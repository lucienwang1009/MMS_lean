"""Compare the 61 records of the 24-page edition with the selected Lean declarations."""
import argparse
import ast
from fractions import Fraction as F
import json
import os
from pathlib import Path
import re

FIELDS = ("pLo", "pHi", "uHi", "lo", "hi", "other", "bgLo", "bgHi")

def make_row(name, bounds, polys):
    p_lo, p_hi, u_hi, lo, hi, other, bg_lo, bg_hi = map(F, bounds)
    positive = lo >= 0
    factor = 1 - p_hi * u_hi
    support = (-other, hi / factor) if positive else (lo / factor, other)
    if (not positive and hi > 0 or lo > hi or p_lo > p_hi or factor <= 0
            or (bg_lo, bg_hi) != support):
        raise ValueError(f"invalid marked or residual interval for {name}")
    if len(polys) != 2 or any(len(cs) != 9 or type(cs[-1]) is not int or cs[-1] == 0
                               or any(type(c) is not int for c in cs) for cs in polys):
        raise ValueError(f"invalid octic witness for {name}")
    return {"name": name, **dict(zip(FIELDS, map(str, bounds))), "positive": positive, "polys": polys}

def rational(x):
    return str(F(x))

def mark(interval):
    if interval is None:
        return "none"
    a, b = map(F, interval)
    if a > b or a < 0 < b:
        raise ValueError(f"invalid signed mark {interval}")
    return f"some ({a},{b})"

def integer_poly(poly):
    if len(poly) not in (9, 13) or any(type(c) is not int for c in poly):
        raise ValueError("expected an octic or twelfth-degree integer witness")
    return "[" + ", ".join(map(str, poly)) + "]"

def polynomial_fields(polys):
    if len(polys) == 1:
        return (integer_poly(polys[0]), integer_poly(polys[0]))
    if len(polys) != 2:
        raise ValueError("too many branches")
    return tuple(map(integer_poly, polys))


PROJECT = Path(__file__).resolve().parents[1]
EXACT_VERIFICATION = PROJECT / "MMSFormal" / "PartC_ExactVerification"
DEFAULT_SOURCE = PROJECT / "paper" / "verification"


def read_json(path):
    return json.loads(path.read_text())


def declaration(text, name):
    match = re.search(rf"^def {re.escape(name)}\s*:.*?(?=\n\s*\n|\Z)", text, re.M | re.S)
    if not match:
        raise ValueError(f"missing Lean declaration {name}")
    return match.group()


def compare_declaration(text, name, typ, fields):
    expected = f"def {name} : {typ} := ⟨" + ",".join(fields) + "⟩"
    actual = declaration(text, name)
    if "".join(expected.split()) != "".join(actual.split()):
        raise ValueError(f"{name}: Lean declaration differs from the edition's parameters or polynomial")


def source_value(node, values=None):
    """Read literal data, small arithmetic expressions and Fraction calls without importing the verifier."""
    if isinstance(node, (ast.List, ast.Tuple)):
        return [source_value(item, values) for item in node.elts]
    if isinstance(node, ast.Name):
        return values[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -source_value(node.operand, values)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "F":
        return F(*(source_value(arg, values) for arg in node.args))
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
        return source_value(node.left, values) ** source_value(node.right, values)
    return ast.literal_eval(node)


def assignment(statements, name):
    for node in statements:
        if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name:
            return node.value
    raise ValueError(f"missing verifier assignment {name}")


def module(path):
    return ast.parse(path.read_text()).body


def function(statements, name):
    return next(node.body for node in statements if isinstance(node, ast.FunctionDef) and node.name == name)


def single_call(statements, name):
    calls = [n for stmt in statements for n in ast.walk(stmt) if isinstance(n, ast.Call)
             and isinstance(n.func, ast.Name) and n.func.id == name]
    if len(calls) != 1:
        raise ValueError(f"expected one verifier call to {name}, found {len(calls)}")
    return calls[0]


def compare_bands(source, text):
    lower = read_json(source / "proof/certificates/cells.json")
    scale = source_value(assignment(module(source / "proof/verify_new.py"), "SCALE"))
    names = []
    for row in lower:
        name = "lower" + row["name"][0].upper() + row["name"][1:]
        if F(row["u"][0]) != 0:
            raise ValueError(f"{name}: a nonzero lower endpoint for 1/k")
        compare_declaration(text, name, "BandRow", [
            *map(rational, row["p"]), rational(row["u"][1]), mark(row["mark"]),
            *map(rational, row["bg"]), "1", str(scale), *polynomial_fields(row["polys"])])
        names.append(name)
    selected = re.findall(r'\blower[A-Z]\w*', declaration(text, "lowerRows").split(":=", 1)[1])
    if len(lower) != 16 or names != selected:
        raise ValueError("lower record IDs differ from the 16 lowerRows")

    def zero(name, p_lo, p_hi, u_span, lo, hi, multiplier, denominator, coefficients):
        if u_span[0] != 0:
            raise ValueError(f"{name}: a nonzero lower endpoint for 1/k")
        compare_declaration(text, name, "BandRow", [
            rational(p_lo), rational(p_hi), rational(u_span[1]), "none", rational(lo), rational(hi),
            rational(multiplier), str(denominator), *polynomial_fields([coefficients])])
        names.append(name)

    twelfth = module(source / "slices/verify_twelfth.py")
    scale = source_value(assignment(twelfth, "SCALE"))
    central = function(twelfth, "verify")
    pl, ph, ul, uh = map(source_value, single_call(central, "coefficient_rows").args[1:])
    left, right = map(source_value, single_call(central, "four_draw_rows").args)
    zero("middleCentral", pl, ph, (ul, uh), left, right, 1, scale,
         read_json(source / "slices/small_coordinates.json"))
    middle = function(module(source / "verify.py"), "middle")
    cap = source_value(assignment(middle, "cap"))
    scale8 = source_value(assignment(module(source / "common/verify_eighth_moment.py"), "SCALE"))
    box = source_value(assignment(middle, "boxes"), {"cap": cap})
    if box[2] != box[3]:
        raise ValueError("complementMiddle: the two draw intervals differ")
    zero("complementMiddle", *box[0], box[1], *box[2],
         source_value(single_call(middle, "verify_band").args[1]), scale8,
         source_value(assignment(middle, "coeff")))
    aux_fn = function(twelfth, "verify_auxiliary")
    target = source_value(assignment(aux_fn, "target"))
    u_span = tuple(map(source_value, single_call(aux_fn, "coefficient_rows").args[3:5]))
    auxiliary = read_json(source / "slices/auxiliary.json")
    if len(auxiliary) != 3:
        raise ValueError("expected three twelfth-degree complement records")
    for i, row in enumerate(auxiliary, 1):
        cap = F(row["cap"])
        zero(f"complementLower{i}", row["lo"], row["hi"], u_span, -cap, cap, target, scale, row["coeff"])
    return names


def compare_octics(source, text):
    names = []

    def check(name, values, polys):
        row = make_row(name, tuple(map(F, values)), polys)
        branches = "fun | false => " + str(polys[0]) + " | true => " + str(polys[1])
        fields = [row[key] for key in FIELDS] + [str(row["positive"]).lower(), branches]
        compare_declaration(text, name, "Row", fields)
        names.append(name)

    scale = source_value(assignment(module(source / "common/verify_conditioned.py"), "SCALE"))
    if scale != 10**10:
        raise ValueError("continuous octic scale differs from the Lean 10^10 normalization")
    middle = read_json(source / "slices/one_mark.json")
    if len(middle) != 5:
        raise ValueError("expected five middle single-mark records")
    for i, r in enumerate(middle, 1):
        check(f"mid{i}", (r["pl"], r["ph"], "1/9", r["lo"], r["hi"], r["other"], r["zlo"], r["zhi"]), r["polys"])
    coeffs = module(source / "upper/coefficients48.py")
    data = {name: source_value(assignment(coeffs, name)) for name in ("conditioned", "conditioned475")}
    upper = function(module(source / "verify.py"), "upper")
    loop = next(node for node in upper if isinstance(node, ast.For))
    bands = source_value(loop.iter, data)
    for label, (lo, hi, rows, end) in zip(("A", "B"), bands, strict=True):
        cuts = source_value(assignment(loop.body, "cuts"), {"end": end})
        if len(cuts) != 5:
            raise ValueError(f"expected five upper intervals in density band {label}")
        for i, ((a, b, cap), polys) in enumerate(zip(cuts, rows, strict=True), 1):
            a, b, cap = (F(v, 100) for v in (a, b, cap))
            check(f"upper{label}{i}", (lo, hi, F(1, 8), a, b, cap, -cap, b / (1-hi/8)), polys)
    return names


def compare_fixed(source, text):
    selected = declaration((EXACT_VERIFICATION / "FixedPairs/SelectedRows.lean").read_text(), "rows")
    names = re.findall(r"\bf\d+k\d+r\d+\b", selected)
    if len(names) != 25:
        raise ValueError("expected 25 selected Lean fixed rows")
    for name, row in zip(names, read_json(source / "slices/finite.json"), strict=True):
        if row["deg"] != 12 or len(row["heads"]) > 1:
            raise ValueError(f"{name}: unexpected degree or more than one mark")
        compare_declaration(text, name, "FixedRow", [
            str(row["n"]), str(row["k"]), mark(next(iter(row["heads"]), None)),
            *map(rational, row["bg"]), rational(row["target"]), str(row.get("scale", 10**12)),
            *polynomial_fields(row["polys"]), str(row.get("draw_splits", 1))])
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", nargs="?", type=Path,
                        default=Path(os.environ.get("MMS_EDITION24_SOURCES") or DEFAULT_SOURCE),
                        help="edition directory or its verification subdirectory "
                             "(default: MMS_EDITION24_SOURCES or bundled paper/verification)")
    path = parser.parse_args().edition
    source = path / "verification" if (path / "verification").is_dir() else path
    if not (source / "verify.py").is_file():
        parser.error(f"could not find the paper's verification/verify.py under {path}")
    archive = (EXACT_VERIFICATION / "Archive/TwelveArchive.lean").read_text()
    bands = compare_bands(source, archive)
    octics = compare_octics(source, (EXACT_VERIFICATION / "OneMark/ContinuousOneMarkData.lean").read_text())
    fixed = compare_fixed(source, archive)
    if len(set(bands + octics + fixed)) != 61:
        raise ValueError("expected 61 distinct edition records")
    print(f"Matched 61 edition records: {len(bands)} continuous moment, "
          f"{len(octics)} continuous octic, {len(fixed)} fixed.")


if __name__ == "__main__":
    main()
