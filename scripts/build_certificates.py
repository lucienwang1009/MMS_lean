"""Build the numerical Lean modules used by the main theorem in bounded groups."""
from functools import lru_cache
import os
from pathlib import Path
import re
import subprocess
import argparse

PROJECT = Path(__file__).resolve().parents[1]
HEAVY_MODULES = {
    "MMSFormal.PartB_AveragedMoments.UniformBounds": r"Checks\d+",
    "MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveRows": r".+",
    "MMSFormal.PartC_ExactVerification.FixedMoments.FixedZero": r"High",
    "MMSFormal.PartC_ExactVerification.FixedMoments.Twelve": r"Batch\d+",
    "MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns": r"BandBlock\d+",
    "MMSFormal.PartC_ExactVerification.OneMark":
        r"ContinuousOneMark(?:LeafIndices|Mid2Leaf6|Middle[12]|Upper[AB][12])",
    "MMSFormal.SmallRank.FixedMoments.FixedZero": r"Batch\d+",
    "MMSFormal.SmallRank.FixedMoments.Twelve": r"(?:Batch\d+|F\d+K\d+R\d+)",
    "MMSFormal.SmallRank.FixedMoments.TwelveSigns": r"FixedBlock\d+",
}


def is_heavy(name):
    package, _, module = name.rpartition(".")
    pattern = HEAVY_MODULES.get(package)
    return pattern is not None and re.fullmatch(pattern, module) is not None


def dependencies(roots):
    imports = {}
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in imports:
            continue
        path = PROJECT.joinpath(*name.split(".")).with_suffix(".lean")
        if not path.is_file():
            continue
        deps = [line.split()[1] for line in path.read_text().splitlines()
                if line.startswith("import ")]
        imports[name] = deps
        todo.extend(dep for dep in deps if dep == "MMSFormal" or dep.startswith("MMSFormal."))
    return imports


def build(names):
    if names:
        subprocess.run(["lake", "--log-level=error", "build", *names], cwd=PROJECT, check=True)


def main():
    jobs = int(os.environ.get("MMS_CHECK_JOBS", "2"))
    if jobs < 1:
        raise SystemExit("MMS_CHECK_JOBS must be positive")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", choices=["MMSFormal", "MMSFormal.Complete"])
    graph = dependencies([parser.parse_args().root])
    heavy = {name for name in graph if is_heavy(name)}

    if not heavy:
        return
    # Lake checks transitive hashes as well as the presence of the outputs.
    # On a verified checkout this avoids one Lake startup for every two leaves.
    cached = subprocess.run(
        ["lake", "--no-build", "--log-level=error", "build", *sorted(heavy)],
        cwd=PROJECT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    if cached.returncode == 0:
        return

    @lru_cache(None)
    def prerequisites(name):
        needed = set()
        for dep in graph[name]:
            if dep in graph:
                needed.update(prerequisites(dep))
                if dep in heavy:
                    needed.add(dep)
        return needed

    # Build common dependencies once before opening parallel verification jobs.
    shared = {dep for name in heavy for dep in graph[name] if dep in graph and dep not in heavy}
    # A common module can itself use an earlier group of checked rows.
    # Prebuild it only when all of its own ancestors are light.
    build(sorted(dep for dep in shared if not prerequisites(dep)))
    pending = heavy.copy()
    while pending:
        ready = sorted(name for name in pending
                       if not pending.intersection(prerequisites(name)))
        if not ready:
            raise SystemExit("cycle between certificate modules")
        for start in range(0, len(ready), jobs):
            build(ready[start:start + jobs])
        pending.difference_update(ready)


if __name__ == "__main__":
    main()
