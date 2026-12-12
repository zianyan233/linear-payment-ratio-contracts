"""Rebuild every local module, check each named axiom report, replay exact tests."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    "DShape": [
        "Contracts.discrete_max",
        "Contracts.radius_spec",
        "Contracts.knot_spec",
        "Contracts.contacts",
        "Contracts.frame_eq",
        "Contracts.meets"
    ],
    "DChord": [
        "Contracts.covering",
        "Contracts.cover_from_zero",
        "Contracts.price_floor",
        "Contracts.short_floor",
        "Contracts.fits_iff",
        "Contracts.chord",
        "Contracts.leftmost"
    ],
    "DMenu": [
        "Contracts.near_width",
        "Contracts.near_menu",
        "Contracts.reduced_menu",
        "Contracts.blend"
    ],
    "DMarket": [
        "Contracts.Project.retain",
        "Contracts.Project.canonical",
        "Contracts.Project.sole_outcome",
        "Contracts.Project.bounds_nonneg"
    ],
    "DSample": [
        "Contracts.Project.union_gain",
        "Contracts.Project.gain_from_best",
        "Contracts.Project.sample"
    ],
    "DOffers": [
        "Contracts.Project.mixed_offer",
        "Contracts.Project.floor_offer",
        "Contracts.Project.light_cost",
        "Contracts.Project.light_offer"
    ],
    "DLevy": [
        "Contracts.covered_levy",
        "Contracts.charge"
    ],
    "DUpper": [
        "Contracts.two",
        "Contracts.wide",
        "Contracts.comparison",
        "Contracts.upper"
    ],
    "DStar": [
        "Contracts.Star.bounded",
        "Contracts.Star.with_head",
        "Contracts.Star.with_cost",
        "Contracts.Star.normalized",
        "Contracts.Star.all_work",
        "Contracts.Star.profit_all",
        "Contracts.Star.wage_floor"
    ],
    "DFinite": [
        "Contracts.lower",
        "Contracts.candidates",
        "Contracts.at_peak",
        "Contracts.formula",
        "Contracts.width_cover"
    ],
    "DOpt": [
        "Contracts.Project.trim",
        "Contracts.Project.realized_pay",
        "Contracts.Project.hit",
        "Contracts.Project.realize",
        "Contracts.Project.opt_bounds",
        "Contracts.Project.opt_le",
        "Contracts.Project.constant_opt"
    ],
    "DPrice": [
        "Contracts.ratio_one",
        "Contracts.controls",
        "Contracts.price_cap",
        "Contracts.price_valid",
        "Contracts.price_exact",
        "Contracts.price_lower",
        "Contracts.price_sandwich"
    ],
    "DProfile": [
        "Contracts.critical_exists",
        "Contracts.critical_share",
        "Contracts.certificate",
        "Contracts.critical_unique",
        "Contracts.limit_upper",
        "Contracts.limit_contact"
    ],
    "DGrid": [
        "Contracts.scaling",
        "Contracts.grid_limit",
        "Contracts.profile_limit",
        "Contracts.peak_limit",
        "Contracts.floor_limit"
    ],
    "DCurve": [
        "Contracts.near_contact",
        "Contracts.far_contact",
        "Contracts.candidate_limit"
    ],
    "DLimit": [
        "Contracts.eventually_one",
        "Contracts.shifted_limit",
        "Contracts.comparison_limit",
        "Contracts.proportional_limit",
        "Contracts.endpoint"
    ],
    "DSides": [
        "Contracts.low_bound",
        "Contracts.sublinear",
        "Contracts.high_bound",
        "Contracts.superlinear"
    ],
    "DExtent": [
        "Contracts.singletons",
        "Contracts.price_valid_all",
        "Contracts.price_lower_all"
    ]
}
CASES = ["markets", "frontier"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "expected Lean 4.33.1")
    require({f.stem for f in (ROOT / "lean").glob("*.lean")} == set(MODULES),
            "unexpected Lean source list")
    done = 0
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="2")
        extra = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        extra = [p for p in extra if not any((Path(p) / (name + ".olean")).is_file()
                                              for name in MODULES)]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + extra)
        for module, expected in MODULES.items():
            src = ROOT / "lean" / (module + ".lean")
            data = src.read_text()
            forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|partial|"
                         r"extern|run_tac|elab|macro)\b")
            require(not re.search(forbidden, data), module + ": prohibited syntax")
            (Path(tmp) / src.name).write_text(data)
            proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", src.name],
                                  cwd=tmp, env=env, capture_output=True, text=True)
            log = (proc.stdout + proc.stderr).strip()
            print(log, flush=True)
            require(proc.returncode == 0 and not re.search(r"warning:|error:|sorryAx", log),
                    module + ": compilation")
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
            require(len(reports) == data.count("#print axioms") and [n for n, _ in reports] == expected,
                    module + ": unexpected axiom report")
            for name, axioms in reports:
                require(set(axioms.split(", ")) <= ALLOWED, name + ": nonstandard dependency")
                done += 1
    print(f"PASS {len(MODULES)} source modules; {done} named axiom checks", flush=True)
    for name in CASES:
        path = ROOT / "verification" / (name + ".py")
        got = subprocess.check_output([sys.executable, "-B", str(path)])
        require(got == path.with_suffix(".json").read_bytes(), name + ": output mismatch")
        print(f"PASS {name}.py: exact output matches", flush=True)


if __name__ == "__main__":
    main()

