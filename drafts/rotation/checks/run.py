"""Run finite examples and consistency tests in separate Python processes."""

import os
from pathlib import Path
import subprocess
import sys


TESTS = (
    "relative_checks", "check_shapes", "local_tests", "plateau_tests",
    "verify_labels", "verify_schur", "matrix_test", "verify_return",
    "checks", "check_angle", "twists_check", "check_pressure", "check_reflection",
)


def main():
    if not __debug__:
        sys.exit("Rerun without optimisation to enable the mathematical assertions.")
    here = Path(__file__).resolve().parent
    env = os.environ.copy()
    # Many small factorizations run faster with one BLAS thread.
    for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        env[name] = "1"
    for test in TESTS:
        print(f"\n{test}", flush=True)
        subprocess.run([sys.executable, f"{test}.py"], cwd=here, env=env, check=True)
    print(f"\nAll {len(TESTS)} finite checks passed.")


if __name__ == "__main__":
    main()
