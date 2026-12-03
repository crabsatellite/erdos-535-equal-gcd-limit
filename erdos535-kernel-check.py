"""Replay Erdős #535 endpoints from source and run `leanchecker --fresh`."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


PROJECT = Path(__file__).resolve().parent
TOOLCHAIN_DIR = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.34.1"
LEAN_EXE_SHA256 = "fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b"
LEANCHECKER_EXE_SHA256 = "1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f"
MATHLIB_REVISION = "d13f23b723b8a846827a245b89c10fc7d3f11612"

KERNEL_ONLY_MODULES = (
    "Erdos535BlockProduct",
    "Erdos535ValuationLayers",
    "Erdos535Limit",
    "Erdos535Constants",
    "Erdos535OpenAISunflowerStatement",
)
KERNEL_ONLY_CHECK_ROOTS = (
    "Erdos535Limit",
    "Erdos535Constants",
    "Erdos535OpenAISunflowerStatement",
)

REFGATED_MODULES = KERNEL_ONLY_MODULES + ("Erdos535ReferenceGate",)
REFGATED_CHECK_ROOTS = ("Erdos535ReferenceGate",)
REFGATED_ENDPOINTS = (
    "Erdos535ReferenceGate.optimalRate_ne_top_refGated",
    "Erdos535ReferenceGate.erdos535_limit_refGated",
    "Erdos535ReferenceGate.erdos535_equation_eight_refGated",
    "Erdos535ReferenceGate.sub_one_le_optimalBase_refGated",
    "Erdos535ReferenceGate.tendsto_uniformRoots_optimalBase_refGated",
)
REFGATED_ALLOWED_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Erdos535ReferenceGate.openai_erdosRadoSunflower",
}
REFGATED_ID = "RG-OPENAI-2026-SUNFLOWER-THEOREM-1-1"


def sha256_file(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def require_sha256(path: Path, expected: str) -> None:
    if sha256_file(path) != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path}")


def git_head(repository: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "HEAD"], text=True
    ).strip()


def verify_environment(build_dir: Path) -> tuple[Path, Path, dict[str, str]]:
    lean_bin = TOOLCHAIN_DIR / "bin"
    lean = lean_bin / "lean.exe"
    checker = lean_bin / "leanchecker.exe"
    require_sha256(lean, LEAN_EXE_SHA256)
    require_sha256(checker, LEANCHECKER_EXE_SHA256)

    manifest_path = PROJECT / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    packages_dir = PROJECT / manifest.get("packagesDir", ".lake/packages")
    cache_rel = Path(".lake", "build", "lib", "lean")

    mathlib_seen = False
    search_paths = [build_dir]
    for package in manifest["packages"]:
        name = package["name"]
        rev = package["rev"]
        directory = packages_dir / name
        if git_head(directory) != rev:
            raise RuntimeError(f"dependency checkout revision changed for {name}")
        if name == "mathlib":
            if rev != MATHLIB_REVISION:
                raise RuntimeError(f"mathlib revision {rev} != expected {MATHLIB_REVISION}")
            mathlib_seen = True
        if (directory / cache_rel).is_dir():
            search_paths.append(directory / cache_rel)
    if not mathlib_seen:
        raise RuntimeError("mathlib entry missing from lake-manifest.json")

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, search_paths))
    env["LEAN_SYSROOT"] = str(TOOLCHAIN_DIR)
    env["PATH"] = f"{lean_bin}{os.pathsep}{env.get('PATH', '')}"
    return lean, checker, env


def check_lease(policy_filename: str) -> dict:
    policy = json.loads((PROJECT / policy_filename).read_text(encoding="utf-8"))
    receipt_path = PROJECT / policy["receipt_path"]
    lease_path = receipt_path.with_suffix(receipt_path.suffix + ".lock")
    lease = json.loads(lease_path.read_text(encoding="utf-8"))
    if lease["pid"] != os.getppid() or lease["receipt_id"] != policy["receipt_id"]:
        raise RuntimeError("Paper Infrastructure execution lease does not match this verifier")
    return policy


def compile_and_collect_axioms(
    lean: Path, env: dict[str, str], build_dir: Path, modules: tuple[str, ...]
) -> dict[str, set[str]]:
    outputs = []
    for module in modules:
        output = build_dir / f"{module}.olean"
        result = subprocess.run(
            [str(lean), "--trust=0", f"--root={PROJECT}", "-o", str(output), f"{module}.lean"],
            cwd=PROJECT,
            env=env,
            check=True,
            text=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=240,
        )
        print(result.stdout, end="", flush=True)
        outputs.append(result.stdout)

    combined = "\n".join(outputs)
    return {
        name: {axiom.strip() for axiom in axioms.split(",") if axiom.strip()}
        for name, axioms in re.findall(
            r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", combined, re.M
        )
    }


def verify_reference_gate_metadata() -> None:
    gates_doc = json.loads((PROJECT / "erdos535-reference-gates.json").read_text(encoding="utf-8"))
    ev_doc = json.loads((PROJECT / "erdos535-reference-gate-evidence.json").read_text(encoding="utf-8"))

    gate = next((g for g in gates_doc["gates"] if g["id"] == REFGATED_ID), None)
    if gate is None or gate.get("status") != "active":
        raise RuntimeError(f"active reference gate {REFGATED_ID} missing")

    receipt = next((r for r in ev_doc["receipts"] if r["gate_id"] == REFGATED_ID), None)
    if receipt is None or receipt.get("review", {}).get("status") != "verified":
        raise RuntimeError(f"verified evidence receipt for {REFGATED_ID} missing")

    stmt_path = PROJECT / gate["statement_file"]
    actual_sha = sha256_file(stmt_path)
    if actual_sha != gate["statement_sha256"]:
        raise RuntimeError("statement_sha256 mismatch in erdos535-reference-gates.json")
    if actual_sha != receipt["formalization"]["statement_sha256"]:
        raise RuntimeError("statement_sha256 mismatch in erdos535-reference-gate-evidence.json")
    if gate.get("lean_declaration") != "Erdos535ReferenceGate.openai_erdosRadoSunflower":
        raise RuntimeError("unexpected lean_declaration in reference gate")

    print(f"reference_gate_verified={REFGATED_ID}", flush=True)


def run_fresh_checker(checker: Path, env: dict[str, str], roots: tuple[str, ...]) -> None:
    for root in roots:
        subprocess.run(
            [str(checker), "--fresh", "-v", root],
            cwd=PROJECT,
            env=env,
            check=True,
            timeout=600,
        )


def verify_kernel_only() -> None:
    policy = check_lease("erdos535-kernel-policy.json")
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])

    with tempfile.TemporaryDirectory(prefix="erdos535_kernel_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, KERNEL_ONLY_MODULES)
        for endpoint in contract["endpoint_declarations"]:
            if audited.get(endpoint) != allowed_axioms:
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, KERNEL_ONLY_CHECK_ROOTS)
        print("erdos535_fresh_kernel_replay=passed", flush=True)


def verify_reference_gated() -> None:
    check_lease("erdos535-refgated-policy.json")
    verify_reference_gate_metadata()

    with tempfile.TemporaryDirectory(prefix="erdos535_refgated_") as tmp:
        build_dir = Path(tmp)
        lean, checker, env = verify_environment(build_dir)
        audited = compile_and_collect_axioms(lean, env, build_dir, REFGATED_MODULES)
        for endpoint in REFGATED_ENDPOINTS:
            if audited.get(endpoint) != REFGATED_ALLOWED_AXIOMS:
                raise RuntimeError(
                    f"unexpected axiom inventory for {endpoint}: {audited.get(endpoint)}"
                )
            print(f"audited={endpoint}", flush=True)
        run_fresh_checker(checker, env, REFGATED_CHECK_ROOTS)
        print("erdos535_refgated_fresh_replay=passed", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("kernel-only", "reference-gated"),
        default="kernel-only",
        help="Verification slice to compile and replay.",
    )
    args = parser.parse_args()
    if args.mode == "kernel-only":
        verify_kernel_only()
    else:
        verify_reference_gated()


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr, end="")
        raise
