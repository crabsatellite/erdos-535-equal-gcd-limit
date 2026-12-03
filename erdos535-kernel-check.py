"""Replay the exact Erdős 535 endpoint using the existing local Lean cache."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


PROJECT = Path(__file__).resolve().parent
MATHLIB = Path(os.environ.get(
    "ERDOS535_MATHLIB", r"E:\Dev\OpenExecution\infra\theorem-notary"
)).resolve()
MATHLIB_REVISION = "3b37d43cfeece59f6ce57bd60b5c7639991ea00c"
MANIFEST_SHA256 = "b5a5899df51aa5dd73186868f0c89a754ceb2f567766f72abbdbfb5b888c9344"
MODULES = ("Erdos535BlockProduct", "Erdos535ValuationLayers", "Erdos535Limit")


def require_sha256(path: Path, expected: str) -> None:
    with path.open("rb") as handle:
        digest = hashlib.file_digest(handle, "sha256").hexdigest()
    if digest != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path}")


def git_head(repository: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "HEAD"], text=True
    ).strip()


def verify_environment() -> tuple[Path, Path, dict[str, str]]:
    toolchain = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2"
    lean = toolchain / "bin" / "lean.exe"
    checker = toolchain / "bin" / "leanchecker.exe"
    require_sha256(lean, "5bead9b39d9a23306507fb59277995b94e71787d86d76a9ed3fb248b1ed3f995")
    require_sha256(checker, "e33d5edb5dbd039b4b1de1a5931b6375245c3b01f72cf162689f11518a6bbe15")
    if git_head(MATHLIB) != MATHLIB_REVISION:
        raise RuntimeError("Mathlib checkout revision changed")
    manifest = MATHLIB / "lake-manifest.json"
    require_sha256(manifest, MANIFEST_SHA256)
    cache = Path(".lake", "build", "lib", "lean")
    search_paths = [PROJECT, MATHLIB / cache]
    for package in json.loads(manifest.read_text(encoding="utf-8"))["packages"]:
        directory = MATHLIB / ".lake" / "packages" / package["name"]
        if git_head(directory) != package["rev"]:
            raise RuntimeError(f"dependency checkout revision changed for {package['name']}")
        if (directory / cache).is_dir():
            search_paths.append(directory / cache)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, search_paths))
    env["LEAN_SYSROOT"] = str(toolchain)
    return lean, checker, env


def verify() -> None:
    policy = json.loads((PROJECT / "erdos535-kernel-policy.json").read_text(encoding="utf-8"))
    receipt_path = PROJECT / policy["receipt_path"]
    lease_path = receipt_path.with_suffix(receipt_path.suffix + ".lock")
    lease = json.loads(lease_path.read_text(encoding="utf-8"))
    if lease["pid"] != os.getppid() or lease["receipt_id"] != policy["receipt_id"]:
        raise RuntimeError("Paper Infrastructure execution lease does not match this verifier")
    lean, checker, env = verify_environment()
    contract = policy["kernel_contract"]
    allowed_axioms = set(contract["allowed_axioms"])
    outputs = [PROJECT / f"{module}.olean" for module in MODULES]
    for path in outputs:
        if path.exists():
            raise RuntimeError(f"existing output could shadow a fresh compilation: {path}")
    created = []
    try:
        for module, output in zip(MODULES, outputs, strict=True):
            created.append(output)
            result = subprocess.run(
                [str(lean), "--trust=0", f"--root={PROJECT}", "-o", str(output), f"{module}.lean"],
                cwd=PROJECT, env=env, check=True, text=True, encoding="utf-8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180,
            )
            print(result.stdout, end="", flush=True)
        audited = {
            name: {axiom.strip() for axiom in axioms.split(",")}
            for name, axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", result.stdout, re.M)
        }
        for endpoint in contract["endpoint_declarations"]:
            if audited.get(endpoint) != allowed_axioms:
                raise RuntimeError(f"unexpected axiom inventory for {endpoint}")
            print(f"audited={endpoint}", flush=True)
        subprocess.run(
            [str(checker), "--fresh", "-v", "Erdos535Limit"],
            cwd=PROJECT, env=env, check=True,
        )
        print("erdos535_fresh_kernel_replay=passed")
    finally:
        for output in created:
            output.unlink(missing_ok=True)


if __name__ == "__main__":
    try:
        verify()
    except subprocess.CalledProcessError as exc:
        if exc.stdout:
            print(exc.stdout, file=sys.stderr, end="")
        raise
