"""Run the formal checks and optionally capture the successful transcript."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")

if sys.argv[1:] not in ([], ["--record"]):
    raise SystemExit("usage: python verify.py [--record]")

lines = []


def log(s):
    print(s, flush=True)
    lines.append(s)


def check(*args):
    log("$ " + " ".join(args).replace(".lake/packages/", "$DEPS/"))
    actual = list(args)
    if args[0] == "git":
        actual[2] = str(pkgs / Path(args[2]).name)
    p = subprocess.run(actual, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    body = p.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n").rstrip()
    log(body)
    if p.returncode:
        raise SystemExit(p.returncode)
    log("exit 0\n")
    return body


source = [Path("InverseCM.lean"), *sorted(Path("InverseCM").glob("*.lean"))]
inputs = source + [Path(s) for s in ("Audit.lean", "Replay.lean", "lean-toolchain",
                                    "lakefile.toml", "lake-manifest.json", "verify.py")]


def digests():
    return [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.as_posix() for p in inputs]


initial = digests()
audit = Path("Audit.lean").read_text(encoding="utf-8")
thms = []
for p in source:
    s = p.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                 r"ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|run_cmd)\b", s):
        raise SystemExit(f"unexpected construct in proof file {p}")
    thms.extend(re.findall(r"^theorem\s+(\S+)", s, flags=re.M))
if not thms or sorted(thms) != sorted(re.findall(
        r"^#print axioms InverseCM\.(\S+)", audit, flags=re.M)):
    raise SystemExit("Audit.lean does not match the public theorem list")
log(f"Source scan passed for {len(source)} modules and {len(thms)} public theorems.")
pkgs = Path(os.environ.get("INVERSE_DEPS", ".lake/packages")).resolve()
log("$DEPS denotes the pinned package directory, optionally set by INVERSE_DEPS.")
paths = []
os.environ["GIT_OPTIONAL_LOCKS"] = "0"
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    folder = ".lake/packages/" + pkg["name"]
    paths.append(str(pkgs / pkg["name"] / ".lake/build/lib/lean"))
    actual = check("git", "-C", folder, "rev-parse", "HEAD").strip()
    if actual != pkg["rev"]:
        raise SystemExit("dependency mismatch: " + folder)
    if check("git", "-C", folder, "status", "--porcelain", "--untracked-files=no").strip():
        raise SystemExit("modified dependency: " + folder)
version = check("lean", "--version")
if "version 4.19.0," not in version:
    raise SystemExit("use the pinned toolchain")
# Always compile into a new directory. No old local .olean is on LEAN_PATH.
os.environ["LEAN_NUM_THREADS"] = "1"
Path(".lake").mkdir(exist_ok=True)
build = tempfile.TemporaryDirectory(prefix="verify-", dir=".lake")
folder = Path(build.name).resolve()
(folder / "InverseCM").mkdir()
os.environ["LEAN_PATH"] = os.pathsep.join([str(folder), *paths])
order = []
def add(p):
    if p in order:
        return
    for dep in re.findall(r"^import InverseCM\.(\w+)", p.read_text(encoding="utf-8"), re.M):
        add(Path("InverseCM") / (dep + ".lean"))
    order.append(p)

add(Path("InverseCM.lean"))
if set(order) != set(source):
    raise SystemExit("import tree incomplete")
log("Fresh serial build. $BUILD denotes a new empty directory.")
for p in order:
    out = p.with_suffix(".olean").as_posix()
    args = ["lean", "-j1", "-DwarningAsError=true", "-o", str(folder / out), p.as_posix()]
    log("$ lean -j1 -DwarningAsError=true -o $BUILD/" + out + " " + p.as_posix())
    res = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if res.stdout:
        log(res.stdout.decode("utf-8", errors="replace").strip())
    if res.returncode:
        raise SystemExit(res.returncode)
    log("exit 0")
output = check("lean", "-j1", "-DwarningAsError=true", "Audit.lean")
n = re.search(r"PASS transitive axiom audit for (\d+) declarations", output)
if n is None:
    raise SystemExit("missing axiom summary")
for name in thms:
    if f"'InverseCM.{name}'" not in output:
        raise SystemExit(f"no axiom output for {name}")
replay = check("lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean")
if f"PASS kernel replay, {len(source)} modules, {n[1]} declarations," not in replay:
    raise SystemExit("incomplete replay or mismatched counts")
for p in source:
    module = ".".join(p.with_suffix("").parts)
    if f"{module}  " not in replay:
        raise SystemExit(f"module missing from replay: {module}")
build.cleanup()
if initial != digests():
    raise SystemExit("inputs changed during verification")
log("SHA-256 of verification inputs\n" + "\n".join(initial))
log("PASS all checks")
if "--record" in sys.argv:
    path = Path("verification/check.txt")
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
