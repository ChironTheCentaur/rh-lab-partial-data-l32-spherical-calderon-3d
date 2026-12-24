#!/usr/bin/env python3
"""Verify this package: manifest hashes, Lake build, and axiom audit.

    python3 check.py            # needs elan on PATH; runs `lake exe cache get`, `lake build`,
                                # and `lake build AxiomAudit`
    python3 check.py --no-build # manifest + axiom audit on existing build
    python3 check.py --no-cache # build without running `lake exe cache get`
"""
import glob, hashlib, json, os, re, subprocess, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))
STD = {"propext", "Classical.choice", "Quot.sound"}
res = {"steps": {}}

def run(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).replace("\r", "")

def axioms_of(out):
    got = {}
    for m in re.finditer(
        r"^(?:info:\s+[^:]+:\d+:\d+:\s+)?'(.+?)' "
        r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
        out, re.M | re.S,
    ):
        got[m.group(1)] = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
    return got

ok = True
bad = []
for line in open("MANIFEST.sha256", encoding="utf-8"):
    line = line.rstrip("\n")
    if not line:
        continue
    h, p = line.split("  ", 1)
    if not os.path.exists(p) or hashlib.sha256(open(p, "rb").read()).hexdigest() != h:
        bad.append(p)
res["steps"]["manifest"] = {"ok": not bad, "mismatch": bad}
ok &= not bad

if "--no-build" not in sys.argv:
    if "--no-cache" not in sys.argv:
        run(["lake", "exe", "cache", "get"])
    rc, out = run(["lake", "build", "PartialDataL32SphericalCalderon3D", "Palomar.Solution"])
    res["steps"]["build"] = {"ok": rc == 0, "rc": rc, "tail": out[-3000:]}
    ok &= rc == 0

want = [l.split()[2] for l in open("AUDIT.txt", encoding="utf-8").read().splitlines() if l.startswith("#print axioms ")]
for art in glob.glob(".lake/build/lib/lean/AxiomAudit.*") + glob.glob(".lake/build/ir/AxiomAudit.*"):
    try: os.remove(art)
    except OSError: pass
rc, out = run(["lake", "build", "AxiomAudit"])
got = axioms_of(out)
missing = sorted(set(want) - set(got))
extra = sorted(set(got) - set(want))
nonstd = {d: sorted(a - STD) for d, a in got.items() if a - STD}
a_ok = rc == 0 and not missing and not extra and not nonstd
res["steps"]["axiom_audit"] = {
    "ok": a_ok, "rc": rc, "declarations": len(want),
    "missing": missing, "extra": extra, "nonstandard": nonstd,
}
ok &= a_ok

res["verdict"] = "PASS" if ok else "FAIL"
res["manifest_sha256"] = hashlib.sha256(open("MANIFEST.sha256", "rb").read()).hexdigest()
with open("CHECK_RESULT.json", "w", encoding="utf-8") as fh:
    json.dump(res, fh, indent=1, sort_keys=True)
print(json.dumps({k: v["ok"] for k, v in res["steps"].items()}, indent=1))
print("VERDICT", res["verdict"], "manifest", res["manifest_sha256"][:12])
if not ok and "build" in res["steps"] and not res["steps"]["build"]["ok"]:
    print(res["steps"]["build"]["tail"])
sys.exit(0 if ok else 1)
