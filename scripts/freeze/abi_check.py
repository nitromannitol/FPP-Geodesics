#!/usr/bin/env python3
"""Recompute the ABI hash of frozen theorem anchors and compare it with the manifest (the frozen-anchor guard
checks file hashes but does not recompute `abi_sha256`).

The ABI hash is the SHA-256 of the elaborated `#check @<export>` text.
usage (repository root, modules already built):
  python3 scripts/freeze/abi_check.py <manifest.json> <scratch dir outside the repo> [export ...]
With no exports, every theorem entry of the manifest is checked. Exit 1 on any mismatch.
Each entry is hashed under three printing conventions: plain, and with `open scoped Topology` (the anchors frozen on
2026-11-12 were hashed with it, so `nhds 0` printed as `𝓝 0`), and with the opens of the strict-convexity statement files
(`open MeasureTheory ProbabilityTheory Filter Set` and `open scoped ENNReal NNReal Topology`, used for
`frozen-anchors-strict.json`); an entry matches if one of the three hashes equals the record.
"""
import hashlib, json, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
mpath, scratch = ROOT / sys.argv[1], Path(sys.argv[2]).resolve()
if ROOT in scratch.parents or scratch == ROOT:
    sys.exit("the scratch directory must be outside the repository")
m = json.loads(mpath.read_text(encoding="utf-8"))
want = set(sys.argv[3:])
entries = [a for a in m["anchors"] if a.get("kind") == "theorem" and (not want or a["export"] in want)]
mods = sorted({a["path"][:-len(".lean")].replace("/", ".") for a in entries})
scratch.mkdir(parents=True, exist_ok=True)
abi = {}
for tag, opener in (("plain", []), ("topology", ["open scoped Topology"]),
                    ("strict", ["open MeasureTheory ProbabilityTheory Filter Set", "open scoped ENNReal NNReal Topology"])):
    lines = [f"import {x}" for x in mods] + [""] + opener
    for a in entries:
        lines += [f'#eval IO.println "@@SEP {a["export"]}@@"', f"#check @{a['export']}"]
    lines.append('#eval IO.println "@@END@@"')
    probe = scratch / "AbiCheck.lean"
    probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
    out = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, capture_output=True, text=True).stdout
    probe.unlink()
    stream = out.split("@@END@@")[0]
    if "error:" in stream:
        sys.exit("probe error:\n" + stream[:2000])
    for block in stream.split("@@SEP ")[1:]:
        name, _, rest = block.partition("@@")
        abi.setdefault(name.strip(), {})[tag] = hashlib.sha256(rest.strip().encode("utf-8")).hexdigest()
bad = [a["export"] for a in entries if a["abi_sha256"] not in abi.get(a["export"], {}).values()]
print(f"{mpath.name}: {len(entries)} theorem anchors, ABI mismatches {len(bad)} {bad}")
sys.exit(1 if bad else 0)
