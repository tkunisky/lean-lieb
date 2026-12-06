"""Check archived multipliers and the containment test on all width-16 core shapes."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations_with_replacement
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CERTIFICATES = HERE.parents[2]
ARCHIVES = CERTIFICATES / "d13_durfee13" / "product_w16"
CHECKPOINT = CERTIFICATES / "d13_durfee13" / "product_other_widths" / "d13_checkpoint.json.gz"


def archives_for(order):
    native = {
        178:["level-178.gz"],179:["level-179.gz"],180:["level-180.gz"],
        181:["band-181.gz","fill-181.gz","thick-181.gz"],
        182:["band-182.gz","repair182a.gz","repair182b.gz"],
        183:["layer-183.gz"],184:["level-184.gz"],185:["band-185.gz"],
        186:["level-186.gz"],187:["band-187.gz"],188:["level-ge188.gz"],
    }
    paths = [ARCHIVES/name for n,names in native.items() if n<=order for name in names]
    mixed = [ARCHIVES/"mixed183a.jsonl.gz"] if order>=183 else []
    mixed.extend(path for n in range(184,min(order,187)+1)
                 if (path:=ARCHIVES/f"extra-{n}.jsonl.gz").exists())
    if order>=188:
        mixed.append(ARCHIVES/"extra-ge188.jsonl.gz")
    return paths,mixed


def read_pack():
    with gzip.open(ARCHIVES / "packed-16.txt.gz", "rb") as stream:
        packed = stream.read()
    with gzip.open(CHECKPOINT, "rt") as stream:
        assert sha256(packed).hexdigest() == json.load(stream)["16"]["sha256"]
    profiles = {}
    for row in packed.splitlines():
        z = tuple(map(int, row.split()))
        h = tuple(j-c for j,c in enumerate(z,1))
        assert len(z)==16 and 12>=h[0] and h[-1]>=1 and h==tuple(sorted(h,reverse=True))
        key = sum(1<<(c+11) for c in z)
        assert key not in profiles
        profiles[key] = h[13:]
    assert len(profiles)==38812
    return profiles


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("verifier", type=Path)
    parser.add_argument("order", type=int)
    parser.add_argument("archives", nargs="*", type=Path)
    parser.add_argument("--all", action="store_true",help="use the complete archives for this order")
    parser.add_argument("--report-missing", action="store_true")
    parser.add_argument("--tableau", action="append", type=Path, default=[])
    parser.add_argument("--mixed", nargs="+", type=Path, default=[],
                        help="archives with explicitly listed ordinary signs")
    parser.add_argument("--prior-signed", type=Path,
                        help="use the exact earlier searches in the d13_packed/ checkpoint")
    parser.add_argument("--shape", help="check one core, given as comma-separated rows")
    parser.add_argument("--incidence-only", action="store_true",
                        help="count containment only, omitting the arithmetic replays")
    args = parser.parse_args()
    if args.all:
        if args.archives or args.mixed:
            parser.error("give archive paths or use --all")
        args.archives,args.mixed = archives_for(args.order)
    profiles, seen = read_pack(), set()
    shape_filter = None
    eligible = {k for k,b in profiles.items() if 172+sum(b)<=args.order}
    if args.shape:
        shape_filter = tuple(map(int,args.shape.split(",")))
        assert len(shape_filter)==13 and shape_filter[0]==16 and shape_filter[-1]>=13
        assert shape_filter==tuple(sorted(shape_filter,reverse=True)) and sum(shape_filter)<=args.order
        h = tuple(sum(x>=j for x in shape_filter[1:]) for j in (14,15,16))
        eligible = {k for k,b in profiles.items() if all(x<=y for x,y in zip(b,h))}
    for path in args.archives:
        with gzip.open(path, "rb") as stream:
            rows = []
            for line in stream:
                key = int(line.split()[0])
                assert key in profiles
                if key in eligible:
                    assert key not in seen
                    seen.add(key)
                    rows.append(line)
        if rows and not args.incidence_only:
            subprocess.run([str(args.verifier.resolve()),"16"], input=b"".join(rows), check=True)
    if args.mixed:
        if not args.incidence_only:
            sys.path.insert(0,str(HERE.parent/"d13_packed"))
            import mixed_height
        for path in args.mixed:
            with gzip.open(path,"rt") as stream:
                for line in stream:
                    z, terms = json.loads(line)
                    assert len(z)==16 and z==sorted(set(z)) and terms
                    key = sum(1<<(c+11) for c in z)
                    assert key in profiles
                    if key in eligible:
                        assert key not in seen
                        if not args.incidence_only:
                            assert mixed_height.recheck.verify(tuple(z),terms)>=0
                        seen.add(key)
    if args.prior_signed:
        keys=list(profiles)
        with gzip.open(CHECKPOINT,"rt") as stream:
            blocks=json.load(stream)["16"]["blocks"]
        with gzip.open(ARCHIVES/"packed-16.txt.gz","rb") as stream:
            rows=stream.readlines()
        for block in blocks:
            needed=[i for i in block["passed"] if keys[i] in eligible and keys[i] not in seen]
            if needed and not args.incidence_only:
                with tempfile.TemporaryDirectory() as scratch:
                    src,dst=Path(scratch)/"input",Path(scratch)/"remaining"
                    src.write_bytes(b"".join(rows[i] for i in needed))
                    cmd=[args.prior_signed.resolve(),"16",src,dst,str(block["order"])]
                    env=os.environ.copy()
                    env.pop("LIEB_NUMERIC_SIGN_SELECTION",None)
                    if block["numeric"]:
                        env["LIEB_NUMERIC_SIGN_SELECTION"]="1"
                    if block["adaptive"]:
                        cmd.append("adaptive")
                    subprocess.run(cmd,env=env,check=True)
                    assert not dst.read_bytes()
            if needed:
                print("earlier checkpoint decisions",block["name"],len(needed))
                seen.update(keys[i] for i in needed)
    tableau_shapes = set()
    for path in args.tableau:
        if args.incidence_only:
            with (gzip.open(path,"rt") if path.suffix==".gz" else path.open()) as stream:
                src=tuple(json.load(stream)["source"])
        else:
            sys.exit("--tableau replays one of the two width-16 tableau exits, which this archive does not hold; "
                     "the type certificates cover every core without them (use --incidence-only to count one)")
        assert src not in tableau_shapes
        tableau_shapes.add(src)
    missing = Counter(profiles[key] for key in profiles.keys()-seen)
    counts, failures = Counter(), {}
    for rev in combinations_with_replacement(range(13),3):
        h = rev[::-1]
        n = 172+sum(h)
        if n>args.order:
            continue
        count = sum(v for b,v in missing.items() if all(x<=y for x,y in zip(b,h)))
        shape = (16,)+tuple(13+sum(x>=i for x in h) for i in range(1,13))
        if shape_filter and shape!=shape_filter:
            continue
        if count and shape not in tableau_shapes:
            failures[h]=count
        else:
            counts[n]+=1
    print("certified width-16 cores by order", sorted(counts.items()))
    print("accounted for",len(seen),"packed types;",len(tableau_shapes),"tableau sources;",
          sum(counts.values()),"cores through",args.order)
    if args.incidence_only:
        print("incidence only; arithmetic replay omitted")
    if failures:
        print("cores with missing types",failures)
        if not args.report_missing:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
