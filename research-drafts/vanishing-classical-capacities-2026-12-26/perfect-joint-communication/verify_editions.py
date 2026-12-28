"""Verify immutable public Git trees without changing either checkout.

Pass a clone of eidetic-arithmetic/finite-memory-realization as the sole
argument. The private repository must contain the source revisions below.
Normal operation is read-only. --emit-receipt writes the corrected parent
manifest to stdout, with paths relative to the public vanishing folder.
"""
import argparse
import csv
from hashlib import sha256
from io import StringIO
from pathlib import Path
from subprocess import check_output

OLD = "59996d3abf24155feba0f7b66302f02d9274b139"
RELEASE = "d31a550b328f1d52a7a90fc461cdf965fbe9ae95"
PIN = "4836a0bd8c5d3ce4abf49aa7256fa888f4ece010"
ROOT = "research-drafts/vanishing-classical-capacities-2026-12-26"
PAPER = ROOT + "/perfect-joint-communication"
GAMES = "research-drafts/binary-capacity-and-nash-spectra-2026-12-27"
HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "PUBLIC-d31a550-SHA256SUMS"


def git(repo, *args):
    return check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def files(repo, ref, path):
    names = git(repo, "ls-tree", "-r", "--name-only", "-z", ref + ":" + path)
    return {s.decode(): git(repo, "show", ref + ":" + path + "/" + s.decode())
            for s in names.rstrip(b"\x00").split(b"\x00")}


def digests(data):
    return {name: sha256(s).hexdigest() for name, s in data.items() if name != "SHA256SUMS"}


def parse(s):
    entries = {}
    for line in s.decode().splitlines():
        value, name = line.split("  ", 1)
        name = name.removeprefix("./")
        assert name not in entries
        entries[name] = value
    return entries


def manifest(hashes):
    return "".join(hashes[path] + "  " + path + "\n" for path in sorted(hashes))


def transfers(repo, path, updated):
    rows = list(csv.DictReader(StringIO(updated["SOURCE-UPDATE-0649.tsv"].decode()),
                               delimiter="\t"))
    for r in rows:
        assert r["private_pin"] == PIN
        assert r["public_path"].startswith(path+"/")
        private = PIN + ":" + r["private_path"]
        exported = RELEASE + ":" + r["public_path"]
        blob = r["git_blob_sha"]
        assert git(HERE, "rev-parse", private).decode().strip() == blob
        assert git(repo, "rev-parse", exported).decode().strip() == blob
        payload = updated[r["public_path"][len(path)+1:]]
        assert payload == git(HERE, "show", private)
        assert sha256(payload).hexdigest() == r["sha256"]
        assert len(payload) == int(r["bytes"])
    return len(rows)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("public", type=Path)
    parser.add_argument("--emit-receipt", action="store_true")
    opt = parser.parse_args()
    old = files(opt.public, OLD, ROOT)
    new = files(opt.public, RELEASE, ROOT)
    source = files(opt.public, RELEASE, PAPER)
    games = files(opt.public, RELEASE, GAMES)
    assert parse(old["SHA256SUMS"]) == digests(old)
    assert old["SHA256SUMS"] == new["SHA256SUMS"]
    nested = digests(source)
    # The older standalone replay log is outside the nested manifest.
    del nested["FRESH-CHECKS.txt"]
    assert parse(source["SHA256SUMS"]) == nested
    assert parse(games["SHA256SUMS"]) == digests(games)
    assert transfers(opt.public, PAPER, source) == 27
    assert transfers(opt.public, GAMES, games) == 2
    archive = parse(source["LATEST-SOURCE-SHA256SUMS"])
    base = "research/obstructions-and-realization/clocks/perfect-joint-communication/"
    assert {p for p, h in archive.items()
            if sha256(git(HERE, "show", PIN+":"+base+p)).hexdigest() != h} == {"README.md"}
    assert archive["INDEPENDENT-AUDIT.md"] == sha256(
        source["INDEPENDENT-AUDIT-CORRECTED-SOURCE.md"]).hexdigest()
    before = digests(old)
    after = digests(new)
    assert len(before) == 103 and len(after) == 122
    assert sum(before[k] != after[k] for k in before) == 13
    assert len(set(after)-set(before)) == 19
    if opt.emit_receipt:
        print(manifest(after), end="")
        return
    assert RECEIPT.read_bytes() == manifest(after).encode()
    assert parse(RECEIPT.read_bytes()) == after
    print("Pins verified. Communication and game transfers: 27 and 2.")
    print("Nested release checks:", len(nested), "and", len(games)-1)
    print("Parent manifest unchanged from the 103-entry previous edition.")
    print("Corrected private receipt:", len(after), "hashes including 13 updated and 19 added.")


if __name__ == "__main__":
    main()
