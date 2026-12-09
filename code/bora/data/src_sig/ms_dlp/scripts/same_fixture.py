# Task003: rebuild the same-sample e-mails (fixture/emails/{orig,padded}) from
# the installed Enron corpus, so the artifact ships no message content: ids.tsv
# names each e-mail by corpus path and SHA-256.  A padded copy is the original
# plus 0x0A bytes up to exactly `arm` bytes.  Idempotent; no network, no git.
import csv
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
FX = os.path.join(REPO, "data", "src_sig", "ms_dlp", "docs", "zombie_bugs",
                  "emails", "fixture")
HINT = "install the corpus: python3 scripts/INSTALL.py --data email"
KINDS = ("orig", "padded")


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def _sha_file(p):
    try:
        with open(p, "rb") as f:
            return _sha(f.read())
    except OSError:
        return None


def build(fx=FX, repo=REPO):
    """Write each ids.tsv e-mail whose file is missing or differs.  A row's
    bytes are all checked before any write; RuntimeError on a bad source."""
    with open(os.path.join(fx, "ids.tsv"), newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    for r in rows:
        path = {k: os.path.join(fx, "emails", k, r["id"] + ".eml")
                for k in KINDS}
        todo = [k for k in KINDS if _sha_file(path[k]) != r["sha256_" + k]]
        if not todo:
            continue
        src = os.path.join(repo, r["source_path"])
        try:
            with open(src, "rb") as f:
                orig = f.read()
        except OSError as e:
            raise RuntimeError("e-mail %s: %s; %s" % (r["id"], e, HINT))
        pad = b"\n" * (int(r["arm"]) - len(orig))
        data = {"orig": orig, "padded": orig + pad}
        if any(_sha(data[k]) != r["sha256_" + k] for k in KINDS):
            raise RuntimeError("e-mail %s: %s does not match ids.tsv; %s"
                               % (r["id"], src, HINT))
        for k in todo:
            os.makedirs(os.path.dirname(path[k]), exist_ok=True)
            tmp = "%s.%d.tmp" % (path[k], os.getpid())
            try:
                with open(tmp, "wb") as f:
                    f.write(data[k])
                os.replace(tmp, path[k])
            finally:
                if os.path.exists(tmp):
                    os.remove(tmp)


if __name__ == "__main__":
    try:
        build()
    except (OSError, RuntimeError, KeyError, ValueError) as e:
        sys.exit("same-sample fixture not built: %s" % e)
    print("same-sample fixture ok: %s" % os.path.join(FX, "emails"))
