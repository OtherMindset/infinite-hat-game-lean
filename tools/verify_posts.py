#!/usr/bin/env python3
"""Check that every Lean file here is, byte for byte, the code of its post.

    python3 tools/verify_posts.py          compare each file with the SHA-256 in manifest.json
    python3 tools/verify_posts.py --site   also fetch each post from the site and compare its hash

The site's address for a post is https://othermindset.com/api/work/infinite-hat-game/<post id>.
"""
import hashlib, json, os, sys, urllib.request

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
manifest = json.load(open(os.path.join(root, "manifest.json"), encoding="utf-8"))
bad = 0
for f in manifest["files"]:
    data = open(os.path.join(root, f["file"]), "rb").read()
    h = hashlib.sha256(data).hexdigest()
    if h != f["sha256"]:
        bad += 1
        print("MISMATCH with manifest:", f["file"])
    if "--site" in sys.argv:
        req = urllib.request.Request(
            "https://othermindset.com/api/work/infinite-hat-game/" + f["post"],
            headers={"User-Agent": "verify_posts"})
        post = json.load(urllib.request.urlopen(req, timeout=60))
        post = post.get("post", post)
        if post.get("code_sha256") != h:
            bad += 1
            print("MISMATCH with the site:", f["file"])
print(len(manifest["files"]), "files checked;", bad, "mismatches")
sys.exit(1 if bad else 0)
