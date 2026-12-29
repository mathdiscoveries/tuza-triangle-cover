# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic verifier for tuza-triangle-cover. | Sections 1, 7 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-28-v13 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3998e722cc6985e8146185396e5dc1d27ae2008e330cff52d19f710099bedbf1`; of this copy: `8a19956898aadc897cfdfc60ab83a6b58b046ce5586ebe46e4b65f9b37637dba`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `0bcafde5bc4b064e653447c4e60af675ec2b057176fc30af0dc08daf4e996f86`; of this copy: `e1553267f5098a3420059092aaa1e44075f93c3f0bb846ebfc4653fae0a0cb87`.
