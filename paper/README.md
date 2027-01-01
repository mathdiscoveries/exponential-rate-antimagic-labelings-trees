# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Finite computations beside the theorems on antimagic labelings of trees. | Sections 12, 15 | 4 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v1 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v3 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: only comments differ. SHA-256 of the original: `8978422f40282ef280afd0fa3466203cb87ff927bced6a67c25134b0d683d893`; of this copy: `53f67b38add331d5284a00b1b7e2480f9135861772023078611b7308a37fa10e`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `e87a4122ef82bc0e7ac731cdc31974a6ef03b93393a59064512390967cd49b8c`; of this copy: `eaad1955b9b946283a7990beba1e75229e27cba34a1e1135ff78cba0b23e6bba`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `91b408f812d9686ef563f9758594273000dcaa83a27b6e42096bd04bb3b3aaab`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
