# Q473 source audit · 2026-12-23

Uniform torsion over solvable extensions

This snapshot preserves work in progress. The unit of the inventory is a submitted module. Historical checks apply to individual revisions, including conditional proofs. No whole-paper acceptance is claimed.

| Evidence | Modules |
| --- | ---: |
| Source bytes matched to submission SHA-256 | 1241 |
| Matching historical success record | 1241 |
| Recorded handoff | 1159 |
| Pending review | 82 |
| Pending verification | 0 |
| Handed off with a direct import still awaiting handoff | 5 |
| Handed off with any such upstream import, including direct imports | 9 |

Success record unconfirmed for none.

The earlier review found sorryAx in the old ray and point proofs. The following legacy modules are held for review, including the downstream transport module. Keep replacements separate until re-integration.

s11_2832_ray_prime, s11_2832_ray_transport, s11_b2856_aux_point

One rejected preflight revision of s03_587 could not be located by its recorded digest. Its replacement is preserved.

## Reading the files

- [inventory.tsv](inventory.tsv) lists the submitted modules with exact digests, historical evidence and review flags. [current](current/) holds their original bytes under logical module names. The handoff column records the old review state. The isolated and warning columns take precedence when reusing a proof.
- The import check follows named imports within the submitted set. External imports and actual parameter instantiations need separate examination. Source flags are a text screen only. Historical success requires a matching module and source digest in a frozen batch and a successful check record. This audit did not rerun Lean.
- [paths.tsv](paths.tsv) maps 32632 source and toolchain paths to payloads. Collections are separate historical or working trees. Retain their boundaries. The archive includes superseded drafts and diagnostic sources.
- [sources.tar.gz](sources.tar.gz) stores additional original content by SHA-256. Extract into an empty directory. For each desired collection, copy the indicated payload from the extracted objects directory or this snapshot into its relative path in a fresh tree. Verify SHA-256 before using it. Decompress the paths table first if its name ends in .gz. Validate paths before writing and inspect historical code before building.
- [SHA256SUMS](SHA256SUMS) covers all other files in this dated directory, including the source archive. The previous snapshot and earlier Git branches remain available.

Full acceptance requires a line-by-line paper coverage review, actual upstream inputs in place of provisional hypotheses, a same-version build and joint import, axiom and external reference checks, independent kernel replay and a clean rebuild from Git.
