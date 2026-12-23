# Verification guide

[Back to the project](../README.md) · [Paper index](paper.md) · [Source manifest](sources.tsv)

## Reproduce the build

The recommended route uses **Linux x86-64**, [Elan](https://github.com/leanprover/elan), Node.js 22 or newer, Git, Bash, curl, GNU tar, zstd, coreutils and a working C toolchain. Use an empty checkout with a short path. Reserve roughly 40 GiB of disk space, 16 GiB of RAM or more, and several hours. The setup downloads several gigabytes. Use fewer workers if memory is limited.

```sh
git clone https://github.com/Riccioverflow/Ancient-Kahler-Ricci-Flow.git
cd Ancient-Kahler-Ricci-Flow
node scripts/build.mjs --check
node scripts/report.mjs
bash scripts/setup.sh
KRF_JOBS=2 node scripts/build.mjs
```

The first two Node commands provide a fast check of files, hashes, import coverage, source links and the saved types. The last command compiles the project and audits the resulting environment. A successful run ends with

```text
PASS 3188 modules, 41151 entries, 41090 names, 40 shared names, 101 shared proofs
```

The [setup script](../scripts/setup.sh) checks out the exact Git commits in the [manifest](../lake-manifest.json). It obtains the Mathlib cache for [201 import roots](../scripts/mathlib.txt) and verifies the [four published SHA-256 digests](../scripts/dg.sha256) of the [DifferentialGeometry v1.0.0 archives](https://github.com/qinz1yang/differential-geometry/releases/tag/v1.0.0). From these it extracts the Lean import files for [9,172 external modules](../scripts/DifferentialGeometry.txt). These caches contain upstream libraries. Every local proof is compiled in this checkout.

[Lake](../lakefile.toml) exposes the library as `AncientKRF`. The package identifier `krfExperiment` retains the original lockfile identity. The dependency setup above extracts a subset of the upstream build, so a plain `lake build` can trigger a lengthy rebuild of upstream modules. The recommended command calls the pinned Lean compiler directly with `autoImplicit=false`, `warningAsError=true` and `maxSynthPendingDepth=3`. Its project objects go into Lake’s normal `.lake/build/lib/lean` directory.

## Outputs and recovery

* [The source manifest](sources.tsv) lists every original proof and check file with its SHA-256. The additional [library entry point](../src/AncientKRF.lean) imports exactly the maximal local modules in the dependency graph. The [joint audit](../Audit.lean) imports the library.
* `.lake/build/verification/receipts.jsonl` records each module, a digest of its compiler options, lockfile, source and transitive inputs, the object hash and the elapsed time. Use `node scripts/build.mjs --resume` after an interruption. It verifies every completed receipt and refuses unexpected objects. To start over, select a new empty directory with `KRF_BUILD`.
* The runner accepts `KRF_PACKAGES` for an existing directory of the ten locked Git checkouts and `KRF_LEAN` for an absolute compiler path. These are optional. The CLI package has no imports in this development. The compiled libraries are required for the other nine packages. On Windows the runner uses extended-length module paths. For an individual file in a deep Windows checkout use `lake env node scripts/lean.mjs Example.lean`.
* With the project already built, `node scripts/build.mjs --audit` runs the check files and joint audit without rebuilding the proofs. This mode assumes that the local objects correspond to your sources. Use a fresh build to verify that correspondence.
* The two main outputs are `.lake/build/verification/Audit.txt` and `.lake/build/verification/checks-Paper-Audit.txt`. Run `node scripts/report.mjs --results` to compare those logs with the source manifest and the [recorded signatures](signatures.txt).

## Axiom policy and coverage

The 74 check files run in separate Lean processes. They cover [foundations](../checks/Foundations), [the splitting argument](../checks/Splitting/Audit.lean) and [the full paper](../checks/Paper/Audit.lean). The last file checks 914 names with `#check` and `#print axioms`, and prints 82 definitions and structures. The output is compared with the saved text after whitespace normalization. The [machine-readable index](coverage.json) connects 35 numbered items to 70 distinct declarations. The [report script](../scripts/report.mjs) checks every source location and regenerates [the readable table](paper.md) with `--write`.

The [joint audit](../Audit.lean) visits each module’s own constants, checks for local axioms and calls `Lean.collectAxioms`. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Every module count is matched to the source manifest. The 41,151 entries include definitions, theorems, constructors, recursors and generated declarations. Forty auxiliary names occur in more than one module. The audit also traverses the constants referenced by each of these 101 theorem types and proof terms, checking the resulting axiom set against the name-based result.

| Transitive axioms in the verified source snapshot | Declaration entries |
|---|---:|
| None | 17,705 |
| `propext` | 953 |
| `propext`, `Quot.sound` | 527 |
| `propext`, `Classical.choice`, `Quot.sound` | 21,966 |

The source snapshot was built from an empty project object directory under Lean 4.36.0 on Windows before packaging. All 3,188 module hashes matched the preceding build under that toolchain. The repository preserves the hashes of the source files, including the check files. Cross-platform verification compares Lean results and source digests. It does not require byte-identical object files across operating systems.

## Continuous integration

The [workflow](../.github/workflows/lean.yml) runs on pushes to `main`, pull requests and manual dispatch. Four consecutive Ubuntu jobs divide the topological order to accommodate [hosted runner time limits](https://docs.github.com/en/actions/reference/limits). Each [job](../.github/actions/verify/action.yml) restores the pinned upstream dependencies. Only intermediate objects and the receipt journal from earlier jobs of **the same run** are passed forward. The first job starts without project objects. Later jobs verify the expected prefix and every object hash before continuing. The last job runs all checks and publishes the logs as the `lean-audit` artifact. Intermediate artifacts are retained for one day and audit logs for fourteen days.

## Updating the index

The manifest and expected counts describe this release. After intentional proof changes, review the changed types and definitions, update source hashes and any changed counts, and rebuild from an empty directory. Update [coverage.json](coverage.json) if names or line numbers change, then run `node scripts/report.mjs --write`. Keep source changes, their proof checks and any changes in the mathematical correspondence together.
