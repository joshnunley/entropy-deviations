# Replay and trust boundary

From a clean checkout, use Python 3.10 or later without optimization. All computation is deterministic and the Python checks use only the standard library.

## Exact checks without Lean

```sh
python3 -B replay.py --quick
```

The [runner](replay.py) checks every listed byte against [SHA256SUMS](SHA256SUMS) before and after the run. It ignores the inventory itself, Git, Lake and Python cache directories. It rejects a changed inventory of paths, a duplicate entry and a changed digest. Eight fault tests modify temporary copies. The reference digest list requires an independent trusted copy to establish authenticity.

[examples.py](checks/examples.py) and [rates.py](checks/rates.py) reproduce [examples.log](records/examples.log) and [rates.log](records/rates.log). The first uses integer comparisons and rational intervals for the reported moments, then checks all nonempty binary three-column supports, a finite Markov chain, a product table, a tagged union and the sharp boxes. The second checks the cut implementation by separate transfer proofs and small enumeration on both contiguous and sparse masks. Negative tests include corrupted certificates, wrong signed prices, illegal masks, a nonclosed agreement set and a broken tag. The [statement map](PROOFS.md) explains the methods. Quick mode omits all Lean checks.

## Full replay

Install elan and the version specified by [lean-toolchain](lean-toolchain). The [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) specify Mathlib v4.33.1 at 0df444a360eaa60ab8c11dca51a86af692955474 and eight transitive packages. Provision them once, for example in a networked clean checkout with the pinned toolchain.

```sh
lake exe cache get
```

Then use this single command.

```sh
lake env python3 -B replay.py
```

For an already provisioned offline environment with the pinned Lean binaries on PATH and **only** dependency directories on LEAN_PATH, use `python3 -B replay.py`. The recorded replay used offline Linux x86-64, Python 3.12.11 and the Lean 4.33.1 release with compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The driver checks the toolchain version and the Mathlib pin in the manifest. The recorded run used prebuilt libraries. It does not reconstruct the dependencies from source or authenticate their provenance. Keep temporary files outside the checkout. A normal Lake build alone omits the program checks and separate kernel replay.

The [kernel driver](checks/kernel.py) requires the complete [module list](modules.txt), scans sources for placeholders, explicit axioms and selected shortcuts, then copies exactly those Lean sources to a fresh temporary directory. No project object files are copied. It compiles in order with warnings fatal. [Audit.lean](lean/Audit.lean) checks transitive axioms for 214 endpoints, allowing only propositional extensionality, classical choice and quotient soundness. It traverses the project dependency graph per endpoint, checks 107 named transitive links and counts 1275 distinct reachable project declarations in the union across the 51 mathematical modules. The import-only module and audit are outside this count. The scan is a convenience check. Kernel replay runs `leanchecker -v` separately on each of the 53 freshly built modules. This uses the pinned Lean toolchain and the same library artifacts.

The runner compares the [Lean output](records/kernel.log) line by line after the platform-dependent version banner and checks the compiler revision separately. The final line of the full run is `PASS complete replay`. This certifies successful reproduction of these checks only. The [statement map](PROOFS.md) says which theorem states each result of the paper and what is not formalized.
