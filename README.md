# Entropy deviations and joint degree counts

Verification for *How often can an entropy inequality fail on one observation?* The paper asks how often the observed negative log probabilities violate a linear inequality valid in expectation. With functional dependencies, a minimum cut on the listed projections determines the exact moment threshold once validity is known. The same question leads to joint loss profiles on rare events and signed products of degree counts on tables.

- Read [the statement map](PROOFS.md) for definitions, actual Lean hypotheses, and the parts proved in writing.
- Follow [the replay instructions](VERIFY.md) for setup, release pins and what a pass means.
- Inspect [Lean](lean/), [finite tests](checks/), [reference records](records/) and [file hashes](SHA256SUMS). No computational search is needed to establish the general statements.

With the pinned dependencies installed, run

```sh
lake env python3 -B replay.py
```

With Python alone run `python3 -B replay.py --quick` for exact examples, independent cut comparisons and negative tests. This omits Lean.

## A tiny example

From the repository root use

```sh
cd checks
python3 -B - <<'PY'
from price import price
from rates import check
terms = [(1,1),(2,1),(3,-1)]  # H(X)+H(Y)-H(X,Y)
for dependencies in ([],[(1,2)]):
    proof = price(3,dependencies,terms)
    print(check(3,dependencies,terms,proof))
PY
```

The outputs are 1 and 0. Bits 1 and 2 identify the two columns. Without dependencies selecting just the full set gives price one. If X determines Y, closure combines the first and last coefficients and only the nonnegative observed loss on Y remains. The code accepts integer masks and exact integer or rational coefficients. It never infers entropy validity.

The [forced-top example](PROOFS.md) in the statement map uses just 7 H(X,Y). With `force_top=True` the signed price is −7. The entropy term is −6, so the optimal power of table size is one. The cut and the entropy tests have different roles.

OpenAI Codex (GPT-6) prepared this companion and developed arguments under the author's direction. Its proofs cover substantial finite steps. Claude (Anthropic) is extending the Lean proof to the complete statements, working from those written proofs. Theorems 1 and 3 to 6, Lemma 2, Corollaries 7 and 8, Section 3 and the Zhang–Yeung inequality are done, as listed under [full statements](PROOFS.md#full-statements-in-lean). The remaining parts still require reading the paper.
