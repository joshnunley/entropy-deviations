# Statement map

These section and equation numbers refer to *How often can an entropy inequality fail on one observation?* The Lean namespace is `Deviation`. All weights and coefficients in Lean are real. The Python cut procedure uses exact rational coefficients. Neither component decides the validity of general information inequalities.

## Full statements in Lean

Version 1.0.0 checked the finite steps described in the numbered sections below and left the limiting and separation arguments in writing. The modules in this table are newer and state the results of the paper in its own terms. Work on the remaining statements continues, and the numbered sections still describe what was written only at v1.0.0.

[Schema](lean/Schema.lean) takes an arbitrary set of dependencies on a finite column set V, defines closure and the price (3) as a maximum over upward closed families, and proves that this price is the maximum of −F over increasing profiles with top value at most one. [Models](lean/Models.lean) defines a permitted law as a positive probability law on finitely many distinct rows which obey the dependencies. `Model.s` is the profile of losses at a row and `Model.H` the entropy profile. `Table` means the uniform law, `Regular` a quasi-uniform table, and `cone` in [Cone](lean/Cone.lean) is the closure of the positive multiples of entropy profiles.

| Result | Lean theorem |
|---|---|
| Lemma 2 | `joint_type` with the multinomial estimates in [Types](lean/Types.lean). `cone_add` and `cone_convex` give the convex cone. |
| Theorem 1 | `one_observation` for the three equivalent statements, `moment_unbounded`, `nonneg_of_cost_zero` and `tail_bounds` for (4), all in [Moment](lean/Moment.lean). The table with one exceptional row is `spike`. |
| Theorem 3 | `joint_losses`, and `joint_losses_tables` for uniform tables with the stated numbers of rows, in [Joint](lean/Joint.lean). |
| Equations (11)–(13) | `least_formula`, `least_dual` and `convex_probability` in [Least](lean/Least.lean). The least cost takes values in the extended reals. |
| Theorem 4 | `price_formula`, `exists_mixture`, `several_observation`, `several_rate`, `max_failure` and `max_failure_moment` in [Several](lean/Several.lean). The finite linear program and the constant prefactor for individually valid forms are `price_program` and `several_tail_bounds` in [Program](lean/Program.lean). |
| Theorem 5 | `full_fibers` and `fibers_unbounded` in [Powers](lean/Powers.lean), with `unitMin_least` and `topCost_greatest` for the two extrema in (15). |
| After Theorem 5 | In [Exponents](lean/Exponents.lean), `regular_power`, `regular_approach` and `row_approach` show which tables reach each term. `nonnegative_exponent` and `nonpositive_exponent` treat powers of one sign, and `pairTwo_exponent`, `pairTwo_regular`, `cross_rows` and `cross_power` the grid example. `validity_test`, `entropy_term_wins` and `unitMin_smul` are the comparisons which decide validity. |
| Submodularity | `cone_submodular` in [Shannon](lean/Shannon.lean). |

## 1. From a schema to the Lean predicates

Work on the finite type Ω of distinct full observations in the support. A law `p` has nonnegative entries of sum one. In results requiring strict positivity this is imposed on Ω. Changed laws `q` can vanish. Lean gives the real logarithm at zero a totalized value. All expectation terms with this ambiguity have weight zero. The proofs take logarithmic identities only where their hypotheses hold.

Each key `f : Ω → α` partitions the rows by equality. Projection onto a column set is the basic example. Use the same type α across a family by padding columns, taking a tagged disjoint union, or using each point's equivalence class as its label. An equivalent key gives identical masses. For mixed degree statistics key and continuation maps may have different codomains.

- [Fibers](lean/Fibers.lean) defines `mass p f x` by summing over rows with key f(x). It defines `loss` as minus its log, `entropy` as its mean, and `divergence q p f` as the q-mean of the loss difference. `exchange`, `mean_ratio` and `reverse_mass` justify rearrangements over fibers.
- [Change](lean/Change.lean) uses `Scheme key` on a finite ordered index set I with bottom and top. The bottom is constant, the top injective and larger indices refine smaller ones. For the paper take I to be the closed column sets. An actual dependency A → B says every pair agreeing on A agrees on B. Iterating gives the closure, with the same partition as A. Therefore closed-set projection satisfies all three conditions. This translation from an arbitrary input schema, including combining equal closures, is written.
- [Layer](lean/Layer.lean) defines `UpperChoice U` by upward closure and exclusion of the bottom. `Cut a c` bounds minus the coefficient sum by c for every such U containing the top. This is a bound, with no optimality hypothesis. Every nonempty upward choice contains the top. For the ordinary price additionally include zero, the empty choice. For the signed full-fiber test retain the forced-top bound, even if negative. `layer_bound` peels the least positive level recursively, strictly reducing the size of the positive support.
- `ValidOn a key b` in [Deviation](lean/Deviation.lean) tests the affine form at the entropy vector of **every** law on Ω. Section 2 obtains this from universal validity since conditioning or changing weights preserves functional dependencies. Knowing it only for p is insufficient.

## 2. Theorem 1 and computing the cost

| Paper step | Checked results and hypotheses |
|---|---|
| Equations (3)–(5) | [Relative](lean/Relative.lean) proves `cross_entropy` and `data_processing`, including zero q entries. [Change](lean/Change.lean) proves `transfer` and `changed_bound`. The latter needs entropy validity at the changed law and a cut upper bound. |
| Finite moment and tail | [Gibbs](lean/Gibbs.lean) constructs the tilt, proves normalization and the log partition identity. [Deviation](lean/Deviation.lean) proves `moment` for nonnegative t with t c ≤ 1, `tail` for any event on which the observed affine score is ≤ −t, and `moment_forces_mean` for positive t. Here t in the moment is the paper's λ. `observed_nonneg` in Change gives the homogeneous zero-cost conclusion. |
| Realizing a chosen family | [Rare](lean/Rare.lean) proves `Rows.agree`, `generated`, `scheme`, `charge` and `multiplicity`. It uses n extra rows per index, replacing a selected mask by the bottom. This denser version simplifies the size formula. For the scheme require the top selected. For a positive maximizing weight this is automatic. |
| Finite witnesses | [Uniform](lean/Uniform.lean) proves full selected loss and bounds the others by log(|I|+1). [Sharp](lean/Sharp.lean) proves `Rows.tail_witness` and `Rows.moment_witness` for any positive-weight upper choice or a choice with t c > 1 respectively. The first gives a row with score ≤ −t and explicit upper bound on its negative log probability. The second beats exp L for arbitrary real L on a uniform finite support. |
| Sparse price | [Transfers](lean/Transfers.lean) proves the dual upper bound `certificate` for forward nonnegative transfers, and `certify_cut` handles raw weights. `certify_ordinary` and `certify_forced` use the reduced weights of the two checker modes, as detailed below. The paper proves the sparse reduction, maximum flow argument and its complexity. The solver and checker are separate Python implementations. |

For the realization the alphabet in column v is given by the tag of the closure of {v}. For each queried A, `generated` assumes that i ≤ j iff every generator of a column of A is ≤ j, for every j. With i the closure of A and j closed this is the defining closure property. It then identifies the abstract tag partition with actual agreement in all columns of A. The same argument applies to the variable multiplicities below. The paper's choice of maximal omitted sets reduces row count further. No scripted optimization of n is needed for the proof.

The implication from failure of validity to failure on a uniform table uses the **written** rational approximation and multinomial type argument of Lemma 2. The Lean mean implication alone does not supply it. The external Zhang–Yeung inequality, optimization over entropy profiles and the binary variant are also outside the Lean proof.

### Exact residual interface for Section 3 and Theorem 5

Write a(i) for the sum of the input coefficients on closure i, setting it to zero at unlisted closures. Include constant projections in a and in S. Extend each rational transfer f(i,j) by zero on pairs absent from the certificate. Interpret coefficients and transfers in the reals. The checker requires strict inclusion and a positive amount on each listed transfer. This implies Lean's `forward` hypothesis of nonnegative entries and i ≤ j whenever f(i,j) > 0. No flow-conservation premise is required. In the formulas below r(i) is the residual after subtracting outgoing and adding incoming transfers, and P is the sum of max(0,r(i)).

| [Checker](checks/rates.py) mode | Weights used to form r | [Lean implication](lean/Transfers.lean) |
|---|---|---|
| Ordinary | `ordinaryWeight a` is zero at bottom and −a(i) elsewhere | `certify_ordinary` takes P ≤ u and returns 0 ≤ u together with `Cut a u`. The nonnegative bound covers the empty choice. |
| Forced top | `reducedWeight a` is zero at bottom and top and −a(i) elsewhere | `certify_forced` takes −a(top) + P ≤ u and returns `Cut a u`, even for negative u. |

Here `ordinary_sum` uses exclusion of bottom. For every upward family U omitting bottom and containing top, `forced_sum` proves

```text
−a(top) + sum over i in U of reducedWeight(a,i) = −sum over i in U of a(i).
```

Apply `certificate` to the reduced weights and the **same U**. Adding the fixed term outside the positive-part sum proves the desired bound. The older raw-weight `certify_cut` alone cannot prove a negative price. The checker removes top from its selected list for the reduced primal calculation and inserts its signed contribution once in both primal and dual values. To lift its selection to all closures, restore top in forced mode and take upward closure. There are no additional nonzero terms or transfers. The Python test enforces equality with the claimed price. The Lean upper implication only needs the comparison ≤ u. Interpreting masks, checking their closures and transporting the exact rational instance to Lean's finite order are separate from the theorem. The Python output is not parsed by Lean.

[The composed theorem](lean/FiberPower.lean) `certified_fiber_power` passes `certify_forced` to `fiber_power`. It requires the separate entropy inequality for the form with (u−1) added at top. The audit checks both dependencies and the path to `moment`. A certified price is only one of the two inputs to the maximum in (15).

**Worked negative price.** For V = 3 (two columns), no dependencies and terms [(3,7)], the only coefficient is 7 on the full set. The ordinary empty choice has price zero. Forced selection is (3,) on the listed sets. There are no transfers, all reduced weights vanish and the signed price is −7. In Lean, `seven_forced` uses the zero transfers in `certify_forced`. For any order with distinct bottom and top, `seven_exact` proves `Cut (sevenTop I) u ↔ −7 ≤ u` using the singleton top as a lower witness. The degenerate schema has no admissible forced choice and the checker rejects that mode. In this example the normalized entropy term in (15) is −6, so u = −6 gives total exponent 7−6 = 1. Indeed every full fiber has size one and the sum is m. The −7 price alone would not suffice for the entropy test.

## 3. Theorems 3–5

- [Deviation](lean/Deviation.lean) proves `event_profile` on a positive-mass event with `restrictLaw`, monotone displacement, zero bottom and top exactly minus the log probability. This is the finite necessity identity of Theorem 3.
- [Profiles](lean/Profiles.lean) constructs `Pieces.Table`, its nested scheme, projection correspondence and exact distinguished fibers in `formula`. For increasing d, `counts` rounds exp(d_top−d_i) down for each proper i. Each observed fiber at the origin is between that exponential and (|I|+1) times it. Use n times the manuscript's d as input. [Product](lean/Product.lean) proves `origin_loss`, `pair_scheme`, `pair_loss` and `event_size`. The regular first factor must have the same projected losses on every row. The pointwise error is at most log(|I|+1). The event consists of all first-factor rows paired with the origin. The looser constant than the paper's |I| has no effect on the limits.
- [Mixture](lean/Mixture.lean) proves `form_blend` and `simultaneous` for a probability vector, validity and a cut bound for its combined form, and a pointwise majorant of each observed score. The maximum is such a majorant. The occurrence limits, separation, minimization over mixtures and the simultaneous lower bound in Theorem 4 are written arguments, as are alphabet restrictions, convex-set bounds and the exact chain supremum.
- [FiberPower](lean/FiberPower.lean) proves `fiber_log` for the actual number of agreeing rows, `cut_addTop` and `fiber_power`. Input u bounds the forced-top choice and the form plus (u−1) times total entropy is nonnegative under every reweighting. Output is (14) with exponent S+u, products expressed by exponentiating sums of logs. Theorem 5 derives those hypotheses from (15), and derives necessity via Theorem 1, in writing. The fixed-arity hardness observation is conditional on Chen's external preprint and unnecessary to the argument.

## 4. Theorem 6, Corollaries 7–8 and Section 8

| Step | What is checked |
|---|---|
| Distinct completions | [Continuations](lean/Continuations.lean) defines `choices` as an image of a key block, with `degree` its cardinality. `supply` distributes key mass uniformly over the distinct projected values, then uniformly among rows realizing each pair. `supply_key`, `supply_pair` and `supply_law` check the projections and normalization. |
| Local optimum | [DegreeEntropy](lean/DegreeEntropy.lean) proves `gap_le` by data processing and `local_attained` for every root law, with the same key marginal. The gap is joint entropy minus key entropy. Equal marginal masses suffice for the local comparison. |
| Global optimum | [Orders](lean/Orders.lean) proves `order_bound` and `order_attained` at every finite p ≥ 0 for key entropy plus p times the gap. The answer is log of the sum of degree powers over distinct observed keys. At p=0 it counts keys on the log scale. For p>0 divide by p for (18). The maximum-degree endpoint is proved in writing. |
| Tagged union | [Contacts](lean/Contacts.lean) uses actual column functions on a common sample space. `Linked` requires literal equality on each contact. `all_obey` takes closure stability of contacts, the root dependencies and each row's dependencies and proves them on all tagged pairs, including cross-copy pairs. `raw` identifies projected sets with `choices`. `relevant`, `exact_contact` and `union_bounds` show the exact selection by contacts and compare the union count to each contribution and their sum. |
| Signed upper bound | [Signed](lean/Signed.lean) proves `log_sum` by constructing the tilted root. `signed_test` uses all local and global suppliers at finite orders. The hypothesis is a signed entropy comparison for all maximizing supplier laws on the fixed table, the local suppliers having the same key marginal as the root. For D raised to w and p>0 the input weight on log power sum is w/p. No sign constraint on the powers is used. |
| Rigidity | [Mixture](lean/Mixture.lean) proves `rigid` for positive support weights, a positive moment parameter and zero mean, by strictness of the exponential tangent away from zero. |

To apply Corollary 7's test to the supplier hypothesis, first couple each local supplier to the root by sampling from its conditional law given the shared key. These conditional laws exist at every positive root key by the marginal requirement. The dependencies give equality on its closure. Global suppliers may be sampled independently. All candidates for each local maximum have that same key marginal. All candidates for each global maximum are supported on the same table. Therefore the maxima give precisely the optimizing values required in `signed_test`. This coupling and its translation to the paper's joint entropy criterion are **written**. Lean does not infer them from separate entropy lists.

Theorem 6 also needs limiting joint profiles, regular type-class ratios, the global union estimates, and necessity and sufficiency for one common table. These steps remain written, as do the reduced-copy sign rule, the uniform curve argument in Corollary 8 and the polytope and projection bounds in Section 8. The proof of the global union estimate uses a maximum and a factor k, which remains valid below order one.

## 5. Independent finite checks

[price.py](checks/price.py) takes V as a nonempty bit mask and a list of dependency and coefficient pairs. Repetition is allowed. The Boolean flag `force_top` removes a mandatory top vertex and adds its weight back to the optimum. It rejects this mode if the top equals the bottom. The solver returns the exact value, selected listed closures and transfers. It uses augmenting paths on the rational network. Selection extends upward to all closed sets. In forced mode the top is included even if unlisted.

[rates.py](checks/rates.py) independently closes masks using sets of bit positions. It checks closure of the selected family on the listed terms, compares the chosen weight to the claimed price, verifies nonnegative forward transfers and compares with the sum of the positive residuals. In forced mode both sides include the fixed weight. It then compares to complete enumeration of upward families on the **full** closed lattice for 6,235 contiguous instances. The enumerator starts with V and repeatedly takes (i−1) bitwise-AND V down to zero. This also handles sparse masks. An extra 120 comparisons use V = 5, V = 10 and a two-column mask on bits 4 and 255. Direct lattice assertions prevent extraneous indices even when they would leave the optimum unchanged. Five negative tests change the signed certificate or its mode. The suite also checks a 256-column example, the hand certificate for (6), and malformed data. The transfer algebra is proved in Lean. The Python parser and its connection to Lean are not formally verified.

[examples.py](checks/examples.py) checks the four-column submodular example, 46 explicit uniform rows and both binary moment enclosures with exact rational comparisons. Further checks cover all 255 nonempty binary three-column supports, a chain of 4,096 paths, the 16 projections of a product with 156 rows and the tagged union at 64 query pairs, including a fractional-order check. In the last test a deliberate tag change violates a dependency. Three box families attain (22). Each test checks those finite inputs only. There is no rounding-based inference about arbitrary laws.

See [VERIFY.md](VERIFY.md) for the independent extraction and replay procedure. The [audit](lean/Audit.lean) specifies the exact endpoint set and the proof dependencies checked in every full run.
