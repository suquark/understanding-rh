# The paper and its Lean formalization

The [formal theorem](../RH/Theorem.lean) combines a proof of all the integer comparisons with an implication to Mathlib’s Riemann hypothesis. The [interval test](#section-1) bounds a weighted sum at one sample. The [finite comparison](#section-9) supplies the exponent and the samples. The [coefficient bound](#section-10) and [nearest poles](#section-10) give the inequality for the real parts of the zeros.

The [dependency diagram](ordinary-rh.pdf#page=4) connects the main results in the paper. The links below identify mathematical counterparts in Lean. A checked dependency path establishes the use of a declaration. The guide records separately where the formal and written arguments differ.

13 headings, 70 topics, 397 labels, 338 distinct project declarations. The paper links lead to the corresponding TeX source lines. Page links refer to the [PDF](ordinary-rh.pdf). The [label index](landmarks.tsv) gives the full coordinates of each reference. The [declaration index](anchors.tsv) lists full names and distances.

## Reachability in the Lean proof

| Mark | Distinct declarations | Reachability in this selection |
|---|---:|---|
| proof | 325 | Used by the final theorem, possibly also by other checks |
| supplement | 13 | Used only by [supplementary construction checks](../inventory/roots.tsv) |

Each edge is a reference in a type or a body. A distance of zero identifies a root. An empty distance means that this declaration is unreachable from those roots. The three checks noted in Section 1 and the scalar example in Section 9 are separate checks. Section 11 contains further arguments in the paper only.

For a shortest path run `python3 -B paper/correspondence.py --trace Disk.primeGenerator`. To trace from a supplementary declaration add `--root supplement`. See the [instructions](README.md) for index verification.

## Contents

| Section | Subject | First page | Topics |
|---|---|---:|---:|
| [1](#section-1) | The Riemann hypothesis and a finite test on primes | [p. 2](ordinary-rh.pdf#page=2) | 3 |
| [2](#section-2) | Finite comparisons of tensor powers | [p. 14](ordinary-rh.pdf#page=14) | 6 |
| [3](#section-3) | A squared distance inequality for tensor prices | [p. 27](ordinary-rh.pdf#page=27) | 7 |
| [4](#section-4) | The four-point inequality and Euclidean distances | [p. 39](ordinary-rh.pdf#page=39) | 8 |
| [5](#section-5) | The cost of sharing and permuting indices | [p. 70](ordinary-rh.pdf#page=70) | 7 |
| [6](#section-6) | Tensor heights and reduction modulo primes | [p. 92](ordinary-rh.pdf#page=92) | 7 |
| [7](#section-7) | Recovering field elements from their powers | [p. 119](ordinary-rh.pdf#page=119) | 5 |
| [8](#section-8) | A lower bound for the cost of recording digits | [p. 143](ordinary-rh.pdf#page=143) | 8 |
| [9](#section-9) | Divisibility of coefficients and the prime sum | [p. 181](ordinary-rh.pdf#page=181) | 10 |
| [10](#section-10) | From the prime sum to zeros of the zeta function | [p. 220](ordinary-rh.pdf#page=220) | 6 |
| [11](#section-11) | Recovering a conjugate pair from four coefficients | [p. 231](ordinary-rh.pdf#page=231) | 1 |
| [A](#section-a) | Constructivity and the scope of the elementary argument | [p. 238](ordinary-rh.pdf#page=238) | 1 |
| [B](#section-b) | Formal verification in Lean | [p. 239](ordinary-rh.pdf#page=239) | 1 |

<a id="section-1"></a>

## Section 1 · The Riemann hypothesis and a finite test on primes

### The statement of the Riemann hypothesis

The final Lean declaration has the type RiemannHypothesis in Mathlib. Both stages use the same integer comparison.

The paper states the assertion for the open strip. Lean excludes the trivial zeros and the exceptional argument 1 explicitly.

Paper · [p. 2](source/lead.tex#L59) · [Theorem 1](source/lead.tex#L62)

Lean · [`Grid.AllNatural`](../RH/IntegerTest/IntegerCut.lean#L55) (proof) · [`Grid.arithmetic_checks`](../RH/Theorem.lean#L7) (proof) · [`Grid.integer_check_suffices`](../RH/Analysis/FromIntegerTest.lean#L9) (proof) · [`Grid.via_integer_test`](../RH/Theorem.lean#L11) (proof)

### The two estimates for the same table

The lower estimate selects one group of coefficients. If every sample sum were large, the upper estimate would apply to every group on the same list.

The dependency diagram shows selected mathematical uses of results. The paths below trace references in the Lean proof. The two graphs have different vertices.

Paper · [Fig. 1](source/overview.tex#L2) · [Fig. 2](source/dependencies.tex#L1) · [p. 9](source/guide.tex#L1) · [Fig. 4](source/guide.tex#L18) · [Fig. 5](source/guide.tex#L103)

Lean · [`ExtendedRiemannHypothesis.apertureMass_lower`](../RH/Digits/Comparison/ApertureMass.lean#L29) (proof) · [`Witness.recover_all`](../RH/Bounds/Assembly/DirectCollect.lean#L94) (proof) · [`Paired.row_lower`](../RH/Bounds/Assembly/DirectLower.lean#L50) (proof) · [`Paired.direct_rates`](../RH/Bounds/Assembly/DirectTransfer.lean#L54) (proof) · [`Ordinary.readings_for`](../RH/IntegerTest/Assembly/ResolveSearch.lean#L27) (proof) · [`Ordinary.stable_for`](../RH/IntegerTest/Assembly/ResolveSearch.lean#L23) (supplement)

### Integer tests and the order of choices

Choose an exponent before specifying the two interval lists. The selected sample may depend on both lists.

The paper proves the strict estimate at all sufficiently large admissible exponents. The program produces one exponent for each input. The analytic implication needs only the weaker integer comparison.

Paper · [p. 5](source/opening.tex#L1) · [(1)](source/opening.tex#L34) · [Fig. 3](source/opening.tex#L125) · [Theorem 2](source/opening.tex#L189) · [(2)](source/opening.tex#L193) · [(3)](source/opening.tex#L250) · [Corollary 3](source/opening.tex#L281)

Lean · [`Grid.price_ok`](../RH/Primes/Grid/GrowthAt.lean#L17) (proof) · [`Grid.primesAt_ok`](../RH/Primes/Grid/GrowthAt.lean#L38) (proof) · [`DilationGrid.hit`](../RH/Primes/Intervals/DilationHit.lean#L151) (proof) · [`DilationGrid.count`](../RH/Primes/Intervals/DilationCount.lean#L57) (proof) · [`Grid.station_ok`](../RH/Primes/Grid/GrowthChoice.lean#L35) (proof) · [`Grid.Good`](../RH/Primes/Grid/GrowthDeck.lean#L23) (proof) · [`Ordinary.start`](../RH/Primes/Grid/RationalStart.lean#L23) (proof) · [`Grid.scale_ready`](../RH/Bounds/Levels/GrowthScale.lean#L11) (proof) · [`Ordinary.checked_from_tables`](../RH/IntegerTest/Rows/Checked.lean#L11) (proof) · [`Grid.from_rows`](../RH/IntegerTest/Arithmetic.lean#L18) (proof) · [`Grid.naturalTest`](../RH/IntegerTest/IntegerCut.lean#L36) (proof) · [`Grid.integerCut`](../RH/IntegerTest/IntegerCut.lean#L9) (proof) · [`Grid.integerCut_iff`](../RH/IntegerTest/IntegerCut.lean#L29) (proof) · [`Grid.exact_test`](../RH/IntegerTest/IntegerCut.lean#L44) (proof) · [`Grid.arithmetic_checks`](../RH/Theorem.lean#L7) (proof) · [`Grid.integer_check_suffices`](../RH/Analysis/FromIntegerTest.lean#L9) (proof)

**A separate check of the quantifiers**

[`Manuscript.arithmetic_family`](../tools/Verification/Manuscript.lean#L32) · [`Manuscript.prescribed_intervals`](../tools/Verification/Manuscript.lean#L409) · [`Manuscript.bound_on_nearest_zero`](../tools/Verification/Manuscript.lean#L48)

The first check gives the strict sample bound at the computed exponent. The second bounds the fraction of geometric intervals with no successful sample, including the ends of the translated cells in the prime sum. The third deduces the nearest-pair bound from the integer comparison. The final theorem does not depend on these additional checks.

<a id="section-2"></a>

## Section 2 · Finite comparisons of tensor powers

### Local maps and repeated restrictions

A tensor power may use a list of supply words and subexponential overhead. The comparison rules have to compose.

Arithmetic comparisons control coefficient sizes as well as the number of terms. The paper includes a two-site calculation.

Paper · [p. 14](source/comparisons.tex#L2) · [p. 14](source/comparisons.tex#L21) · [(4)](source/comparisons.tex#L117)

Lean · [`PowerBound.covers_of_res`](../RH/Prices/Height/Powers.lean#L151) (proof) · [`PowerBound.explicit_restriction`](../RH/Prices/Height/Powers.lean#L161) (proof) · [`TensorPrice.mask_block`](../RH/Tensor/Comparison/Mask.lean#L88) (proof) · [`Units.settle`](../RH/Tensor/Layout/CountableOrder.lean#L186) (proof) · [`Units.keep`](../RH/Tensor/Layout/CountableOrder.lean#L289) (proof) · [`Cert.laws`](../RH/Tensor/Comparison/ProofTree.lean#L86) (proof) · [`TensorPrice.tx_sum`](../RH/Tensor/Cost/Sum.lean#L267) (proof)

### Composition of the certificates

Expand each permitted product and substitute the certificates for its factors.

Lean tracks the cost of the coefficient and denominator bounds separately.

Paper · [p. 16](source/substitution.tex#L1) · [Lemma 4](source/substitution.tex#L9)

Lean · [`TensorPrice.CertifiedSpan`](../RH/Tensor/Comparison/Composition.lean#L33) (proof) · [`TensorPrice.CertifiedOrder`](../RH/Tensor/Comparison/Composition.lean#L36) (proof) · [`CertifiedOrder.trans`](../RH/Tensor/Comparison/Composition.lean#L249) (proof) · [`CertifiedOrder.mul_right`](../RH/Tensor/Comparison/Composition.lean#L262) (proof)

### Failure of a finite comparison

Failure leaves every fixed finite set of price constraints feasible. The proof uses a quadratic penalty on multiplicities.

The comparison is imposed on the chosen finite collection. No single price assignment to all tensors is part of this conclusion.

Paper · [p. 17](source/fees.tex#L1) · [Lemma 5](source/fees.tex#L68) · [(5)](source/fees.tex#L86) · [Lemma 6](source/fees.tex#L142) · [(6)](source/fees.tex#L148) · [(7)](source/fees.tex#L193)

Lean · [`Units.settle`](../RH/Tensor/Layout/CountableOrder.lean#L186) (proof) · [`Units.keep`](../RH/Tensor/Layout/CountableOrder.lean#L289) (proof) · [`Cert.laws`](../RH/Tensor/Comparison/ProofTree.lean#L86) (proof) · [`TensorPrice.tx_sum`](../RH/Tensor/Cost/Sum.lean#L267) (proof)

### Precision and simultaneous requests

Combine tests that need to use the same entries and project to the finite list that has to be retained.

A finite list can have an exact solution even if a given approximate solution has to be changed.

Paper · [p. 20](source/rows.tex#L1)

Lean · [`InsertRows.exact_old`](../RH/Prices/Interpolate/Transfer.lean#L44) (proof) · [`Rows.force`](../RH/Prices/Fractions/ForceRows.lean#L17) (proof) · [`InsertRows.issue`](../RH/Prices/Interpolate/OneMark.lean#L16) (proof)

### Adding new sites

Project a common coordinate on a word before applying the comparison at old sites.

The projection may depend on that word. The exact result concerns the requested inequalities.

Paper · [p. 22](source/insertion.tex#L1) · [Theorem 7](source/insertion.tex#L26) · [(8)](source/insertion.tex#L31) · [(9)](source/insertion.tex#L69)

Lean · [`InsertRows.insert_exact`](../RH/Prices/Interpolate/ExactLift.lean#L30) (proof) · [`Rows.insertList`](../RH/Prices/Fractions/ForceRows.lean#L48) (proof) · [`CertifiedOrder.word_retract`](../RH/Tensor/Cost/Retract.lean#L38) (proof)

### Addition of tensors

A common bit selects a summand. The repetition argument controls the loss when combining many summands.

The addition bound has separate versions over a finite field and for arrays over the rationals.

Paper · [p. 25](source/addition.tex#L1) · [(10)](source/addition.tex#L21) · [p. 25](source/addition.tex#L52)

Lean · [`TensorPrice.sum_at`](../RH/Tensor/Cost/Sum.lean#L245) (proof) · [`TensorPrice.tx_sum`](../RH/Tensor/Cost/Sum.lean#L267) (proof) · [`Cert.plus`](../RH/Tensor/Comparison/ProofTree.lean#L76) (proof) · [`BinaryWords.restrict`](../RH/Tensor/Cost/Sum.lean#L203) (proof) · [`Desk.binary`](../RH/Prices/Compatibility/H17Cube.lean#L90) (proof) · [`Desk.move_test`](../RH/Prices/Compatibility/H17Move.lean#L22) (proof)

<a id="section-3"></a>

## Section 3 · A squared distance inequality for tensor prices

### Identity matrices at four sites

The two cuts constrain the supply of the product of two identities.

The formal argument finds a suitable common scale. Only one sufficiently accurate scale is needed.

Paper · [p. 27](source/crossing.tex#L2) · [p. 27](source/crossing.tex#L22) · [Lemma 8](source/crossing.tex#L45)

Lean · [`Crossing.integral_eq`](../RH/Tensor/Crossing/Integral.lean#L92) (proof) · [`Partitions.commonSize`](../RH/Tensor/Crossing/Growth.lean#L270) (proof) · [`Partitions.finite_dimensions`](../RH/Tensor/Crossing/Growth.lean#L320) (proof)

### The cost along two paths

Apply the identity-matrix inequalities on the same finite family of points.

All the requested distances are bounded on that family.

Paper · [p. 29](source/routes.tex#L1) · [(11)](source/routes.tex#L78)

Lean · [`Desk.hot_edge`](../RH/Prices/Compatibility/H17Triangle.lean#L33) (proof) · [`Desk.steps`](../RH/Prices/Compatibility/H17Triangle.lean#L69) (proof) · [`Words.total`](../RH/Prices/Compatibility/H17Bundle.lean#L48) (proof) · [`Routes.two_routes`](../RH/Prices/Planar/Routes.lean#L14) (proof)

### Division points at fixed distances

Subdivide at the required ratios and show that two choices with the same ratio have vanishing distance in the limit.

The proof uses a bounded family. Lean tracks the sequence of finite requests needed for the approximation.

Paper · [p. 30](source/unique.tex#L1) · [Lemma 9](source/unique.tex#L17) · [(12)](source/unique.tex#L35) · [(13)](source/unique.tex#L82)

Lean · [`Contracts.segment`](../RH/Prices/Fractions/Contracts.lean#L61) (proof) · [`Chart.midpoint`](../RH/Prices/Planar/FiniteMidpoint.lean#L39) (proof)

### Lengths on parallel chords

The distances on selected chords scale with their parameters.

The figure shows the parameter triangle. An isometric realization has yet to be justified at this stage.

Paper · [p. 32](source/flat.tex#L1) · [(14)](source/flat.tex#L47) · [(15)](source/flat.tex#L86) · [Fig. 6](source/flat.tex#L105)

Lean · [`Chart.parallel`](../RH/Prices/Planar/FiniteChart.lean#L20) (proof) · [`Chart.bisect`](../RH/Prices/Planar/FiniteTriangle.lean#L44) (proof)

### The parallelogram inequality on the chart

Sum the bounds on second differences along the chosen segments.

The estimate concerns the selected points at the required accuracy.

Paper · [p. 34](source/quadratic.tex#L1)

Lean · [`Chart.parallelogram`](../RH/Prices/Planar/FiniteMidpoint.lean#L16) (proof) · [`Chart.differences`](../RH/Prices/Planar/FinitePara.lean#L42) (proof)

### Distances determined by a quadratic form

Compute squared distances in the triangle from its three side lengths. In Lean the estimate is applied to a fixed pair of marks.

Degeneracy is still possible. The four-site estimate will exclude it for the triangle used to place the grid.

Paper · [p. 35](source/quadratic.tex#L97) · [p. 35](source/quadratic.tex#L103)

Lean · [`Chart.quadratic`](../RH/Prices/Planar/FiniteTriangle.lean#L93) (proof) · [`Chart.gram_bound`](../RH/Prices/Planar/FiniteGram.lean#L82) (proof)

### Transfer to the original distances

Use the affine inequalities for the inserted points to recover the squared distance estimate at the original sites.

The tests concern only a prescribed finite list of placements.

Paper · [p. 37](source/transfer.tex#L1) · [Theorem 10](source/transfer.tex#L10)

Lean · [`InsertRows.cat`](../RH/Prices/Fractions/CatRows.lean#L57) (proof) · [`Rows.square`](../RH/Prices/Fractions/CatRows.lean#L36) (proof) · [`Diagram.square`](../RH/Prices/Fractions/SquareEstimate.lean#L53) (proof)

<a id="section-4"></a>

## Section 4 · The four-point inequality and Euclidean distances

### The four-site obstruction

A comparison between the three pairings would give a signed expansion at every required length.

A failed finite test need not disprove the unrounded inequality at that length. The argument needs the implication from a passed test and failure somewhere after each prescribed start. The paper uses a binary product for the frequency estimate. Lean bounds a sine quotient.

Paper · [p. 39](source/four-gap.tex#L2) · [p. 39](source/four-gap.tex#L25) · [(16)](source/four-gap.tex#L50) · [(17)](source/four-gap.tex#L60) · [Fig. 7](source/four-gap.tex#L67) · [Theorem 11](source/four-gap.tex#L101) · [(18)](source/four-gap.tex#L122)

Lean · [`Square.test_blocks`](../RH/Tensor/Comparison/Square.lean#L320) (proof) · [`Height.inputFailures`](../RH/Prices/Height/Inputs.lean#L52) (proof) · [`Schedule.forbidden`](../RH/Prices/Supply/Demand.lean#L25) (proof)

### Ordered terminals and replacement inside a disk

A bounded region can be replaced while controlling the error on its exposed terminals.

The application uses a height at least the width. Lean takes this range as a hypothesis.

Paper · [p. 43](source/gap-patch.tex#L1) · [Fig. 8](source/gap-patch.tex#L45) · [Example 12](source/gap-patch.tex#L89) · [Lemma 13](source/gap-patch.tex#L99) · [(19)](source/gap-patch.tex#L110) · [(20)](source/gap-patch.tex#L117) · [Fig. 9](source/gap-patch.tex#L158) · [Fig. 10](source/gap-patch.tex#L203)

Lean · [`Patch.balanced_edges`](../RH/Tensor/Planar/PatchFinish.lean#L69) (proof) · [`Ready.expand`](../RH/Tensor/Planar/PatchFinish.lean#L236) (proof)

### The local order and the cut between groups

Certify the cyclic order, separate the groups and count the remaining cut ports.

The written argument counts edges, faces and components. The formal estimates use flow spaces for part of this count.

Paper · [p. 48](source/gap-separator.tex#L1) · [Lemma 14](source/gap-separator.tex#L58) · [Fig. 11](source/gap-separator.tex#L75) · [(21)](source/gap-separator.tex#L157)

Lean · [`HasPanelCert.rootStep`](../RH/Tensor/Planar/DiskPanel.lean#L378) (proof) · [`HasOpenLift.treeStep`](../RH/Tensor/Planar/DiskRouting.lean#L317) (proof) · [`SparseGenus.pairStep`](../RH/Tensor/Planar/DiskRouting.lean#L746) (proof) · [`Fast.check_cost`](../RH/Tensor/Separation/SeparatorMeso.lean#L80) (proof) · [`Separator.replay`](../RH/Tensor/Separation/SeparatorConstruction.lean#L37) (proof)

### Grouping signed products and tracking volume

Retain the grouped values in each replacement, then iterate the volume bound.

The counts in the formal encodings allow extra padding. The numerical cancellation is a worked example.

Paper · [p. 52](source/gap-compression.tex#L1) · [Example 15](source/gap-compression.tex#L7) · [Fig. 12](source/gap-compression.tex#L11) · [Lemma 16](source/gap-compression.tex#L70) · [(22)](source/gap-compression.tex#L86) · [(23)](source/gap-compression.tex#L101) · [(24)](source/gap-compression.tex#L155)

Lean · [`Diagonal.combined_product`](../RH/Tensor/Diagonal/Clip.lean#L250) (proof) · [`Step.descend`](../RH/Tensor/Grammar/GrammarStep.lean#L188) (proof) · [`Diagonal.one_window`](../RH/Tensor/Grammar/GrammarStep.lean#L700) (proof) · [`Ready.twoCuts`](../RH/Tensor/Grammar/GrammarStep.lean#L729) (proof)

### Encoding a signed count by additive tests

The additive tests permit grouping records by packets while keeping the required boundary data.

Dividing the terminal bits into packets introduces extra tests. The next section checks their consistency.

Paper · [p. 57](source/gap-recut.tex#L1) · [(25)](source/gap-recut.tex#L13) · [(26)](source/gap-recut.tex#L33) · [Proposition 17](source/gap-recut.tex#L40) · [(27)](source/gap-recut.tex#L110) · [(28)](source/gap-recut.tex#L112) · [(29)](source/gap-recut.tex#L206) · [(30)](source/gap-recut.tex#L247) · [Fig. 13](source/gap-recut.tex#L255)

Lean · [`CompressionImpliesPhaseA.paired_calls`](../RH/Tensor/Simulation/PhaseA.lean#L121) (proof) · [`Recut.grouped`](../RH/Tensor/Simulation/PhaseBOutput.lean#L516) (proof)

### Uniqueness and the diagonal evaluation

A valid collection contributes with the required multiplicity. The two evaluations of the signed count differ by one.

The contradiction excludes the proposed diagonal certificates of Section 4.1.

Paper · [p. 63](source/gap-diagonal.tex#L1) · [Lemma 18](source/gap-diagonal.tex#L6) · [(31)](source/gap-diagonal.tex#L11) · [Example 19](source/gap-diagonal.tex#L16) · [Fig. 14](source/gap-diagonal.tex#L29) · [(32)](source/gap-diagonal.tex#L194)

Lean · [`Session.plans_injective`](../RH/Tensor/Simulation/HostSimulate.lean#L254) (proof) · [`Host.assemble_gates`](../RH/Tensor/Simulation/HostSimulate.lean#L407) (proof) · [`Session.diagonal`](../RH/Tensor/Simulation/HostSimulate.lean#L398) (proof) · [`NoCrossing.of_two_cuts`](../RH/Tensor/Diagonal/Final.lean#L50) (proof)

### The choice of a nondegenerate triangle

A balanced division gives two excess bounds. On the longer part of the segment these imply all three triangle inequalities with a fixed positive margin.

The same endpoint works after rescaling. Only its triangle needs marks.

Paper · [p. 67](source/square-test.tex#L1) · [(33)](source/square-test.tex#L12)

Lean · [`InsertRows.pick`](../RH/Prices/Interpolate/Balance.lean#L22) (proof) · [`InsertRows.choose_side`](../RH/Prices/Interpolate/ThreeRays.lean#L18) (proof) · [`InsertRows.longMargins`](../RH/Prices/Fractions/PickTriangle.lean#L46) (proof) · [`Rows.seed`](../RH/Prices/Fractions/PlaneSeed.lean#L16) (proof)

### A finite grid for prescribed sites

The three margins bound the height from below. Choose one grid before reading the side lengths. Use a single placement for shared indices.

The output realizes the requested wire prices up to the specified error.

Paper · [p. 68](source/scaling.tex#L1) · [(34)](source/scaling.tex#L11)

Lean · [`FiniteRoutes.axes`](../RH/Prices/Planar/FiniteAxes.lean#L66) (proof) · [`Chart.place_grid`](../RH/Prices/Planar/FinitePlacement.lean#L52) (proof) · [`Chart.seed`](../RH/Prices/Planar/FiniteSeed.lean#L15) (proof)

<a id="section-5"></a>

## Section 5 · The cost of sharing and permuting indices

### Planar price of a common index

Half the perimeter determines the price per logarithmic unit of a shared letter.

The lower bound for a diagonal is distinct from the upper bound obtained by copying along edges.

Paper · [p. 70](source/triangle-block.tex#L2) · [p. 70](source/triangle-block.tex#L26) · [p. 70](source/triangle-block.tex#L36) · [Lemma 20](source/triangle-block.tex#L56) · [p. 71](source/copy.tex#L2) · [(35)](source/copy.tex#L24) · [(36)](source/copy.tex#L109) · [p. 73](source/labels.tex#L2) · [(37)](source/labels.tex#L13) · [(38)](source/labels.tex#L27)

Lean · [`Reading.triangle`](../RH/Geometry/Sharing/Models/PaperTriangle.lean#L32) (proof) · [`Width.increment`](../RH/Geometry/Sharing/Bounds/PaperStep.lean#L24) (proof) · [`Width.lower`](../RH/Geometry/Sharing/Lanes/PaperLabel.lean#L20) (proof) · [`Watch.trial_label`](../RH/Geometry/Sharing/Lanes/PaperLabel.lean#L65) (proof)

### Reflection and the finite comparison

Replace a failed finite test by a tensor restriction. Compare the two planar copies with a common wire.

The paper chooses the sites needed in the two configurations at rational positions. The finite tests have to hold for one choice of the data on each old plane.

Paper · [p. 74](source/mirror.tex#L2) · [Theorem 21](source/mirror.tex#L37) · [(39)](source/mirror.tex#L40) · [(40)](source/mirror.tex#L172) · [Lemma 22](source/mirror.tex#L219) · [(41)](source/mirror.tex#L221) · [(42)](source/mirror.tex#L227)

Lean · [`FiniteMirror.extend`](../RH/Geometry/Reflection/Geometry/TriLower.lean#L19) (proof) · [`IceLane.cost_list_le`](../RH/Geometry/Reflection/Lanes/IceBlock.lean#L67) (proof) · [`IceLane.per_factor`](../RH/Geometry/Reflection/Lanes/IceRates.lean#L42) (proof) · [`IceLane.per_mul`](../RH/Geometry/Reflection/Lanes/IceRates.lean#L19) (proof) · [`ShortMirror.feed`](../RH/Geometry/Reflection/Comparisons/FitMul.lean#L28) (proof) · [`IceLane.wire_budget`](../RH/Geometry/Reflection/Lanes/IceRows.lean#L63) (proof) · [`FiniteReflection.displayed`](../RH/Geometry/Reflection/Rows/Flags.lean#L97) (proof) · [`FiniteReflection.force`](../RH/Geometry/Reflection/Rows/Force.lean#L41) (proof)

### The distance bound and a common row matrix

Two midpoint estimates control the cross distance. A planar restriction gives a matrix before the price evaluation is chosen.

The paper cancels the reference prices in the matrix estimate. Lean keeps the corresponding factors through the comparison.

Paper · [p. 78](source/mirror.tex#L313) · [(43)](source/mirror.tex#L320) · [(44)](source/mirror.tex#L362) · [(45)](source/mirror.tex#L379) · [(46)](source/mirror.tex#L420) · [(47)](source/mirror.tex#L429)

Lean · [`Capacity.contract`](../RH/Geometry/Reflection/Geometry/CapacityContraction.lean#L127) (proof) · [`FiniteReflection.midpoint`](../RH/Geometry/Reflection/Rows/Pin.lean#L41) (proof) · [`FiniteReflection.reflected_midpoint`](../RH/Geometry/Reflection/Rows/Pin.lean#L55) (proof) · [`FiniteReflection.finite_separation`](../RH/Geometry/Reflection/Rows/Split.lean#L23) (proof) · [`FiniteReflection.rows`](../RH/Geometry/Reflection/Rows/Split.lean#L92) (proof)

### A permutation from matrix addition

For each row label an involution pairs positions. Grouping words by their counts bounds the price loss.

The row count gives a finite word length. Adding parallel wires changes the available width at that length.

Paper · [(48)](source/mirror.tex#L450) · [(49)](source/mirror.tex#L479) · [Fig. 15](source/mirror.tex#L622) · [(50)](source/mirror.tex#L671) · [(51)](source/mirror.tex#L690)

Lean · [`AffineRows.shifts`](../RH/Geometry/Reflection/Lanes/PairTest.lean#L25) (proof) · [`AffineRows.sampleLength`](../RH/Geometry/Reflection/Lanes/PairTest.lean#L30) (proof) · [`Twist.lane_pairing`](../RH/Geometry/Reflection/Twist/TwistMatching.lean#L90) (proof) · [`Twist.match_cv`](../RH/Geometry/Reflection/Twist/TwistMatching.lean#L61) (proof) · [`Twist.systems_coset`](../RH/Geometry/Reflection/Twist/TwistMatching.lean#L114) (proof) · [`IceLane.price_type`](../RH/Geometry/Reflection/Lanes/IceTypes.lean#L33) (proof) · [`IceLane.weighted`](../RH/Geometry/Reflection/Lanes/StickMaximum.lean#L29) (proof) · [`IceLane.partition`](../RH/Geometry/Reflection/Lanes/StickPartition.lean#L30) (proof) · [`FixedLength.type_bits`](../RH/Geometry/Reflection/Lanes/LaneTest.lean#L58) (proof) · [`IceLane.short`](../RH/Geometry/Reflection/Lanes/IceRows.lean#L18) (proof)

### The common length for the requested tests

Find a length for each requested configuration and take a common multiple.

Lean uses a prescribed slack for the digit construction. The paper also explains the passage to costs per letter.

Paper · [p. 84](source/mirror-prefix.tex#L2) · [Lemma 23](source/mirror-prefix.tex#L17) · [Lemma 24](source/mirror-prefix.tex#L88) · [(52)](source/mirror-prefix.tex#L94)

Lean · [`IceLane.wire_target`](../RH/Geometry/Reflection/Lanes/IceRows.lean#L95) (proof) · [`IceLane.at_multiple`](../RH/Geometry/Reflection/Lanes/IceBlock.lean#L80) (proof) · [`ShortMirror.mirror_length`](../RH/Geometry/Reflection/Length/MirrorSchedule.lean#L15) (proof) · [`Length.all_sizes`](../RH/Geometry/Reflection/Length/MirrorCases.lean#L64) (proof) · [`Length.terminates`](../RH/Geometry/Reflection/Length/MirrorProgram.lean#L25) (proof) · [`Length.block_ok`](../RH/Geometry/Reflection/Length/MirrorProgram.lean#L53) (proof) · [`FiniteReflection.mirror_length`](../RH/Geometry/Reflection/Rows/Top.lean#L102) (proof) · [`FiniteReflection.full_bound`](../RH/Geometry/Reflection/Rows/Top.lean#L19) (proof) · [`FiniteReflection.paid_multiple`](../RH/Geometry/Reflection/Rows/Top.lean#L65) (proof)

### Convexity in the positions

Compare two simultaneous placements of the indices and use a wire to bound each displacement.

The estimate also allows negative local values. Dilation of a whole geometric configuration requires the conditions of the next section.

Paper · [p. 87](source/motion.tex#L1) · [(53)](source/motion.tex#L21) · [Lemma 25](source/motion.tex#L35)

Lean · [`Joint.anticommutator`](../RH/Prices/Joint/Exterior.lean#L108) (proof) · [`Joint.both_cuts`](../RH/Prices/Joint/Cut.lean#L60) (proof) · [`Quotation.paired`](../RH/Prices/Requests/PairStep.lean#L34) (proof) · [`Prepared.joint`](../RH/Prices/Requests/Coupled.lean#L131) (proof)

### Geometric lower bounds that admit more tests

Fix a product of geometric factors and then impose the requested inequalities.

The proof retains a finite collection of lower bounds through the subsequent requests.

Paper · [p. 89](source/regular.tex#L1) · [Lemma 26](source/regular.tex#L36) · [(54)](source/regular.tex#L42)

Lean · [`Request.issue`](../RH/Prices/Requests/Adaptive.lean#L31) (proof) · [`Forces.get`](../RH/Prices/Requests/Conditions.lean#L36) (proof) · [`Watch.paper_live`](../RH/Geometry/Sharing/Lanes/PaperDemand.lean#L32) (proof)

<a id="section-6"></a>

## Section 6 · Tensor heights and reduction modulo primes

### Squared distances along the grid

Compare two grid steps with the same distant point. Subtracting the two changes of squared distance gives a bound on the error for the selected pair.

The averaging estimate uses the same placements for all requested pairs. It controls their total error.

Paper · [p. 92](source/grid.tex#L2) · [p. 92](source/grid.tex#L29) · [(55)](source/grid.tex#L103) · [(56)](source/grid.tex#L112) · [(57)](source/grid.tex#L130) · [(58)](source/grid.tex#L144) · [(59)](source/grid.tex#L195) · [(60)](source/grid.tex#L197) · [(61)](source/grid.tex#L199)

Lean · [`Slab.gap_step`](../RH/Prices/Layer/TreeSlab.lean#L204) (proof) · [`Slab.pair_avg`](../RH/Prices/Layer/TreeSlab.lean#L236) (proof) · [`FiniteStock.lower_bundle`](../RH/Prices/Market/RowGrid.lean#L34) (proof) · [`Slab.mean_progress`](../RH/Prices/Layer/TreeSlab.lean#L137) (proof)

### The grid bounds and their precision

Compare the grid costs before and after retaining the requested sites. Sum the placement errors with the same normalization.

The two estimates have different hypotheses on the allowed extensions.

Paper · [(62)](source/grid.tex#L245) · [(63)](source/grid.tex#L259) · [(64)](source/grid.tex#L262) · [(65)](source/grid.tex#L283) · [(66)](source/grid.tex#L330) · [(67)](source/grid.tex#L356) · [(68)](source/grid.tex#L357) · [(69)](source/grid.tex#L377) · [(70)](source/grid.tex#L425) · [(71)](source/grid.tex#L443) · [(72)](source/grid.tex#L472) · [(73)](source/grid.tex#L484) · [(74)](source/grid.tex#L496)

Lean · [`Derives.check`](../RH/Prices/Supply/Registered.lean#L35) (proof) · [`FiniteStock.grid_budget`](../RH/Prices/Market/RowOffer.lean#L92) (proof) · [`FiniteStock.grid_price`](../RH/Prices/Market/RowWindow.lean#L82) (proof) · [`FiniteStock.of_grid`](../RH/Prices/Market/RowGrid.lean#L122) (proof)

### Ordinary and local size in a common comparison

A nonzero rational coefficient cannot be too small at every listed place once the denominators outside that list are bounded.

Lean keeps bounds on the sizes of maps and on the cost of clearing denominators.

Paper · [p. 100](source/grid-height.tex#L2) · [p. 100](source/grid-height.tex#L2) · [Theorem 27](source/grid-height.tex#L27) · [(75)](source/grid-height.tex#L46) · [(76)](source/grid-height.tex#L79) · [(77)](source/grid-height.tex#L147) · [(78)](source/grid-height.tex#L202) · [(79)](source/grid-height.tex#L244) · [(80)](source/grid-height.tex#L246)

Lean · [`FiniteInput.by_bits`](../RH/Prices/Program/BitLedger.lean#L37) (proof) · [`Plan.exclude`](../RH/Prices/Program/H17Closed.lean#L129) (proof) · [`Plan.height`](../RH/Prices/Program/H17Levels.lean#L42) (proof) · [`Plan.paper_wall`](../RH/Prices/Program/H17Depth.lean#L54) (proof)

### Assembly of the finite height bound

Expand the same tensor power using two different origins for the scalar variable. The coefficient of a fixed degree contains the same intermediate list on both sides.

The Lean proof generates the same subsets one slot at a time and applies the binomial changes of basis recursively. Each list has finite support.

Paper · [Lemma 28](source/grid-height.tex#L266) · [(81)](source/grid-height.tex#L269) · [(82)](source/grid-height.tex#L301) · [(83)](source/grid-height.tex#L350) · [(84)](source/grid-height.tex#L393) · [(85)](source/grid-height.tex#L426)

Lean · [`Batch.combine_succ`](../RH/Prices/Purchases/BuyDifference.lean#L38) (proof) · [`Batch.combine_pick`](../RH/Prices/Purchases/BuyDifference.lean#L14) (proof) · [`FiniteStock.buy`](../RH/Prices/Market/RowBuy.lean#L29) (proof) · [`FiniteStock.accepted`](../RH/Prices/Market/RowStage.lean#L58) (proof)

### Local prices and the height bound

At each prime maximize the price of the prescribed tensor over the admissible rows. A shortfall gives the accuracy of a local approximation. The height bound controls the sum of the shortfalls.

The paper selects a row of largest price. Lean takes the least shortfall and caps it at the largest precision used by the height bound.

Paper · [p. 109](source/local-depth.tex#L1) · [Theorem 29](source/local-depth.tex#L24) · [(86)](source/local-depth.tex#L33) · [(87)](source/local-depth.tex#L35) · [(88)](source/local-depth.tex#L37)

Lean · [`Depth.Credit`](../RH/Prices/Program/H17Credit.lean#L89) (proof) · [`Depth.inspect`](../RH/Prices/Program/H17Local.lean#L26) (proof) · [`Depth.settle`](../RH/Prices/Program/H17Demand.lean#L48) (proof) · [`Depth.upper_price`](../RH/Prices/Program/H17Descent.lean#L65) (proof) · [`Depth.same`](../RH/Prices/Program/H17Board.lean#L16) (proof) · [`Depth.payment`](../RH/Prices/Program/H17Board.lean#L37) (proof) · [`Depth.cover`](../RH/Prices/Program/H17Cover.lean#L63) (proof)

### Selecting summands by their local norm

Apply the maps before measuring the summands at the root. Group the summands by their nonzero norms. A tree with $s$ distinct positive norms gives at most $s+1$ sums, including zero. The tree may depend on the price row, but the finite list precedes it.

Lean uses integer orders. At a prime $v$, the threshold $e^{-Nd_v}$ keeps exactly the terms of norm at least $v^j$ for $j=-\lfloor Nd_v/\log v\rfloor$. The omitted sum has norm at most $v^{j-1}$. The proof also allows any maximizing entry when undoing an insertion.

Paper · [(89)](source/local-depth.tex#L119) · [p. 111](source/catalogue.tex#L1)

Lean · [`Family.map`](../RH/Prices/Program/H17Credit.lean#L59) (proof) · [`Depth.binary`](../RH/Prices/Program/H17Debit.lean#L21) (proof) · [`LeafCut.levels`](../RH/Prices/Program/H17Cut.lean#L27) (proof) · [`LeafCut.takeAt`](../RH/Prices/Program/H17Cut.lean#L32) (proof) · [`LeafCut.err`](../RH/Prices/Program/H17Cut.lean#L79) (proof) · [`LeafCut.cuts`](../RH/Prices/Program/H17Cut.lean#L146) (proof) · [`LeafCut.offer`](../RH/Prices/Program/H17Cut.lean#L164) (proof) · [`Depth.alternatives`](../RH/Prices/Program/H17Threshold.lean#L33) (proof)

### Rational and residue comparisons on one list

Calibrate the wire prices and compare reductions for the whole finite request. For the main theorem the positions have one fixed normalization.

A long enough prefix admits approximate completion with the retained values fixed. Solving a fresh finite list exactly may change those values. The supplementary checks also cover dilations.

Paper · [p. 113](source/calibrate.tex#L1) · [Theorem 30](source/residues.tex#L72) · [Corollary 31](source/prefix.tex#L40)

Lean · [`Words.collect`](../RH/Prices/Compatibility/H17Bundle.lean#L64) (proof) · [`Words.setup`](../RH/Prices/Compatibility/H17Wires.lean#L34) (proof) · [`Words.victory`](../RH/Prices/Compatibility/H17Choose.lean#L70) (proof) · [`Unified.local_supply`](../RH/Certificates/Unified/UnifiedRequests.lean#L33) (proof) · [`FiniteDemand.prepared`](../RH/Prices/Compatibility/HPlus.lean#L49) (proof) · [`Level.simultaneous`](../RH/Supplement/Certificates/SheetAll.lean#L36) (supplement) · [`Room.unchanged_on`](../RH/Supplement/Residues/Extension/LiftProtect.lean#L22) (supplement) · [`Room.certified`](../RH/Supplement/Residues/Extension/LiftProtect.lean#L67) (supplement) · [`Signal.quote`](../RH/Supplement/Sectors/WireValue.lean#L27) (supplement) · [`Signal.ternary`](../RH/Supplement/Sectors/WireCourse.lean#L58) (supplement)

<a id="section-7"></a>

## Section 7 · Recovering field elements from their powers

### The cost of recording the summands

The table records all decompositions of the given sum. Subtract the price for zero, then compare the costs of copying before and after the read.

The price of a free letter and the cost of appending a sum are different quantities.

Paper · [p. 119](source/k8sharing.tex#L2) · [p. 119](source/k8sharing.tex#L20) · [(90)](source/k8sharing.tex#L29) · [(91)](source/k8sharing.tex#L41) · [Proposition 32](source/k8sharing.tex#L49) · [(92)](source/k8sharing.tex#L51)

Lean · [`Desk.obtain_page`](../RH/Prices/Compatibility/H17Session.lean#L48) (proof) · [`FiniteDemand.prepared`](../RH/Prices/Compatibility/HPlus.lean#L49) (proof) · [`Probe.observed`](../RH/Prices/Places/Sampling/JLink.lean#L43) (proof) · [`Probe.given`](../RH/Prices/Places/Sampling/VActual.lean#L37) (proof) · [`View.read`](../RH/Digits/Labels/Read.lean#L32) (proof) · [`Ice.maskCost`](../RH/Bounds/Cold/PairedRead.lean#L21) (proof) · [`Ice.maskCost_eq_zero`](../RH/Bounds/Cold/PairedZero.lean#L24) (proof) · [`Ice.maskCost_nonneg`](../RH/Bounds/Cold/PairedPositive.lean#L37) (proof) · [`Ice.freshCost_eq_value`](../RH/Bounds/Lower/DemandBasic.lean#L102) (proof) · [`Ice.read_ceiling`](../RH/Bounds/Lower/DemandBasic.lean#L129) (proof)

### Coefficient sectors at a fixed degree

Group the coefficient arrays by their degree totals before estimating costs at the ordinary and finite places.

Each request concerns a finite list of sectors. The successful sector need not be fixed in advance.

Paper · [p. 122](source/k8sectors.tex#L1) · [(93)](source/k8sectors.tex#L35) · [Lemma 33](source/k8sectors.tex#L48) · [(94)](source/k8sectors.tex#L84) · [Lemma 34](source/k8sectors.tex#L90) · [(95)](source/k8sectors.tex#L120)

Lean · [`Bose.graded`](../RH/Coefficients/Bose/Press.lean#L41) (proof) · [`Family.by_checks`](../RH/Coefficients/Grading/SectorFamilyTransform.lean#L52) (proof)

### The integral for a wire and the cost of adding one row

Translate all forms by a common profile. Applying the resulting integral formula to one independent row bounds the extra cost of adding powers of a signal.

The paper derives the projection identity by polynomial approximation. Lean uses an explicit antiderivative. Both arguments need the integral of the positive part of the difference of the two profiles.

Paper · [Lemma 35](source/k8sectors.tex#L129) · [(96)](source/k8sectors.tex#L172) · [(97)](source/k8sectors.tex#L251) · [Lemma 36](source/k8sectors.tex#L287) · [(98)](source/k8sectors.tex#L357) · [Fig. 16](source/k8sectors.tex#L431) · [(99)](source/k8sectors.tex#L478) · [(100)](source/k8sectors.tex#L597)

Lean · [`ExtendedRiemannHypothesis.finite_hinge_bounds`](../RH/Geometry/Approximation/Sandwich.lean#L645) (proof) · [`Cook.compare_hinges`](../RH/Coefficients/Weights/FireExtrusion.lean#L188) (proof) · [`Cook.spread_cost`](../RH/Coefficients/Weights/FireScalar.lean#L102) (proof) · [`Cook.insertion`](../RH/Coefficients/Weights/FireInsertion.lean#L98) (proof) · [`ArcCost.arc_total`](../RH/Geometry/Integration/Abel.lean#L102) (proof) · [`Cook.cost_extrude`](../RH/Coefficients/Weights/FireExtrusion.lean#L138) (proof) · [`Cook.le_add_excess`](../RH/Coefficients/Weights/FireInsertion.lean#L20) (proof)

### Powers of a sum and its reference cost

For each expression of the signal as a sum, select the summand with least intercept. A common shift makes the minima convex. It cancels from the difference in the one-row estimate.

The paper defines one summand by subtraction in the independent model. Lean keeps it as a separate row and makes the difference vanish on substitution. The lower comparison for the reference cost permits removing the auxiliary powers.

Paper · [p. 134](source/k8masks.tex#L1) · [(101)](source/k8masks.tex#L17) · [Example 37](source/k8masks.tex#L23) · [Theorem 38](source/k8masks.tex#L120) · [(102)](source/k8masks.tex#L122) · [Theorem 39](source/k8masks.tex#L130) · [(103)](source/k8masks.tex#L134) · [(104)](source/k8masks.tex#L204) · [(105)](source/k8masks.tex#L215) · [Lemma 40](source/k8masks.tex#L223)

Lean · [`Cook.stationary_lower`](../RH/Coefficients/Weights/FireLower.lean#L106) (proof) · [`Cook.taps`](../RH/Coefficients/Weights/FireTap.lean#L128) (proof) · [`Cook.upper`](../RH/Coefficients/Weights/FireUpper.lean#L35) (proof) · [`Read.frob`](../RH/Coefficients/Bose/TapPL.lean#L93) (proof) · [`Probes.shell_cover`](../RH/Geometry/Reflection/Probes/ComparisonTaper.lean#L111) (proof) · [`Cook.path_bound`](../RH/Coefficients/Weights/FireTap.lean#L21) (proof) · [`Cook.stationary_dummy`](../RH/Coefficients/Weights/FireLower.lean#L100) (proof)

### Recovery on a multiplicative interval

Repeated applications of the Frobenius identities cover the interval of powers used for recovery.

The estimate depends on the specified interval and the simultaneous share constraints.

Paper · [p. 139](source/k8probes.tex#L1) · [Theorem 41](source/k8probes.tex#L32) · [(106)](source/k8probes.tex#L35) · [(107)](source/k8probes.tex#L41) · [Example 42](source/k8probes.tex#L47)

Lean · [`Replay.along`](../RH/Geometry/Reflection/Probes/Model.lean#L207) (proof) · [`Replay.weighted`](../RH/Geometry/Reflection/Probes/Model.lean#L328) (proof) · [`Probes.stage_spec`](../RH/Geometry/Reflection/Probes/Implementation.lean#L27) (proof) · [`Reach.frob`](../RH/Geometry/Reflection/Probes/Reach.lean#L99) (proof) · [`Probes.shell_cover`](../RH/Geometry/Reflection/Probes/ComparisonTaper.lean#L111) (proof)

<a id="section-8"></a>

## Section 8 · A lower bound for the cost of recording digits

### The input and output for one digit

The same digit table must admit a lower price estimate and multiplicity tests for its use at other primes.

The test concerns derived coefficients. The integer update itself need not be a multiple of its place value.

Paper · [p. 143](source/k8layout.tex#L2) · [p. 143](source/k8layout.tex#L21) · [(108)](source/k8layout.tex#L46) · [(109)](source/k8layout.tex#L50) · [Fig. 17](source/k8layout.tex#L66) · [(110)](source/k8layout.tex#L113) · [(111)](source/k8layout.tex#L128) · [(112)](source/k8layout.tex#L146) · [(113)](source/k8layout.tex#L161) · [Theorem 43](source/k8layout.tex#L173) · [(114)](source/k8layout.tex#L201)

Lean · [`Marginal.maskCost_marginal_paired`](../RH/Digits/Marginal/PairedThird.lean#L54) (proof) · [`Knows.predecessor_paired`](../RH/Bounds/Cold/PairedTables.lean#L113) (proof) · [`Low.charge`](../RH/Digits/Comparison/LowSignal.lean#L72) (proof) · [`Low.budget`](../RH/Digits/Comparison/LowSignal.lean#L76) (proof)

### Copying an upper digit over the prime field

After subtracting common lower residues, the required digit is a sum in the prime field. Powers with one negative intercept suffice. The polynomial $1-(z-a)^{q-1}$ selects the value $a$.

Both constructions use the given prime field. The estimate bounds the cost for each requested vertex before taking the union of the finite tests.

Paper · [p. 146](source/k8layout.tex#L213) · [Example 44](source/k8layout.tex#L216) · [Fig. 18](source/k8layout.tex#L244) · [Proposition 45](source/k8layout.tex#L272) · [p. 147](source/k8layout.tex#L279) · [Proposition 46](source/k8layout.tex#L318) · [(115)](source/k8layout.tex#L320)

Lean · [`Marginal.maskCost_marginal_paired`](../RH/Digits/Marginal/PairedThird.lean#L54) (proof) · [`Knows.predecessor_paired`](../RH/Bounds/Cold/PairedTables.lean#L113) (proof) · [`Bose.fire_tap`](../RH/Coefficients/Weights/FireRadius.lean#L19) (proof) · [`Family.local_copy`](../RH/Digits/Residues/Access/DemandTapCopy.lean#L16) (proof)

### Angular decomposition of an integer

Split an integer into pieces with prescribed ranges of directions. Bound the error on adjacent sectors.

The proof accounts for the separate linear split used to produce the angular partition.

Paper · [p. 148](source/k8angles.tex#L1) · [(116)](source/k8angles.tex#L5) · [Lemma 47](source/k8angles.tex#L20) · [(117)](source/k8angles.tex#L29) · [Lemma 48](source/k8angles.tex#L68) · [(118)](source/k8angles.tex#L77) · [Example 49](source/k8angles.tex#L127) · [Fig. 19](source/k8angles.tex#L137) · [Definition 50](source/k8angles.tex#L196)

Lean · [`Ice.split_charge`](../RH/Bounds/Cold/PairedSplit.lean#L18) (proof) · [`Fan.gap_output`](../RH/Digits/Recovery/Splitting/Compose.lean#L228) (proof) · [`Fan.fan_output`](../RH/Digits/Recovery/Splitting/Compose.lean#L193) (proof) · [`Fan.wall_bound`](../RH/Digits/Recovery/Splitting/Compose.lean#L218) (proof)

### Products retained by the slope test

The slope records how many factors of each kind occur. Keep the terms in the specified range.

The construction uses a common length at all digit positions.

Paper · [p. 152](source/k8filter.tex#L1) · [(119)](source/k8filter.tex#L10) · [Fig. 20](source/k8filter.tex#L19) · [(120)](source/k8filter.tex#L76) · [(121)](source/k8filter.tex#L123) · [(122)](source/k8filter.tex#L165)

Lean · [`Fan.assemble`](../RH/Digits/Recovery/Splitting/Compose.lean#L101) (proof) · [`Toolkit.iterate`](../RH/Digits/Recovery/Circuits/Pulse.lean#L607) (proof) · [`Length.block_ok`](../RH/Geometry/Reflection/Length/MirrorProgram.lean#L53) (proof) · [`Resonance.paired_pulse`](../RH/Digits/Recovery/Low/PairedPulse.lean#L74) (proof)

### The residue calculation in the first range

Propagation through the retained products and subtraction of the common part recover the required power.

The residue at the digit prime is used for a different purpose from the tests at the primes in the interval sum.

Paper · [p. 156](source/k8increment.tex#L1) · [(123)](source/k8increment.tex#L6) · [(124)](source/k8increment.tex#L25) · [(125)](source/k8increment.tex#L51) · [Lemma 51](source/k8increment.tex#L69) · [p. 158](source/k8increment.tex#L100) · [(126)](source/k8increment.tex#L102) · [Lemma 52](source/k8increment.tex#L108) · [Fig. 21](source/k8increment.tex#L149) · [(127)](source/k8increment.tex#L239) · [Lemma 53](source/k8increment.tex#L250) · [(128)](source/k8increment.tex#L252) · [(129)](source/k8increment.tex#L271) · [Fig. 22](source/k8increment.tex#L279) · [(130)](source/k8increment.tex#L515) · [(131)](source/k8increment.tex#L548)

Lean · [`Propagator.propagate_thin`](../RH/Digits/Recovery/Depth/Engine.lean#L257) (proof) · [`Resonance.probePropagation`](../RH/Digits/Recovery/Depth/Probe.lean#L98) (proof) · [`Tangent.packet_product`](../RH/Digits/Recovery/Tangent/Multiply.lean#L130) (proof) · [`Context.power_model`](../RH/Digits/Recovery/Tangent/Power.lean#L235) (proof) · [`Secant.price_secant`](../RH/Digits/Recovery/Lower/Accounting.lean#L188) (proof) · [`Resonance.paired_pulse`](../RH/Digits/Recovery/Low/PairedPulse.lean#L74) (proof) · [`SeedBank.observed_one_cut`](../RH/Digits/Recovery/High/TwoSeeds.lean#L208) (proof)

### Window coefficients in a product

Select products with the required mean displacement and evaluate the indicated coefficients by doubling.

The construction includes the truncations and the placement of the marked factor.

Paper · [p. 164](source/ordered.tex#L1) · [Lemma 54](source/ordered.tex#L55) · [(132)](source/ordered.tex#L70) · [Example 55](source/ordered.tex#L86) · [Fig. 23](source/ordered.tex#L104) · [Fig. 24](source/ordered.tex#L163) · [(133)](source/ordered.tex#L229) · [(134)](source/ordered.tex#L241) · [(135)](source/ordered.tex#L276) · [Lemma 56](source/ordered.tex#L291)

Lean · [`Window.sandwich`](../RH/Digits/Corrections/Window/Newton.lean#L152) (proof) · [`Window.inverse_tangent`](../RH/Digits/Corrections/Window/Cancellation.lean#L107) (proof) · [`Window.hasTemplate`](../RH/Digits/Corrections/Window/Template.lean#L218) (proof) · [`Power.triangular`](../RH/Digits/Corrections/Polynomial/Packed.lean#L195) (proof)

### Corrections at the remaining digit positions

The signed binary expansion schedules the factors. The subtraction preserves the required local residue and the tests at the other primes.

A given digit position has one integer output. The arguments for its two properties share the same product expansion.

Paper · [p. 169](source/correction.tex#L1) · [(136)](source/correction.tex#L28) · [(137)](source/correction.tex#L45) · [(138)](source/correction.tex#L98) · [Fig. 25](source/correction.tex#L112) · [(139)](source/correction.tex#L161) · [(140)](source/correction.tex#L167) · [(141)](source/correction.tex#L223) · [(142)](source/correction.tex#L260) · [Lemma 57](source/correction.tex#L342) · [(143)](source/correction.tex#L357) · [Fig. 26](source/correction.tex#L369)

Lean · [`Bits.sum_complement`](../RH/Digits/Corrections/Expansion/Expansion.lean#L44) (proof) · [`Arithmetic.evaluate`](../RH/Digits/Corrections/Evaluate/ClockEvaluate.lean#L14) (proof) · [`Window.replace_middle`](../RH/Digits/Corrections/Window/Credit.lean#L257) (proof) · [`PeelGeom.peel_ends`](../RH/Digits/Corrections/Geometry/Propagate.lean#L174) (proof) · [`Ordinary.high_run`](../RH/Digits/Corrections/Terminal/LinkHigh.lean#L29) (proof)

### Carries and the total price of the digits

At the designated site subtract the known difference modulo the next place value. Include the carry from the lower shares before summing the digit estimates.

The formal aggregate bound allows an extra n/128. The paper uses the available slack in the earlier digit parameters. Both bounds suffice for the final separation.

Paper · [p. 176](source/k8assembly.tex#L1) · [Example 58](source/k8assembly.tex#L18) · [Lemma 59](source/k8assembly.tex#L29) · [Fig. 27](source/k8assembly.tex#L86) · [p. 178](source/k8assembly.tex#L111) · [(144)](source/k8assembly.tex#L132) · [Proposition 60](source/k8assembly.tex#L157) · [(145)](source/k8assembly.tex#L160) · [(146)](source/k8assembly.tex#L166) · [(147)](source/k8assembly.tex#L180)

Lean · [`DigitSum.split_table_paired`](../RH/Digits/Sharing/PairedSeq.lean#L39) (proof) · [`DigitSum.carry_one_paired`](../RH/Digits/Sharing/PairedTri.lean#L69) (proof) · [`DigitSum.collect_each_paired`](../RH/Digits/Sharing/PairedCollect.lean#L39) (proof) · [`DigitSum.read_one_paired`](../RH/Digits/Sharing/PairedNext.lean#L30) (proof) · [`ExtendedRiemannHypothesis.apertureMass_lower`](../RH/Digits/Comparison/ApertureMass.lean#L29) (proof) · [`Witness.recover_all`](../RH/Bounds/Assembly/DirectCollect.lean#L94) (proof) · [`Paired.row_lower`](../RH/Bounds/Assembly/DirectLower.lean#L50) (proof) · [`Clock.tree`](../RH/Digits/Corrections/Polynomial/Direct.lean#L27) (proof) · [`Clock.tree_ok`](../RH/Digits/Corrections/Polynomial/Direct.lean#L94) (proof) · [`Packed.run`](../RH/Digits/Rows/RowFold.lean#L50) (proof)

<a id="section-9"></a>

## Section 9 · Divisibility of coefficients and the prime sum

### The phase coefficient at one prime

The local congruence forces divisibility of a factorial times a coefficient. It supplies the weight (p−1)/p².

A separate scalar check in tools/Verification/PrimeCoefficient.lean proves equality at degrees divisible by p². It is independent of the final theorem.

Paper · [p. 181](source/coefficients.tex#L2) · [p. 181](source/coefficients.tex#L19) · [(148)](source/coefficients.tex#L44) · [Lemma 61](source/coefficients.tex#L56) · [(149)](source/coefficients.tex#L59) · [(150)](source/coefficients.tex#L65) · [(151)](source/coefficients.tex#L107) · [Fig. 28](source/coefficients.tex#L121)

Lean · [`CyclotomicDigits.blockPolynomial`](../RH/Tensor/Blocks/FusionFrobenius.lean#L79) (proof) · [`Fusion.scaled_coefficient`](../RH/Tensor/Blocks/FusionCoefficient.lean#L49) (proof) · [`Score.dwork`](../RH/Coefficients/Score/RawSlope.lean#L95) (proof) · [`Comparison.integral_phase_frob`](../RH/Coefficients/Payments/SectorPhase.lean#L50) (proof) · [`Scalar.log_coeff_unit`](../RH/Coefficients/Payments/SectorCharge.lean#L105) (proof) · [`Scaled.exact_factor`](../RH/Tensor/Blocks/FusionNormalize.lean#L84) (proof) · [`Paper.group_cover`](../RH/Coefficients/Payments/SectorGroup.lean#L27) (proof)

Additional scalar example · [tools/Verification/PrimeCoefficient.lean](../tools/Verification/PrimeCoefficient.lean)

### Multiplicities of products in the coefficient arrays

Exchanging powers with rows and reversing the transformations controls the two prices of a common coefficient.

The local comparison runs forwards to an array with a valuation estimate. After the passage to geometric prices the argument reverses the changes of variables.

Paper · [Theorem 62](source/coefficients.tex#L216) · [(152)](source/coefficients.tex#L250) · [(153)](source/coefficients.tex#L338) · [(154)](source/coefficients.tex#L365) · [(155)](source/coefficients.tex#L452) · [Corollary 63](source/coefficients.tex#L586) · [(156)](source/coefficients.tex#L591)

Lean · [`LocalData.cell`](../RH/Coefficients/Local/KCell.lean#L27) (proof) · [`Exchange.pair_entry`](../RH/Coefficients/Exchange/Coeff.lean#L154) (proof) · [`Paper.exchange_return`](../RH/Coefficients/Family/SectorFamilyExchange.lean#L34) (proof) · [`Paper.exchange_perturbed`](../RH/Coefficients/Family/SectorFamilyExchange.lean#L55) (proof) · [`Rated.product_order`](../RH/Coefficients/Payments/SectorPair.lean#L66) (proof) · [`Comparison.compile`](../RH/Coefficients/Payments/SectorTicket.lean#L37) (proof) · [`Paper.read_sheets`](../RH/Coefficients/Payments/SectorSheets.lean#L26) (proof) · [`Paper.fixed_plans`](../RH/Coefficients/Payments/SectorFixed.lean#L28) (proof)

### Finite cuts on a prescribed strip

Subdivide the two factors so that the same list of linear tests covers the indicated strip.

The finite family of cuts must cover the full range before the particular prime is selected.

Paper · [p. 189](source/cuts.tex#L1) · [(157)](source/cuts.tex#L40) · [Theorem 64](source/cuts.tex#L55)

Lean · [`WallMask.priced`](../RH/Bounds/PrimePowers/Transfer/Wall.lean#L268) (proof) · [`Can.run`](../RH/Coefficients/FiniteCuts/Products/Compose.lean#L33) (proof) · [`Scene.run`](../RH/Coefficients/FiniteCuts/Splitting/Scene.lean#L64) (proof) · [`FiniteCuts.uniform`](../RH/Coefficients/FiniteCuts/Elimination/Uniform.lean#L25) (proof)

### The test for the actual integer updates

Apply the finite multiplicity rules at the chosen prime to the digit calculation already used for the price estimate.

The nonterminal components can be omitted on the selected region because of their multiplicity bounds. As formal polynomials they can be nonzero.

Paper · [p. 191](source/digit-proof.tex#L1) · [(158)](source/digit-proof.tex#L24) · [Corollary 65](source/digit-proof.tex#L374) · [Lemma 66](source/digit-proof.tex#L402)

Lean · [`AdmissibleOn.tag`](../RH/Digits/Comparison/GainOn.lean#L27) (proof) · [`Window.replace_middle`](../RH/Digits/Corrections/Window/Credit.lean#L257) (proof) · [`PeelGeom.peel_ends`](../RH/Digits/Corrections/Geometry/Propagate.lean#L174) (proof) · [`Ordinary.high_run`](../RH/Digits/Corrections/Terminal/LinkHigh.lean#L29) (proof) · [`readAt.output`](../RH/Coefficients/FiniteCuts/Tables/AtPrime.lean#L33) (proof) · [`Request.output`](../RH/Coefficients/FiniteCuts/Products/Apply.lean#L25) (proof)

### Weight of an additional group of observations

Control the ordinary size once and distribute the local changes in the intercepts among the listed primes.

The estimates keep all changed coordinates on the same coefficient table.

Paper · [p. 197](source/walk.tex#L1) · [(159)](source/walk.tex#L27) · [Lemma 67](source/walk.tex#L55) · [(160)](source/walk.tex#L59) · [(161)](source/walk.tex#L129) · [Fig. 29](source/walk.tex#L145) · [Theorem 68](source/walk.tex#L236) · [(162)](source/walk.tex#L251) · [(163)](source/walk.tex#L357) · [(164)](source/walk.tex#L394) · [(165)](source/walk.tex#L480)

Lean · [`Arch.box_weighted`](../RH/Tensor/Identities/FusionBox.lean#L95) (proof) · [`Arch.finite_table`](../RH/Tensor/Identities/FusionTable.lean#L16) (proof) · [`Column.at_level`](../RH/Prices/Places/Sampling/JDebit.lean#L93) (proof) · [`Paper.whole_balance`](../RH/Bounds/PrimePowers/Schedule/SectorBalance.lean#L32) (proof) · [`Gain.grid_perturb`](../RH/Bounds/PrimePowers/Gain/Perturb.lean#L115) (proof) · [`Costs.walk`](../RH/Bounds/PrimePowers/Schedule/SectorCaps.lean#L22) (proof) · [`FiniteDemand.schedule`](../RH/Bounds/PrimePowers/Schedule/SectorRun.lean#L118) (proof)

### The three ranges of powers

Use the assumed excess of prime mass to bound the added cost. Enlarge the available range of powers twice.

The powers depend on the location of the observation. The table has already been chosen.

Paper · [p. 203](source/k8sensors.tex#L1) · [(166)](source/k8sensors.tex#L5) · [(167)](source/k8sensors.tex#L23) · [Example 69](source/k8sensors.tex#L47) · [Lemma 70](source/k8sensors.tex#L51) · [(168)](source/k8sensors.tex#L91) · [(169)](source/k8sensors.tex#L121)

Lean · [`Resolution.covers_near`](../RH/Bounds/PrimePowers/Low/Reach.lean#L66) (proof) · [`FiniteDemand.by_signal`](../RH/Bounds/PrimePowers/Sector/SectorLow.lean#L23) (proof) · [`FiniteDemand.install_three_quarters`](../RH/Bounds/PrimePowers/Sector/SectorLow.lean#L87) (proof) · [`FiniteDemand.shift_shared`](../RH/Bounds/PrimePowers/Sector/SectorLow.lean#L102) (proof) · [`LowSensors.start_program`](../RH/Bounds/PrimePowers/Low/SectorStart.lean#L40) (proof) · [`Has.root_at`](../RH/Bounds/PrimePowers/Low/Frob.lean#L54) (proof) · [`High.split_primes`](../RH/Bounds/PrimePowers/High/Places.lean#L71) (proof) · [`High.priced_centers`](../RH/Bounds/PrimePowers/High/Install.lean#L64) (proof)

### Intervals with a sufficient total prime weight

Test rational intervals to choose the next shift. The prime number theorem guarantees eventual success.

The paper specifies the input for the prime number theorem and an elementary source. Lean uses its library theorem.

Paper · [(170)](source/k8sensors.tex#L230) · [(171)](source/k8sensors.tex#L246) · [(172)](source/k8sensors.tex#L260) · [(173)](source/k8sensors.tex#L303)

Lean · [`High.startup`](../RH/Bounds/PrimePowers/High/Seed.lean#L148) (proof) · [`Pool.resume`](../RH/Bounds/PrimePowers/High/Propagate.lean#L121) (proof) · [`Restart.inner`](../RH/Primes/Intervals/A40Inner.lean#L39) (proof) · [`Restart.balanced`](../RH/Primes/Intervals/A40Price.lean#L48) (proof) · [`Round.covers_period`](../RH/Bounds/PrimePowers/High/RoofPhases.lean#L37) (proof) · [`High.record_schedule`](../RH/Bounds/PrimePowers/High/ScheduleProof.lean#L160) (proof) · [`Primes.rational_band`](../RH/Analysis/Windows/RationalBound.lean#L13) (proof) · [`Restart.wait_of_length`](../RH/Primes/Intervals/RationalWindow.lean#L102) (proof) · [`Restart.shiftAt_spec`](../RH/Primes/Intervals/RationalWindow.lean#L129) (proof)

### Interpolation before reducing the integer

An exact output is an index of its own. Recover it by interpolation before reduction can identify distinct values.

Both estimates concern the same table. The comparison uses one set of numerical values for all shared columns.

Paper · [p. 210](source/k8extraction.tex#L1) · [(174)](source/k8extraction.tex#L5) · [(175)](source/k8extraction.tex#L18) · [(176)](source/k8extraction.tex#L36) · [Lemma 71](source/k8extraction.tex#L49) · [Lemma 72](source/k8extraction.tex#L79) · [(177)](source/k8extraction.tex#L81) · [(178)](source/k8extraction.tex#L152) · [(179)](source/k8extraction.tex#L168)

Lean · [`Family.reached`](../RH/Digits/Residues/Access/DemandReach.lean#L24) (proof) · [`SmallBox.sizes`](../RH/Bounds/PrimePowers/Readout/SmallBox.lean#L49) (proof) · [`Extraction.decodeGrid_eq`](../RH/Bounds/PrimePowers/Readout/Interpolate.lean#L39) (proof) · [`Ice.fair`](../RH/Bounds/Lower/DemandFair.lean#L32) (proof) · [`Witness.recover_one`](../RH/Bounds/Assembly/DirectCollect.lean#L73) (proof) · [`Paired.direct_rates`](../RH/Bounds/Assembly/DirectTransfer.lean#L54) (proof) · [`Paired.row_lower`](../RH/Bounds/Assembly/DirectLower.lean#L50) (proof) · [`Ordinary.readings_for`](../RH/IntegerTest/Assembly/ResolveSearch.lean#L27) (proof) · [`Ordinary.stable_for`](../RH/IntegerTest/Assembly/ResolveSearch.lean#L23) (supplement)

### Common precision for the finite list

Fix the precision threshold before requesting the upper estimate on the finite list from the lower estimate.

The upper bound holds for every requested sector. The lower bound can choose a sector after solving the joint constraints.

Paper · [p. 215](source/k8rows.tex#L18) · [Theorem 73](source/k8rows.tex#L29) · [(180)](source/k8rows.tex#L37) · [(181)](source/k8rows.tex#L42)

Lean · [`Peak.certify`](../RH/Bounds/Choices/PeakJoint.lean#L24) (proof) · [`Peak.fixed_persistent`](../RH/Bounds/Choices/RoofPersist.lean#L51) (supplement) · [`Scalar.coeff_price`](../RH/Coefficients/Payments/SectorCharge.lean#L60) (proof) · [`Scalar.reduced_coeff`](../RH/Coefficients/Payments/SectorCharge.lean#L70) (proof) · [`Operations.pair`](../RH/Coefficients/Payments/SectorTicket.lean#L32) (proof) · [`Comparison.compile`](../RH/Coefficients/Payments/SectorTicket.lean#L37) (proof) · [`FiniteSheet.low_input`](../RH/Bounds/Choices/FiniteOnePrecision.lean#L29) (proof) · [`FiniteSheet.high_input`](../RH/Bounds/Choices/FiniteOnePrecision.lean#L34) (proof)

### Finite separation and the search for the exponent

Solve the combined inequalities and compare the endpoints for one sector. A finite search provides an exponent for the integer test.

The paper gives a direct exhaustive search and a more detailed construction of certificates. The Lean program computes a starting exponent before searching over the allowed parameters.

Paper · [p. 216](source/search.tex#L2) · [Fig. 30](source/search.tex#L40) · [(182)](source/search.tex#L114)

Lean · [`ExactPrice.solve`](../RH/Certificates/Elimination/LogSolve.lean#L60) (proof) · [`ExactPrice.sound`](../RH/Certificates/Elimination/LogSolve.lean#L64) (proof) · [`ExactPrice.complete`](../RH/Certificates/Elimination/LogSolve.lean#L78) (proof) · [`Test.reject_iff`](../RH/Certificates/Elimination/CoverTest.lean#L63) (proof) · [`Temperatures.startAt`](../RH/Bounds/Choices/StartCeiling.lean#L47) (proof) · [`Peak.certify`](../RH/Bounds/Choices/PeakJoint.lean#L24) (proof) · [`Peak.Fixed`](../RH/Bounds/Choices/RoofSearch.lean#L25) (proof) · [`Peak.selected_pair`](../RH/Bounds/Choices/RoofSearch.lean#L86) (proof) · [`Peak.exists_pair`](../RH/Bounds/Choices/RoofSearch.lean#L76) (proof) · [`Peak.later`](../RH/Bounds/Choices/RoofPersist.lean#L43) (supplement) · [`Peak.selectPair`](../RH/Bounds/Choices/RoofSearch.lean#L83) (proof) · [`Peak.contradict`](../RH/Bounds/Choices/CounterMatch.lean#L22) (proof) · [`Ordinary.single_use`](../RH/IntegerTest/Assembly/ResolvePlan.lean#L31) (proof) · [`Ordinary.checked_from_tables`](../RH/IntegerTest/Rows/Checked.lean#L11) (proof) · [`Peak.inspect`](../RH/Bounds/Choices/PeakJoint.lean#L30) (supplement) · [`Request.later`](../RH/Supplement/Rows/RowProposal.lean#L56) (supplement) · [`Request.together`](../RH/Supplement/Rows/RowShare.lean#L42) (supplement) · [`Peak.separated`](../RH/Bounds/Choices/PeakPrice.lean#L36) (proof) · [`Peak.split_result`](../RH/Bounds/Choices/PeakReport.lean#L30) (supplement) · [`Listing.estimate_ok`](../RH/Supplement/Rows/UpperQuote.lean#L42) (supplement) · [`FiniteSheet.low_decision`](../RH/Bounds/Choices/FiniteOnePrecision.lean#L52) (proof) · [`FiniteSheet.high_decision`](../RH/Bounds/Choices/FiniteOnePrecision.lean#L80) (proof) · [`FiniteSheet.finite_iff`](../RH/Bounds/Choices/FiniteJoint.lean#L64) (proof)

<a id="section-10"></a>

## Section 10 · From the prime sum to zeros of the zeta function

### Prime weights and the generating function

Place weight (p−1) log(p)/p² at log(p). Integration over a moving interval gives a generating function for the weighted sums.

The figures illustrate the window and the transformed disk. The proof uses the generating identity at each prescribed translation.

Paper · [p. 220](source/mixture.tex#L2) · [Fig. 31](source/mixture.tex#L33) · [(183)](source/mixture.tex#L125) · [(184)](source/mixture.tex#L136) · [(185)](source/mixture.tex#L174) · [(188)](source/radius.tex#L13) · [(189)](source/radius.tex#L21) · [Fig. 33](source/disks.tex#L13)

Lean · [`Ordinary.weighted`](../RH/Analysis/Windows/DirectDirichlet.lean#L173) (proof) · [`Disk.primeSum`](../RH/Analysis/PrimeCounts/PrimeSum.lean#L9) (proof) · [`Disk.primeGenerator`](../RH/Analysis/PrimeCounts/PrimeGenerator.lean#L127) (proof)

### The choice of a common sample

Average a product of affine majorants over independent cell choices. This gives a bound at one dilation after mixing.

The argument sums over a fixed sample list before averaging over choices. The selected sample bounds the average and may fail for an individual translate.

Paper · [p. 220](source/mixture.tex#L19) · [Lemma 74](source/mixture.tex#L237) · [Theorem 75](source/mixture.tex#L286) · [(186)](source/mixture.tex#L297)

Lean · [`Fractional.direct`](../RH/Primes/Rounding/Affine.lean#L122) (proof) · [`Primes.fractional_bound_at`](../RH/Primes/Rounding/WindowBound.lean#L152) (proof)

### The sampled coefficient estimate

The period sum bounds the translated weights. Control both tails before applying the estimate at the selected sample.

The analytic proof uses a scale for each integer request. The stronger assertion about all sufficiently large exponents is unnecessary here.

Paper · [p. 224](source/moments.tex#L2) · [(187)](source/moments.tex#L35) · [Corollary 76](source/moments.tex#L99)

Lean · [`Disk.prime_bound_at`](../RH/Analysis/PrimeCounts/PrimeBound.lean#L141) (proof) · [`Disk.prime_bound_eventually`](../RH/Analysis/PrimeCounts/PrimeBound.lean#L217) (proof) · [`Disk.prime_select_sequence`](../RH/Analysis/Translations/RowSamples.lean#L71) (proof)

### The selected logarithmic phases

Choose the log intervals after fixing the degree. The selected point has positive leading phase and grows more slowly than the degree.

The control of every point in the prescribed intervals allows the arithmetic estimate to choose the sample.

Paper · [p. 225](source/radius.tex#L1) · [Lemma 77](source/radius.tex#L36) · [Fig. 32](source/radius.tex#L89)

Lean · [`Disk.prime_phase_samples`](../RH/Analysis/Translations/PhaseSamples.lean#L39) (proof) · [`Disk.prime_schedule`](../RH/Analysis/Translations/RowSamples.lean#L16) (proof)

### Translation and the radius of convergence

Translation multiplies the residue by an exponential factor. The nearest complex poles control the oscillating part of the coefficients.

The identity for the limit of the radii and the residue from the even powers are derived in the paper. Lean needs a bound only when a unique nearest conjugate pair lies inside the indicated disk.

Paper · [(190)](source/radius.tex#L150) · [(191)](source/radius.tex#L186) · [Proposition 78](source/radius.tex#L213) · [(192)](source/radius.tex#L215)

Lean · [`Disk.primeGenerator`](../RH/Analysis/PrimeCounts/PrimeGenerator.lean#L127) (proof) · [`PrimePoles.translated_bound`](../RH/Analysis/Poles/PrimePoleBound.lean#L26) (proof) · [`Disk.NearestBound`](../RH/Analysis/Poles/NearestInput.lean#L6) (proof)

### The nearest poles and the functional equation

The upper estimate at a positive phase bounds the distance to a nearest conjugate pair. The functional equation gives the opposite inequality on the real parts.

The paper separates tied pairs by translation. Lean selects a parameter avoiding ties in a finite list and uses the completed functional equation.

Paper · [Lemma 79](source/radius.tex#L277) · [(193)](source/radius.tex#L283) · [Theorem 80](source/radius.tex#L303) · [p. 230](source/radius.tex#L375)

Lean · [`Grid.AllNatural`](../RH/IntegerTest/IntegerCut.lean#L55) (proof) · [`Grid.arithmetic_checks`](../RH/Theorem.lean#L7) (proof) · [`Grid.integer_check_suffices`](../RH/Analysis/FromIntegerTest.lean#L9) (proof) · [`Grid.via_integer_test`](../RH/Theorem.lean#L11) (proof) · [`Disk.nearest_of_wave`](../RH/Analysis/Translations/SignalBound.lean#L44) (proof) · [`Disk.no_right_zero`](../RH/Analysis/Poles/NearestRH.lean#L8) (proof) · [`Disk.reflected`](../RH/Analysis/Poles/NearestRH.lean#L68) (proof) · [`Disk.rh_of_nearest`](../RH/Analysis/Poles/NearestRH.lean#L86) (proof)

<a id="section-11"></a>

## Section 11 · Recovering a conjugate pair from four coefficients

### Consequences and numerical examples

The paper computes the contribution of the even powers and illustrates how four coefficients locate a conjugate pair. The final disk test certifies a zero locally.

These arguments follow the theorem and are separate from the Lean proof. The accompanying arithmetic checks are described in the paper directory.

Paper · [p. 231](source/recovery.tex#L3) · [p. 231](source/recovery.tex#L13) · [(194)](source/recovery.tex#L27) · [Fig. 34](source/recovery.tex#L65) · [(195)](source/recovery.tex#L131) · [Proposition 81](source/recovery.tex#L145) · [(196)](source/recovery.tex#L230) · [(197)](source/recovery.tex#L259)

<a id="section-a"></a>

## Appendix A · Constructivity and the scope of the elementary argument

### Scope of the arithmetic construction

The program takes the two integer inputs, fixes an exponent and finds a successful sample for each interval choice. Finite certificates explain why the search terminates.

The tensor height calculation uses the image of the rationals, of degree one. The polynomial factorization is checked over `ZMod p` for prime $p$. These checks identify the coefficient fields in the cited steps. The classification of the proof as elementary concerns the written arithmetic argument.

Paper · [p. 238](source/scope.tex#L3)

Lean · [`Grid.Good`](../RH/Primes/Grid/GrowthDeck.lean#L23) (proof) · [`Ordinary.start`](../RH/Primes/Grid/RationalStart.lean#L23) (proof) · [`Grid.scale_ready`](../RH/Bounds/Levels/GrowthScale.lean#L11) (proof) · [`Ordinary.checked_from_tables`](../RH/IntegerTest/Rows/Checked.lean#L11) (proof) · [`Grid.from_rows`](../RH/IntegerTest/Arithmetic.lean#L18) (proof) · [`Grid.naturalTest`](../RH/IntegerTest/IntegerCut.lean#L36) (proof) · [`Grid.integerCut`](../RH/IntegerTest/IntegerCut.lean#L9) (proof) · [`Grid.integerCut_iff`](../RH/IntegerTest/IntegerCut.lean#L29) (proof) · [`Grid.exact_test`](../RH/IntegerTest/IntegerCut.lean#L44) (proof) · [`Grid.arithmetic_checks`](../RH/Theorem.lean#L7) (proof) · [`Grid.integer_check_suffices`](../RH/Analysis/FromIntegerTest.lean#L9) (proof) · [`ExactPrice.solve`](../RH/Certificates/Elimination/LogSolve.lean#L60) (proof) · [`ExactPrice.sound`](../RH/Certificates/Elimination/LogSolve.lean#L64) (proof) · [`ExactPrice.complete`](../RH/Certificates/Elimination/LogSolve.lean#L78) (proof) · [`Test.reject_iff`](../RH/Certificates/Elimination/CoverTest.lean#L63) (proof) · [`Length.all_sizes`](../RH/Geometry/Reflection/Length/MirrorCases.lean#L64) (proof) · [`Length.terminates`](../RH/Geometry/Reflection/Length/MirrorProgram.lean#L25) (proof) · [`Length.block_ok`](../RH/Geometry/Reflection/Length/MirrorProgram.lean#L53) (proof) · [`Temperatures.startAt`](../RH/Bounds/Choices/StartCeiling.lean#L47) (proof) · [`Peak.certify`](../RH/Bounds/Choices/PeakJoint.lean#L24) (proof) · [`Peak.Fixed`](../RH/Bounds/Choices/RoofSearch.lean#L25) (proof) · [`Peak.selected_pair`](../RH/Bounds/Choices/RoofSearch.lean#L86) (proof) · [`Peak.exists_pair`](../RH/Bounds/Choices/RoofSearch.lean#L76) (proof) · [`Peak.later`](../RH/Bounds/Choices/RoofPersist.lean#L43) (supplement) · [`Peak.selectPair`](../RH/Bounds/Choices/RoofSearch.lean#L83) (proof) · [`Peak.contradict`](../RH/Bounds/Choices/CounterMatch.lean#L22) (proof) · [`Ordinary.single_use`](../RH/IntegerTest/Assembly/ResolvePlan.lean#L31) (proof) · [`TensorHeight.rowDigits`](../RH/Prices/Height/RowDigits.lean#L124) (proof) · [`ExtendedRiemannHypothesis.identify`](../RH/Bounds/PrimePowers/Sector/SectorActual.lean#L17) (proof) · [`PrimeBase.rank`](../RH/Prices/Places/Extension/PrimeBase.lean#L24) (proof) · [`CyclotomicDigits.primeFieldFactors`](../RH/Tensor/Blocks/FusionFrobenius.lean#L17) (proof)

<a id="section-b"></a>

## Appendix B · Formal verification in Lean

### The statement checked in Lean

The theorem about the integer comparisons supplies the only hypothesis of the implication to the Riemann hypothesis.

The comparison checks the target against Mathlib. The formal deduction of the statement in the open strip is in tools/comparison/PrintedStatement.lean.

Paper · [p. 239](source/verification.tex#L1)

Lean · [`Grid.arithmetic_checks`](../RH/Theorem.lean#L7) (proof) · [`Grid.integer_check_suffices`](../RH/Analysis/FromIntegerTest.lean#L9) (proof) · [`Grid.via_integer_test`](../RH/Theorem.lean#L11) (proof)
