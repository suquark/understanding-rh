# A. Constructivity and the scope of the elementary argument

[Index and key](../CORRESPONDENCE.md) · [Article](../ordinary-rh.pdf#page=163)

| Source | Mathematical step | Lean scope and source |
|---|---|---|
| [Appendix A](../source/scope.tex#L6) · [p. 163](../ordinary-rh.pdf#page=163) | For fixed J and t the common length and the prime table are chosen before the shifts. Computing the scale and the rational dilations does not require either auxiliary construction. | **Different argument**<br>Lean proves termination of the integer scan for the least passing H ≥ 20Jt by a Tauberian estimate using zeta nonvanishing on Re s = 1 away from the pole. The paper uses Selberg’s elementary prime number theorem. [`OnePeriod.block`](../../RH/Digits/Parameters/OnePeriod.lean#L25-L26) · [`OnePeriod.block_ok`](../../RH/Digits/Parameters/OnePeriod.lean#L99-L133) · [`Wide.spacing_spec`](../../RH/Primes/Search/WideStop.lean#L79-L85) · [`Wide.stops`](../../RH/Primes/Search/WideStop.lean#L62-L71) · [`Wide.eventually_cell`](../../RH/Primes/Search/WideStop.lean#L14-L58) · [`Primes.analytic_dLog`](../../RH/Analysis/Windows/RationalSmooth.lean#L8-L17) · [`ChebAux.interval`](../../RH/Analysis/Windows/ChebotarevProof.lean#L215-L252) |
