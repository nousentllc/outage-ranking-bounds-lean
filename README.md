# Support extension and integer ranking bounds

Integer report constraints yield conditional score bounds on enlarged supports and lower bounds on the mass needed to change a score.

This formalization accompanies Justin Candler’s [When do outage records identify the better transmission upgrade?](https://hexagonmath.org/abs/2612.13252v1), [v1.1 on Zenodo](https://doi.org/10.5281/zenodo.25832356). See Appendix B.1, integer support and pricing arguments. It adapts Lean/02-ranking, Support22, Extension23 and Radius24 with OpenAI Codex assistance. The historical supplement credits GPT-6.3 Astra. The new comparison uses the same source lineage for statements and proofs.

The results use integer weights and finite lists. Each price or feasibility assumption appears in the theorem type. These results do not estimate a physical outage distribution or certify the empirical minimum shift.

The challenge states the targets with intentional proof holes. The solution supplies all proofs. See `formalization.yaml` for alignment, `audit.log` for exact types and axioms and `mutation.diff` for the deliberately changed statement that the comparator rejected. The comparison tests statement agreement. It cannot establish the accuracy of the mathematical translation by itself.

Use Lean 4.36.0 and the provided Lake manifest. Run `lake build Challenge Solution` and `lake comparator --paranoid` on a supported sandbox host.

The kernel criterion quantifies over all positive integer scalings of a strictly positive baseline. A price is a weighted sum of the listed rows. Extending its guarantee requires matched reports and a strict margin after allowing for the added cells. The bound on moved mass uses a given price, and conversion to half the absolute difference requires balanced mass. Lists count repeated entries repeatedly. Empty lists and zero multipliers remain possible wherever the hypotheses allow them. These are conditional inequalities. They establish neither attainability nor a particular cost in MW or MWh. The three published modules are combined into one solution.

## Statement guide

- `Support22.affine` — Taking a dot product commutes with scaling the baseline and adding a direction.
- `Support22.cover` — On a finite list, scaling a strictly positive baseline enough covers any signed perturbation.
- `Support22.kernelCriterion` — For a positive integer baseline, constancy under all positive integer scalings is equivalent to annihilating directions invisible to every row.
- `Support22.nested` — An upper bound survives restriction to a smaller feasible set.
- `Support22.dominate` — Pointwise dominance implies dominance after weighting by a nonnegative vector.
- `Support22.negative` — A matched strictly negative price that dominates the score ensures a negative score.
- `Support22.leftAffine` — A weighted sum is linear in the score argument.
- `Support22.matchedPrice` — Matching listed rows preserves their weighted price.
- `Support22.dualSign` — A price assembled from matched rows gives a negative ranking under pointwise dominance and strict baseline negativity.
- `Extension23.zeroExtension` — Zero baseline mass on the added list preserves the baseline dot product.
- `Extension23.extendWithSlack` — An enlarged list preserves the negative ranking when the old price absorbs the uniform slack times total mass and the rows and mass match.
- `Extension23.exchange` — Swapping the first arguments preserves a separable sum when the two second arguments are fixed as specified.
- `Extension23.leastSlack` — A tight upper slack characterizes feasible nonnegative allowances.
- `Extension23.massPenalty` — A cap on added mass limits the excess score by slack times that cap.
- `Extension23.necessaryMass` — Reaching zero requires slack times fresh mass to cover the stated cost.
- `Radius24.balance` — The difference between the two directed moved masses equals the total mass difference.
- `Radius24.halfL1` — With balanced total mass, twice the moved mass equals the sum of absolute changes.
- `Radius24.hinge` — A pointwise hinge inequality bounds the loss using a lower price limit.
- `Radius24.priceBound` — Summing the hinge inequality gives a price bound on moved mass.
- `Radius24.strictMix` — Mixing one strict improvement with a weak improvement preserves strictness at the specified scaling.
- `Radius24.radius` — The reported upper price bound and pointwise lower limit imply a lower bound on scaled moved mass.
- `Radius24.mixCost` — The moved mass of the stated integer mixture is at most the scaled sum of its component moves.

Justin Candler directed the research. OpenAI Codex adapted the Lean supplement for comparison. Independent human assessment of the translation remains open. The allowed axioms are propext, Classical.choice and Quot.sound. This repository is distributed under [CC BY 4.0](LICENSE).
