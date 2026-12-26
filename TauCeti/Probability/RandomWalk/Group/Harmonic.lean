/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Harmonic functions of random walks

The random walk with step law `μ` moves from `x` to `x * g` with `g ∼ μ`
(`MeasureTheory.Measure.multiplicativeWalk`). A function `u` is harmonic for its step kernel
(`ProbabilityTheory.Kernel.IsHarmonic`) exactly when `u x` is the mean of `u (x * g)` over `g ∼ μ`,
for every `x`. This is the form in which harmonic functions on a group are usually written, and in
which harmonicity is checked for functions built from the group law, such as
`x ↦ φ (a * x) - φ x`.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {M : Type*} [MeasurableSpace M] [Mul M] [MeasurableMul₂ M]

/-- A measurable function `u` is harmonic for the random walk with step law `μ` exactly when `u x`
is the mean of `u (x * g)` over `g ∼ μ`, for every `x`. -/
@[to_additive isHarmonic_additiveWalk_iff
  /-- A measurable function `u` is harmonic for the random walk with step law `μ` exactly when
  `u x` is the mean of `u (x + g)` over `g ∼ μ`, for every `x`. -/]
theorem isHarmonic_multiplicativeWalk_iff (μ : Measure M) [SFinite μ] {u : M → ℝ}
    (hu : Measurable u) :
    (multiplicativeWalk μ).IsHarmonic u ↔ ∀ x, u x = ∫ g, u (x * g) ∂μ := by
  simp only [Kernel.isHarmonic_iff, integral_multiplicativeWalk μ _ hu.aestronglyMeasurable]

end MeasureTheory.Measure
