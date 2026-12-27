/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.Mixture
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Poisson approximation of a mixture of two binomial laws

Four coins are tossed, and with probability `1/2` each all four have success probability `1/10`,
or all four have success probability `1/5`. The four indicators are dependent, and the number of
successes has mean `3/5`. The success probability has mean `3/20` and variance `1/400`, so the
bound `2 (1 - e^(-n m)) (m + (n - 1) Var(t) / m)` for mixed binomial laws is
`(2/5) (1 - e^(-3/5))`, which is less than `0.181`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace TauCeti.Examples

/-- The even mixture of `Bin(4, 1/10)` and `Bin(4, 1/5)` is within `(2/5) (1 - e^(-3/5))` of the
Poisson law with mean `3/5`. -/
theorem tvDist_mixture_binomial_le {a b h : I} (ha : (a : ℝ) = 1 / 10) (hb : (b : ℝ) = 1 / 5)
    (hh : (h : ℝ) = 1 / 2) :
    tvDist ((bernoulliMeasure a b h).bind fun t ↦ binomial 4 t) (poissonMeasure (3 / 5)) ≤
      2 / 5 * (1 - Real.exp (-(3 / 5))) := by
  have hmean : ∫ t : I, (t : ℝ) ∂bernoulliMeasure a b h = 3 / 20 := by
    rw [integral_bernoulliMeasure, ha, hb, hh]
    norm_num
  have hvar : Var[fun t : I ↦ (t : ℝ); bernoulliMeasure a b h] = 1 / 400 := by
    rw [variance_eq_integral measurable_subtypeVal.aemeasurable, hmean, integral_bernoulliMeasure,
      ha, hb, hh]
    norm_num
  have key := Probability.tvDist_bind_binomial_le (Q := bernoulliMeasure a b h) 4 aemeasurable_id
    (m := 3 / 20) (by simp [hmean])
  simp only [id_eq, hvar] at key
  have hrate : ((4 : ℕ) : ℝ≥0) * (3 / 20) = 3 / 5 := by
    ext
    push_cast
    norm_num
  rw [hrate] at key
  refine key.trans (le_of_eq ?_)
  push_cast
  norm_num
  ring

/-- The bound `(2/5) (1 - e^(-3/5))` is less than `0.181`. -/
example : 2 / 5 * (1 - Real.exp (-(3 / 5))) < 0.181 := by
  -- `(e^(-3/5))^5 = e^(-3) = 1 / e^3`, and `e < 2.7182818286`
  have h5 : Real.exp (-(3 / 5)) ^ 5 = (Real.exp 1 ^ 3)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    norm_num
  have he : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hlt : (0.5476 : ℝ) < Real.exp (-(3 / 5)) := by
    refine lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le ?_
    rw [h5]
    refine lt_trans (by norm_num) (inv_strictAnti₀ (by positivity) he)
  linarith

end TauCeti.Examples
