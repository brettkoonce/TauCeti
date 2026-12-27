/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Exchangeability.Basic
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.DeFinetti.Theorem
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Exchangeability.ConditionallyIID.CoinFlips
import TauCeti.Probability.Exchangeability.MixedIID.Implications
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Poisson approximation of mixtures of independent indicators

Draw a random parameter `θ` with law `Q` and then, given `θ`, independent indicators with success
probabilities `p i θ`. If the probabilities vary together, `Monovary (p i) (p j)` for all `i` and
`j`, then conditioning on one success favours the parameters at which every indicator is more
likely, so the indicators are positively related and the theorem on increasing couplings applies.
With `mᵢ = E[pᵢ]` and `λ = ∑ mᵢ` the mean number of successes, the law of the number of successes
is within

`2 (1 - e^(-λ)) / λ · (∑ᵢ mᵢ² + ∑_{i ≠ j} Cov(pᵢ, pⱼ))`

of the Poisson law with mean `λ`. For a constant parameter the covariances vanish and this is the
bound of Barbour and Hall. The covariances measure how much the randomness of the parameter
disperses the number of successes.

For `n` indicators with a common random probability `t` of mean `m`, the number of successes has
the mixed binomial law, and the bound is `2 (1 - e^(-n m)) (m + (n - 1) Var(t) / m)`. By de
Finetti's theorem every infinite exchangeable sequence of events is of this form, with `m = P(A₀)`
and `Var(t) = P(A₀ ∩ A₁) - P(A₀)²`, so the bound for its first `n` events needs only the
probabilities of one event and of two.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`.

## Main statements

* `TauCeti.Probability.tvDist_bind_poissonBinomialMeasure_le`: mixtures of independent indicators
  whose success probabilities vary together.
* `TauCeti.Probability.tvDist_bind_binomial_le`: mixed binomial laws.
* `TauCeti.Probability.Exchangeable.tvDist_map_card_filter_range_le`: the first `n` events of an
  exchangeable sequence.

## Implementation notes

Let `ξ` be the joint law of the indicators and `U` an increasing event. Given `θ`, the event
`xᵢ = true` has probability `pᵢ(θ)` and is positively correlated with `U`, and the probability of
`U` varies together with `pᵢ`. Chebyshev's integral inequality then gives
`ξ(U) ξ{xᵢ = true} ≤ ξ({xᵢ = true} ∩ U)`: the law `ξ` is stochastically below `ξ[· | xᵢ = true]`.
The ordered coupling is `TauCeti.stochasticLE_iff_exists_isCoupling`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.14 (arXiv:1109.1880v1), for the theorem on increasing couplings.
* A. D. Barbour, L. Holst, S. Janson, *Poisson approximation*, Oxford University Press, 1992, for
  positively related indicators.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace TauCeti.Probability

section Mixture

variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ] {Q : Measure Θ} {p : ι → Θ → I}

/-- Under independent indicators with probabilities `q i`, those of a finite set `s` are all `true`
with probability `∏ i ∈ s, q i`. -/
private theorem measureReal_pi_forall_mem (q : ι → I) (s : Finset ι) :
    (Measure.pi fun i ↦ bernoulliMeasure true false (q i)).real {x | ∀ i ∈ s, x i = true} =
      ∏ i ∈ s, (q i : ℝ) := by
  have hs : {x : ι → Bool | ∀ i ∈ s, x i = true} = (s : Set ι).pi fun _ ↦ {true} := by
    ext x
    simp
  rw [hs, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, bernoulliMeasure_real_apply_singleton_left _ (by simp)]

/-- Independent indicators increase stochastically with their probabilities. -/
private theorem stochasticLE_pi_bernoulliMeasure {q r : ι → I} (h : q ≤ r) :
    StochasticLE (Measure.pi fun i ↦ bernoulliMeasure true false (q i))
      (Measure.pi fun i ↦ bernoulliMeasure true false (r i)) := by
  refine .pi fun i ↦ (stochasticLE_bool_iff _ _).2 ?_
  rw [bernoulliMeasure_apply_singleton_left _ (by simp),
    bernoulliMeasure_apply_singleton_left _ (by simp)]
  exact_mod_cast unitInterval.toNNReal_le_toNNReal.2 (h i)

/-- For independent indicators, the event `x i = true` is positively correlated with every
increasing event. -/
private theorem mul_measureReal_pi_le_inter (q : ι → I) (i : ι) {U : Set (ι → Bool)}
    (hU : IsUpperSet U) :
    (Measure.pi fun i ↦ bernoulliMeasure true false (q i)).real U * q i ≤
      (Measure.pi fun i ↦ bernoulliMeasure true false (q i)).real ({x | x i = true} ∩ U) := by
  classical
  set π := Measure.pi fun i ↦ bernoulliMeasure true false (q i) with hπ
  have hm {s : Set (ι → Bool)} : MeasurableSet s := (Set.toFinite s).measurableSet
  have hi : π.real {x | x i = true} = q i := measureReal_pi_bernoulliMeasure_eval_eq_true q i
  rcases eq_or_ne (π {x | x i = true}) 0 with h0 | h0
  · rw [← hi, measureReal_def π {x | x i = true}, h0]
    simp
  -- Conditioning on `x i = true` conditions the `i`-th factor on `{true}` and no other factor.
  let S : ι → Set Bool := fun j ↦ if j = i then {true} else Set.univ
  have hS : {x : ι → Bool | x i = true} = Set.univ.pi S := by
    ext x
    refine ⟨fun hx j _ ↦ ?_, fun hx ↦ by simpa [S] using hx i trivial⟩
    by_cases hj : j = i
    · simpa [S, hj] using hx
    · simp only [S, ite_eq_right hj, Set.mem_univ]
  have hle : StochasticLE π (π[|{x | x i = true}]) := by
    have h0' (j : ι) : bernoulliMeasure true false (q j) (S j) ≠ 0 := by
      rw [hS, hπ, Measure.pi_pi] at h0
      exact Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j)
    have (j : ι) : IsProbabilityMeasure (bernoulliMeasure true false (q j))[|S j] :=
      cond_isProbabilityMeasure (h0' j)
    rw [hS, hπ, cond_pi_univ_pi _ fun _ ↦ (Set.toFinite _).measurableSet]
    refine .pi fun j ↦ (stochasticLE_bool_iff _ _).2 ?_
    by_cases hj : j = i
    · have h1 : (bernoulliMeasure true false (q j))[|S j] {true} = 1 := by
        have := cond_apply_self (h0' j) (measure_ne_top _ _)
        simpa [S, hj] using this
      exact h1 ▸ prob_le_one
    · simp only [S, ite_eq_right hj, cond_univ, le_refl]
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (hle.measure_le hm hU)
  rw [cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, hi] at h
  have hpos : (0 : ℝ) < q i := hi ▸ ENNReal.toReal_pos h0 (measure_ne_top _ _)
  rwa [inv_mul_eq_div, le_div_iff₀ hpos] at h

/-- The random product law with success probabilities `p i θ` depends measurably on `θ`. -/
private theorem aemeasurable_pi_bernoulliMeasure (hp : ∀ i, AEMeasurable (p i) Q) :
    AEMeasurable (fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)) Q := by
  simpa only [ProbabilityMeasure.toMeasure_pi, coinKernel_toMeasure] using
    MeasureTheory.aemeasurable_probabilityMeasure_pi_toMeasure (fun i θ ↦ coinKernel (p i θ))
      fun i ↦ measurable_coinKernel.comp_aemeasurable (hp i)

/-- A random element of `[0, 1]` is square integrable. -/
private theorem memLp_unitInterval [IsFiniteMeasure Q] {f : Θ → I} (hf : AEMeasurable f Q) :
    MemLp (fun θ ↦ (f θ : ℝ)) 2 Q :=
  .of_bound (measurable_subtypeVal.comp_aemeasurable hf).aestronglyMeasurable 1
    (.of_forall fun θ ↦ by simpa [abs_of_nonneg (f θ).property.1] using (f θ).property.2)

/-- The mass of an event under a mixture of independent indicators. -/
private theorem measureReal_bind_pi (hp : ∀ i, AEMeasurable (p i) Q)
    (s : Set (ι → Bool)) :
    (Q.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real s =
      ∫ θ, (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real s ∂Q :=
  Measure.bind_apply_real (aemeasurable_pi_bernoulliMeasure hp) (Set.toFinite s).measurableSet
    (.of_forall fun _ ↦ measure_ne_top _ _)

/-- For a mixture of independent indicators whose success probabilities vary together, the event
`x i = true` is positively correlated with every increasing event. -/
private theorem integral_mul_integral_pi_le_inter [IsProbabilityMeasure Q]
    (hp : ∀ i, AEMeasurable (p i) Q) (hmono : ∀ i j, Monovary (p i) (p j)) (i : ι)
    {U : Set (ι → Bool)} (hU : IsUpperSet U) :
    (∫ θ, (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real U ∂Q) *
        ∫ θ, (p i θ : ℝ) ∂Q ≤
      ∫ θ, (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real
        ({x | x i = true} ∩ U) ∂Q := by
  have hm {s : Set (ι → Bool)} : MeasurableSet s := (Set.toFinite s).measurableSet
  have hint (s : Set (ι → Bool)) : Integrable
      (fun θ ↦ (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real s) Q :=
    .of_bound ((Measure.measurable_coe hm).ennreal_toReal.comp_aemeasurable
      (aemeasurable_pi_bernoulliMeasure hp)).aestronglyMeasurable 1
      (.of_forall fun θ ↦ by simp [abs_of_nonneg, measureReal_nonneg, measureReal_le_one])
  -- The probability of `U` given `θ` varies together with the `i`-th success probability.
  have hvary : Monovary
      (fun θ ↦ (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real U)
      fun θ ↦ (p i θ : ℝ) := fun θ θ' h ↦
    ENNReal.toReal_mono (measure_ne_top _ _) ((stochasticLE_pi_bernoulliMeasure fun j ↦
      hmono j i (Subtype.coe_lt_coe.1 h)).measure_le hm hU)
  have hpi : Integrable (fun θ ↦ (p i θ : ℝ)) Q := (memLp_unitInterval (hp i)).integrable one_le_two
  have hprod : Integrable (fun θ ↦ (Measure.pi fun i ↦
      bernoulliMeasure true false (p i θ)).real U * p i θ) Q :=
    (hint U).mul_bdd (c := 1) hpi.aestronglyMeasurable
      (.of_forall fun θ ↦ by simpa [abs_of_nonneg (p i θ).property.1] using (p i θ).property.2)
  -- Chebyshev's integral inequality: some `c` separates the values of `F` where `p i` is below its
  -- mean from those where it is above, so `(F - c) * (p i - mean)` is nonnegative.
  set F := fun θ ↦ (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real U
  set a := ∫ θ, (p i θ : ℝ) ∂Q
  obtain ⟨c, hc⟩ : ∃ c, ∀ θ, 0 ≤ (F θ - c) * (p i θ - a) := by
    have hbdd : BddAbove (F '' {θ | (p i θ : ℝ) < a}) :=
      ⟨1, Set.forall_mem_image.2 fun _ _ ↦ measureReal_le_one⟩
    refine ⟨sSup (F '' {θ | (p i θ : ℝ) < a}), fun θ ↦ ?_⟩
    rcases lt_trichotomy (p i θ : ℝ) a with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (le_csSup hbdd (Set.mem_image_of_mem F h))) (sub_nonpos.2 h.le)
    · simp [h]
    · exact mul_nonneg (sub_nonneg.2 (Real.sSup_le (Set.forall_mem_image.2 fun _ h' ↦
        hvary (lt_trans h' h)) measureReal_nonneg)) (sub_nonneg.2 h.le)
  have hdev : Integrable (fun θ ↦ c * ((p i θ : ℝ) - a)) Q :=
    (hpi.sub (integrable_const a)).const_mul c
  calc (∫ θ, F θ ∂Q) * a = ∫ θ, (F θ * a + c * (p i θ - a)) ∂Q := by
        rw [integral_add ((hint U).mul_const a) hdev, integral_mul_const, integral_const_mul,
          integral_sub hpi (integrable_const a)]
        simp [a, F]
    _ ≤ ∫ θ, F θ * p i θ ∂Q := integral_mono (((hint U).mul_const a).add hdev) hprod fun θ ↦ by
        change F θ * a + c * (p i θ - a) ≤ F θ * p i θ
        linarith [hc θ]
    _ ≤ _ := integral_mono hprod (hint _) fun θ ↦ mul_measureReal_pi_le_inter _ i hU

/-- The increasing coupling of a mixture of independent indicators: if the success probabilities
vary together, some coupling of the joint law with its law given one success makes, almost surely,
no indicator decrease. -/
private theorem exists_isCoupling_bind_pi [IsProbabilityMeasure Q] (hp : ∀ i, AEMeasurable (p i) Q)
    (hmono : ∀ i j, Monovary (p i) (p j)) (i : ι) {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ]
    (hξ : ξ = Q.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p i θ))
    (h0 : ξ {x | x i = true} ≠ 0) :
    ∃ γ : Measure ((ι → Bool) × (ι → Bool)), IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧
      ∀ᵐ z ∂γ, z.1 ≤ z.2 := by
  have := cond_isProbabilityMeasure h0
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  have hm {s : Set (ι → Bool)} : MeasurableSet s := (Set.toFinite s).measurableSet
  refine (stochasticLE_iff_exists_isCoupling _ _).1 ((stochasticLE_def _ _).2 fun U _ hU ↦ ?_)
  rw [cond_apply hm, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0)
    (.inl (measure_ne_top _ _)), ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def, hξ,
    measureReal_bind_pi hp, measureReal_bind_pi hp, measureReal_bind_pi hp]
  simp only [measureReal_pi_bernoulliMeasure_eval_eq_true]
  exact integral_mul_integral_pi_le_inter hp hmono i hU

/-- Counting the successes of a mixture of independent indicators gives the mixture of the
Poisson-binomial laws. -/
private theorem map_occurrences_bind_pi (hp : ∀ i, AEMeasurable (p i) Q) :
    (Q.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).map occurrences =
      Q.bind fun θ ↦ poissonBinomialMeasure fun i ↦ p i θ := by
  rw [Measure.map_bind (aemeasurable_pi_bernoulliMeasure hp) (measurable_of_finite _).aemeasurable,
    funext (occurrences_def (ι := ι))]
  exact congrArg _ (funext fun θ ↦
    (hasLaw_card_filter_pi_bernoulliMeasure_poissonBinomialMeasure (by simp)
      (measurableSet_singleton _) fun i ↦ p i θ).map_eq)

/-- The quantity `Var W - λ + 2 ∑ pᵢ²` of the increasing-coupling bound, for a mixture of
independent indicators. -/
private theorem variance_occurrences_sub_intensity_add [IsProbabilityMeasure Q]
    (hp : ∀ i, AEMeasurable (p i) Q) {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    (hξ : ξ = Q.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)) :
    variance (fun x ↦ (occurrences x : ℝ)) ξ - intensity ξ +
        2 * ∑ i, ξ.real {x | x i = true} ^ 2 =
      ∑ i, (∫ θ, (p i θ : ℝ) ∂Q) ^ 2 +
        ∑ q ∈ Finset.univ.offDiag, cov[fun θ ↦ (p q.1 θ : ℝ), fun θ ↦ (p q.2 θ : ℝ); Q] := by
  classical
  have hone (i : ι) : ξ.real {x | x i = true} = ∫ θ, (p i θ : ℝ) ∂Q := by
    simp only [hξ, measureReal_bind_pi hp, measureReal_pi_bernoulliMeasure_eval_eq_true]
  have htwo : ∀ q ∈ (Finset.univ : Finset ι).offDiag,
      cov[fun θ ↦ (p q.1 θ : ℝ), fun θ ↦ (p q.2 θ : ℝ); Q] =
        ξ.real {x | x q.1 = true ∧ x q.2 = true} -
          (∫ θ, (p q.1 θ : ℝ) ∂Q) * ∫ θ, (p q.2 θ : ℝ) ∂Q := fun q hq ↦ by
    have hpair (θ : Θ) : (Measure.pi fun i ↦ bernoulliMeasure true false (p i θ)).real
        {x | x q.1 = true ∧ x q.2 = true} = p q.1 θ * p q.2 θ := by
      simpa [Finset.prod_pair (Finset.mem_offDiag.1 hq).2.2] using
        measureReal_pi_forall_mem (fun i ↦ p i θ) {q.1, q.2}
    rw [covariance_eq_sub (memLp_unitInterval (hp _)) (memLp_unitInterval (hp _)), hξ,
      measureReal_bind_pi hp]
    simp only [hpair, Pi.mul_apply]
  have hsq : (intensity ξ : ℝ) ^ 2 = ∑ i, (∫ θ, (p i θ : ℝ) ∂Q) ^ 2 +
      ∑ q ∈ (Finset.univ : Finset ι).offDiag,
        (∫ θ, (p q.1 θ : ℝ) ∂Q) * ∫ θ, (p q.2 θ : ℝ) ∂Q := by
    simp only [coe_intensity, hone, sq, Finset.sum_mul_sum]
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
  have h := intensity_sub_variance_occurrences ξ
  rw [Finset.sum_congr rfl htwo, Finset.sum_sub_distrib]
  simp only [hone]
  linarith

/-- **Poisson approximation of mixtures of independent indicators.** Draw a parameter `θ` with law
`Q` and then independent indicators with success probabilities `p i θ`, and suppose that these
probabilities vary together, for instance that each `p i` is a monotone function of a real
parameter. With `mᵢ = E[pᵢ]` and `r = ∑ mᵢ`, the law of the number of successes, a mixture of
Poisson-binomial laws, is within `2 (1 - e^(-r)) / r · (∑ᵢ mᵢ² + ∑_{i ≠ j} Cov(pᵢ, pⱼ))` of the
Poisson law with mean `r`. -/
theorem tvDist_bind_poissonBinomialMeasure_le [IsProbabilityMeasure Q]
    (hp : ∀ i, AEMeasurable (p i) Q) (hmono : ∀ i j, Monovary (p i) (p j)) {r : ℝ≥0}
    (hr : (r : ℝ) = ∑ i, ∫ θ, (p i θ : ℝ) ∂Q) :
    tvDist (Q.bind fun θ ↦ poissonBinomialMeasure fun i ↦ p i θ) (poissonMeasure r) ≤
      2 * ((1 - Real.exp (-(r : ℝ))) / r) *
        (∑ i, (∫ θ, (p i θ : ℝ) ∂Q) ^ 2 +
          ∑ q ∈ Finset.univ.offDiag, cov[fun θ ↦ (p q.1 θ : ℝ), fun θ ↦ (p q.2 θ : ℝ); Q]) := by
  set ξ := Q.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p i θ) with hξ
  have : IsProbabilityMeasure ξ := isProbabilityMeasure_bind (aemeasurable_pi_bernoulliMeasure hp)
    (.of_forall fun _ ↦ inferInstance)
  have hint : intensity ξ = r := by
    ext
    simp only [coe_intensity, hr, hξ, measureReal_bind_pi hp,
      measureReal_pi_bernoulliMeasure_eval_eq_true]
  have h := tvDist_le_of_increasingCoupling ξ fun i h0 ↦
    (exists_isCoupling_bind_pi hp hmono i hξ h0).imp fun γ hγ ↦
      ⟨hγ.1, hγ.2.mono fun z hz j _ ↦ hz j⟩
  rwa [variance_occurrences_sub_intensity_add hp hξ, hint, hξ, map_occurrences_bind_pi hp] at h

/-- **Poisson approximation of mixed binomial laws.** Let `t` be a random success probability with
mean `m`. The mixture of the binomial laws `Bin(n, t)` is within
`2 (1 - e^(-n m)) (m + (n - 1) Var(t) / m)` of the Poisson law with mean `n m`. At `m = 0` both
sides are `0`. -/
theorem tvDist_bind_binomial_le [IsProbabilityMeasure Q] (n : ℕ) {t : Θ → I}
    (ht : AEMeasurable t Q) {m : ℝ≥0} (hm : (m : ℝ) = ∫ θ, (t θ : ℝ) ∂Q) :
    tvDist (Q.bind fun θ ↦ binomial n (t θ)) (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m : ℝ))) * (m + (n - 1) * Var[fun θ ↦ (t θ : ℝ); Q] / m) := by
  have h := tvDist_bind_poissonBinomialMeasure_le (ι := Fin n) (p := fun _ ↦ t) (fun _ ↦ ht)
    (fun _ _ ↦ monovary_self t) (r := n * m) (by simp [hm])
  simp only [poissonBinomialMeasure_const, Fintype.card_fin,
    covariance_self (memLp_unitInterval ht).aemeasurable, ← hm] at h
  refine h.trans (le_of_eq ?_)
  have hcard : (((Finset.univ : Finset (Fin n)).offDiag.card : ℕ) : ℝ) = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self n),
      Nat.cast_mul]
    ring
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin,
    NNReal.coe_mul, NNReal.coe_natCast]
  -- With `n = 0` or `m = 0` both sides vanish, since then `1 - exp (-(n * m)) = 0`.
  rcases eq_or_ne (n : ℝ) 0 with hn | hn
  · simp [hn]
  rcases eq_or_ne (m : ℝ) 0 with hm0 | hm0
  · simp [hm0]
  field_simp

end Mixture

/-- **Poisson approximation for exchangeable events.** Let `A₀, A₁, …` be the events
`X i = true` of an infinite exchangeable sequence of indicators, and let `m = P(A₀)`. The law of
the number of the events `A₀, …, Aₙ₋₁` that occur is within
`2 (1 - e^(-n m)) (m + (n - 1) (P(A₀ ∩ A₁) - m²) / m)` of the Poisson law with mean `n m`. -/
theorem Exchangeable.tvDist_map_card_filter_range_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} (hX : Exchangeable μ X)
    (hXm : ∀ i, AEMeasurable (X i) μ) (n : ℕ) {m : ℝ≥0}
    (hm : (m : ℝ) = μ.real {ω | X 0 ω = true}) :
    tvDist (μ.map fun ω ↦ ((Finset.range n).filter fun i ↦ X i ω = true).card)
        (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m : ℝ))) *
        (m + (n - 1) * (μ.real {ω | X 0 ω = true ∧ X 1 ω = true} - m ^ 2) / m) := by
  classical
  obtain ⟨ν, hν⟩ :=
    (mixedIID_of_conditionallyIID (deFinetti hXm hX)).exists_mixingRepresentative
  -- `t ω` is the conditional probability of `true` given the directing measure `ν ω`.
  let t : Ω → I := fun ω ↦
    ⟨(ν ω : Measure Bool).real {true}, measureReal_nonneg, measureReal_le_one⟩
  have ht : Measurable t := (((Measure.measurable_coe (measurableSet_singleton true)).comp
    (measurable_subtypeVal.comp hν.measurable_mixingRepresentative)).ennreal_toReal).subtype_mk
  have hνt (ω : Ω) : (ν ω : Measure Bool) = bernoulliMeasure true false (t ω) := by
    rw [ext_iff_measureReal_singleton, Bool.forall_bool, measureReal_singleton_false,
      measureReal_singleton_false, probReal_univ, probReal_univ,
      bernoulliMeasure_real_apply_singleton_left _ (by simp)]
    exact ⟨rfl, rfl⟩
  -- The first `k` indicators are a mixture of independent indicators of probability `t ω`.
  have hlaw (k : ℕ) : μ.map (fun ω (i : Fin k) ↦ X i ω) =
      μ.bind fun ω ↦ Measure.pi fun _ : Fin k ↦ bernoulliMeasure true false (t ω) := by
    simpa only [prefixLaw_def, blockLaw_def, ProbabilityMeasure.toMeasure_pi, hνt] using
      hν.prefixLaw_eq_mixture k
  have hXm' (k : ℕ) : AEMeasurable (fun ω (i : Fin k) ↦ X i ω) μ := .of_eval fun i ↦ hXm i
  have hprob (s : Finset (Fin 2)) :
      μ.real {ω | ∀ i ∈ s, X i ω = true} = ∫ ω, (t ω : ℝ) ^ s.card ∂μ := by
    have h := map_measureReal_apply_of_aemeasurable (hXm' 2)
      (Set.toFinite {x : Fin 2 → Bool | ∀ i ∈ s, x i = true}).measurableSet
    rw [hlaw, measureReal_bind_pi fun _ ↦ ht.aemeasurable] at h
    simpa only [measureReal_pi_forall_mem, Finset.prod_const, Set.preimage_ofPred_eq] using h.symm
  have hmt : (m : ℝ) = ∫ ω, (t ω : ℝ) ∂μ := by simpa [hm] using hprob {0}
  have hvar : Var[fun ω ↦ (t ω : ℝ); μ] = μ.real {ω | X 0 ω = true ∧ X 1 ω = true} - m ^ 2 := by
    have h01 : μ.real {ω | X 0 ω = true ∧ X 1 ω = true} = ∫ ω, (t ω : ℝ) ^ 2 ∂μ := by
      simpa using hprob {0, 1}
    rw [variance_eq_sub (memLp_unitInterval ht.aemeasurable), ← hmt, h01]
    simp only [Pi.pow_apply]
  have hcount : μ.map (fun ω ↦ ((Finset.range n).filter fun i ↦ X i ω = true).card) =
      μ.bind fun ω ↦ binomial n (t ω) := by
    have h := map_occurrences_bind_pi (ι := Fin n) fun _ ↦ ht.aemeasurable (μ := μ)
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable (measurable_of_finite _).aemeasurable
      (hXm' n)] at h
    simpa only [poissonBinomialMeasure_const, Fintype.card_fin, Function.comp_def, occurrences_def,
      Finset.card_filter, Finset.sum_range] using h
  rw [hcount, ← hvar]
  exact tvDist_bind_binomial_le n ht.aemeasurable hmt

end TauCeti.Probability
