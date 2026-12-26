/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.RandomWalk.Group.KarlssonLedrappier
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.MeasureTheory.Group.ChoquetDeny

/-!
# The Karlsson–Ledrappier theorem for word lengths and for the biased walk on `ℤ`

The theorem of Karlsson and Ledrappier applies to the word length of any generating family of a
countable group. The biased walk on `ℤ`, written multiplicatively, which steps `+1` with
probability `p` and `-1` with probability `1 - p`, shows that the symmetry hypothesis in its second
half cannot be dropped:

* `TauCeti.Examples.RandomWalk.hasLiouvilleProperty_biasedStep`: for every `p` its bounded harmonic
  functions are constant, by the Choquet–Deny theorem;
* `TauCeti.Examples.RandomWalk.walkSpeed_biasedStep`: its speed for the absolute value is
  `|2p - 1|`, which is positive for `p ≠ 1/2`. The additive functions `φ` on `ℤ` are the multiples
  of the identity, and those with `|φ| ≤ |·|` have mean at most `|2p - 1|`.

## References

* A. Karlsson and F. Ledrappier, Linear drift and Poisson boundary for random walks, *Pure Appl.
  Math. Q.* 3 (2007), 1027–1036.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.22, pp. 482–483.
-/

public section

open MeasureTheory Measure ProbabilityTheory Multiplicative

namespace TauCeti.Examples.RandomWalk

section WordLength

variable {Γ ι : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
  (P : Group.Generators Γ ι) (μ : Measure Γ) [IsProbabilityMeasure μ]

/-- For the word length of a generating family, finite or not, the speed of a walk with finite
first moment and the Liouville property is the mean of a homomorphism to `ℝ`. -/
example (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ)
    (hL : (multiplicativeWalk μ).HasLiouvilleProperty) :
    ∃ φ : Γ → ℝ, (∀ a b, φ (a * b) = φ a + φ b) ∧ (∀ g, |φ g| ≤ P.wordLength g) ∧
      ∫ g, φ g ∂μ = μ.walkSpeed fun g ↦ (P.wordLength g : ℝ) :=
  exists_hom_integral_eq_walkSpeed μ (fun a b ↦ by exact_mod_cast P.wordLength_mul_le a b)
    (by simp) hint hL

/-- For the word length of a generating family, a symmetric walk with finite first moment and the
Liouville property has speed `0`. -/
example (hsymm : ∀ g, μ {g⁻¹} = μ {g}) (hint : Integrable (fun g ↦ (P.wordLength g : ℝ)) μ)
    (hL : (multiplicativeWalk μ).HasLiouvilleProperty) :
    μ.walkSpeed (fun g ↦ (P.wordLength g : ℝ)) = 0 :=
  have : μ.IsInvInvariant := ⟨ext_of_singleton fun g ↦ by simp [hsymm]⟩
  walkSpeed_eq_zero_of_hasLiouvilleProperty μ
    (fun a b ↦ by exact_mod_cast P.wordLength_mul_le a b) (by simp) hint hL

end WordLength

/-- The step law of the biased walk on `ℤ`, written multiplicatively: `+1` with probability `p` and
`-1` with probability `1 - p`. -/
noncomputable def biasedStep (p : unitInterval) : Measure (Multiplicative ℤ) :=
  bernoulliMeasure (ofAdd 1) (ofAdd (-1)) p

instance (p : unitInterval) : IsProbabilityMeasure (biasedStep p) := by
  unfold biasedStep
  infer_instance

/-- The mean of a function under one step of the biased walk. -/
theorem integral_biasedStep (p : unitInterval) (f : Multiplicative ℤ → ℝ) :
    ∫ g, f g ∂biasedStep p = p * f (ofAdd 1) + (1 - p) * f (ofAdd (-1)) := by
  simp [biasedStep, integral_bernoulliMeasure]

/-- The law `Ber(-1, 1, p)` of the reversed step generates `ℤ`, for every `p`. -/
private theorem closure_support_bernoulliMeasure (p : unitInterval) :
    AddSubgroup.closure (bernoulliMeasure (-1 : ℤ) 1 p).support = ⊤ := by
  have hmem (x : ℤ) (hx : bernoulliMeasure (-1 : ℤ) 1 p {x} ≠ 0) :
      x ∈ (bernoulliMeasure (-1 : ℤ) 1 p).support :=
    (mem_support_iff_forall x).2 fun U hU ↦
      (pos_iff_ne_zero.2 hx).trans_le (measure_mono (by simpa using mem_of_mem_nhds hU))
  rw [eq_top_iff, ← Int.addSubgroupClosure_one, AddSubgroup.closure_le,
    Set.singleton_subset_iff, SetLike.mem_coe]
  by_cases hp : p = 0
  · exact AddSubgroup.subset_closure (hmem 1 (by simp [hp]))
  · rw [← neg_mem_iff]
    refine AddSubgroup.subset_closure (hmem (-1) ?_)
    rw [bernoulliMeasure_apply_singleton_left _ (by decide)]
    simpa [← NNReal.coe_eq_zero] using hp

/-- **The biased walk on `ℤ` has the Liouville property**, for every bias `p`. -/
theorem hasLiouvilleProperty_biasedStep (p : unitInterval) :
    (multiplicativeWalk (biasedStep p)).HasLiouvilleProperty := by
  refine Kernel.hasLiouvilleProperty_iff.2 fun u hu ⟨C, hC⟩ hharm x y ↦ ?_
  rw [isHarmonic_multiplicativeWalk_iff _ hu] at hharm
  refine apply_eq_of_forall_eq_integral_sub (ν := bernoulliMeasure (-1 : ℤ) 1 p)
    (h := fun n ↦ u (ofAdd n)) (C := C) ?_ (fun n ↦ hC _)
    (DiscreteUniformity.uniformContinuous _ _) (fun n ↦ ?_) x.toAdd y.toAdd
  · simp [closure_support_bernoulliMeasure]
  · rw [hharm, integral_biasedStep, integral_bernoulliMeasure]
    simp [ofAdd_sub, div_eq_mul_inv]

/-- **The speed of the biased walk on `ℤ`** for the absolute value is `|2p - 1|`. For `p ≠ 1/2` it
is positive although the walk has the Liouville property, so a walk with the Liouville property
that is not symmetric need not have speed `0`. -/
theorem walkSpeed_biasedStep (p : unitInterval) :
    (biasedStep p).walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = |2 * (p : ℝ) - 1| := by
  have hmul (a b : Multiplicative ℤ) :
      |((a * b).toAdd : ℝ)| ≤ |(a.toAdd : ℝ)| + |(b.toAdd : ℝ)| := by
    simpa using abs_add_le (a.toAdd : ℝ) b.toAdd
  have hint : Integrable (fun g : Multiplicative ℤ ↦ |(g.toAdd : ℝ)|) (biasedStep p) :=
    integrable_bernoulliMeasure _ _ _ _
  refine le_antisymm ?_ ?_
  · -- The Karlsson–Ledrappier function is `n ↦ φ 1 * n` with `|φ 1| ≤ 1`.
    obtain ⟨φ, hφ, hφℓ, hspeed⟩ := exists_hom_integral_eq_walkSpeed _ hmul (by simp) hint
      (hasLiouvilleProperty_biasedStep p)
    have h0 : φ 1 = 0 := by simpa using hφ 1 1
    have hneg : φ (ofAdd (-1)) = -φ (ofAdd 1) := by
      have h := hφ (ofAdd (-1)) (ofAdd 1)
      rw [← ofAdd_add, neg_add_cancel, ofAdd_zero, h0] at h
      linarith
    have h1 : |φ (ofAdd 1)| ≤ 1 := by simpa using hφℓ (ofAdd 1)
    rw [← hspeed, integral_biasedStep, hneg]
    calc (p : ℝ) * φ (ofAdd 1) + (1 - p) * -φ (ofAdd 1)
        = (2 * p - 1) * φ (ofAdd 1) := by ring
      _ ≤ |2 * (p : ℝ) - 1| * |φ (ofAdd 1)| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ |2 * (p : ℝ) - 1| := mul_le_of_le_one_right (abs_nonneg _) h1
  · have h := abs_integral_le_walkSpeed (φ := fun g : Multiplicative ℤ ↦ (g.toAdd : ℝ))
      .of_discrete hmul hint .of_discrete (by simp) (fun _ ↦ le_rfl)
    have hmean : ∫ g, (g.toAdd : ℝ) ∂biasedStep p = 2 * p - 1 := by
      rw [integral_biasedStep, toAdd_ofAdd, toAdd_ofAdd]
      push_cast
      ring
    rwa [hmean] at h

end TauCeti.Examples.RandomWalk
