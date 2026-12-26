/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.Laplacian
public import TauCeti.Analysis.SierpinskiGasket.Neighbors
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SierpinskiGasket.LevelForm

/-!
# Normal derivatives on the Sierpiński gasket

The boundary of the gasket is the set of the three corners `pᵢ`. The normal derivative of a function
`v` at a corner is the limit

`∂ₙv(pᵢ) = lim (5/3)^m ∑_(y ∼_m pᵢ) (v(pᵢ) - v(y))`

over the two neighbours `y` of `pᵢ` in the level-`m` graph (`normalDerivative`,
`levelNetwork_laplacian_mulVec_cornerVertex`), that is, the limit of the values at `pᵢ` of the
Laplacians `L_m v` of the level networks. These are the boundary terms of the Gauss–Green formula.

The limit exists as soon as `Δv = φ` on the gasket (`IsLaplacianOn.tendsto_normalDerivative`).
Extend the indicator of `pᵢ` from `V_m` to `V_(m+1)` by the `(2/5, 2/5, 1/5)` rule. The rule
preserves the level forms, so `(L_m v)(pᵢ)` is the sum of `(L_(m+1) v)(pᵢ)` and of the values of
`L_(m+1) v` at the new vertices, weighted by the extension, and these weights are nonnegative with
sum `1`. Hence the two values at `pᵢ` differ by at most the largest value of `|L_(m+1) v|` off the
corners (`abs_levelNetwork_laplacian_mulVec_cornerVertex_sub_succ_le`), which is of order `3^(-m)`
when `v` has a Laplacian, and is `0` when `v` is harmonic. So the sequence is Cauchy in the first
case and constant in the second, where `∂ₙv(pᵢ) = 2 v(pᵢ) - v(pᵢ₊₁) - v(pᵢ₊₂)`
(`IsHarmonic.normalDerivative_eq`).

Kigami obtains the limit by pairing `v` with the harmonic functions on the gasket; the argument here
compares two consecutive levels and does not use the existence of harmonic functions.

## Main definitions

* `TauCeti.SierpinskiGasket.normalDerivative`: the normal derivative of a function at a corner.

## Main results

* `TauCeti.SierpinskiGasket.IsLaplacianOn.tendsto_normalDerivative`: the limit defining the normal
  derivative exists for functions with a Laplacian on the gasket.
* `TauCeti.SierpinskiGasket.IsHarmonic.normalDerivative_eq`: the normal derivatives of a harmonic
  function in terms of its corner values.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Lemma 4.5, Definition 6.2 and Lemma 6.4.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (10).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix

namespace TauCeti.SierpinskiGasket

/-! ### The level Laplacians at a corner -/

/-- The Laplacian of the level network at a corner `pᵢ` is `(5/3)^m` times the sum of the
differences `v(pᵢ) - v(y)` over the two neighbours `y` of `pᵢ` in the level-`m` graph. -/
theorem levelNetwork_laplacian_mulVec_cornerVertex (m : ℕ) (v : Plane → ℝ) (i : Fin 3) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i) =
      (5 / 3 : ℝ) ^ m * ∑ y ∈ neighbors m (corner i), (v (corner i) - v y) := by
  classical
  have hn := map_neighborFinset_levelGraph (cornerVertex m i)
  rw [coe_cornerVertex] at hn
  rw [levelNetwork_laplacian_mulVec_apply, ← hn, Finset.sum_map]
  congr 1
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ by simp

/-- The Laplacians of levels `m` and `m + 1` at the corner `pᵢ` differ by the pairing of the rule
extension of the indicator of `pᵢ` with the Laplacian of level `m + 1` at the new vertices. -/
private theorem levelNetwork_laplacian_mulVec_cornerVertex_eq_add (m : ℕ) (v : Plane → ℝ)
    (i : Fin 3) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i) =
      ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) (cornerVertex (m + 1) i) +
        ∑ w : Fin m → Fin 3, ∑ j, ruleExtension m (Pi.single (corner i) 1)
          (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (j + 1)) (corner (j + 2)))) *
          energyForm (m + 1) (Pi.single (sierpinskiIFS.wordMap (List.ofFn w)
            (midpoint ℝ (corner (j + 1)) (corner (j + 2)))) 1) v := by
  classical
  rw [← energyForm_single_corner_left, ← energyForm_succ_ruleExtension_left,
    energyForm_eq_sum_mul_single, sum_vertices_succ, ← energyForm_single_corner_left]
  congr 1
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [eqOn_ruleExtension m _ hx]]
  simp [Pi.single_apply]

/-- **Consecutive levels at a corner.** If the Laplacian of `v` in the level network of level
`m + 1` is at most `B` in absolute value at every vertex outside the corners, then its values at a
corner in the networks of levels `m` and `m + 1` differ by at most `B`. -/
theorem abs_levelNetwork_laplacian_mulVec_cornerVertex_sub_succ_le {m : ℕ} {v : Plane → ℝ}
    {B : ℝ} (hB : ∀ x : ↥(vertices (m + 1)), (x : Plane) ∉ vertices 0 →
      |((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) x| ≤ B) (i : Fin 3) :
    |((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i) -
      ((levelNetwork (m + 1)).laplacian *ᵥ fun y ↦ v y) (cornerVertex (m + 1) i)| ≤ B := by
  classical
  set r := ruleExtension m (Pi.single (corner i) 1)
  have hr : 0 ≤ r := ruleExtension_nonneg (Pi.single_nonneg.2 zero_le_one)
  have hsum : ∑ w : Fin m → Fin 3, ∑ j, r (sierpinskiIFS.wordMap (List.ofFn w)
      (midpoint ℝ (corner (j + 1)) (corner (j + 2)))) = 1 := by
    rw [sum_ruleExtension_wordMap_midpoint, sum_wordMap_corner, Finset.sum_eq_zero, smul_zero,
      zero_add]
    · simp [Pi.single_apply, corner_injective.eq_iff]
    · intro x hx
      refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact (Finset.mem_sdiff.1 hx).2 (corner_mem_vertices 0 i)
  rw [levelNetwork_laplacian_mulVec_cornerVertex_eq_add, add_sub_cancel_left]
  calc _ ≤ ∑ w : Fin m → Fin 3, ∑ j, r (sierpinskiIFS.wordMap (List.ofFn w)
        (midpoint ℝ (corner (j + 1)) (corner (j + 2)))) * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        rw [abs_mul, abs_of_nonneg (hr _)]
        refine mul_le_mul_of_nonneg_left ?_ (hr _)
        rw [energyForm_single_left_of_mem (wordMap_midpoint_mem_vertices_succ w j)]
        exact hB _ fun h ↦ wordMap_midpoint_notMem_vertices w j
          (monotone_vertices (Nat.zero_le m) h)
    _ = B := by simp_rw [← Finset.sum_mul]; rw [hsum, one_mul]

/-! ### Normal derivatives -/

/-- The normal derivative `∂ₙv(pᵢ)` of `v` at the corner `pᵢ`: the limit of the Laplacians
`(L_m v)(pᵢ) = (5/3)^m ∑_(y ∼_m pᵢ) (v(pᵢ) - v(y))` of the level networks at `pᵢ`. The differences
are taken outwards, from the neighbours to the corner. The limit exists when `v` has a Laplacian on
the gasket (`IsLaplacianOn.tendsto_normalDerivative`); otherwise the value may be meaningless. -/
def normalDerivative (v : Plane → ℝ) (i : Fin 3) : ℝ :=
  limUnder atTop fun m ↦ ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i)

/-- The defining formula of the normal derivative. -/
theorem normalDerivative_def (v : Plane → ℝ) (i : Fin 3) :
    normalDerivative v i =
      limUnder atTop fun m ↦ ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i) :=
  (rfl)

/-- If the level Laplacians of `v` at the corner `pᵢ` converge to `d`, then `d` is the normal
derivative of `v` at `pᵢ`. -/
theorem normalDerivative_eq_of_tendsto {v : Plane → ℝ} {i : Fin 3} {d : ℝ}
    (h : Tendsto (fun m ↦ ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i)) atTop
      (𝓝 d)) : normalDerivative v i = d :=
  h.limUnder_eq

/-- The normal derivatives depend only on the values on the vertex set `V_*`. -/
theorem normalDerivative_congr {f g : Plane → ℝ} (h : EqOn f g vertexSet) :
    normalDerivative f = normalDerivative g := by
  have hfg (m : ℕ) : (fun y : ↥(vertices m) ↦ f y) = fun y : ↥(vertices m) ↦ g y :=
    funext fun y ↦ h (vertices_subset_vertexSet m y.property)
  funext i
  simp only [normalDerivative_def, hfg]

/-! ### Harmonic functions -/

namespace IsHarmonic

variable {v : Plane → ℝ}

/-- The Laplacians of a harmonic function at a corner are the same at every level, hence equal to
the Laplacian on the triangle (Kigami, Lemma 4.5). -/
theorem levelNetwork_laplacian_mulVec_cornerVertex (hv : IsHarmonic v) (m : ℕ) (i : Fin 3) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i) =
      2 * v (corner i) - v (corner (i + 1)) - v (corner (i + 2)) := by
  induction m with
  | zero =>
    have hne : corner (i + 1) ≠ corner (i + 2) := fun h ↦ by
      have := corner_injective h
      revert this
      fin_cases i <;> decide
    rw [SierpinskiGasket.levelNetwork_laplacian_mulVec_cornerVertex, neighbors_zero_corner,
      Finset.sum_pair hne]
    ring
  | succ m ih =>
    rw [← ih, eq_comm, ← sub_eq_zero, ← abs_nonpos_iff]
    refine abs_levelNetwork_laplacian_mulVec_cornerVertex_sub_succ_le (fun x hx ↦ ?_) i
    rw [((levelNetwork (m + 1)).harmonicAt_iff_laplacian_mulVec_apply_eq_zero).1
      (isHarmonic_def.1 hv (m + 1) x hx), abs_zero]

/-- **Normal derivatives of harmonic functions.** The normal derivative of a harmonic function `v`
at the corner `pᵢ` is `2 v(pᵢ) - v(pᵢ₊₁) - v(pᵢ₊₂)`. -/
theorem normalDerivative_eq (hv : IsHarmonic v) (i : Fin 3) :
    normalDerivative v i = 2 * v (corner i) - v (corner (i + 1)) - v (corner (i + 2)) :=
  normalDerivative_eq_of_tendsto (by
    simp only [hv.levelNetwork_laplacian_mulVec_cornerVertex, tendsto_const_nhds])

end IsHarmonic

/-- The normal derivatives of a constant function vanish. -/
@[simp]
theorem normalDerivative_const (c : ℝ) : normalDerivative (fun _ ↦ c) = 0 := by
  funext i
  rw [(isHarmonic_const c).normalDerivative_eq, Pi.zero_apply]
  ring

/-! ### Functions with a Laplacian -/

namespace IsLaplacianOn

variable {K : Set Plane} {u v φ ψ : Plane → ℝ}

/-- **Existence of normal derivatives.** If `v` has a Laplacian on an attractor `K` of the
Sierpiński system, its level Laplacians at each corner converge to its normal derivative there
(Kigami, Lemma 6.4). -/
theorem tendsto_normalDerivative (hK : sierpinskiIFS.IsAttractor K) (hv : IsLaplacianOn K v φ)
    (i : Fin 3) :
    Tendsto (fun m ↦ ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i)) atTop
      (𝓝 (normalDerivative v i)) := by
  obtain ⟨C, hC⟩ := hK.isCompact.exists_bound_of_continuousOn hv.continuousOn_laplacian
  obtain ⟨M, hM⟩ := (isLaplacianOn_def.1 hv).2.2 1 one_pos
  -- From level `M` on, the level Laplacians at the non-corner vertices are `O(3^(-m))`.
  have hbound (n : ℕ) (x : ↥(vertices (n + M + 1))) (hx : (x : Plane) ∉ vertices 0) :
      |((levelNetwork (n + M + 1)).laplacian *ᵥ fun y ↦ v y) x| ≤ (C + 1) * (1 / 3) ^ n := by
    have hxK := vertexSet_subset_of_isAttractor hK (vertices_subset_vertexSet _ x.property)
    have h₁ := hM (n + M + 1) (by lia) x hx
    have h₂ := hC x hxK
    set l := ((levelNetwork (n + M + 1)).laplacian *ᵥ fun y ↦ v y) x
    have h₃ : 3 / 2 * 3 ^ (n + M + 1) * |l| ≤ C + 1 := by
      rw [Real.norm_eq_abs] at h₂
      have h : |-(3 / 2 * 3 ^ (n + M + 1)) * l| = 3 / 2 * 3 ^ (n + M + 1) * |l| := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      rw [← h]
      calc _ = |(-(3 / 2 * 3 ^ (n + M + 1)) * l - φ x) + φ x| := by rw [sub_add_cancel]
        _ ≤ 1 + C := (abs_add_le _ _).trans (add_le_add h₁ h₂)
        _ = C + 1 := add_comm _ _
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg l)).trans h₃
    have h₄ : (3 : ℝ) ^ n ≤ 3 ^ (n + M + 1) := pow_le_pow_right₀ (by norm_num) (by lia)
    linarith [pow_pos (zero_lt_three' ℝ) (n + M + 1)]
  have hcauchy : CauchySeq fun n ↦
      ((levelNetwork (n + M)).laplacian *ᵥ fun y ↦ v y) (cornerVertex (n + M) i) := by
    refine cauchySeq_of_le_geometric (1 / 3) (C + 1) (by norm_num) fun n ↦ ?_
    rw [Real.dist_eq, show n + 1 + M = n + M + 1 by lia]
    exact abs_levelNetwork_laplacian_mulVec_cornerVertex_sub_succ_le (hbound n) i
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hd' := (tendsto_add_atTop_iff_nat (f := fun m ↦
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i)) M).1 hd
  rwa [normalDerivative_eq_of_tendsto hd']

/-- Normal derivatives are additive on functions with a Laplacian on the gasket. -/
theorem normalDerivative_add (hK : sierpinskiIFS.IsAttractor K) (hu : IsLaplacianOn K u ψ)
    (hv : IsLaplacianOn K v φ) :
    normalDerivative (u + v) = normalDerivative u + normalDerivative v := by
  funext i
  refine normalDerivative_eq_of_tendsto (((hu.tendsto_normalDerivative hK i).add
    (hv.tendsto_normalDerivative hK i)).congr fun m ↦ ?_)
  simp only [← energyForm_single_corner_left, map_add]

/-- Normal derivatives are homogeneous on functions with a Laplacian on the gasket. -/
theorem normalDerivative_const_smul (hK : sierpinskiIFS.IsAttractor K) (hv : IsLaplacianOn K v φ)
    (c : ℝ) : normalDerivative (c • v) = c • normalDerivative v := by
  funext i
  refine normalDerivative_eq_of_tendsto (((hv.tendsto_normalDerivative hK i).const_smul
    c).congr fun m ↦ ?_)
  simp only [← energyForm_single_corner_left, map_smul]

end IsLaplacianOn

end TauCeti.SierpinskiGasket
