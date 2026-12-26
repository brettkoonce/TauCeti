/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Free
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Speed
import TauCeti.Probability.RandomWalk.Group.KarlssonLedrappier

/-!
# Bounded harmonic functions of the simple random walk on a free group

For a finite type `α` with at least two elements, the simple random walk on `FreeGroup α`, whose
step law `TauCeti.freeWalkStep α` is uniform on the free generators and their inverses, has a
nonconstant bounded harmonic function: it does not have the Liouville property. The walk is
symmetric and its reduced word length grows at the positive linear rate `(k - 1)/k` with
`k = |α|`, whereas by the theorem of Karlsson and Ledrappier a symmetric walk with the Liouville
property has speed `0`.

The hypothesis `2 ≤ |α|` cannot be dropped: for `|α| = 1` the group is `ℤ` and the bounded harmonic
functions of the simple random walk are constant.

## References

* A. Karlsson and F. Ledrappier, Linear drift and Poisson boundary for random walks, *Pure Appl.
  Math. Q.* 3 (2007), 1027–1036.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.22, pp. 482–483.
-/

public section

open MeasureTheory Measure ProbabilityTheory

namespace TauCeti

/-- **The simple random walk on a free group is not Liouville.** On the free group on a finite type
with at least two elements, the simple random walk has a nonconstant bounded harmonic function. -/
theorem not_hasLiouvilleProperty_multiplicativeWalk_freeWalkStep {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace (FreeGroup α)] [MeasurableSingletonClass (FreeGroup α)] :
    ¬ (multiplicativeWalk (freeWalkStep α)).HasLiouvilleProperty := by
  classical
  intro hL
  have hmul (g h : FreeGroup α) : ((g * h).norm : ℝ) ≤ g.norm + h.norm := by
    exact_mod_cast FreeGroup.norm_mul_le g h
  have hint := integrable_freeWalkStep fun g : FreeGroup α ↦ (g.norm : ℝ)
  -- The Liouville property and symmetry force the speed to be `0`, but it is `(k - 1)/k > 0`.
  have hspeed := tendsto_integral_div_walkSpeed .of_discrete (fun _ ↦ Nat.cast_nonneg _) hmul hint
  rw [walkSpeed_eq_zero_of_hasLiouvilleProperty _ hmul (by simp) hint hL] at hspeed
  have h := tendsto_nhds_unique hspeed tendsto_integral_norm_mconvolutionPower_freeWalkStep_div
  have hk : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card
  exact (div_pos (sub_pos.2 hk) (by linarith)).ne h

end TauCeti
