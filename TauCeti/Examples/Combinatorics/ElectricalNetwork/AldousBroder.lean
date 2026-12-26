/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.AldousBroder
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# First-entrance trees of random walks on small networks

The Aldous–Broder theorem `TauCeti.ElectricalNetwork.map_firstEntranceTree` in examples. The random
walk of a network may start at any vertex, or from any initial probability law.

* On a preconnected graph with unit conductances, the first-entrance tree of the simple random walk
  is uniform on the spanning trees.
* On the complete graph on `n` vertices, each of Cayley's `n ^ (n - 2)` trees has probability
  `1 / n ^ (n - 2)`; on the triangle, `1/3`.
* On a tree, the first-entrance tree is almost surely the tree itself.
* On the triangle with conductances `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`, the trees
  `{01, 02}`, `{01, 12}` and `{02, 12}` have probabilities `3/11`, `2/11` and `6/11`, from every
  starting vertex.
* Preconnectedness is needed: on a network that is not preconnected the weighted uniform spanning
  tree is the zero measure, but the first-entrance tree has a probability law.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.ElectricalNetworkAldousBroder

open TauCeti ElectricalNetwork ElectricalNetworkTransferCurrent

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The first-entrance tree of the walk is the edge set `T` with the probability that `T` has under
the weighted uniform spanning tree. -/
theorem markovChainLaw_firstEntranceTree_eq (N : ElectricalNetwork V) (hN : N.graph.Preconnected)
    (ν : Measure V) [IsProbabilityMeasure ν] (T : Finset (Sym2 V)) :
    markovChainLaw ν N.walk {ω | firstEntranceTree ω = T} = N.ust {T} := by
  rw [← N.map_firstEntranceTree hN ν,
    Measure.map_apply measurable_firstEntranceTree (measurableSet_singleton T)]
  simp only [Set.preimage, Set.mem_singleton_iff]

/-! ### Unit conductances -/

/-- **The simple random walk draws a uniform spanning tree.** On a preconnected graph, each spanning
tree is the first-entrance tree of the simple random walk with probability one over the number of
spanning trees. -/
theorem markovChainLaw_firstEntranceTree_unitNetwork {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Preconnected) (ν : Measure V) [IsProbabilityMeasure ν] {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTrees) :
    markovChainLaw ν G.unitNetwork.walk {ω | firstEntranceTree ω = T} =
      (G.numSpanningTrees : ENNReal)⁻¹ := by
  classical
  have hS : G.unitNetwork.graph.spanningTrees = G.spanningTrees := by
    ext; simp [subset_iff]
  -- Every spanning tree has weight `1`.
  have hw : ∀ T ∈ G.spanningTrees, ∏ e ∈ T, G.unitNetwork.edgeCond e = 1 := by
    refine fun T hT => prod_eq_one fun e he => ?_
    have hadj := mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 he)
    induction e using Sym2.ind with
    | _ x y => simpa using hadj
  have hpos : (0 : ℝ) < G.numSpanningTrees := by
    rw [numSpanningTrees_def]
    exact_mod_cast card_pos.2 ⟨T, hT⟩
  rw [markovChainLaw_firstEntranceTree_eq _ (by simpa using hG),
    ust_singleton_of_mem _ (hS ▸ hT), hS, hw T hT, sum_congr rfl hw, sum_const, nsmul_one,
    ← numSpanningTrees_def, one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]

/-- **Cayley's trees.** On the complete graph on `n` vertices, every tree on the vertex type is the
first-entrance tree of the simple random walk with probability `1 / n ^ (n - 2)`. -/
theorem markovChainLaw_firstEntranceTree_complete (ν : Measure V) [IsProbabilityMeasure ν]
    {T : Finset (Sym2 V)} (hT : T ∈ (⊤ : SimpleGraph V).spanningTrees) :
    markovChainLaw ν (⊤ : SimpleGraph V).unitNetwork.walk {ω | firstEntranceTree ω = T} =
      ((Fintype.card V ^ (Fintype.card V - 2) : ℕ) : ENNReal)⁻¹ := by
  obtain ⟨r⟩ := nonempty_of_isProbabilityMeasure ν
  rw [markovChainLaw_firstEntranceTree_unitNetwork preconnected_top ν hT, numSpanningTrees_def,
    ← card_isArborescence r, Fintype.card_congr (arborescenceEquivSpanningTree r),
    Fintype.card_coe]

/-- On the unit triangle, each of the three spanning trees has probability `1/3`. -/
theorem markovChainLaw_firstEntranceTree_triangle (x : Fin 3)
    {T : Finset (Sym2 (Fin 3))} (hT : T ∈ (⊤ : SimpleGraph (Fin 3)).spanningTrees) :
    markovChainLaw (Measure.dirac x) (⊤ : SimpleGraph (Fin 3)).unitNetwork.walk
      {ω | firstEntranceTree ω = T} = 3⁻¹ := by
  simpa using markovChainLaw_firstEntranceTree_complete (Measure.dirac x) hT

/-- On a tree, the first-entrance tree of the simple random walk is almost surely the tree. -/
theorem ae_firstEntranceTree_eq_of_isTree {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (ν : Measure V) :
    ∀ᵐ ω ∂markovChainLaw ν G.unitNetwork.walk, firstEntranceTree ω = G.edgeFinset := by
  classical
  filter_upwards [G.unitNetwork.ae_firstEntranceTree_mem_spanningTrees
    (by simpa using hG.connected.preconnected) ν] with ω hω
  have h : firstEntranceTree ω ∈ G.spanningTrees := by simpa [subset_iff] using hω
  simpa [hG.spanningTrees_eq] using h

/-! ### A weighted triangle -/

/-- The graph of the weighted triangle is the complete graph on `0, 1, 2`. -/
theorem graph_weightedTriangle : weightedTriangle.graph = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedTriangle_cond]

/-- The spanning trees of the triangle are the three pairs of edges: there are three spanning trees
by Cayley's formula, and each has two edges. -/
theorem spanningTrees_triangle :
    (⊤ : SimpleGraph (Fin 3)).spanningTrees =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by
  have hpairs : (⊤ : SimpleGraph (Fin 3)).edgeFinset.powersetCard 2 =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by decide
  rw [← hpairs]
  refine eq_of_subset_of_card_le (fun T hT => mem_powersetCard.2
    ⟨(mem_spanningTrees.1 hT).1, by simpa using card_add_one_of_mem_spanningTrees hT⟩) ?_
  rw [← Fintype.card_coe (⊤ : SimpleGraph (Fin 3)).spanningTrees,
    ← Fintype.card_congr (arborescenceEquivSpanningTree 0), card_isArborescence, hpairs]
  decide

/-- On the weighted triangle, from every starting vertex, the first-entrance tree is `{01, 02}`,
`{01, 12}` or `{02, 12}` with probability `3/11`, `2/11` or `6/11`: the weights of the three trees
are `1 · 3`, `1 · 2` and `3 · 2`. -/
theorem markovChainLaw_firstEntranceTree_weightedTriangle (x : Fin 3) :
    (markovChainLaw (Measure.dirac x) weightedTriangle.walk).real
        {ω | firstEntranceTree ω = {s(0, 1), s(0, 2)}} = 3 / 11 ∧
      (markovChainLaw (Measure.dirac x) weightedTriangle.walk).real
        {ω | firstEntranceTree ω = {s(0, 1), s(1, 2)}} = 2 / 11 ∧
      (markovChainLaw (Measure.dirac x) weightedTriangle.walk).real
        {ω | firstEntranceTree ω = {s(0, 2), s(1, 2)}} = 6 / 11 := by
  classical
  have hS : weightedTriangle.graph.spanningTrees =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by
    rw [← spanningTrees_triangle]
    ext; simp [subset_iff, graph_weightedTriangle]
  have hZ : ∑ T ∈ weightedTriangle.graph.spanningTrees,
      ∏ e ∈ T, weightedTriangle.edgeCond e = 11 := by
    rw [hS, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
    norm_num [weightedTriangle_cond]
  simp only [measureReal_def, markovChainLaw_firstEntranceTree_eq _ weightedTriangle_preconnected]
  simp only [← measureReal_def]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [ust_real_singleton_of_mem _ (by rw [hS]; decide), hZ, prod_pair (by decide)]
    norm_num [weightedTriangle_cond]

/-! ### Networks that are not preconnected -/

/-- On a network that is not preconnected, the first-entrance tree of the walk does not have the law
of the weighted uniform spanning tree: that is the zero measure, as there is no spanning tree. -/
theorem map_firstEntranceTree_ne_ust {N : ElectricalNetwork V} (hN : ¬N.graph.Preconnected)
    (ν : Measure V) [IsProbabilityMeasure ν] :
    (markovChainLaw ν N.walk).map firstEntranceTree ≠ N.ust := by
  rw [N.ust_eq_zero_of_not_connected fun h => hN h.preconnected]
  exact IsProbabilityMeasure.ne_zero _

end TauCeti.Examples.ElectricalNetworkAldousBroder
