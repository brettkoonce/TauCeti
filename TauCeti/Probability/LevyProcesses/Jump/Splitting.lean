/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Jump.Measure
public import TauCeti.Probability.LevyProcesses.Basic
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Independence.Process.DisjointJumps
import TauCeti.Probability.Independence.Process.Windows
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.Sum
import TauCeti.Probability.Process.SkorokhodSpace.Jump.Restrict
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# The jumps of a Lévy process in a set away from `0` split off independently

Let `X` be a real Lévy process all of whose paths are càdlàg, with jump measure `N`
(`TauCeti.levyJumpMeasure`), and let `U` be a measurable set at positive distance from `0`. Up to
any time `t` only finitely many jumps of `X` lie in `U`, and their sum is the integral
`J t = ∫_{(0,t] × U} r N(ds, dr)`. This module splits `X` into `J` and the remainder `X - J`.

On each path, `J` jumps exactly when `X` has a jump in `U`, by the same amount, and `X - J` has
exactly the jumps of `X` off `U`; so the jump measures of `J` and `X - J` are the restrictions of
`N` to the marks in `U` and off `U`. This part holds for processes in a normed space.

Both `J` and `X - J` are Lévy processes, and their paths are independent. So the restriction of `N`
to the marks in `U` is independent of `X - J`. This separates the large jumps in the Lévy–Itô
decomposition: with `U = {r | 1 ≤ |r|}`, a Lévy process is the independent sum of a process with
jumps smaller than `1` and of the sum of its large jumps.

Both increments, of `X` and of `J`, over `[a, b]` are functions of the window of `X` over `[a, b]`,
so the pair `(X, J)` has independent and stationary increments. Independence of `J` and `X - J` then
follows from the absence of common jumps, by
`ProbabilityTheory.HasIndepIncrements.indepFun_of_disjoint_jumps`, applied with the number
`N ((0, t] × U)` of jumps of `J`.

## Main results

* `TauCeti.levyJumpMeasure_setIntegral_levyJumpMeasure`,
  `TauCeti.levyJumpMeasure_sub_setIntegral_levyJumpMeasure`: the jump measures of `J` and of
  `X - J`.
* `TauCeti.IsLevyProcess.setIntegral_levyJumpMeasure`,
  `TauCeti.IsLevyProcess.sub_setIntegral_levyJumpMeasure`: `J` and `X - J` are Lévy processes.
* `TauCeti.IsLevyProcess.integrable_real_levyJumpMeasure`: the number of jumps in `U` up to a fixed
  time is integrable.
* `TauCeti.IsLevyProcess.indepFun_setIntegral_levyJumpMeasure`,
  `TauCeti.IsLevyProcess.indepFun_restrict_levyJumpMeasure`: `J`, and the restriction of `N` to the
  marks in `U`, are independent of `X - J`.

## References

* D. Applebaum, *Lévy Processes and Stochastic Calculus*, second edition, Cambridge Studies in
  Advanced Mathematics 116, Cambridge University Press, 2009, Section 2.4.
* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace TauCeti

variable {Ω : Type*}

section Path

variable {E : Type*} [NormedAddCommGroup E] {U : Set E}

private theorem zero_notMem (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) : (0 : E) ∉ U := by
  obtain ⟨ε, hε, h⟩ := hU0
  exact fun h0 ↦ (h 0 h0).not_gt (by simpa using hε)

variable [MeasurableSpace E] {X : ℝ≥0 → Ω → E} {ω : Ω}

/-- The jump measure at an outcome with càdlàg path is the jump point measure of the path. -/
private theorem levyJumpMeasure_eq (hc : IsCadlag fun t ↦ X t ω) :
    levyJumpMeasure X ω = (⟨_, hc⟩ : Cadlag E).jumpPointMeasure := by
  rw [levyJumpMeasure_def]
  exact congrArg _ (Cadlag.ofFun_coe (⟨_, hc⟩ : Cadlag E))

variable [SecondCountableTopology E] [BorelSpace E]

/-- The marks of a set at positive distance from `0` are integrable against the jump measure up to
time `t`: the integral is a finite sum of jumps. -/
theorem integrableOn_snd_levyJumpMeasure (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) (t : ℝ≥0) :
    IntegrableOn Prod.snd (Ioc 0 t ×ˢ U) (levyJumpMeasure X ω) := by
  obtain ⟨ε, hε, h⟩ := hU0
  rw [levyJumpMeasure_eq hc]
  exact Cadlag.integrableOn_snd_jumpPointMeasure _ hU hε h t

/-- The number of jumps in `U` up to time `t` is finite, in the form of an integrability
statement. -/
private theorem integrableOn_one_levyJumpMeasure (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) (t : ℝ≥0) :
    IntegrableOn (fun _ ↦ (1 : ℝ)) (Ioc 0 t ×ˢ U) (levyJumpMeasure X ω) := by
  have h := integrableOn_snd_levyJumpMeasure hc hU hU0 t
  obtain ⟨ε, hε, hU0⟩ := hU0
  refine Integrable.mono' (h.norm.const_mul ε⁻¹) aestronglyMeasurable_const ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hU)] with p hp
  rw [norm_one, ← inv_mul_cancel₀ hε.ne']
  gcongr
  exact hU0 _ (mem_prod.1 hp).2

variable [NormedSpace ℝ E]

/-- The path of the sum of the jumps in a set at positive distance from `0` is càdlàg. -/
theorem isCadlag_setIntegral_levyJumpMeasure (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) :
    IsCadlag fun t ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω :=
  isCadlag_setIntegral_Ioc_prod hU (integrableOn_snd_levyJumpMeasure hc hU hU0)

/-- Subtracting from `X` the sum of its jumps in `U` leaves a càdlàg path. -/
theorem isCadlag_sub_setIntegral_levyJumpMeasure (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) :
    IsCadlag fun t ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω :=
  hc.sub (isCadlag_setIntegral_levyJumpMeasure hc hU hU0)

variable [CompleteSpace E]

/-- The jump at time `s` of the sum of the jumps in `U` is the jump of `X` if it lies in `U`, and
`0` otherwise. -/
theorem setIntegral_levyJumpMeasure_sub_leftLim (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) (s : ℝ≥0) :
    ∫ p in Ioc 0 s ×ˢ U, p.2 ∂levyJumpMeasure X ω -
        leftLim (fun t ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) s =
      U.indicator id (X s ω - leftLim (fun t ↦ X t ω) s) := by
  have hint := integrableOn_snd_levyJumpMeasure hc hU hU0
  simp only [levyJumpMeasure_eq hc] at hint ⊢
  exact Cadlag.setIntegral_jumpPointMeasure_sub_leftLim _ hU (zero_notMem hU0) hint s

/-- The jump measure of the sum of the jumps of `X` in `U` is the jump measure of `X` restricted to
the marks in `U`. -/
theorem levyJumpMeasure_setIntegral_levyJumpMeasure (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) :
    levyJumpMeasure (fun t ω ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) ω =
      (levyJumpMeasure X ω).restrict (univ ×ˢ U) := by
  have h := setIntegral_levyJumpMeasure_sub_leftLim hc hU hU0
  rw [levyJumpMeasure_eq (X := fun t ω ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω)
    (isCadlag_setIntegral_levyJumpMeasure hc hU hU0)]
  conv_rhs => rw [levyJumpMeasure_eq hc]
  refine Cadlag.jumpPointMeasure_eq_restrict (MeasurableSet.univ.prod hU) (fun s hs ↦ ?_)
    fun s hs ↦ ?_
  · exact (h s).trans (indicator_of_mem (mem_prod.1 hs).2 _)
  · exact (h s).trans (indicator_of_notMem (fun h' ↦ hs ⟨mem_univ _, h'⟩) _)

/-- After subtracting the sum of the jumps in `U`, the jumps in `U` are gone and the others are
unchanged. -/
theorem sub_setIntegral_levyJumpMeasure_sub_leftLim (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) (s : ℝ≥0) :
    (X s ω - ∫ p in Ioc 0 s ×ˢ U, p.2 ∂levyJumpMeasure X ω) -
        leftLim (fun t ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) s =
      Uᶜ.indicator id (X s ω - leftLim (fun t ↦ X t ω) s) := by
  rw [hc.leftLim_continuous_comp₂ (isCadlag_setIntegral_levyJumpMeasure hc hU hU0)
    (φ := (· - ·)) (by fun_prop), sub_sub_sub_comm,
    setIntegral_levyJumpMeasure_sub_leftLim hc hU hU0, sub_eq_iff_eq_add,
    indicator_compl_add_self_apply, id]

/-- The jump measure of what remains of `X` after subtracting its jumps in `U` is the jump measure
of `X` restricted to the marks off `U`. -/
theorem levyJumpMeasure_sub_setIntegral_levyJumpMeasure (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ ‖r‖) :
    levyJumpMeasure (fun t ω ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) ω =
      (levyJumpMeasure X ω).restrict (univ ×ˢ Uᶜ) := by
  have h := sub_setIntegral_levyJumpMeasure_sub_leftLim hc hU hU0
  rw [levyJumpMeasure_eq (X := fun t ω ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω)
    (isCadlag_sub_setIntegral_levyJumpMeasure hc hU hU0)]
  conv_rhs => rw [levyJumpMeasure_eq hc]
  refine Cadlag.jumpPointMeasure_eq_restrict (MeasurableSet.univ.prod hU.compl) (fun s hs ↦ ?_)
    fun s hs ↦ ?_
  · exact (h s).trans (indicator_of_mem (mem_prod.1 hs).2 _)
  · exact (h s).trans (indicator_of_notMem (fun h' ↦ hs ⟨mem_univ _, h'⟩) _)

end Path

namespace IsLevyProcess

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {U : Set ℝ}

/-- The sum of the jumps in `U` up to time `t` is a measurable function of the càdlàg path. -/
private theorem measurable_setIntegral_jumpPointMeasure (hU : MeasurableSet U) (t : ℝ≥0) :
    Measurable fun x : Cadlag ℝ ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂x.jumpPointMeasure :=
  (measurable_snd.stronglyMeasurable.setIntegral_measure Cadlag.measurable_jumpPointMeasure
    (measurableSet_Ioc.prod hU)).measurable

private theorem measurable_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (t : ℝ≥0) :
    Measurable fun ω ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω :=
  (measurable_snd.stronglyMeasurable.setIntegral_measure
    (measurable_levyJumpMeasure hX.measurable hc) (measurableSet_Ioc.prod hU)).measurable

/-- The process `X` and the sum of its jumps in `U` have jointly independent increments: over an
interval, both increments are functions of the window of `X` over this interval. -/
private theorem hasIndepIncrements_prodMk (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|) :
    HasIndepIncrements
      (fun t ω ↦ (X t ω, ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω)) P := by
  refine hX.hasIndepIncrements.of_measurable_sub_window hX.measurable fun a b hab ↦ ?_
  -- The window over `[a, b]`, as a càdlàg path constant after time `b - a`.
  let x (ω : Ω) : Cadlag ℝ := ⟨_, hc ω⟩
  let w (ω : Ω) : Cadlag ℝ :=
    ⟨fun u ↦ Cadlag.shift a (Cadlag.stop b (x ω)) u - X a ω, (Cadlag.isCadlag _).sub .const⟩
  let m : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (s : Icc a b) ↦ X s ω - X a ω) inferInstance
  have hcoord (s : ℝ≥0) (hs : s ∈ Icc a b) : Measurable[m] fun ω ↦ X s ω - X a ω :=
    (measurable_pi_apply (⟨s, hs⟩ : Icc a b)).comp
      (comap_measurable (fun ω (s : Icc a b) ↦ X s ω - X a ω))
  have hw : Measurable[m] w := by
    refine Cadlag.measurable_iff_eval.2 fun u ↦ ?_
    have hu : min (a + u) b ∈ Icc a b := ⟨le_min le_self_add hab, min_le_right _ _⟩
    have hwu : (fun ω ↦ w ω u) = fun ω ↦ X (min (a + u) b) ω - X a ω :=
      funext fun ω ↦ by simp [w, x]
    exact hwu ▸ hcoord _ hu
  have hwJ (ω : Ω) : ∫ p in Ioc 0 b ×ˢ U, p.2 ∂levyJumpMeasure X ω -
      ∫ p in Ioc 0 a ×ˢ U, p.2 ∂levyJumpMeasure X ω =
        ∫ p in Ioc 0 (b - a) ×ˢ U, p.2 ∂(w ω).jumpPointMeasure := by
    rw [setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hU hab
      (integrableOn_snd_levyJumpMeasure (hc ω) hU hU0 b),
      Cadlag.jumpPointMeasure_of_forall_eq_sub_const (x := Cadlag.shift a (Cadlag.stop b (x ω)))
        (c := X a ω) fun _ ↦ rfl, levyJumpMeasure_eq (hc ω)]
    refine .trans ?_
      (Cadlag.setIntegral_jumpPointMeasure_shift _ hU stronglyMeasurable_id a (b - a)).symm
    rw [add_tsub_cancel_of_le hab, Cadlag.setIntegral_jumpPointMeasure_stop _ hU _ _ le_rfl]
    rfl
  simp only [Prod.mk_sub_mk, hwJ]
  exact (hcoord b ⟨hab, le_rfl⟩).prodMk
    ((measurable_setIntegral_jumpPointMeasure hU (b - a)).comp hw)

/-- The process `X` and the sum of its jumps in `U` have jointly stationary increments: the path of
`X` restarted at time `s` has the law of the path of `X`. -/
private theorem identDistrib_prodMk (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|)
    (s t : ℝ≥0) :
    IdentDistrib
      (fun ω ↦ (X (s + t) ω, ∫ p in Ioc 0 (s + t) ×ˢ U, p.2 ∂levyJumpMeasure X ω) -
        (X s ω, ∫ p in Ioc 0 s ×ˢ U, p.2 ∂levyJumpMeasure X ω))
      (fun ω ↦ (X t ω, ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω)) P P := by
  let x (ω : Ω) : Cadlag ℝ := ⟨_, hc ω⟩
  let y (ω : Ω) : Cadlag ℝ :=
    ⟨fun u ↦ Cadlag.shift s (x ω) u - X s ω, (Cadlag.isCadlag _).sub .const⟩
  have hyX (u : ℝ≥0) (ω : Ω) : y ω u = X (s + u) ω - X s ω := by simp [y, x]
  have hx : IsLevyProcessInLaw (fun u ω ↦ x ω u) P := hX.toIsLevyProcessInLaw
  have hy : IsLevyProcessInLaw (fun u ω ↦ y ω u) P := by
    simpa only [hyX] using hX.toIsLevyProcessInLaw.shift s
  have hlaw : IdentDistrib y x P P :=
    ⟨(Cadlag.measurable_iff_eval.2 hy.measurable).aemeasurable,
      (Cadlag.measurable_iff_eval.2 hx.measurable).aemeasurable,
      hy.map_cadlag_eq hx (by simp only [hyX]; exact (hX.identDistrib_eval_add_sub s 1).map_eq)⟩
  convert hlaw.comp ((Cadlag.measurable_eval t).prodMk
    (measurable_setIntegral_jumpPointMeasure hU t)) using 1
  · refine funext fun ω ↦ Prod.ext (hyX t ω).symm ?_
    simp only [Prod.snd_sub, comp_apply]
    rw [setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hU le_self_add
      (integrableOn_snd_levyJumpMeasure (hc ω) hU hU0 _),
      Cadlag.jumpPointMeasure_of_forall_eq_sub_const (x := Cadlag.shift s (x ω)) (c := X s ω)
        fun _ ↦ rfl, levyJumpMeasure_eq (hc ω)]
    exact (Cadlag.setIntegral_jumpPointMeasure_shift (x ω) hU stronglyMeasurable_id s t).symm
  · refine funext fun ω ↦ Prod.ext rfl ?_
    simp only [comp_apply, levyJumpMeasure_eq (hc ω)]
    rfl

/-- The sum of the jumps in `U` is continuous in probability: `X` has no jump at a fixed time. -/
private theorem tendstoInMeasure_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|)
    (t : ℝ≥0) :
    TendstoInMeasure P (fun t ω ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) (𝓝 t)
      (fun ω ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) := by
  have := hX.isProbabilityMeasure
  refine fun ε hε ↦ tendsto_of_seq_tendsto fun u hu ↦ ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX.measurable_setIntegral_levyJumpMeasure hc hU
    (u n)).aestronglyMeasurable) ?_ ε hε
  filter_upwards [hX.ae_leftLim_eq t] with ω hω
  have hJ := isCadlag_setIntegral_levyJumpMeasure (hc ω) hU hU0
  refine Tendsto.comp (hJ.inseparable_leftLim_iff.1 (.of_eq (sub_eq_zero.1 ?_).symm)).tendsto hu
  rw [setIntegral_levyJumpMeasure_sub_leftLim (hc ω) hU hU0, hω, sub_self,
    indicator_of_notMem (zero_notMem hU0)]

/-- Every linear combination of `X` and the sum of its jumps in `U` is a Lévy process. -/
private theorem isLevyProcess_clm_comp_prodMk (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|)
    (L : ℝ × ℝ →L[ℝ] ℝ) :
    IsLevyProcess
      (fun t ω ↦ L (X t ω, ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω)) P where
  measurable t := L.measurable.comp
    ((hX.measurable t).prodMk (hX.measurable_setIntegral_levyJumpMeasure hc hU t))
  ae_eval_zero := by
    filter_upwards [hX.ae_eval_zero] with ω hω
    simp [hω, ← Prod.zero_eq_mk]
  hasIndepIncrements := (hX.hasIndepIncrements_prodMk hc hU hU0).map L
  identDistrib_eval_add_sub s t := by
    simpa only [comp_def, map_sub] using (hX.identDistrib_prodMk hc hU hU0 s t).comp L.measurable
  tendstoInMeasure t := ((hX.tendstoInMeasure t).prodMk
    (hX.tendstoInMeasure_setIntegral_levyJumpMeasure hc hU hU0 t)).uniformContinuous_comp
      L.uniformContinuous
  ae_isCadlag := .of_forall fun ω ↦ (hc ω).continuous_comp₂
    (isCadlag_setIntegral_levyJumpMeasure (hc ω) hU hU0) (φ := fun x y ↦ L (x, y)) L.continuous

/-- **The sum of the jumps in a set away from `0` is a Lévy process.** -/
theorem setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|) :
    IsLevyProcess (fun t ω ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) P :=
  hX.isLevyProcess_clm_comp_prodMk hc hU hU0 (.snd ℝ ℝ ℝ)

/-- **Removing the jumps in a set away from `0` leaves a Lévy process.** -/
theorem sub_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|) :
    IsLevyProcess (fun t ω ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) P :=
  hX.isLevyProcess_clm_comp_prodMk hc hU hU0 (.fst ℝ ℝ ℝ - .snd ℝ ℝ ℝ)

/-- **The expected number of jumps in a set away from `0` is finite** up to any time `t`. -/
theorem integrable_real_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ (levyJumpMeasure X ω).real (Ioc 0 t ×ˢ U)) P := by
  obtain ⟨ε, hε, hU0⟩ := hU0
  have hS : MeasurableSet (Ioc 0 t ×ˢ U) := measurableSet_Ioc.prod hU
  -- Bound the indicator of `U` by a continuous function vanishing near `0`.
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun r ↦ max 0 (min 1 (2 * ε⁻¹ * |r| - 1)))
    (by fun_prop) 1 fun r ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
  have hf0 (r : ℝ) : 0 ≤ f r := le_max_left _ _
  have hf (r : ℝ) (hr : |r| < ε / 2) : f r = 0 := by
    refine max_eq_left (min_le_of_right_le (sub_nonpos.2 ?_))
    calc 2 * ε⁻¹ * |r| ≤ 2 * ε⁻¹ * (ε / 2) := by gcongr
      _ = 1 := by field_simp
  have hf1 (r : ℝ) (hr : r ∈ U) : 1 ≤ f r := by
    refine le_max_of_le_right (le_min le_rfl (le_sub_iff_add_le.2 ?_))
    calc (1 : ℝ) + 1 = 2 * ε⁻¹ * ε := by field_simp; norm_num
      _ ≤ 2 * ε⁻¹ * |r| := by gcongr; exact hU0 r hr
  refine (hX.integrable_finsum_mem_jump f ⟨ε / 2, half_pos hε, hf⟩ 0 t).mono'
    ((Measure.measurable_coe hS).comp
      (measurable_levyJumpMeasure hX.measurable hc)).ennreal_toReal.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  have hfin := (hc ω).finite_Ioc_inter_support_jump (half_pos hε) hf 0 t
  set A := {s | leftLim (fun t ↦ X t ω) s ≠ X s ω ∧
    (s, X s ω - leftLim (fun t ↦ X t ω) s) ∈ Ioc 0 t ×ˢ U}
  have hA : A ⊆ hfin.toFinset := fun s hs ↦ by
    simpa using ⟨hs.2.1, (zero_lt_one.trans_le (hf1 _ hs.2.2)).ne'⟩
  have hAfin : A.Finite := (Finset.finite_toSet _).subset hA
  rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def, levyJumpMeasure_apply (hc ω) hS,
    hAfin.encard_eq_coe_toFinset_card]
  refine le_of_le_of_eq ?_ (finsum_mem_eq_sum _ hfin).symm
  calc _ = ∑ _ ∈ hAfin.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ hAfin.toFinset, f (X s ω - leftLim (X · ω) s) :=
      Finset.sum_le_sum fun s hs ↦ hf1 _ (hAfin.mem_toFinset.1 hs).2.2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hAfin.toFinset_subset.2 hA) fun _ _ _ ↦ hf0 _

/-- If the sum of the jumps in `U` changes between `s` and `t`, then there is at least one jump in
`U` in between. -/
private theorem setIntegral_one_levyJumpMeasure_add_one_le {ω : Ω} (hc : IsCadlag fun t ↦ X t ω)
    (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|) {s t : ℝ≥0} (hst : s ≤ t)
    (hne : ∫ p in Ioc 0 s ×ˢ U, p.2 ∂levyJumpMeasure X ω ≠
      ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) :
    ∫ _ in Ioc 0 s ×ˢ U, (1 : ℝ) ∂levyJumpMeasure X ω + 1 ≤
      ∫ _ in Ioc 0 t ×ˢ U, (1 : ℝ) ∂levyJumpMeasure X ω := by
  have h1 := integrableOn_one_levyJumpMeasure hc hU hU0 t
  have hsub : Ioc s t ×ˢ U ⊆ Ioc 0 t ×ˢ U := prod_mono_left (Ioc_subset_Ioc_left zero_le)
  have hfin : levyJumpMeasure X ω (Ioc s t ×ˢ U) ≠ ∞ :=
    (((integrableOn_const_iff (by simp)).1 (h1.mono_set hsub)).resolve_left (by simp)).ne
  rw [← le_sub_iff_add_le', setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hU hst h1,
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have h0 : levyJumpMeasure X ω (Ioc s t ×ˢ U) ≠ 0 := fun h ↦ hne <| by
    rw [eq_comm, ← sub_eq_zero, setIntegral_Ioc_prod_sub_setIntegral_Ioc_prod hU hst
      (integrableOn_snd_levyJumpMeasure hc hU hU0 t), setIntegral_measure_zero _ h]
  rw [← ENNReal.toReal_one]
  refine ENNReal.toReal_mono hfin ?_
  rw [levyJumpMeasure_apply hc (measurableSet_Ioc.prod hU)] at h0 ⊢
  rw [Ne, ENat.toENNReal_eq_zero, ← Ne, encard_ne_zero] at h0
  exact_mod_cast one_le_encard_iff_nonempty.2 h0

/-- **The jumps in a set away from `0` are independent of the rest of the process.** The path of the
sum of the jumps of a Lévy process in `U` is independent of the path that remains after subtracting
it. -/
theorem indepFun_setIntegral_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|) :
    IndepFun (fun ω t ↦ ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω)
      (fun ω t ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) P := by
  have hJ := hX.setIntegral_levyJumpMeasure hc hU hU0
  have hY := hX.sub_setIntegral_levyJumpMeasure hc hU hU0
  have h1 (ω : Ω) := integrableOn_one_levyJumpMeasure (hc ω) hU hU0
  have hYJ := (hX.hasIndepIncrements_prodMk hc hU hU0).map
    ((ContinuousLinearMap.fst ℝ ℝ ℝ - .snd ℝ ℝ ℝ).prod (.snd ℝ ℝ ℝ))
  simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hYJ
  refine (hYJ.indepFun_of_disjoint_jumps
    (C := fun t ω ↦ ∫ _ in Ioc 0 t ×ˢ U, (1 : ℝ) ∂levyJumpMeasure X ω)
    hY.measurable hJ.measurable hY.ae_eval_zero hJ.ae_eval_zero hY.tendstoInMeasure hY.ae_isCadlag
    (.of_forall fun ω ↦ isCadlag_setIntegral_Ioc_prod hU (h1 ω)) (fun t ↦ ?_)
    (.of_forall fun ω s t hst ↦ ⟨?_, setIntegral_one_levyJumpMeasure_add_one_le (hc ω) hU hU0 hst⟩)
    (.of_forall fun ω s ↦ ?_)).symm
  · simpa using hX.integrable_real_levyJumpMeasure hc hU hU0 t
  · exact setIntegral_mono_set (h1 ω t) (.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall (prod_mono_left (Ioc_subset_Ioc_right hst)))
  · by_cases hs : X s ω - leftLim (fun t ↦ X t ω) s ∈ U
    · have h := sub_setIntegral_levyJumpMeasure_sub_leftLim (hc ω) hU hU0 s
      rw [indicator_of_notMem (notMem_compl_iff.2 hs)] at h
      exact .inl (sub_eq_zero.1 h).symm
    · have h1 := h1 ω
      simp only [levyJumpMeasure_eq (hc ω)] at h1 ⊢
      have h := Cadlag.setIntegral_jumpPointMeasure_sub_leftLim _ hU (zero_notMem hU0) h1 s
      exact .inr (sub_eq_zero.1 (h.trans (indicator_of_notMem hs _))).symm

/-- **The jumps in a set away from `0` split off independently.** For `U` at positive distance from
`0`, the restriction to `U` of the jump measure of a Lévy process `X` is independent of the path of
`X` with its jumps in `U` removed. The latter is again a Lévy process, by
`TauCeti.IsLevyProcess.sub_setIntegral_levyJumpMeasure`. -/
theorem indepFun_restrict_levyJumpMeasure (hX : IsLevyProcess X P)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω) (hU : MeasurableSet U) (hU0 : ∃ ε > 0, ∀ r ∈ U, ε ≤ |r|) :
    IndepFun (fun ω ↦ (levyJumpMeasure X ω).restrict (univ ×ˢ U))
      (fun ω t ↦ X t ω - ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω) P := by
  -- The restricted jump measure is the jump measure of the sum of the jumps in `U`.
  let J (t : ℝ≥0) (ω : Ω) : ℝ := ∫ p in Ioc 0 t ×ˢ U, p.2 ∂levyJumpMeasure X ω
  let m : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ J t ω) inferInstance
  have hJ : Measurable[m] (levyJumpMeasure J) :=
    @measurable_levyJumpMeasure Ω ℝ _ _ _ _ m J
      (fun t ↦ (measurable_pi_apply t).comp (comap_measurable (fun ω t ↦ J t ω)))
      fun ω ↦ isCadlag_setIntegral_levyJumpMeasure (hc ω) hU hU0
  have h : (fun ω ↦ (levyJumpMeasure X ω).restrict (univ ×ˢ U)) = levyJumpMeasure J :=
    funext fun ω ↦ (levyJumpMeasure_setIntegral_levyJumpMeasure (hc ω) hU hU0).symm
  rw [h, IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1
    (hX.indepFun_setIntegral_levyJumpMeasure hc hU hU0)) hJ.comap_le

end IsLevyProcess

end TauCeti
