/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.RandomPolynomial.FubiniStudy
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Wishart.AbsDet
import TauCeti.Probability.Independence.Pi

/-!
# The Kac–Rice kernel of a Gaussian system of random linear combinations

Let `A 0, …, A (m - 1)` be independent centred Gaussian vectors with covariance `S`, let `φ k` be
real functions on `ℝᵐ`, and consider the random map `X t = (∑ k, A i k * φ k t)ᵢ` from `ℝᵐ` to
itself. The Kac–Rice formula expresses the mean number of solutions of `X t = u` through the
density of `X t` at `u` times the conditional mean of `|det DX(t)|` given `X t = u`. This file
computes that product, `Matrix.kacRiceKernel S φ t u`, and shows that at the level `u = 0` it is
the Edelman–Kostlan intensity `Matrix.commonZeroIntensity S φ t`.

Write `q(x, y) = x ⬝ᵥ S *ᵥ y`, `v = (φ k t)ₖ`, `wⱼ = (∂ⱼ φ k (t))ₖ`, and suppose `q(v, v) > 0`. The
value `X t` has law `N(0, q(v, v) I)`. Linear regression of each row of the derivative matrix on the
value of the same row gives `∂ⱼ Xᵢ(t) = Zᵢⱼ + Xᵢ(t) q(v, wⱼ) / q(v, v)`, where the rows of `Z` are
independent of each other and of `X t`, with law `N(0, q(v, v) G)`, and `G` is the pulled-back
Fubini–Study metric `Matrix.fubiniStudyPullback S φ t`. So the kernel at `u` is the density of
`N(0, q(v, v) I)` at `u` times the mean of `|det (Zᵢⱼ + uᵢ q(v, wⱼ) / q(v, v))|`, and at `u = 0`
the mean absolute determinant of a square Gaussian matrix gives the intensity.

## Main definitions

* `Matrix.kacRiceKernel`: the kernel.

## Main results

* `TauCeti.lintegral_mul_abs_det_fderiv_eq_lintegral_mul_kacRiceKernel`: for measurable `g ≥ 0`,
  `E[g(X t) |det DX(t)|] = ∫ g(u) kacRiceKernel S φ t u du`.
* `Matrix.PosSemidef.kacRiceKernel_zero`: at `u = 0` the kernel is the intensity of common zeros.
* `Matrix.continuous_kacRiceKernel`: the kernel is continuous in the level `u`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 7.1.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of Shub
  and Smale and some extensions*, Found. Comput. Math. 5 (2005), 125–144, for the regression
  argument.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {m : ℕ}

namespace Matrix

variable {S : Matrix ι ι ℝ} {φ : ι → EuclideanSpace ℝ (Fin m) → ℝ} {t : EuclideanSpace ℝ (Fin m)}

/-- The Kac–Rice kernel at the point `t` and the level `u` of the random map
`X t = (∑ k, A i k * φ k t)ᵢ`, for independent rows `A i` of law `N(0, S)`: the density of `X t` at
`u` times the conditional mean of `|det DX(t)|` given `X t = u`. With `v = (φ k t)ₖ` and
`q(x, y) = x ⬝ᵥ S *ᵥ y`, it is the density of `N(0, q(v, v) I)` at `u` times the mean of
`|det (zᵢⱼ + uᵢ q(v, ∂ⱼv) / q(v, v))|` for independent rows `zᵢ` of law `N(0, q(v, v) G)`, where `G`
is `Matrix.fubiniStudyPullback S φ t`. -/
def kacRiceKernel (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (t u : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  multivariateGaussianPDF 0 (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) • (1 : Matrix (Fin m) (Fin m) ℝ)) u *
    ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m), ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i *
        (((φ · t) ⬝ᵥ S *ᵥ (fun k ↦ fderiv ℝ (φ k) t (EuclideanSpace.single j 1))) /
          ((φ · t) ⬝ᵥ S *ᵥ (φ · t)))).det|
      ∂Measure.pi fun _ ↦ multivariateGaussian 0
        (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) • S.fubiniStudyPullback φ t)

/-- The defining formula of the Kac–Rice kernel. -/
theorem kacRiceKernel_def (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (t u : EuclideanSpace ℝ (Fin m)) :
    S.kacRiceKernel φ t u =
      multivariateGaussianPDF 0 (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) • (1 : Matrix (Fin m) (Fin m) ℝ)) u *
        ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m), ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i *
            (((φ · t) ⬝ᵥ S *ᵥ (fun k ↦ fderiv ℝ (φ k) t (EuclideanSpace.single j 1))) /
              ((φ · t) ⬝ᵥ S *ᵥ (φ · t)))).det|
          ∂Measure.pi fun _ ↦ multivariateGaussian 0
            (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) • S.fubiniStudyPullback φ t) := (rfl)

/-- **The Kac–Rice kernel at level zero is the Edelman–Kostlan intensity.** The density of the
values of the system at `0`, times the conditional mean of the absolute Jacobian determinant given
that the values are `0`, is `π^(-(m+1)/2) Γ((m+1)/2) (det G)^(1/2)`, where `G` is the pulled-back
Fubini–Study metric. -/
theorem PosSemidef.kacRiceKernel_zero (hS : S.PosSemidef)
    (φ : ι → EuclideanSpace ℝ (Fin m) → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    S.kacRiceKernel φ t 0 = ENNReal.ofReal (S.commonZeroIntensity φ t) := by
  have hG := hS.fubiniStudyPullback φ t
  have hGdet := hG.det_nonneg
  have hq : 0 ≤ (φ · t) ⬝ᵥ S *ᵥ (φ · t) := by simpa using hS.dotProduct_mulVec_nonneg (φ · t)
  have hdet0 : ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) ^ m = 0 → (S.fubiniStudyPullback φ t).det = 0 := by
    intro h
    obtain ⟨h0, hm⟩ := pow_eq_zero_iff'.1 h
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hm)
    have hG0 : S.fubiniStudyPullback φ t = 0 := by
      ext j k
      simp [fubiniStudyPullback_apply, h0]
    rw [hG0, det_zero]
  rw [kacRiceKernel_def, commonZeroIntensity_def]
  set q := (φ · t) ⬝ᵥ S *ᵥ (φ · t)
  set G := S.fubiniStudyPullback φ t
  have hmean := lintegral_abs_det_gaussian (P := Measure.pi fun _ : Fin m ↦
    multivariateGaussian 0 (q • G)) (X := fun i z ↦ z i) (hG.smul hq)
    (fun i ↦ (measurePreserving_eval (fun _ ↦ multivariateGaussian 0 (q • G)) i).hasLaw)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
  simp only [PiLp.zero_apply, zero_mul, add_zero, hmean, multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hhalf (x : ℝ) (hx : 0 ≤ x) : x ^ (-(1 : ℝ) / 2) = (√x)⁻¹ := by
    rw [neg_div, rpow_neg hx, sqrt_eq_rpow]
  have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ (-(m : ℝ) / 2) = (√(x ^ m))⁻¹ := by
    rw [← hhalf _ (by positivity), ← rpow_natCast, ← rpow_mul hx]
    ring_nf
  have hpi : π ^ (-((m : ℝ) + 1) / 2) = (√(π ^ m))⁻¹ * (√π)⁻¹ := by
    rw [← hpow _ pi_pos.le, ← hhalf _ pi_pos.le, ← rpow_add pi_pos]
    ring_nf
  rw [multivariateGaussianPDFReal_smul]
  simp only [Fintype.card_fin, sub_self, map_zero, inner_zero_left, mul_zero, neg_zero, zero_div,
    exp_zero, mul_one, det_one, det_smul]
  rw [hpow _ (by positivity), hhalf _ (by positivity), hpi, mul_pow, sqrt_mul (by positivity),
    sqrt_mul (by positivity), sqrt_mul (by positivity)]
  rcases eq_or_ne (q ^ m) 0 with h | h
  · simp [hdet0 h]
  · have : √(q ^ m) ≠ 0 := (sqrt_pos.2 ((pow_nonneg hq m).lt_of_ne' h)).ne'
    field_simp

/-- The absolute determinant of `z + u rᵀ` is jointly continuous in `u` and the rows `z i`. -/
private theorem continuous_abs_det_add_mul (r : Fin m → ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin m) × (Fin m → EuclideanSpace ℝ (Fin m)) ↦
      |(Matrix.of fun i j ↦ p.2 i j + p.1 i * r j).det| := by
  refine (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)).abs
  simp only [of_apply]
  fun_prop

/-- For independent Gaussian rows `z i`, the absolute determinant of `z + u rᵀ` has an integrable
majorant that is uniform in the vectors `u` of norm at most `C`. -/
private theorem exists_integrable_abs_det_add_mul_le (G : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) (C : ℝ) :
    ∃ b : (Fin m → EuclideanSpace ℝ (Fin m)) → ℝ,
      Integrable b (Measure.pi fun _ ↦ multivariateGaussian 0 G) ∧
        ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ ≤ C → ∀ z,
          |(Matrix.of fun i j ↦ z i j + u i * r j).det| ≤ b z := by
  refine ⟨fun z ↦ ∏ i, ∑ j, (|z i j| + C * |r j|), Integrable.fintype_prod
    (f := fun _ (x : EuclideanSpace ℝ (Fin m)) ↦ ∑ j, (|x j| + C * |r j|))
    fun _ ↦ integrable_finsetSum _ fun j _ ↦ ?_, fun u hu z ↦ ?_⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp IsGaussian.integrable_id).abs.add
      (integrable_const _)
  · -- the `ℓ¹` form of Hadamard's inequality
    refine (abs_det_le_prod_sum_abs _).trans (Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
      fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    rw [of_apply]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul]
    gcongr
    exact (PiLp.norm_apply_le u i).trans hu

/-- **Continuity of the Kac–Rice kernel in the level.** So the kernel is the continuous version of
the density of the values weighted by the absolute Jacobian determinant. -/
theorem continuous_kacRiceKernel (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (t : EuclideanSpace ℝ (Fin m)) : Continuous (S.kacRiceKernel φ t) := by
  set q := (φ · t) ⬝ᵥ S *ᵥ (φ · t)
  set r : Fin m → ℝ := fun j ↦
    ((φ · t) ⬝ᵥ S *ᵥ (fun k ↦ fderiv ℝ (φ k) t (EuclideanSpace.single j 1))) / q
  set μ := Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 (q • S.fubiniStudyPullback φ t)
  let d (u : EuclideanSpace ℝ (Fin m)) (z : Fin m → EuclideanSpace ℝ (Fin m)) : ℝ :=
    |(Matrix.of fun i j ↦ z i j + u i * r j).det|
  have hdm (u : EuclideanSpace ℝ (Fin m)) : AEStronglyMeasurable (d u) μ :=
    ((continuous_abs_det_add_mul r).comp (Continuous.prodMk_right u)).aestronglyMeasurable
  have hcont : Continuous fun u ↦ ∫ z, d u z ∂μ := continuous_iff_continuousAt.2 fun u₀ ↦ by
    obtain ⟨b, hb, hdb⟩ := exists_integrable_abs_det_add_mul_le
      (q • S.fubiniStudyPullback φ t) r (‖u₀‖ + 1)
    refine continuousAt_of_dominated (bound := b) (.of_forall hdm) ?_ hb (.of_forall fun z ↦
      ((continuous_abs_det_add_mul r).comp (Continuous.prodMk_left z)).continuousAt)
    filter_upwards [continuous_norm.continuousAt.eventually_le_const (lt_add_one ‖u₀‖)] with u hu
    exact .of_forall fun z ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hdb u hu z)
  have hker : S.kacRiceKernel φ t = fun u ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (q • 1) u * ∫ z, d u z ∂μ) := by
    ext u
    obtain ⟨b, hb, hdb⟩ := exists_integrable_abs_det_add_mul_le
      (q • S.fubiniStudyPullback φ t) r ‖u‖
    have hint : Integrable (d u) μ := hb.mono' (hdm u) (.of_forall fun z ↦
      (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hdb u le_rfl z))
    rw [ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
      kacRiceKernel_def, multivariateGaussianPDF_def]
  rw [hker]
  exact ENNReal.continuous_ofReal.comp ((continuous_multivariateGaussianPDFReal _ _).mul hcont)

end Matrix

namespace TauCeti

variable [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Matrix ι ι ℝ}
  {A : Fin m → Ω → EuclideanSpace ℝ ι} {φ : ι → EuclideanSpace ℝ (Fin m) → ℝ}
  {t : EuclideanSpace ℝ (Fin m)}

/-- The values `(∑ k, A i k * v k)ᵢ` of independent centred Gaussian rows of covariance `S` have
law `N(0, q(v, v) I)`. -/
private theorem hasLaw_values (hS : S.PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 S) P) (hind : iIndepFun A P) (v : ι → ℝ) :
    HasLaw (fun ω ↦ (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * v k : EuclideanSpace ℝ (Fin m)))
      (multivariateGaussian 0 ((v ⬝ᵥ S *ᵥ v) • (1 : Matrix (Fin m) (Fin m) ℝ))) P := by
  have hq : 0 ≤ v ⬝ᵥ S *ᵥ v := by simpa using hS.dotProduct_mulVec_nonneg v
  have hrow (i : Fin m) : HasLaw (fun ω ↦ ∑ k, A i ω k * v k)
      (gaussianReal 0 (v ⬝ᵥ S *ᵥ v).toNNReal) P := by
    let L : Matrix Unit ι ℝ := replicateRow Unit v
    have hLS : (L * S * Lᵀ) () () = v ⬝ᵥ S *ᵥ v := by
      rw [Matrix.mul_assoc]
      simp [L, Matrix.mul_apply, dotProduct, mulVec]
    have hpsd : (L * S * Lᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L
    have h := (measurePreserving_eval_multivariateGaussian (μ := 0) hpsd (i := ())).fun_comp_hasLaw
      (by simpa using (hA i).affine_multivariateGaussian hS L 0)
    rw [hLS] at h
    simpa [L, mulVec, dotProduct, mul_comm] using h
  have hdiag : (v ⬝ᵥ S *ᵥ v) • (1 : Matrix (Fin m) (Fin m) ℝ) =
      diagonal fun _ ↦ ((v ⬝ᵥ S *ᵥ v).toNNReal : ℝ) := by
    rw [smul_one_eq_diagonal, Real.coe_toNNReal _ hq]
  rw [hdiag, hasLaw_multivariateGaussian_diagonal_iff]
  exact ⟨hind.comp (fun _ x ↦ ∑ k, x k * v k) fun _ ↦ by fun_prop, hrow⟩

/-- The regression residuals of the gradient rows are independent, with law `N(0, q(v, v) G)`. -/
private theorem hasLaw_residuals (hS : S.PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 S) P) (hind : iIndepFun A P)
    (hq : (φ · t) ⬝ᵥ S *ᵥ (φ · t) ≠ 0) :
    HasLaw (fun ω i ↦ (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin (A i ω))
      (Measure.pi fun _ : Fin m ↦
        multivariateGaussian 0 (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) • S.fubiniStudyPullback φ t)) P := by
  refine (hind.comp (fun _ ↦ (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin)
    fun _ ↦ by fun_prop).hasLaw_pi fun i ↦ ?_
  simpa [Function.comp_def, hS.isHermitian.gradientResidualMatrix_transpose_mul_mul hq] using
    (hA i).affine_multivariateGaussian hS (S.gradientResidualMatrix φ t)ᵀ 0

/-- The values are independent of the regression residuals of the gradient rows. -/
private theorem indepFun_values_residuals (hS : S.PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 S) P) (hind : iIndepFun A P)
    (hq : (φ · t) ⬝ᵥ S *ᵥ (φ · t) ≠ 0) :
    IndepFun (fun ω ↦ (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ k t : EuclideanSpace ℝ (Fin m)))
      (fun ω i ↦ (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin (A i ω)) P := by
  let L : Matrix Unit ι ℝ := replicateRow Unit (φ · t)
  have hzero : L * S * (S.gradientResidualMatrix φ t)ᵀᵀ = 0 := by
    ext _ j
    have h := dotProduct_mulVec_col_gradientResidualMatrix hq j
    rw [transpose_transpose, Matrix.mul_assoc]
    simpa [L, Matrix.mul_apply, dotProduct, mulVec, col] using h
  have hLm : Measurable (L.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ Unit) := by
    fun_prop
  have hRm : Measurable ((S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin m)) := by fun_prop
  have h := iIndepFun.indepFun_pi_of_indepFun (P := P)
    (X := fun i ω ↦ L.toEuclideanLin (A i ω))
    (Y := fun i ω ↦ (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin (A i ω))
    (fun i ↦ hLm.comp_aemeasurable (hA i).aemeasurable)
    (fun i ↦ hRm.comp_aemeasurable (hA i).aemeasurable)
    (hind.comp (fun _ x ↦ (L.toEuclideanLin x, (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin x))
      fun _ ↦ hLm.prodMk hRm)
    fun i ↦ (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS (hA i) _ _).2 hzero
  have h' := h.comp (φ := fun x ↦ (WithLp.toLp 2 fun i ↦ x i () : EuclideanSpace ℝ (Fin m)))
    (ψ := id) (by fun_prop) measurable_id
  simpa [Function.comp_def, L, mulVec, dotProduct, mul_comm] using h'

/-- **Regression of the derivative on the values.** The Jacobian determinant of the random map
`X t = (∑ k, a i k * φ k t)ᵢ` in terms of the regression residuals of its gradient rows and of the
values. -/
private theorem det_fderiv_eq_det_residuals (hφ : ∀ k, DifferentiableAt ℝ (φ k) t)
    (S : Matrix ι ι ℝ) (a : Fin m → EuclideanSpace ℝ ι) :
    (fderiv ℝ (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ k s : EuclideanSpace ℝ (Fin m)))
        t).det =
      (Matrix.of fun i j ↦ (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin (a i) j +
        (∑ k, a i k * φ k t) *
          (((φ · t) ⬝ᵥ S *ᵥ (fun k ↦ fderiv ℝ (φ k) t (EuclideanSpace.single j 1))) /
            ((φ · t) ⬝ᵥ S *ᵥ (φ · t)))).det := by
  have hd (i : Fin m) : HasFDerivAt (fun s ↦ ∑ k, a i k * φ k s)
      (∑ k, a i k • fderiv ℝ (φ k) t) t :=
    HasFDerivAt.fun_sum fun k _ ↦ (hφ k).hasFDerivAt.const_mul (a i k)
  have hdiff : DifferentiableAt ℝ
      (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ k s : EuclideanSpace ℝ (Fin m))) t :=
    differentiableAt_euclidean.2 fun i ↦ (hd i).differentiableAt
  rw [← det_derivMatrix]
  congr 1
  ext i j
  rw [of_apply, of_apply, derivMatrix_apply, ← hdiff.fderiv_piLp_apply, (hd i).fderiv]
  set c := ((φ · t) ⬝ᵥ S *ᵥ (fun k ↦ fderiv ℝ (φ k) t (EuclideanSpace.single j 1))) /
    ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) with hc
  have hL : (∑ k, a i k • fderiv ℝ (φ k) t) (EuclideanSpace.single j 1) =
      ∑ k, a i k * fderiv ℝ (φ k) t (EuclideanSpace.single j 1) := by simp
  have hR : (S.gradientResidualMatrix φ t)ᵀ.toEuclideanLin (a i) j =
      ∑ k, (fderiv ℝ (φ k) t (EuclideanSpace.single j 1) - c * φ k t) * a i k := by
    simp [mulVec, dotProduct, gradientResidualMatrix_apply, hc]
  rw [hL, hR, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The integrand of `TauCeti.lintegral_prod_mul_abs_det_add_mul` is measurable. -/
private theorem measurable_mul_abs_det_add_mul (r : Fin m → ℝ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : EuclideanSpace ℝ (Fin m) × (Fin m → EuclideanSpace ℝ (Fin m)) ↦
      g p.1 * ENNReal.ofReal |(Matrix.of fun i j ↦ p.2 i j + p.1 i * r j).det| :=
  (hg.comp measurable_fst).mul (continuous_abs_det_add_mul r).measurable.ennreal_ofReal

/-- Tonelli's theorem and the Gaussian density for an independent pair of a vector `u` of law
`N(0, q I)` and a matrix `z` with independent rows of law `N(0, G)`. -/
private theorem lintegral_prod_mul_abs_det_add_mul {q : ℝ} (hq : 0 < q)
    (G : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p : EuclideanSpace ℝ (Fin m) × (Fin m → EuclideanSpace ℝ (Fin m)),
        g p.1 * ENNReal.ofReal |(Matrix.of fun i j ↦ p.2 i j + p.1 i * r j).det|
        ∂(multivariateGaussian 0 (q • (1 : Matrix (Fin m) (Fin m) ℝ))).prod
          (Measure.pi fun _ ↦ multivariateGaussian 0 G) =
      ∫⁻ u, g u * (multivariateGaussianPDF 0 (q • (1 : Matrix (Fin m) (Fin m) ℝ)) u *
        ∫⁻ z : Fin m → EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i * r j).det|
          ∂Measure.pi fun _ ↦ multivariateGaussian 0 G) := by
  have hm := measurable_mul_abs_det_add_mul r hg
  rw [lintegral_prod _ hm.aemeasurable, multivariateGaussian_eq_withDensity (PosDef.one.smul hq),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _)
      hm.lintegral_prod_right']
  refine lintegral_congr fun u ↦ ?_
  have hu : Measurable fun z : Fin m → EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal |(Matrix.of fun i j ↦ z i j + u i * r j).det| :=
    ((continuous_abs_det_add_mul r).comp (Continuous.prodMk_right u)).measurable.ennreal_ofReal
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ hu, mul_left_comm]

/-- **The Kac–Rice kernel of a Gaussian system.** Let `A 0, …, A (m - 1)` be independent centred
Gaussian vectors with covariance `S`, let the functions `φ k` be differentiable at `t`, and let the
values of the random map `X s = (∑ k, A i k * φ k s)ᵢ` have positive variance at `t`. Then for
every measurable `g ≥ 0`, `E[g(X t) |det DX(t)|] = ∫ g(u) kacRiceKernel S φ t u du`. -/
theorem lintegral_mul_abs_det_fderiv_eq_lintegral_mul_kacRiceKernel (hS : S.PosSemidef)
    (hA : ∀ i, HasLaw (A i) (multivariateGaussian 0 S) P) (hind : iIndepFun A P)
    (hφ : ∀ k, DifferentiableAt ℝ (φ k) t) (hq : 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t))
    {g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ k t) * ENNReal.ofReal |(fderiv ℝ
        (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, A i ω k * φ k s : EuclideanSpace ℝ (Fin m)))
          t).det| ∂P =
      ∫⁻ u, g u * S.kacRiceKernel φ t u := by
  have := hind.isProbabilityMeasure
  have hlaw := (indepFun_values_residuals hS hA hind hq.ne').hasLaw_prod
    (hasLaw_values hS hA hind (φ · t)) (hasLaw_residuals hS hA hind hq.ne')
  simp_rw [det_fderiv_eq_det_residuals hφ S, kacRiceKernel_def]
  rw [← lintegral_prod_mul_abs_det_add_mul hq _ _ hg]
  exact hlaw.lintegral_comp (measurable_mul_abs_det_add_mul _ hg).aemeasurable

end TauCeti
