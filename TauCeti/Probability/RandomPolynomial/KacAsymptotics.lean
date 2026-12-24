/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The logarithmic asymptotics of Kac's zero intensity

For a polynomial `∑ i ≤ n, aᵢ tⁱ` with independent standard normal coefficients, Kac's formula
gives the density of its real zeros as
`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}` (`TauCeti.kacIntensity`),
and the mean number of real zeros as `4 ∫₀¹ ρₙ`. This file proves the deterministic half of the
asymptotics of that mean: `4 ∫₀¹ ρₙ − (2/π) log n` tends to the constant
`C₁ = (2/π) (log 2 + ∫₀^∞ ((1/x² − 1/sinh² x)^{1/2} − 1/(x + 1)) dx)`
(`TauCeti.kacConstant`). Combined with Kac's formula, which is not proved here, this gives the
statement that the mean number of real zeros is `(2/π) log n + C₁ + o(1)`.

## Main results

* `TauCeti.kacIntensity_eq_sqrt_sum`: away from `t = 0, ±1`, the radicand of `ρₙ` is the
  Gram expression `(P R − Q²)/(t² P²)` of the moment sums `P = ∑ t^{2i}`, `Q = ∑ i t^{2i}` and
  `R = ∑ i² t^{2i}`.
* `TauCeti.kacIntensity_le`: `ρₙ(t) ≤ n/π` for `|t| < 1`.
* `TauCeti.integrableOn_kacConstant_integrand`: the integral defining `C₁` converges absolutely.
* `TauCeti.tendsto_four_mul_integral_kacIntensity_sub_log`: `4 ∫₀¹ ρₙ − (2/π) log n → C₁`.

## Implementation notes

The proof is by dominated convergence rather than by the asymptotic series of the source. After
the substitution `t = 1 − x/n`, the rescaled intensity `hₙ(x) = (π/n) ρₙ(1 − x/n)` on `(0, n)`
converges to `(1/x² − 1/sinh² x)^{1/2}/2`. It is compared with
`bₙ(x) = ((x + 1)⁻¹ + (2n − x)⁻¹)/2`, whose integral over `(0, n)` is `(log (n + 1) + log 2)/2`.
The difference `hₙ − bₙ` is dominated by `2/(1 + x²) + c e^{−x}`: on `(0, 1)` because
`0 ≤ hₙ ≤ 1` (the Gram expression bounds `π ρₙ` by `n`), and on `[1, n)` because
`π ρₙ = (A² − D²)^{1/2}` with `A = 1/(1 − t²)` and `D = (n + 1) tⁿ/(1 − t^{2n+2})`, so that
`0 ≤ A − π ρₙ ≤ D`, `D/n ≤ c e^{−x}`, and `A/n − bₙ = (1/x − 1/(x + 1))/2`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Bull. Amer. Math. Soc. (N.S.) 32 (1995), 1–37, Theorem 2.2 and equation (3).
-/

public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set

namespace TauCeti

/-- Kac's zero intensity
`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}`, which Kac's formula
identifies with the density of the real zeros of a polynomial of degree `n` with independent
standard normal coefficients. At `t = ±1` both denominators vanish and the value is `0`, a junk
value on a null set. -/
def kacIntensity (n : ℕ) (t : ℝ) : ℝ :=
  √(1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) / π

/-- The constant `C₁ = (2/π) (log 2 + ∫₀^∞ ((1/x² − 1/sinh² x)^{1/2} − 1/(x + 1)) dx)` of the
asymptotics of the mean number of real zeros of Kac polynomials. The integrand is integrable
(`TauCeti.integrableOn_kacConstant_integrand`). -/
def kacConstant : ℝ :=
  2 / π * (log 2 + ∫ x in Ioi (0 : ℝ), (√(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / (x + 1)))

/-! ### The radicand as a Gram expression -/

/-- The radicand of Kac's intensity, `π² ρₙ(t)²`. -/
private def kacRadicand (n : ℕ) (t : ℝ) : ℝ :=
  1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2

private lemma kacIntensity_eq (n : ℕ) (t : ℝ) : kacIntensity n t = √(kacRadicand n t) / π := rfl

/-- The closed form of `∑ i sⁱ`, cleared of denominators. -/
private lemma one_sub_sq_mul_sum_mul_pow (n : ℕ) (s : ℝ) :
    (1 - s) ^ 2 * ∑ i ∈ range (n + 1), (i : ℝ) * s ^ i =
      s - (n + 1) * s ^ (n + 1) + n * s ^ (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- The closed form of `∑ i² sⁱ`, cleared of denominators. -/
private lemma one_sub_cube_mul_sum_sq_mul_pow (n : ℕ) (s : ℝ) :
    (1 - s) ^ 3 * ∑ i ∈ range (n + 1), (i : ℝ) ^ 2 * s ^ i =
      s + s ^ 2 - (n + 1) ^ 2 * s ^ (n + 1) + (2 * n ^ 2 + 2 * n - 1) * s ^ (n + 2) -
        n ^ 2 * s ^ (n + 3) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- The rational identity behind Kac's intensity: the radicand is `(P R − Q²)/(s P²)` for the
moment sums `P`, `Q`, `R` of the weights `sⁱ`, `s = t²`. -/
private lemma kacRadicand_eq_sum {n : ℕ} {t : ℝ} (ht₀ : t ≠ 0) (ht₁ : t ^ 2 ≠ 1) :
    kacRadicand n t =
      ((∑ i ∈ range (n + 1), (t ^ 2) ^ i) * (∑ i ∈ range (n + 1), (i : ℝ) ^ 2 * (t ^ 2) ^ i) -
        (∑ i ∈ range (n + 1), (i : ℝ) * (t ^ 2) ^ i) ^ 2) /
        (t ^ 2 * (∑ i ∈ range (n + 1), (t ^ 2) ^ i) ^ 2) := by
  set s := t ^ 2 with hs
  have hs₀ : 0 < s := by positivity
  have hs₁ : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm ht₁)
  have hpow : 1 - s ^ (n + 1) ≠ 0 := by
    intro h
    exact ht₁ ((pow_eq_one_iff_of_nonneg hs₀.le n.succ_ne_zero).mp (sub_eq_zero.mp h).symm)
  have hP := mul_neg_geom_sum s (n + 1)
  have hQ := one_sub_sq_mul_sum_mul_pow n s
  have hR := one_sub_cube_mul_sum_sq_mul_pow n s
  replace hP := eq_div_of_mul_eq hs₁ ((mul_comm _ _).trans hP)
  replace hQ := eq_div_of_mul_eq (pow_ne_zero 2 hs₁) ((mul_comm _ _).trans hQ)
  replace hR := eq_div_of_mul_eq (pow_ne_zero 3 hs₁) ((mul_comm _ _).trans hR)
  rw [hP, hQ, hR, kacRadicand, pow_mul, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, ← hs]
  field_simp
  ring

/-- `Q² ≤ P R`, by the Cauchy–Schwarz inequality. -/
private lemma sq_sum_mul_pow_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ i ∈ range (n + 1), (i : ℝ) * s ^ i) ^ 2 ≤
      (∑ i ∈ range (n + 1), s ^ i) * ∑ i ∈ range (n + 1), (i : ℝ) ^ 2 * s ^ i :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by ring_nf; rfl)

/-- `R ≤ n² s P`: the derivative of the curve `(tⁱ)ᵢ` is at most `n / t` times the curve. -/
private lemma sum_sq_mul_pow_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i ∈ range (n + 1), (i : ℝ) ^ 2 * s ^ i ≤ n ^ 2 * s * ∑ i ∈ range (n + 1), s ^ i := by
  rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    pow_zero, mul_one, add_zero]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi ↦ ?_) (by positivity)
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
  have hsq : ((i : ℝ) + 1) ^ 2 ≤ n ^ 2 := by gcongr
  calc ((i + 1 : ℕ) : ℝ) ^ 2 * s ^ (i + 1) = ((i : ℝ) + 1) ^ 2 * s * s ^ i := by push_cast; ring
    _ ≤ n ^ 2 * s * s ^ i := by gcongr

/-- On `(-1, 1)` the radicand lies in `[0, n²]`. -/
private lemma kacRadicand_nonneg_and_le {n : ℕ} {t : ℝ} (ht : |t| < 1) :
    0 ≤ kacRadicand n t ∧ kacRadicand n t ≤ n ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht₀
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp [kacRadicand]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp [kacRadicand, hn.ne', this]
  have ht₁ : t ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have hs : 0 < t ^ 2 := by positivity
  have hP : 0 < ∑ i ∈ range (n + 1), (t ^ 2) ^ i :=
    sum_pos (fun _ _ ↦ by positivity) nonempty_range_add_one
  rw [kacRadicand_eq_sum ht₀ ht₁.ne]
  refine ⟨div_nonneg (sub_nonneg.mpr (sq_sum_mul_pow_le n hs.le)) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have := sum_sq_mul_pow_le n hs.le
  nlinarith [sq_nonneg (∑ i ∈ range (n + 1), (i : ℝ) * (t ^ 2) ^ i)]

/-- Away from `t = 0` and `t = ±1`, Kac's intensity is `π⁻¹ ((P R − Q²)/(t² P²))^{1/2}`, where
`P = ∑ t^{2i}`, `Q = ∑ i t^{2i}` and `R = ∑ i² t^{2i}`, `i ≤ n`. For the curve `v = (tⁱ)ᵢ` the
radicand is `(|v|² |v′|² − ⟨v, v′⟩²)/|v|⁴`, the Gram expression of `v` and `v′` divided by
`|v|⁴`, which is the squared speed of `v/|v|`. -/
theorem kacIntensity_eq_sqrt_sum {n : ℕ} {t : ℝ} (ht₀ : t ≠ 0) (ht₁ : t ^ 2 ≠ 1) :
    kacIntensity n t =
      √(((∑ i ∈ range (n + 1), (t ^ 2) ^ i) *
            (∑ i ∈ range (n + 1), (i : ℝ) ^ 2 * (t ^ 2) ^ i) -
          (∑ i ∈ range (n + 1), (i : ℝ) * (t ^ 2) ^ i) ^ 2) /
        (t ^ 2 * (∑ i ∈ range (n + 1), (t ^ 2) ^ i) ^ 2)) / π := by
  rw [kacIntensity_eq, kacRadicand_eq_sum ht₀ ht₁]

/-! ### Elementary properties of Kac's intensity -/

/-- Kac's intensity is nonnegative. -/
theorem kacIntensity_nonneg (n : ℕ) (t : ℝ) : 0 ≤ kacIntensity n t := by
  rw [kacIntensity]; positivity

/-- On `(-1, 1)` Kac's intensity is at most `n / π`. -/
theorem kacIntensity_le {n : ℕ} {t : ℝ} (ht : |t| < 1) : kacIntensity n t ≤ n / π := by
  rw [kacIntensity_eq]
  gcongr
  exact sqrt_le_left (Nat.cast_nonneg n) |>.mpr (kacRadicand_nonneg_and_le ht).2

/-- Kac's intensity is measurable. -/
theorem measurable_kacIntensity (n : ℕ) : Measurable (kacIntensity n) := by
  unfold kacIntensity; fun_prop

/-! ### The rescaled intensity and its comparison function -/

/-- The rescaled intensity `hₙ(x) = (π/n) ρₙ(1 − x/n)`, so that `π ∫₀¹ ρₙ = ∫₀ⁿ hₙ`. -/
private def kacRescaled (n : ℕ) (x : ℝ) : ℝ := π / n * kacIntensity n (1 - x / n)

/-- The comparison function `bₙ(x) = ((x + 1)⁻¹ + (2n − x)⁻¹)/2`, with the same growth as `hₙ`
and an explicit integral over `(0, n)`. -/
private def kacComparison (n : ℕ) (x : ℝ) : ℝ := ((x + 1)⁻¹ + (2 * n - x)⁻¹) / 2

/-- The substitution `t = 1 − x/n`. -/
private lemma integral_kacRescaled {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..n, kacRescaled n x = π * ∫ t in (0 : ℝ)..1, kacIntensity n t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [kacRescaled, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_div _ hn', div_self hn', sub_self, zero_div, sub_zero,
    smul_eq_mul]
  field_simp

/-- The two terms of `kacComparison n` are interval integrable on `[0, n]`. -/
private lemma intervalIntegrable_kacComparison_aux {n : ℕ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x : ℝ ↦ (x + 1)⁻¹) volume 0 n ∧
      IntervalIntegrable (fun x : ℝ ↦ (2 * n - x)⁻¹) volume 0 n := by
  have hn' : (0 : ℝ) < n := by positivity
  constructor
  · have hc : ContinuousOn (fun x : ℝ ↦ x + 1) (uIcc 0 n) := by fun_prop
    refine (hc.inv₀ fun x hx ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hn'.le] at hx
    exact (by linarith [hx.1] : (0 : ℝ) < x + 1).ne'
  · have hc : ContinuousOn (fun x : ℝ ↦ 2 * (n : ℝ) - x) (uIcc 0 n) := by fun_prop
    refine (hc.inv₀ fun x hx ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hn'.le] at hx
    exact (by linarith [hx.2] : (0 : ℝ) < 2 * n - x).ne'

private lemma intervalIntegrable_kacComparison {n : ℕ} (hn : n ≠ 0) :
    IntervalIntegrable (kacComparison n) volume 0 n :=
  ((intervalIntegrable_kacComparison_aux hn).1.add
    (intervalIntegrable_kacComparison_aux hn).2).div_const 2

private lemma integral_kacComparison {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..n, kacComparison n x = (log (n + 1) + log 2) / 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨h1, h2⟩ := intervalIntegrable_kacComparison_aux hn
  simp only [kacComparison, intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x⁻¹),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x⁻¹)]
  rw [integral_inv_of_pos (by norm_num) (by linarith), integral_inv_of_pos (by linarith)
    (by linarith)]
  congr 2
  · simp
  · congr 1; field_simp; ring

/-- On `(0, n]` the rescaled intensity lies in `[0, 1]`. -/
private lemma kacRescaled_nonneg_and_le_one {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx₀ : 0 < x)
    (hxn : x ≤ n) : 0 ≤ kacRescaled n x ∧ kacRescaled n x ≤ 1 := by
  have hn' : (0 : ℝ) < n := by positivity
  have ht : |1 - x / n| < 1 := by
    rw [abs_lt]; constructor
    · have : x / n ≤ 1 := (div_le_one hn').mpr hxn
      linarith
    · have : 0 < x / n := by positivity
      linarith
  refine ⟨mul_nonneg (by positivity) (kacIntensity_nonneg _ _), ?_⟩
  calc kacRescaled n x ≤ π / n * (n / π) := by
        rw [kacRescaled]; gcongr; exact kacIntensity_le ht
    _ = 1 := by field_simp

/-- On `[0, n]` the comparison function lies in `[0, 1]`. -/
private lemma kacComparison_nonneg_and_le_one {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx₀ : 0 ≤ x)
    (hxn : x ≤ n) : 0 ≤ kacComparison n x ∧ kacComparison n x ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 : (x + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2 : (2 * n - x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1' : 0 ≤ (x + 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2' : 0 ≤ (2 * n - x)⁻¹ := inv_nonneg.mpr (by linarith)
  constructor <;> rw [kacComparison] <;> linarith

/-- The rescaled radicand `ρₙ(1 − x/n)² π²/n²` is `(A/n)² − (D/n)²` with `A = 1/(1 − t²)` and
`D = (n + 1) tⁿ/(1 − t^{2n+2})`, `t = 1 − x/n`, where `A/n = (x⁻¹ + (2n − x)⁻¹)/2`. -/
private lemma sq_sub_sq_eq_kacRadicand {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx₀ : 0 < x)
    (hxn : x < n) :
    ((x⁻¹ + (2 * n - x)⁻¹) / 2) ^ 2 -
        ((1 + 1 / n) * ((1 - x / n) ^ n / (1 - (1 - x / n) ^ (2 * n + 2)))) ^ 2 =
      kacRadicand n (1 - x / n) / n ^ 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  set t := 1 - x / n with ht
  have ht₀ : 0 < t := by rw [ht, sub_pos, div_lt_one hn']; exact hxn
  have ht₁ : t < 1 := by rw [ht]; linarith [div_pos hx₀ hn']
  have h2 : 1 - t ^ 2 = x * (2 * n - x) / n ^ 2 := by rw [ht]; field_simp; ring
  have h3 : 1 - t ^ (2 * n + 2) ≠ 0 := by
    have : t ^ (2 * n + 2) < 1 := pow_lt_one₀ ht₀.le ht₁ (by omega)
    linarith
  have hx2 : 2 * (n : ℝ) - x ≠ 0 := by linarith
  rw [kacRadicand, h2, show t ^ (2 * n) = (t ^ n) ^ 2 by ring]
  field_simp
  ring

private lemma kacRescaled_eq_sqrt {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx₀ : 0 < x) (hxn : x < n) :
    kacRescaled n x = √(((x⁻¹ + (2 * n - x)⁻¹) / 2) ^ 2 -
        ((1 + 1 / n) * ((1 - x / n) ^ n / (1 - (1 - x / n) ^ (2 * n + 2)))) ^ 2) := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [sq_sub_sq_eq_kacRadicand hn hx₀ hxn, sqrt_div' _ (by positivity), sqrt_sq hn'.le,
    kacRescaled, kacIntensity_eq]
  field_simp

/-- For `1 ≤ x < n`, the term `D/n` of `kacRescaled_eq_sqrt` decays exponentially in `x`. -/
private lemma kacDecay_nonneg_and_le {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx₁ : 1 ≤ x) (hxn : x < n) :
    0 ≤ (1 + 1 / n) * ((1 - x / n) ^ n / (1 - (1 - x / n) ^ (2 * n + 2))) ∧
      (1 + 1 / n) * ((1 - x / n) ^ n / (1 - (1 - x / n) ^ (2 * n + 2))) ≤
        2 / (1 - exp (-2)) * exp (-x) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  set t := 1 - x / n with ht
  have ht₀ : 0 < t := by rw [ht, sub_pos, div_lt_one (by linarith)]; exact hxn
  have ht₁ : t ≤ 1 := by
    rw [ht]; linarith [div_pos (by linarith : 0 < x) (by linarith : 0 < (n : ℝ))]
  have htn : t ^ n ≤ exp (-x) := one_sub_div_pow_le_exp_neg hxn.le
  have he2 : exp (-2) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hpow : t ^ (2 * n + 2) ≤ exp (-2) := by
    calc t ^ (2 * n + 2) = (t ^ n) ^ 2 * t ^ 2 := by ring
      _ ≤ exp (-x) ^ 2 * 1 := by
          gcongr
          exact pow_le_one₀ ht₀.le ht₁
      _ = exp (-(2 * x)) := by rw [mul_one, ← exp_natCast_mul]; push_cast; ring_nf
      _ ≤ exp (-2) := exp_le_exp.mpr (by linarith)
  have hden : 0 < 1 - t ^ (2 * n + 2) := by linarith
  have h1 : 1 + 1 / (n : ℝ) ≤ 2 := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn'
    linarith
  have h2 : t ^ n / (1 - t ^ (2 * n + 2)) ≤ exp (-x) / (1 - exp (-2)) := by gcongr
  refine ⟨by positivity, ?_⟩
  calc (1 + 1 / n) * (t ^ n / (1 - t ^ (2 * n + 2))) ≤ 2 * (exp (-x) / (1 - exp (-2))) := by
        gcongr
    _ = _ := by ring

/-- For `1 ≤ x < n`, the difference `hₙ − bₙ` is at most `c e^{−x} + (1 + x²)⁻¹`: the
rescaled intensity `√((A/n)² − (D/n)²)` differs from `A/n` by at most `D/n`, and
`A/n − bₙ = (x⁻¹ − (x + 1)⁻¹)/2`. -/
private lemma abs_kacRescaled_sub_kacComparison_le {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx₁ : 1 ≤ x)
    (hxn : x < n) :
    |kacRescaled n x - kacComparison n x| ≤
      2 / (1 - exp (-2)) * exp (-x) + (1 + x ^ 2)⁻¹ := by
  have hn' : (0 : ℝ) < n := by positivity
  have hx₀ : 0 < x := by linarith
  obtain ⟨hd₀, hd₁⟩ := kacDecay_nonneg_and_le hn hx₁ hxn
  set a := (x⁻¹ + (2 * n - x)⁻¹) / 2 with ha
  set d := (1 + 1 / n) * ((1 - x / n) ^ n / (1 - (1 - x / n) ^ (2 * n + 2))) with hd
  have hrad : 0 ≤ a ^ 2 - d ^ 2 := by
    rw [ha, hd, sq_sub_sq_eq_kacRadicand hn hx₀ hxn]
    have : |1 - x / n| < 1 := by
      rw [abs_lt]; constructor
      · linarith [(div_le_one hn').mpr hxn.le]
      · linarith [div_pos hx₀ hn']
    exact div_nonneg (kacRadicand_nonneg_and_le this).1 (by positivity)
  have ha₀ : 0 ≤ a := by
    rw [ha]; have : 0 < 2 * (n : ℝ) - x := by linarith
    positivity
  have hda : d ≤ a := (sq_le_sq₀ hd₀ ha₀).mp (by linarith)
  -- `a - d ≤ √(a² - d²) ≤ a`
  have hsqrt₁ : a - d ≤ √(a ^ 2 - d ^ 2) := (le_sqrt (by linarith) hrad).mpr (by nlinarith)
  have hsqrt₂ : √(a ^ 2 - d ^ 2) ≤ a := (sqrt_le_left ha₀).mpr (by nlinarith)
  -- `0 ≤ a - bₙ ≤ (1 + x²)⁻¹`
  have hab : a - kacComparison n x = (x⁻¹ - (x + 1)⁻¹) / 2 := by
    rw [ha, kacComparison]; ring
  have hab' : (x⁻¹ - (x + 1)⁻¹) / 2 ≤ (1 + x ^ 2)⁻¹ := by
    rw [inv_sub_inv hx₀.ne' (by linarith), div_div, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  have hab₀ : 0 ≤ (x⁻¹ - (x + 1)⁻¹) / 2 := by
    have : (x + 1)⁻¹ ≤ x⁻¹ := inv_anti₀ hx₀ (by linarith)
    linarith
  rw [kacRescaled_eq_sqrt hn hx₀ hxn, ← ha, ← hd, abs_le]
  constructor <;> linarith

/-! ### Pointwise limits -/

/-- The limit of `(A/n)² − (D/n)²` is `(1/x² − 1/sinh² x)/4`. -/
private lemma sq_sub_sq_exp_eq {x : ℝ} (hx : 0 < x) :
    (x⁻¹ / 2) ^ 2 - (exp (-x) / (1 - exp (-x) ^ 2)) ^ 2 = (1 / x ^ 2 - 1 / sinh x ^ 2) / 4 := by
  have he : 1 < exp x := one_lt_exp_iff.mpr hx
  have : exp x ^ 2 - 1 ≠ 0 := by nlinarith
  rw [sinh_eq, exp_neg]
  field_simp
  ring

private lemma tendsto_add_inv_two_mul_sub_div_two (c x : ℝ) :
    Tendsto (fun n : ℕ ↦ (c + (2 * (n : ℝ) - x)⁻¹) / 2) atTop (𝓝 (c / 2)) := by
  have h : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  simpa using (h.const_add c).div_const 2

/-- The rescaled intensity converges to `(1/x² − 1/sinh² x)^{1/2}/2`. -/
private lemma tendsto_kacRescaled {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ kacRescaled n x) atTop (𝓝 (√(1 / x ^ 2 - 1 / sinh x ^ 2) / 2)) := by
  have hx0 : Tendsto (fun n : ℕ ↦ x / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat x
  have hexp : Tendsto (fun n : ℕ ↦ (1 - x / n) ^ n) atTop (𝓝 (exp (-x))) :=
    (tendsto_one_add_div_pow_exp (-x)).congr fun n ↦ by ring
  have h1 : Tendsto (fun n : ℕ ↦ 1 - x / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hx0
  have hpow : Tendsto (fun n : ℕ ↦ (1 - x / n) ^ (2 * n + 2)) atTop (𝓝 (exp (-x) ^ 2)) := by
    have := (hexp.pow 2).mul (h1.pow 2)
    rw [one_pow, mul_one] at this
    exact this.congr fun n ↦ by ring
  have hne : 1 - exp (-x) ^ 2 ≠ 0 := by
    have : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
    have : 0 < exp (-x) := exp_pos _
    nlinarith
  have hd := (tendsto_one_div_atTop_nhds_zero_nat.const_add 1).mul
    (hexp.div (tendsto_const_nhds.sub hpow) hne)
  have hlim := (((tendsto_add_inv_two_mul_sub_div_two x⁻¹ x).pow 2).sub (hd.pow 2)).sqrt
  rw [add_zero, one_mul, sq_sub_sq_exp_eq hx, sqrt_div' _ (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (⌈x⌉₊ + 1)] with n hn
  have hn0 : n ≠ 0 := by omega
  have hxn : x < n := (Nat.le_ceil x).trans_lt (by exact_mod_cast (show ⌈x⌉₊ < n by omega))
  rw [kacRescaled_eq_sqrt hn0 hx hxn, Pi.div_apply]

/-! ### Dominated convergence -/

/-- The integrable majorant of the dominated convergence argument. -/
private def kacMajorant (x : ℝ) : ℝ := 2 * (1 + x ^ 2)⁻¹ + 2 / (1 - exp (-2)) * exp (-x)

private lemma integrableOn_kacMajorant : IntegrableOn kacMajorant (Ioi 0) := by
  have he : IntegrableOn (fun x : ℝ ↦ exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 zero_lt_one
  exact (integrable_inv_one_add_sq.integrableOn.const_mul 2).add (he.const_mul _)

/-- The difference `hₙ − bₙ`, cut off at `n`, is dominated by `kacMajorant`. -/
private lemma abs_indicator_le_kacMajorant {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    |(Iio (n : ℝ)).indicator (fun y ↦ kacRescaled n y - kacComparison n y) x| ≤
      kacMajorant x := by
  have he : 0 ≤ 2 / (1 - exp (-2)) * exp (-x) := by
    have : exp (-2) < 1 := exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - exp (-2) := by linarith
    positivity
  have hq : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  by_cases hxn : x < n
  · rw [indicator_of_mem hxn]
    rcases lt_or_ge x 1 with hx₁ | hx₁
    · have h := kacRescaled_nonneg_and_le_one hn hx hxn.le
      have h' := kacComparison_nonneg_and_le_one hn hx.le hxn.le
      have h1 : 1 ≤ 2 * (1 + x ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; nlinarith
      rw [kacMajorant, abs_le]; constructor <;> linarith
    · have := abs_kacRescaled_sub_kacComparison_le hn hx₁ hxn
      rw [kacMajorant]; linarith
  · rw [indicator_of_notMem hxn, abs_zero, kacMajorant]; linarith

/-- The difference `hₙ − bₙ`, cut off at `n`, converges pointwise to half the integrand of
`kacConstant`. -/
private lemma tendsto_indicator_kacRescaled_sub_kacComparison {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
        (Iio (n : ℝ)).indicator (fun y ↦ kacRescaled n y - kacComparison n y) x) atTop
      (𝓝 ((√(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / (x + 1)) / 2)) := by
  have h := (tendsto_kacRescaled hx).sub (tendsto_add_inv_two_mul_sub_div_two (x + 1)⁻¹ x)
  rw [← sub_div, ← one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈x⌉₊] with n hn
  have hxn : x < n := (Nat.le_ceil x).trans_lt (by exact_mod_cast hn)
  rw [indicator_of_mem (Set.mem_Iio.mpr hxn), kacComparison, one_div]

/-- Half the integrand of `kacConstant` is dominated by `kacMajorant`. -/
private lemma abs_kacConstant_integrand_le {x : ℝ} (hx : 0 < x) :
    |(√(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / (x + 1)) / 2| ≤ kacMajorant x :=
  le_of_tendsto ((tendsto_indicator_kacRescaled_sub_kacComparison hx).abs)
    ((eventually_ne_atTop 0).mono fun _ hn ↦ abs_indicator_le_kacMajorant hn hx)

/-- The integrand `(1/x² − 1/sinh² x)^{1/2} − 1/(x + 1)` of `kacConstant` is integrable on
`(0, ∞)`: it is bounded near `0` and `O(1/x²)` at infinity. -/
theorem integrableOn_kacConstant_integrand :
    IntegrableOn (fun x : ℝ ↦ √(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / (x + 1)) (Ioi 0) := by
  have hm : Measurable fun x : ℝ ↦ √(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / (x + 1) := by fun_prop
  refine Integrable.mono' (integrableOn_kacMajorant.const_mul 2) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦ ?_))
  have := abs_kacConstant_integrand_le hx
  rw [abs_div, abs_two, div_le_iff₀ two_pos] at this
  rw [Real.norm_eq_abs]; linarith

/-- Dominated convergence for the difference `hₙ − bₙ`. -/
private lemma tendsto_integral_indicator :
    Tendsto (fun n : ℕ ↦ ∫ x in Ioi 0,
        (Iio (n : ℝ)).indicator (fun y ↦ kacRescaled n y - kacComparison n y) x) atTop
      (𝓝 (∫ x in Ioi 0, (√(1 / x ^ 2 - 1 / sinh x ^ 2) - 1 / (x + 1)) / 2)) := by
  refine tendsto_integral_filter_of_dominated_convergence kacMajorant
    (.of_forall fun n ↦ ?_) ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    integrableOn_kacMajorant ?_
  · refine (Measurable.indicator ?_ measurableSet_Iio).aestronglyMeasurable
    unfold kacRescaled kacComparison
    have := measurable_kacIntensity n
    fun_prop
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun x hx ↦ abs_indicator_le_kacMajorant hn hx)
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun x hx ↦ tendsto_indicator_kacRescaled_sub_kacComparison hx)

/-! ### The asymptotics -/

private lemma intervalIntegrable_kacRescaled {n : ℕ} (hn : n ≠ 0) :
    IntervalIntegrable (kacRescaled n) volume 0 n := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hn'.le]
  have hm : Measurable (kacRescaled n) := by
    unfold kacRescaled
    have := measurable_kacIntensity n
    fun_prop
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ))) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx ↦ ?_))
  have := kacRescaled_nonneg_and_le_one hn hx.1 hx.2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- The mean `4 ∫₀¹ ρₙ`, less `(2/π) log n`, in terms of the integral of `hₙ − bₙ`. -/
private lemma four_mul_integral_kacIntensity_sub_log_eq {n : ℕ} (hn : n ≠ 0) :
    4 * (∫ t in (0 : ℝ)..1, kacIntensity n t) - 2 / π * log n =
      4 / π * ((∫ x in Ioi 0,
          (Iio (n : ℝ)).indicator (fun y ↦ kacRescaled n y - kacComparison n y) x) +
        (log (n + 1) - log n) / 2 + log 2 / 2) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hsplit : ∫ x in Ioi 0,
      (Iio (n : ℝ)).indicator (fun y ↦ kacRescaled n y - kacComparison n y) x =
        (∫ x in (0 : ℝ)..n, kacRescaled n x) - ∫ x in (0 : ℝ)..n, kacComparison n x := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hn'.le,
      intervalIntegral.integral_sub (intervalIntegrable_kacRescaled hn)
        (intervalIntegrable_kacComparison hn)]
  have hπ := integral_kacRescaled hn
  rw [hsplit, integral_kacComparison hn]
  have : ∫ t in (0 : ℝ)..1, kacIntensity n t = π⁻¹ * ∫ x in (0 : ℝ)..n, kacRescaled n x := by
    rw [hπ]; field_simp
  rw [this]
  field_simp
  ring

/-- **The asymptotics of Kac's intensity**: `4 ∫₀¹ ρₙ − (2/π) log n` tends to
`C₁ = kacConstant`. Kac's formula identifies `4 ∫₀¹ ρₙ` with the mean number `E Nₙ` of real
zeros of a polynomial of degree `n` with independent standard normal coefficients; together
with it this gives `E Nₙ = (2/π) log n + C₁ + o(1)` (Edelman–Kostlan, Theorem 2.2). -/
theorem tendsto_four_mul_integral_kacIntensity_sub_log :
    Tendsto (fun n : ℕ ↦ 4 * (∫ t in (0 : ℝ)..1, kacIntensity n t) - 2 / π * log n) atTop
      (𝓝 kacConstant) := by
  have h := ((tendsto_integral_indicator.add
    (tendsto_log_nat_add_one_sub_log.div_const 2)).add_const (log 2 / 2)).const_mul (4 / π)
  rw [integral_div, zero_div, add_zero] at h
  convert h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
    (four_mul_integral_kacIntensity_sub_log_eq hn).symm) using 2
  rw [kacConstant]
  ring

end TauCeti
