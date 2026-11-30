/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Harald Helfgott
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Classical inputs of the Mertens note: integrals (B1–B3)

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude,
version of 27 November 2026). This file proves the statements B1–B3 of its classical inputs,
copied verbatim (`P_a(x) = a/(a² + x²)`):

* `fourierPoissonKernel : FourierPoissonKernel` (B1): `∫ P_a(x) e^{-2πixξ} dx = π e^{-2πa|ξ|}`.
  The Fourier transform of `ξ ↦ e^{-2πa|ξ|}` is `P_a/π`, computed directly
  (`fourier_expNegAbs`); Fourier inversion (`MeasureTheory.Integrable.fourier_fourierInv_eq`)
  then gives B1.
* `integralPoissonSqrt : IntegralPoissonSqrt` (B2): `∫ P_a(v) √|v| dv = 2 ∫_0^∞ P_a(v) √v dv`
  (Mathlib's `integral_comp_abs`). The substitutions `v = ay` and `y = w²` reduce this to
  `∫_0^∞ w² dw/(1 + w⁴) = π/(2√2)` (`integral_sq_div_one_add_pow_four`), which follows from an
  explicit antiderivative (`quarticPrimitive`).
* `besselBound : BesselBound` (B3): `∫_0^{2π} e^{x cos θ} dθ = ∑_k (x^k/k!) ∫_0^{2π} cos^k θ dθ`
  by dominated convergence (`hasSum_integral_exp_mul_cos`). Mathlib's reduction formula
  `integral_cos_pow` gives `∫_0^{2π} cos^{2m+1} = 0` and `∫_0^{2π} cos^{2m} = 2π (2m)!/(4^m (m!)²)`.
  So the left side of B3 is `∑_m (x²/4)^m/(m!)² ≤ ∑_m (x²/4)^m/m! = e^{x²/4}`.

## AI usage

This file was written by Claude (Anthropic) in November 2026. It compiles, but has not been
reviewed by a human.
-/

@[expose] public section

open Real Complex MeasureTheory Set Filter Topology FourierTransform
open scoped Nat

noncomputable section

namespace MertensNote.Inputs

/-! ## B. Integrals -/

/-- **B1. The Fourier transform of the Poisson kernel** (proof of Lemma 2.1): for `a > 0` and real
`ξ`, `∫ P_a(x) e^{-2πixξ} dx = π e^{-2πa|ξ|}`. -/
def FourierPoissonKernel : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ξ : ℝ,
    ∫ x : ℝ, ((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ) =
      ((π * Real.exp (-2 * π * a * |ξ|) : ℝ) : ℂ)

/-! ### B1 -/

/-- `ξ ↦ e^{-2πa|ξ|}`, complex-valued. -/
def expNegAbs (a ξ : ℝ) : ℂ := ((Real.exp (-2 * π * a * |ξ|) : ℝ) : ℂ)

theorem integrable_expNegAbs {a : ℝ} (ha : 0 < a) : Integrable (expNegAbs a) := by
  have hc : 0 < 2 * π * a := by positivity
  have h1 : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-2 * π * a * |ξ|)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (show (0 : ℝ) < ξ from hξ)]
    ring_nf
  have h2 : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-2 * π * a * |ξ|)) (Iio 0) := by
    have := (exp_neg_integrableOn_Ioi 0 hc).comp_neg
    rw [neg_Ioi, neg_zero] at this
    refine this.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Iio
    rw [abs_of_neg (show ξ < 0 from hξ)]
    ring_nf
  have h : Integrable (fun ξ : ℝ ↦ Real.exp (-2 * π * a * |ξ|)) := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact h2.union ((integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun ξ : ℝ ↦ Real.exp (-2 * π * a * |ξ|))).2 h1)
  exact h.ofReal

theorem continuous_expNegAbs (a : ℝ) : Continuous (expNegAbs a) := by
  unfold expNegAbs
  fun_prop

theorem re_neg_two_pi_mul_add {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (-(2 * π : ℂ) * (a + x * I)).re < 0 := by
  have : (-(2 * π : ℂ) * (a + x * I)).re = -(2 * π * a) := by simp
  rw [this]
  have := Real.pi_pos
  nlinarith

theorem re_neg_two_pi_mul_sub {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (-(2 * π : ℂ) * (a - x * I)).re < 0 := by
  have : (-(2 * π : ℂ) * (a - x * I)).re = -(2 * π * a) := by simp
  rw [this]
  have := Real.pi_pos
  nlinarith

theorem neg_one_div_add_neg_one_div {a : ℝ} (ha : 0 < a) (x : ℝ) :
    -1 / (-(2 * π : ℂ) * (a + x * I)) + -1 / (-(2 * π : ℂ) * (a - x * I)) =
      ((a / (π * (a ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (a : ℂ) + x * I ≠ 0 := fun h ↦ by simpa [ha.ne'] using congrArg re h
  have h2 : (a : ℂ) - x * I ≠ 0 := fun h ↦ by simpa [ha.ne'] using congrArg re h
  have h3 : ((a : ℂ) ^ 2 + (x : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < a ^ 2 + x ^ 2 := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The (inverse) Fourier transform of `e^{-2πa|ξ|}`: `P_a(x)/π`. -/
theorem fourier_expNegAbs {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕 (expNegAbs a) x = ((a / (π * (a ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v ↦ cexp (↑(-2 * π * v * x) * I) • expNegAbs a v with hg
  have hint : Integrable g := by
    refine (integrable_expNegAbs ha).bdd_mul (c := 1) (by fun_prop) ?_
    exact Eventually.of_forall fun v ↦ by
      rw [norm_exp_ofReal_mul_I]
  have hpos : ∫ v in Ioi (0 : ℝ), g v = -1 / (-(2 * π : ℂ) * (a + x * I)) := by
    have h := integral_exp_mul_complex_Ioi (re_neg_two_pi_mul_add ha x) 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    simp only [hg, expNegAbs, smul_eq_mul, abs_of_pos (show (0 : ℝ) < v from hv)]
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hneg : ∫ v in Iic (0 : ℝ), g v = -1 / (-(2 * π : ℂ) * (a - x * I)) := by
    have h := integral_exp_mul_complex_Ioi (re_neg_two_pi_mul_sub ha x) 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
    rw [← neg_zero, ← integral_comp_neg_Ioi, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    simp only [hg, expNegAbs, smul_eq_mul, abs_neg, abs_of_pos (show (0 : ℝ) < v from hv)]
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, hpos, hneg,
    add_comm]
  exact neg_one_div_add_neg_one_div ha x

theorem integrable_fourier_expNegAbs {a : ℝ} (ha : 0 < a) : Integrable (𝓕 (expNegAbs a)) := by
  have h : 𝓕 (expNegAbs a) = fun x : ℝ ↦ (((1 / (π * a)) * (1 + (x / a) ^ 2)⁻¹ : ℝ) : ℂ) := by
    funext x
    rw [fourier_expNegAbs ha]
    congr 1
    field_simp
  rw [h]
  exact ((integrable_inv_one_add_sq.comp_div ha.ne').const_mul _).ofReal

/-- **B1** -/
theorem fourierPoissonKernel : FourierPoissonKernel := by
  intro a ha ξ
  have hinv : 𝓕⁻ (expNegAbs a) = 𝓕 (expNegAbs a) := by
    funext x
    rw [fourierInv_eq_fourier_neg, fourier_expNegAbs ha, fourier_expNegAbs ha, neg_sq]
  have h := (integrable_expNegAbs ha).fourier_fourierInv_eq (integrable_fourier_expNegAbs ha)
    (continuous_expNegAbs a).continuousAt (v := ξ)
  rw [hinv, fourier_real_eq_integral_exp_smul] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  calc ∫ x : ℝ, ((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.exp (-2 * π * I * x * ξ)
      = (π : ℂ) * ∫ v : ℝ, cexp (↑(-2 * π * v * ξ) * I) • 𝓕 (expNegAbs a) v := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        simp only [fourier_expNegAbs ha, smul_eq_mul]
        have h4 : ((π : ℂ) * ((a : ℂ) ^ 2 + (v : ℂ) ^ 2)) ≠ 0 := by
          refine mul_ne_zero hπ ?_
          have : (0 : ℝ) < a ^ 2 + v ^ 2 := by positivity
          exact_mod_cast this.ne'
        have h5 : ((a : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 := by
          have : (0 : ℝ) < a ^ 2 + v ^ 2 := by positivity
          exact_mod_cast this.ne'
        push_cast
        rw [show (-2 * π * I * v * ξ : ℂ) = (-2 * π * v * ξ) * I by ring]
        field_simp
    _ = ((π * Real.exp (-2 * π * a * |ξ|) : ℝ) : ℂ) := by
        rw [h, expNegAbs]
        push_cast
        ring

/-! ### B2 -/

/-- **B2** (proof of Proposition 2.2, (ii)): for `a > 0`, `∫ P_a(v) √|v| dv = π √(2a)`. -/
def IntegralPoissonSqrt : Prop :=
  ∀ a : ℝ, 0 < a → ∫ v : ℝ, a / (a ^ 2 + v ^ 2) * Real.sqrt |v| = π * Real.sqrt (2 * a)

/-- An antiderivative of `w²/(1 + w⁴)`:
`(√2/8) log((w² - √2w + 1)/(w² + √2w + 1)) + (√2/4)(arctan(√2w + 1) + arctan(√2w - 1))`. -/
def quarticPrimitive (w : ℝ) : ℝ :=
  √2 / 8 * (Real.log (w ^ 2 - √2 * w + 1) - Real.log (w ^ 2 + √2 * w + 1)) +
    √2 / 4 * (Real.arctan (√2 * w + 1) + Real.arctan (√2 * w - 1))

theorem sq_sub_sqrt_two_mul_add_one_pos (w : ℝ) : 0 < w ^ 2 - √2 * w + 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (w - √2 / 2)]

theorem sq_add_sqrt_two_mul_add_one_pos (w : ℝ) : 0 < w ^ 2 + √2 * w + 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (w + √2 / 2)]

theorem hasDerivAt_quarticPrimitive (w : ℝ) :
    HasDerivAt quarticPrimitive (w ^ 2 / (1 + w ^ 4)) w := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hP := sq_sub_sqrt_two_mul_add_one_pos w
  have hQ := sq_add_sqrt_two_mul_add_one_pos w
  have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 - √2 * w + 1) (2 * w - √2) w := by
    have := ((hasDerivAt_pow 2 w).sub ((hasDerivAt_id w).const_mul √2)).add_const 1
    convert this using 1
    simp
  have h2 : HasDerivAt (fun w : ℝ ↦ w ^ 2 + √2 * w + 1) (2 * w + √2) w := by
    have := ((hasDerivAt_pow 2 w).add ((hasDerivAt_id w).const_mul √2)).add_const 1
    convert this using 1
    simp
  have h3 : HasDerivAt (fun w : ℝ ↦ √2 * w + 1) √2 w := by
    simpa using ((hasDerivAt_id w).const_mul √2).add_const 1
  have h4 : HasDerivAt (fun w : ℝ ↦ √2 * w - 1) √2 w := by
    simpa using ((hasDerivAt_id w).const_mul √2).sub_const 1
  have H := (((h1.log hP.ne').sub (h2.log hQ.ne')).const_mul (√2 / 8)).add
    ((h3.arctan.add h4.arctan).const_mul (√2 / 4))
  convert H using 1
  have e3 : 1 + (√2 * w + 1) ^ 2 = 2 * (w ^ 2 + √2 * w + 1) := by linear_combination w ^ 2 * hs
  have e4 : 1 + (√2 * w - 1) ^ 2 = 2 * (w ^ 2 - √2 * w + 1) := by linear_combination w ^ 2 * hs
  have e5 : 1 + w ^ 4 = (w ^ 2 - √2 * w + 1) * (w ^ 2 + √2 * w + 1) := by
    linear_combination w ^ 2 * hs
  rw [e3, e4, e5]
  have hP' : w * (w - √2) + 1 ≠ 0 := by
    rw [show w * (w - √2) + 1 = w ^ 2 - √2 * w + 1 by ring]
    exact hP.ne'
  have hQ' : w * (w + √2) + 1 ≠ 0 := by
    rw [show w * (w + √2) + 1 = w ^ 2 + √2 * w + 1 by ring]
    exact hQ.ne'
  field_simp
  linear_combination (-32 * w ^ 2) * hs

theorem quarticPrimitive_zero : quarticPrimitive 0 = 0 := by
  simp [quarticPrimitive, Real.arctan_neg]

theorem tendsto_quarticPrimitive : Tendsto quarticPrimitive atTop (𝓝 (√2 * π / 4)) := by
  have hs0 : 0 < √2 := by positivity
  have hv : Tendsto (fun w : ℝ ↦ w⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hr : Tendsto (fun w : ℝ ↦ (1 - √2 * w⁻¹ + w⁻¹ ^ 2) / (1 + √2 * w⁻¹ + w⁻¹ ^ 2)) atTop
      (𝓝 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hv.const_mul √2)).add (hv.pow 2)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).add (hv.const_mul √2)).add (hv.pow 2))
      (by norm_num : (1 : ℝ) + √2 * 0 + 0 ^ 2 ≠ 0)
    simpa using this
  have hlog : Tendsto (fun w : ℝ ↦ Real.log (w ^ 2 - √2 * w + 1) - Real.log (w ^ 2 + √2 * w + 1))
      atTop (𝓝 0) := by
    have hl := hr.log one_ne_zero
    rw [Real.log_one] at hl
    refine hl.congr' ((eventually_gt_atTop 0).mono fun w (hw : 0 < w) ↦ ?_)
    dsimp only
    rw [← Real.log_div (sq_sub_sqrt_two_mul_add_one_pos w).ne'
      (sq_add_sqrt_two_mul_add_one_pos w).ne']
    congr 1
    have h1 : 1 + √2 * w⁻¹ + w⁻¹ ^ 2 ≠ 0 := by positivity
    have h2 := (sq_add_sqrt_two_mul_add_one_pos w).ne'
    field_simp
  have harc : ∀ c : ℝ, Tendsto (fun w : ℝ ↦ Real.arctan (√2 * w + c)) atTop (𝓝 (π / 2)) :=
    fun c ↦ (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atTop hs0))
  have h := (hlog.const_mul (√2 / 8)).add (((harc 1).add (harc (-1))).const_mul (√2 / 4))
  rw [show √2 / 8 * 0 + √2 / 4 * (π / 2 + π / 2) = √2 * π / 4 by ring] at h
  refine h.congr fun w ↦ ?_
  simp only [quarticPrimitive, sub_eq_add_neg]

/-- `∫_0^∞ w² dw/(1 + w⁴) = π/(2√2)`. -/
theorem integral_sq_div_one_add_pow_four :
    ∫ w in Ioi (0 : ℝ), w ^ 2 / (1 + w ^ 4) = √2 * π / 4 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun w _ ↦ hasDerivAt_quarticPrimitive w)
    (fun w _ ↦ by positivity) tendsto_quarticPrimitive, quarticPrimitive_zero, sub_zero]

/-- `∫_0^∞ √y dy/(1 + y²) = π/√2`, by `y = w²`. -/
theorem integral_sqrt_div_one_add_sq :
    ∫ y in Ioi (0 : ℝ), √y / (1 + y ^ 2) = √2 * π / 2 := by
  rw [← integral_comp_rpow_Ioi (fun y : ℝ ↦ √y / (1 + y ^ 2)) two_ne_zero]
  have e : ∀ x ∈ Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • (√(x ^ (2 : ℝ)) /
      (1 + (x ^ (2 : ℝ)) ^ 2)) = 2 * (x ^ 2 / (1 + x ^ 4)) := fun x (hx : 0 < x) ↦ by
    rw [smul_eq_mul, Real.rpow_two, Real.sqrt_sq hx.le, abs_two,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_sq_div_one_add_pow_four]
  ring

/-- `∫_0^∞ P_a(v) √v dv = √a π/√2`, by `v = a y`. -/
theorem integral_poisson_mul_sqrt_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ v in Ioi (0 : ℝ), a / (a ^ 2 + v ^ 2) * √v = √a * (√2 * π / 2) := by
  have h := integral_comp_mul_left_Ioi (fun v : ℝ ↦ a / (a ^ 2 + v ^ 2) * √v) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  have e : ∀ x ∈ Ioi (0 : ℝ), a / (a ^ 2 + (a * x) ^ 2) * √(a * x) =
      √a / a * (√x / (1 + x ^ 2)) := fun x _ ↦ by
    rw [Real.sqrt_mul ha.le]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_sqrt_div_one_add_sq] at h
  rw [eq_inv_mul_iff_mul_eq₀ ha.ne'] at h
  rw [← h]
  field_simp

/-- **B2** -/
theorem integralPoissonSqrt : IntegralPoissonSqrt := by
  intro a ha
  have h := integral_comp_abs (f := fun u : ℝ ↦ a / (a ^ 2 + u ^ 2) * √u)
  simp only [sq_abs] at h
  rw [h, integral_poisson_mul_sqrt_Ioi ha, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### B3 -/

/-- **B3** (proof of Lemma 3.4 (i)): for real `x`, `(1/2π) ∫₀^{2π} e^{x cos θ} dθ ≤ e^{x²/4}`
(the left side is `∑_m (x/2)^{2m}/(m!)²`). -/
def BesselBound : Prop :=
  ∀ x : ℝ, (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos θ) ≤ Real.exp (x ^ 2 / 4)

/-- `∫_0^{2π} cos^{n+2} = ((n + 1)/(n + 2)) ∫_0^{2π} cos^n`. -/
theorem integral_cos_pow_add_two (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ (n + 2) =
      (n + 1) / (n + 2) * ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ n := by
  rw [integral_cos_pow]
  simp

theorem integral_cos_pow_odd (m : ℕ) : ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ (2 * m + 1) = 0 := by
  induction m with
  | zero => simp [integral_cos]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, integral_cos_pow_add_two, ih, mul_zero]

theorem integral_cos_pow_even (m : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ (2 * m) =
      2 * π * ((2 * m)! : ℝ) / (4 ^ m * (m ! : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_cos_pow_add_two, ih]
    have h1 : ((2 * m + 2)! : ℝ) = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
      rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have h2 : ((m + 1)! : ℝ) = (m + 1) * m ! := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [h1, h2]
    push_cast
    field_simp
    ring

/-- `∫_0^{2π} e^{x cos θ} dθ = ∑_k x^k/k! ∫_0^{2π} cos^k`. -/
theorem hasSum_integral_exp_mul_cos (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / k ! * ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ k)
      (∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos θ)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun k θ ↦ (x * Real.cos θ) ^ k / k !) (f := fun θ ↦ Real.exp (x * Real.cos θ))
    (μ := volume) (a := 0) (b := 2 * π) (fun k _ ↦ |x| ^ k / k !)
    (fun k ↦ (by fun_prop : Continuous fun θ ↦ (x * Real.cos θ) ^ k / k !).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun θ _ ↦ ?_)
    (Eventually.of_forall fun θ _ ↦ Real.summable_pow_div_factorial |x|)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ ?_)
  · convert h using 1
    funext k
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    dsimp only
    rw [mul_pow]
    ring
  · dsimp only
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)
  · have := NormedSpace.expSeries_div_hasSum_exp (x * Real.cos θ)
    rwa [← Real.exp_eq_exp_ℝ] at this

/-- **B3** -/
theorem besselBound : BesselBound := by
  intro x
  set J : ℕ → ℝ := fun k ↦ ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ k with hJ
  have hser := hasSum_integral_exp_mul_cos x
  have hodd : ∀ k ∉ Set.range (fun m : ℕ ↦ 2 * m), x ^ k / k ! * J k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd ⟨m, by dsimp only; omega⟩ hk
      · exact ⟨m, hm⟩
    simp only [hJ]
    rw [integral_cos_pow_odd, mul_zero]
  have heven := (Function.Injective.hasSum_iff (fun a b h ↦ by simpa using h) hodd).2 hser
  have hexp : HasSum (fun m : ℕ ↦ (x ^ 2 / 4) ^ m / m !) (Real.exp (x ^ 2 / 4)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 4)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hle := hasSum_le (fun m ↦ ?_) heven (hexp.mul_left (2 * π))
  · have hπ : 0 < 2 * π := by positivity
    calc 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, Real.exp (x * Real.cos θ)
        ≤ 1 / (2 * π) * (2 * π * Real.exp (x ^ 2 / 4)) := by gcongr
      _ = Real.exp (x ^ 2 / 4) := by field_simp
  · simp only [Function.comp_apply, hJ]
    rw [integral_cos_pow_even]
    have hf : (1 : ℝ) ≤ m ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
    have e : x ^ (2 * m) / ((2 * m)! : ℝ) * (2 * π * ((2 * m)! : ℝ) / (4 ^ m * (m ! : ℝ) ^ 2)) =
        2 * π * ((x ^ 2 / 4) ^ m / m !) / m ! := by
      rw [div_pow, ← pow_mul]
      field_simp
    rw [e]
    exact div_le_self (by positivity) hf

end MertensNote.Inputs
