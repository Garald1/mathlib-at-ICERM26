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

/-! # Classical inputs of the Mertens note: integrals (B1–B3)

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude,
version of 27 November 2026). This file proves the statements B1–B3 of its classical inputs,
copied verbatim (`P_a(x) = a/(a² + x²)`):

* `fourierPoissonKernel : FourierPoissonKernel` (B1): `∫ P_a(x) e^{-2πixξ} dx = π e^{-2πa|ξ|}`.
  The Fourier transform of `ξ ↦ e^{-2πa|ξ|}` is `P_a/π`, computed directly
  (`fourier_expNegAbs`); Fourier inversion (`MeasureTheory.Integrable.fourier_fourierInv_eq`)
  then gives B1.

B2 and B3 are not done yet.

## AI usage

This file was written by Claude (Anthropic) in November 2026. It compiles, but has not been
reviewed by a human.
-/

@[expose] public section

open Real Complex MeasureTheory Set Filter Topology FourierTransform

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

end MertensNote.Inputs
