/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Harald Helfgott
-/
module

public import Mathlib.NumberTheory.MertensNote.Integrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Classical inputs of the Mertens note: the digamma function (A1, A2, A5)

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude,
version of 27 November 2026). This file proves the statements A1, A2 and A5 of its classical
inputs, copied verbatim; `ψ = Complex.digamma = Γ'/Γ`.

* `gaussIntegral : GaussIntegral` (A1): `ψ(z) = ∫_0^∞ (e^{-w}/w - e^{-zw}/(1 - e^{-w})) dw` for
  `Re z > 0`. The series `ψ(z) + γ = ∑_k (1/(k+1) - 1/(k+z))` (`Complex.hasSum_digamma`), summed
  under the integral sign, gives `ψ(z) + γ = ∫_0^∞ (e^{-w} - e^{-zw})/(1 - e^{-w}) dw`
  (`digamma_add_eulerMascheroni_eq_integral`). Gauss's integral for `γ`
  (`integral_eulerIntegrand`) follows from `H_n - log n → γ` and the Frullani integral
  `log z = ∫_0^∞ (e^{-w} - e^{-zw})/w dw` (`integral_frullani`, by Fubini on `(0, ∞) × [0, 1]`).
* `poissonIntegralDigamma : PoissonIntegralDigamma` (A2): by A1,
  `Re ψ(1/4 + iu/2) = ψ(1/4) + ∫_0^∞ e^{-w/4} (1 - cos(uw/2))/(1 - e^{-w}) dw`. The double integral
  against `P_a(t - u)` has a nonnegative integrand, so Fubini applies (`integrable_prod_iff'`), and
  B1 gives `(1/π) ∫ P_a(t - u) cos(uw/2) du = e^{-aw/2} cos(tw/2)`
  (`integral_poisson_sub_mul_cos`).
* `digammaReal : DigammaReal` (A5): by A1,
  `ψ(s₂) - ψ(s₁) = ∫_0^∞ (e^{-s₁w} - e^{-s₂w})/(1 - e^{-w}) dw` (`digamma_sub_digamma`).

A3 and A4 are in `Binet.lean`.

The series for `ψ` is in `Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean`, a file of
this branch that is not in Mathlib at IEANTN's pin; `WeilExplicitFormula/GoodHeights.lean`
already depends on it.

## AI usage

This file was written by Claude (Anthropic) in November 2026. It compiles, but has not been
reviewed by a human.
-/

@[expose] public section

open Real Complex MeasureTheory Set Filter Topology

noncomputable section

namespace MertensNote.Inputs

/-! ### A Frullani integral: `log z = ∫_0^∞ (e^{-w} - e^{-zw})/w dw` for `Re z > 0` -/

/-- `(z - 1) e^{-(1 + τ(z - 1))w}`; its integral over `τ ∈ [0, 1]` is `(e^{-w} - e^{-zw})/w`. -/
def frullaniKernel (z : ℂ) (w τ : ℝ) : ℂ := (z - 1) * cexp (-(1 + τ * (z - 1)) * w)

theorem min_one_re_le {z : ℂ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    min 1 z.re ≤ (1 + τ * (z - 1)).re := by
  have h : (1 + τ * (z - 1)).re = (1 - τ) * 1 + τ * z.re := by simp; ring
  rw [h]
  have h1 := min_le_left 1 z.re
  have h2 := min_le_right 1 z.re
  nlinarith

theorem continuous_frullaniKernel (z : ℂ) : Continuous (Function.uncurry (frullaniKernel z)) := by
  unfold frullaniKernel
  fun_prop

theorem norm_frullaniKernel_le {z : ℂ} {w τ : ℝ} (hw : 0 ≤ w) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖frullaniKernel z w τ‖ ≤ ‖z - 1‖ * Real.exp (-(min 1 z.re) * w) := by
  rw [frullaniKernel, norm_mul, Complex.norm_exp]
  gcongr
  have h := min_one_re_le (z := z) hτ0 hτ1
  have : (-(1 + τ * (z - 1)) * (w : ℂ)).re = -((1 + τ * (z - 1)).re * w) := by simp; ring
  rw [this]
  nlinarith

theorem intervalIntegral_frullaniKernel (z : ℂ) {w : ℝ} (hw : w ≠ 0) :
    ∫ τ in (0 : ℝ)..1, frullaniKernel z w τ = (cexp (-(w : ℂ)) - cexp (-z * w)) / w := by
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ -cexp (-(1 + τ * (z - 1)) * w) / w)
      (frullaniKernel z w τ) τ := by
    intro τ _
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(1 + (τ : ℂ) * (z - 1)) * w) (-(z - 1) * w) τ := by
      have := ((hasDerivAt_id (τ : ℂ)).mul_const (z - 1)).const_add 1 |>.neg.mul_const (w : ℂ)
      simpa using this.comp_ofReal
    have h2 := (h1.cexp.neg).div_const (w : ℂ)
    convert h2 using 1
    rw [frullaniKernel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero]
    rw [show (1 : ℂ) + (z - 1) = z by ring]
    field_simp
    ring_nf
  · exact ((continuous_frullaniKernel z).comp (Continuous.prodMk_right w)).intervalIntegrable _ _

theorem norm_cexp_neg_sub_cexp_neg_le (z : ℂ) {w : ℝ} (hw : 0 ≤ w) :
    ‖cexp (-(w : ℂ)) - cexp (-z * w)‖ ≤ ‖z - 1‖ * w * Real.exp (-(min 1 z.re) * w) := by
  rcases hw.eq_or_lt with rfl | hw'
  · simp
  have h := intervalIntegral_frullaniKernel z hw'.ne'
  have hb : ‖∫ τ in (0 : ℝ)..1, frullaniKernel z w τ‖ ≤
      ‖z - 1‖ * Real.exp (-(min 1 z.re) * w) * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [uIoc_of_le zero_le_one] at hτ
      exact norm_frullaniKernel_le hw'.le hτ.1.le hτ.2
  rw [h, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hw', div_le_iff₀ hw'] at hb
  simpa [mul_comm, mul_assoc, mul_left_comm] using hb

theorem integral_frullaniKernel_Ioi {z : ℂ} (hz : 0 < z.re) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ w in Ioi (0 : ℝ), frullaniKernel z w τ = (z - 1) / (1 + τ * (z - 1)) := by
  have hre : 0 < (1 + τ * (z - 1)).re := lt_of_lt_of_le (lt_min one_pos hz) (min_one_re_le hτ0 hτ1)
  have hne : (1 : ℂ) + τ * (z - 1) ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have hre' : (-(1 + τ * (z - 1))).re < 0 := by rw [neg_re]; linarith
  have h := integral_exp_mul_complex_Ioi hre' 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
  simp only [frullaniKernel]
  rw [integral_const_mul, h]
  field_simp

theorem integrable_frullaniKernel {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (frullaniKernel z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set m := min 1 z.re with hm
  have hm0 : 0 < m := lt_min one_pos hz
  have hb : Integrable (fun p : ℝ × ℝ ↦ (‖z - 1‖ * Real.exp (-m * p.1)) * (1 : ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.mul_prod (f := fun w : ℝ ↦ ‖z - 1‖ * Real.exp (-m * w))
      (g := fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_
    · exact ((exp_neg_integrableOn_Ioi 0 hm0).const_mul _)
    · exact integrable_const _
  refine hb.mono' (continuous_frullaniKernel z).aestronglyMeasurable ?_
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)]
  refine Eventually.of_forall fun p hp ↦ ?_
  simp only [mem_prod, mem_Ioi, mem_Ioc] at hp
  simpa [Function.uncurry] using norm_frullaniKernel_le hp.1.le hp.2.1.le hp.2.2

theorem integral_div_one_add_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ τ in (0 : ℝ)..1, (z - 1) / (1 + τ * (z - 1)) = Complex.log z := by
  have hre : ∀ τ ∈ uIcc (0 : ℝ) 1, 0 < (1 + τ * (z - 1)).re := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    exact lt_of_lt_of_le (lt_min one_pos hz) (min_one_re_le hτ.1 hτ.2)
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ Complex.log (1 + τ * (z - 1)))
      ((z - 1) / (1 + τ * (z - 1))) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ : ℝ ↦ (1 : ℂ) + τ * (z - 1)) (z - 1) τ := by
      have := ((hasDerivAt_id (τ : ℂ)).mul_const (z - 1)).const_add 1
      simpa using this.comp_ofReal
    exact h1.clog_real (Or.inl (hre τ hτ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · refine ContinuousOn.intervalIntegrable fun τ hτ ↦ ?_
    have hne : (1 : ℂ) + τ * (z - 1) ≠ 0 := fun h ↦ by
      have := hre τ hτ
      rw [h, zero_re] at this
      exact lt_irrefl _ this
    exact (by fun_prop (disch := exact hne) :
      ContinuousAt (fun τ : ℝ ↦ (z - 1) / (1 + τ * (z - 1))) τ).continuousWithinAt

/-- **Frullani**: for `Re z > 0`, `w ↦ (e^{-w} - e^{-zw})/w` is integrable on `(0, ∞)`, with
integral `log z`. -/
theorem integrableOn_frullani {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun w : ℝ ↦ (cexp (-(w : ℂ)) - cexp (-z * w)) / w) (Ioi 0) := by
  have h := (integrable_frullaniKernel hz).integral_prod_left
  refine h.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun w hw ↦ ?_
  rw [← intervalIntegral_frullaniKernel z (ne_of_gt hw),
    intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem integral_frullani {z : ℂ} (hz : 0 < z.re) :
    ∫ w in Ioi (0 : ℝ), (cexp (-(w : ℂ)) - cexp (-z * w)) / w = Complex.log z := by
  have h := integral_integral_swap (integrable_frullaniKernel hz)
  have hl : ∫ w in Ioi (0 : ℝ), (cexp (-(w : ℂ)) - cexp (-z * w)) / w =
      ∫ w in Ioi (0 : ℝ), ∫ τ in Ioc (0 : ℝ) 1, frullaniKernel z w τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    rw [← intervalIntegral_frullaniKernel z (ne_of_gt hw),
      intervalIntegral.integral_of_le zero_le_one]
  have hr : ∫ τ in Ioc (0 : ℝ) 1, ∫ w in Ioi (0 : ℝ), frullaniKernel z w τ =
      ∫ τ in (0 : ℝ)..1, (z - 1) / (1 + τ * (z - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
      integral_frullaniKernel_Ioi hz hτ.1.le hτ.2
  rw [hl, h, hr, integral_div_one_add_mul hz]

/-! ### The series for `ψ` as an integral: `ψ(s) + γ = ∫_0^∞ (e^{-w} - e^{-sw})/(1 - e^{-w}) dw` -/

theorem one_sub_rexp_neg_pos {w : ℝ} (hw : 0 < w) : 0 < 1 - Real.exp (-w) := by
  have := Real.exp_lt_one_iff.2 (neg_neg_of_pos hw)
  linarith

/-- `1 - e^{-w} ≥ w / (1 + w)` for `w ≥ 0`. -/
theorem div_one_add_le_one_sub_rexp_neg {w : ℝ} (hw : 0 ≤ w) :
    w / (1 + w) ≤ 1 - Real.exp (-w) := by
  have h1 : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have h2 : Real.exp (-w) ≤ 1 / (1 + w) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h3 : w / (1 + w) = 1 - 1 / (1 + w) := by field_simp; ring
  linarith

theorem integral_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ w in Ioi (0 : ℝ), cexp (-c * w) = 1 / c := by
  have hc' : (-c).re < 0 := by rw [neg_re]; linarith
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, zero_re] at hc; exact lt_irrefl _ hc
  rw [integral_exp_mul_complex_Ioi hc' 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

theorem integrableOn_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun w : ℝ ↦ cexp (-c * w)) (Ioi 0) :=
  integrableOn_exp_mul_complex_Ioi (by rw [neg_re]; linarith) 0

theorem integrableOn_mul_rexp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ w * Real.exp (-c * w)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) le_rfl hc
  refine h.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one]

theorem integral_mul_rexp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ w in Ioi (0 : ℝ), w * Real.exp (-c * w) = 1 / c ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) two_pos hc
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, mul_one, Real.rpow_two, div_pow,
    one_pow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  simp only [Real.rpow_one, neg_mul]

/-- `e^{-(k+1)w} - e^{-(k+s)w}`, whose integral over `(0, ∞)` is `1/(k+1) - 1/(k+s)`. -/
def digammaIntegrand (s : ℂ) (k : ℕ) (w : ℝ) : ℂ :=
  cexp (-((k : ℂ) + 1) * w) - cexp (-((k : ℂ) + s) * w)

theorem integrable_digammaIntegrand {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (digammaIntegrand s k) (Ioi 0) := by
  have h1 : 0 < ((k : ℂ) + 1).re := by simp only [add_re, natCast_re, one_re]; positivity
  have h2 : 0 < ((k : ℂ) + s).re := by simp only [add_re, natCast_re]; positivity
  exact (integrableOn_cexp_neg_mul h1).sub (integrableOn_cexp_neg_mul h2)

theorem integral_digammaIntegrand {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ w in Ioi (0 : ℝ), digammaIntegrand s k w = digammaTerm s k := by
  have h1 : 0 < ((k : ℂ) + 1).re := by simp only [add_re, natCast_re, one_re]; positivity
  have h2 : 0 < ((k : ℂ) + s).re := by simp only [add_re, natCast_re]; positivity
  rw [digammaTerm, ← integral_cexp_neg_mul h1, ← integral_cexp_neg_mul h2, ← integral_sub
    (integrableOn_cexp_neg_mul h1) (integrableOn_cexp_neg_mul h2)]
  rfl

theorem norm_digammaIntegrand_le (s : ℂ) (k : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ‖digammaIntegrand s k w‖ ≤ ‖s - 1‖ * (w * Real.exp (-((k : ℝ) + min 1 s.re) * w)) := by
  have e : digammaIntegrand s k w = cexp (-(k : ℂ) * w) * (cexp (-(w : ℂ)) - cexp (-s * w)) := by
    rw [digammaIntegrand, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  rw [e, norm_mul, Complex.norm_exp]
  have h1 := norm_cexp_neg_sub_cexp_neg_le s hw
  have h2 : (-(k : ℂ) * (w : ℂ)).re = -(k * w) := by simp
  rw [h2]
  calc Real.exp (-(k * w)) * ‖cexp (-(w : ℂ)) - cexp (-s * w)‖
      ≤ Real.exp (-(k * w)) * (‖s - 1‖ * w * Real.exp (-(min 1 s.re) * w)) := by gcongr
    _ = ‖s - 1‖ * (w * Real.exp (-((k : ℝ) + min 1 s.re) * w)) := by
        rw [show -((k : ℝ) + min 1 s.re) * w = -(k * w) + -(min 1 s.re) * w by ring, Real.exp_add]
        ring

theorem integral_norm_digammaIntegrand_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ w in Ioi (0 : ℝ), ‖digammaIntegrand s k w‖ ≤ ‖s - 1‖ * (1 / ((k : ℝ) + min 1 s.re) ^ 2) := by
  have hm : 0 < (k : ℝ) + min 1 s.re := by have := lt_min one_pos hs; positivity
  rw [← integral_mul_rexp_neg_mul hm, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_digammaIntegrand hs k).norm
    ((integrableOn_mul_rexp_neg_mul hm).const_mul _) measurableSet_Ioi fun w hw ↦ ?_
  exact norm_digammaIntegrand_le s k (le_of_lt hw)

theorem summable_integral_norm_digammaIntegrand {s : ℂ} (hs : 0 < s.re) :
    Summable fun k : ℕ ↦ ∫ w in Ioi (0 : ℝ), ‖digammaIntegrand s k w‖ := by
  set m := min 1 s.re with hm
  have hm0 : 0 < m := lt_min one_pos hs
  have hsum : Summable fun k : ℕ ↦ ‖s - 1‖ * (1 / ((k : ℝ) + m) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_one_div_nat_add_rpow m 2).2 one_lt_two
    refine this.congr fun k ↦ ?_
    rw [abs_of_pos (by positivity), Real.rpow_two]
  exact hsum.of_nonneg_of_le (fun k ↦ integral_nonneg fun w ↦ norm_nonneg _)
    (integral_norm_digammaIntegrand_le hs)

theorem hasSum_digammaIntegrand (s : ℂ) {w : ℝ} (hw : 0 < w) :
    HasSum (fun k ↦ digammaIntegrand s k w)
      ((cexp (-(w : ℂ)) - cexp (-s * w)) / (1 - cexp (-(w : ℂ)))) := by
  have hr : ‖cexp (-(w : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]
    simpa using Real.exp_lt_one_iff.2 (neg_neg_of_pos hw)
  have h := (hasSum_geometric_of_norm_lt_one hr).mul_right (cexp (-(w : ℂ)) - cexp (-s * w))
  rw [div_eq_mul_inv, mul_comm]
  refine h.congr_fun fun k ↦ ?_
  rw [digammaIntegrand, mul_sub, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> ring

theorem norm_one_sub_cexp_neg {w : ℝ} (hw : 0 < w) :
    ‖1 - cexp (-(w : ℂ))‖ = 1 - Real.exp (-w) := by
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_pos (one_sub_rexp_neg_pos hw)]

theorem integrableOn_digammaIntegral {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun w : ℝ ↦ (cexp (-(w : ℂ)) - cexp (-s * w)) / (1 - cexp (-(w : ℂ))))
      (Ioi 0) := by
  set m := min 1 s.re with hm
  have hm0 : 0 < m := lt_min one_pos hs
  have hb : IntegrableOn (fun w : ℝ ↦ ‖s - 1‖ * Real.exp (-m * w) +
      ‖s - 1‖ * (w * Real.exp (-m * w))) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hm0).const_mul _).add
      ((integrableOn_mul_rexp_neg_mul hm0).const_mul _)
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun w hw ↦ ?_) measurableSet_Ioi
    have hd : (1 : ℂ) - cexp (-(w : ℂ)) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_one_sub_cexp_neg hw]
      exact (one_sub_rexp_neg_pos hw).ne'
    exact (by fun_prop (disch := exact hd) : ContinuousAt (fun w : ℝ ↦
      (cexp (-(w : ℂ)) - cexp (-s * w)) / (1 - cexp (-(w : ℂ)))) w).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw ↦ ?_)
    have hw' : (0 : ℝ) < w := hw
    have hden := div_one_add_le_one_sub_rexp_neg hw'.le
    have hden0 := one_sub_rexp_neg_pos hw'
    rw [norm_div, norm_one_sub_cexp_neg hw', div_le_iff₀ hden0]
    have h1 := norm_cexp_neg_sub_cexp_neg_le s hw'.le
    have h2 : ‖s - 1‖ * w * Real.exp (-m * w) =
        (‖s - 1‖ * Real.exp (-m * w) + ‖s - 1‖ * (w * Real.exp (-m * w))) * (w / (1 + w)) := by
      field_simp
    have h3 : 0 ≤ ‖s - 1‖ * Real.exp (-m * w) + ‖s - 1‖ * (w * Real.exp (-m * w)) := by
      positivity
    calc ‖cexp (-(w : ℂ)) - cexp (-s * w)‖ ≤ ‖s - 1‖ * w * Real.exp (-m * w) := h1
      _ ≤ _ := by rw [h2]; exact mul_le_mul_of_nonneg_left hden h3

/-- `ψ(s) + γ = ∫_0^∞ (e^{-w} - e^{-sw})/(1 - e^{-w}) dw` for `Re s > 0`. -/
theorem digamma_add_eulerMascheroni_eq_integral {s : ℂ} (hs : 0 < s.re) :
    digamma s + Real.eulerMascheroniConstant =
      ∫ w in Ioi (0 : ℝ), (cexp (-(w : ℂ)) - cexp (-s * w)) / (1 - cexp (-(w : ℂ))) := by
  rw [← (Complex.hasSum_digamma hs).tsum_eq]
  have h := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun k w ↦ digammaIntegrand s k w) (integrable_digammaIntegrand hs)
    (summable_integral_norm_digammaIntegrand hs)
  simp only [integral_digammaIntegrand hs] at h
  rw [h]
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ (hasSum_digammaIntegrand s hw).tsum_eq

/-! ### Gauss's integral for `γ` -/

/-- `e^{-w}/(1 - e^{-w}) - e^{-w}/w`, whose integral over `(0, ∞)` is `γ`. -/
def eulerIntegrand (w : ℝ) : ℝ := Real.exp (-w) / (1 - Real.exp (-w)) - Real.exp (-w) / w

/-- `0 ≤ 1/(1 - e^{-w}) - 1/w ≤ 1` for `w > 0`. -/
theorem one_div_one_sub_rexp_neg_sub_mem {w : ℝ} (hw : 0 < w) :
    0 ≤ 1 / (1 - Real.exp (-w)) - 1 / w ∧ 1 / (1 - Real.exp (-w)) - 1 / w ≤ 1 := by
  have hd := one_sub_rexp_neg_pos hw
  have h1 : 1 - Real.exp (-w) ≤ w := by linarith [Real.add_one_le_exp (-w)]
  have h2 := div_one_add_le_one_sub_rexp_neg hw.le
  constructor
  · exact sub_nonneg.2 (one_div_le_one_div_of_le hd h1)
  · have h3 : 1 / (1 - Real.exp (-w)) ≤ 1 / (w / (1 + w)) :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / (w / (1 + w)) = 1 + 1 / w := by field_simp; ring
    linarith

theorem eulerIntegrand_eq (w : ℝ) :
    eulerIntegrand w = Real.exp (-w) * (1 / (1 - Real.exp (-w)) - 1 / w) := by
  rw [eulerIntegrand]
  ring

theorem eulerIntegrand_mem {w : ℝ} (hw : 0 < w) :
    0 ≤ eulerIntegrand w ∧ eulerIntegrand w ≤ Real.exp (-w) := by
  rw [eulerIntegrand_eq]
  obtain ⟨h1, h2⟩ := one_div_one_sub_rexp_neg_sub_mem hw
  have he := Real.exp_pos (-w)
  exact ⟨mul_nonneg he.le h1, by nlinarith⟩

theorem continuousOn_eulerIntegrand : ContinuousOn eulerIntegrand (Ioi 0) := by
  intro w hw
  have hw' : (0 : ℝ) < w := hw
  have hd := (one_sub_rexp_neg_pos hw').ne'
  have hw0 : w ≠ 0 := hw'.ne'
  exact (by fun_prop (disch := assumption) : ContinuousAt (fun w : ℝ ↦
    Real.exp (-w) / (1 - Real.exp (-w)) - Real.exp (-w) / w) w).continuousWithinAt

theorem integrableOn_eulerIntegrand : IntegrableOn eulerIntegrand (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' ?_ ?_
  · exact continuousOn_eulerIntegrand.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw ↦ ?_)
    obtain ⟨h1, h2⟩ := eulerIntegrand_mem (show (0 : ℝ) < w from hw)
    rw [Real.norm_of_nonneg h1]
    simpa using h2

theorem integral_rexp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ w in Ioi (0 : ℝ), Real.exp (-c * w) = 1 / c := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := c) one_pos hc
  rw [sub_self, Real.Gamma_one, mul_one, Real.rpow_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  simp only [Real.rpow_zero, one_mul, neg_mul]

/-- The real Frullani integral: `∫_0^∞ (e^{-w} - e^{-xw})/w dw = log x` for `x > 0`. -/
theorem integrableOn_frullani_real {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun w : ℝ ↦ (Real.exp (-w) - Real.exp (-x * w)) / w) (Ioi 0) := by
  have h : IntegrableOn (fun w : ℝ ↦ ((cexp (-(w : ℂ)) - cexp (-(x : ℂ) * w)) / w).re) (Ioi 0) :=
    (integrableOn_frullani (z := (x : ℂ)) (by simpa using hx)).re
  refine h.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
  have e : (cexp (-(w : ℂ)) - cexp (-(x : ℂ) * w)) / w =
      (((Real.exp (-w) - Real.exp (-x * w)) / w : ℝ) : ℂ) := by
    push_cast
    ring_nf
  rw [e, ofReal_re]

theorem integral_frullani_real {x : ℝ} (hx : 0 < x) :
    ∫ w in Ioi (0 : ℝ), (Real.exp (-w) - Real.exp (-x * w)) / w = Real.log x := by
  have h := integral_frullani (z := (x : ℂ)) (by simpa using hx)
  rw [← ofReal_log hx.le] at h
  apply ofReal_injective
  rw [← h, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  push_cast
  ring_nf

/-- The identity behind `H_n - log n → ∫ eulerIntegrand`. -/
theorem sum_rexp_sub_frullani_eq {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) + 1) * w) -
        (Real.exp (-w) - Real.exp (-(n : ℝ) * w)) / w =
      eulerIntegrand w - Real.exp (-(n : ℝ) * w) *
        (Real.exp (-w) / (1 - Real.exp (-w)) - 1 / w) := by
  set x := Real.exp (-w) with hx
  have hx1 : x ≠ 1 := (Real.exp_lt_one_iff.2 (neg_neg_of_pos hw)).ne
  have hd : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  have hpow : ∀ k : ℕ, Real.exp (-(k : ℝ) * w) = x ^ k := fun k ↦ by
    rw [hx, ← Real.exp_nat_mul]
    ring_nf
  have hsum : ∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) + 1) * w) =
      x * ((x ^ n - 1) / (x - 1)) := by
    rw [← geom_sum_eq hx1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -((j : ℝ) + 1) * w = -(j : ℝ) * w + -w by ring, Real.exp_add, hpow, ← hx]
    ring
  rw [hsum, hpow, eulerIntegrand, ← hx]
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  field_simp
  ring

/-- **Gauss's integral for `γ`**: `γ = ∫_0^∞ (e^{-w}/(1 - e^{-w}) - e^{-w}/w) dw`. -/
theorem integral_eulerIntegrand :
    ∫ w in Ioi (0 : ℝ), eulerIntegrand w = Real.eulerMascheroniConstant := by
  set E := ∫ w in Ioi (0 : ℝ), eulerIntegrand w with hE
  have key : ∀ n : ℕ, 1 ≤ n →
      |((harmonic n : ℚ) : ℝ) - Real.log n - E| ≤ 1 / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    -- `H_n` as an integral
    have hH : ((harmonic n : ℚ) : ℝ) =
        ∫ w in Ioi (0 : ℝ), ∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) + 1) * w) := by
      have hs : ∫ w in Ioi (0 : ℝ), ∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) + 1) * w) =
          ∑ j ∈ Finset.range n, ∫ w in Ioi (0 : ℝ), Real.exp (-((j : ℝ) + 1) * w) :=
        integral_finsetSum _ fun j _ ↦ exp_neg_integrableOn_Ioi 0 (by positivity)
      rw [hs]
      have hj : ∀ j ∈ Finset.range n, ∫ w in Ioi (0 : ℝ), Real.exp (-((j : ℝ) + 1) * w) =
          1 / ((j : ℝ) + 1) := fun j _ ↦ integral_rexp_neg_mul (by positivity)
      rw [Finset.sum_congr rfl hj, harmonic]
      push_cast
      simp only [one_div]
    set k₀ : ℝ → ℝ := fun w ↦ Real.exp (-w) / (1 - Real.exp (-w)) - 1 / w with hk₀
    have hk₀mem : ∀ w : ℝ, 0 < w → -1 ≤ k₀ w ∧ k₀ w ≤ 0 := by
      intro w hw
      obtain ⟨h1, h2⟩ := one_div_one_sub_rexp_neg_sub_mem hw
      have e : k₀ w = (1 / (1 - Real.exp (-w)) - 1 / w) - 1 := by
        simp only [hk₀]
        have hd := (one_sub_rexp_neg_pos hw).ne'
        field_simp
        ring
      constructor <;> linarith
    have hint₁ : IntegrableOn (fun w ↦ Real.exp (-(n : ℝ) * w) * k₀ w) (Ioi 0) := by
      refine (exp_neg_integrableOn_Ioi 0 hn0).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun w hw ↦ ?_) measurableSet_Ioi
        have hw' : (0 : ℝ) < w := hw
        have hd := (one_sub_rexp_neg_pos hw').ne'
        have hw0 : w ≠ 0 := hw'.ne'
        have hc : ContinuousAt (fun w : ℝ ↦ Real.exp (-(n : ℝ) * w) *
            (Real.exp (-w) / (1 - Real.exp (-w)) - 1 / w)) w := by
          fun_prop (disch := assumption)
        exact hc.continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun w hw ↦ ?_)
        obtain ⟨h1, h2⟩ := hk₀mem w hw
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have : ‖k₀ w‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
        calc Real.exp (-(n : ℝ) * w) * ‖k₀ w‖ ≤ Real.exp (-(n : ℝ) * w) * 1 :=
              mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
          _ = Real.exp (-(n : ℝ) * w) := mul_one _
    have hdiff : ((harmonic n : ℚ) : ℝ) - Real.log n =
        E - ∫ w in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * w) * k₀ w := by
      rw [hH, ← integral_frullani_real hn0, ← integral_sub
        (integrable_finsetSum _ fun j _ ↦ exp_neg_integrableOn_Ioi 0 (by positivity))
        (integrableOn_frullani_real hn0), hE, ← integral_sub integrableOn_eulerIntegrand hint₁]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      exact sum_rexp_sub_frullani_eq hw n
    have hbound : |∫ w in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * w) * k₀ w| ≤ 1 / n := by
      rw [← integral_rexp_neg_mul hn0]
      refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on hint₁.abs
        (exp_neg_integrableOn_Ioi 0 hn0) measurableSet_Ioi fun w hw ↦ ?_)
      obtain ⟨h1, h2⟩ := hk₀mem w hw
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have : |k₀ w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc Real.exp (-(n : ℝ) * w) * |k₀ w| ≤ Real.exp (-(n : ℝ) * w) * 1 :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = Real.exp (-(n : ℝ) * w) := mul_one _
    rw [hdiff, sub_sub_cancel_left, abs_neg]
    exact hbound
  have hlim : Tendsto (fun n : ℕ ↦ ((harmonic n : ℚ) : ℝ) - Real.log n) atTop (𝓝 E) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hl : Tendsto (fun n : ℕ ↦ E - 1 / (n : ℝ)) atTop (𝓝 E) := by
      simpa using tendsto_const_nhds.sub h0
    have hu : Tendsto (fun n : ℕ ↦ E + 1 / (n : ℝ)) atTop (𝓝 E) := by
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := abs_le.1 (key n hn)
      linarith [this.1]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := abs_le.1 (key n hn)
      linarith [this.2]
  exact tendsto_nhds_unique hlim Real.tendsto_harmonic_sub_log

/-! ### A1 -/

/-- **A1. Gauss's integral** [WW27, Ch. XII] (proof of Proposition 2.2, to bring the `Γ`-terms of
Montgomery–Vaughan's Theorem 12.13 into the form (2.5)): for `Re z > 0` the function
`w ↦ e^{-w}/w - e^{-zw}/(1 - e^{-w})` is integrable on `(0, ∞)`, and its integral is `ψ(z)`. -/
def GaussIntegral : Prop :=
  ∀ z : ℂ, 0 < z.re →
    IntegrableOn (fun w : ℝ ↦ ((Real.exp (-w) / w : ℝ) : ℂ) -
        Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) (Set.Ioi 0) ∧
    Complex.digamma z = ∫ w in Set.Ioi (0 : ℝ),
      (((Real.exp (-w) / w : ℝ) : ℂ) - Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ))

theorem gaussIntegrand_eq {z : ℂ} {w : ℝ} (hw : 0 < w) :
    ((Real.exp (-w) / w : ℝ) : ℂ) - Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ) =
      (cexp (-(w : ℂ)) - cexp (-z * w)) / (1 - cexp (-(w : ℂ))) - (eulerIntegrand w : ℂ) := by
  have hd : (1 : ℂ) - cexp (-(w : ℂ)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_one_sub_cexp_neg hw]
    exact (one_sub_rexp_neg_pos hw).ne'
  have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  rw [eulerIntegrand]
  push_cast
  field_simp
  ring

theorem integrableOn_eulerIntegrand_complex :
    IntegrableOn (fun w : ℝ ↦ (eulerIntegrand w : ℂ)) (Ioi 0) :=
  integrableOn_eulerIntegrand.ofReal

theorem integral_eulerIntegrand_complex :
    ∫ w in Ioi (0 : ℝ), (eulerIntegrand w : ℂ) = Real.eulerMascheroniConstant := by
  rw [integral_complex_ofReal, integral_eulerIntegrand]

theorem integrableOn_gaussIntegrand {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun w : ℝ ↦ ((Real.exp (-w) / w : ℝ) : ℂ) -
        Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) (Set.Ioi 0) := by
  have h := (integrableOn_digammaIntegral hz).sub integrableOn_eulerIntegrand_complex
  refine h.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
  exact (gaussIntegrand_eq hw).symm

/-- **A1** -/
theorem gaussIntegral : GaussIntegral := by
  intro z hz
  refine ⟨integrableOn_gaussIntegrand hz, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ gaussIntegrand_eq (z := z) hw,
    integral_sub (integrableOn_digammaIntegral hz) integrableOn_eulerIntegrand_complex,
    ← digamma_add_eulerMascheroni_eq_integral hz, integral_eulerIntegrand_complex]
  ring

/-! ### A5 -/

/-- **A5** (proof of Lemma 2.5): for `x > 0` and real `y`, `ψ(x) ≤ Re ψ(x + iy)`; and `ψ` is
nondecreasing on `(0, ∞)`. -/
def DigammaReal : Prop :=
  (∀ x y : ℝ, 0 < x → (Complex.digamma x).re ≤ (Complex.digamma (x + y * I)).re) ∧
  MonotoneOn (fun x : ℝ ↦ (Complex.digamma x).re) (Set.Ioi 0)

/-- `ψ(s₂) - ψ(s₁) = ∫_0^∞ (e^{-s₁w} - e^{-s₂w})/(1 - e^{-w}) dw`, from A1. -/
theorem digamma_sub_digamma {s₁ s₂ : ℂ} (h₁ : 0 < s₁.re) (h₂ : 0 < s₂.re) :
    IntegrableOn (fun w : ℝ ↦ (cexp (-s₁ * w) - cexp (-s₂ * w)) /
        ((1 - Real.exp (-w) : ℝ) : ℂ)) (Ioi 0) ∧
    digamma s₂ - digamma s₁ = ∫ w in Ioi (0 : ℝ), (cexp (-s₁ * w) - cexp (-s₂ * w)) /
        ((1 - Real.exp (-w) : ℝ) : ℂ) := by
  obtain ⟨i₁, e₁⟩ := gaussIntegral s₁ h₁
  obtain ⟨i₂, e₂⟩ := gaussIntegral s₂ h₂
  have hpt : ∀ w ∈ Ioi (0 : ℝ),
      (((Real.exp (-w) / w : ℝ) : ℂ) - cexp (-s₂ * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) -
        (((Real.exp (-w) / w : ℝ) : ℂ) - cexp (-s₁ * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) =
      (cexp (-s₁ * w) - cexp (-s₂ * w)) / ((1 - Real.exp (-w) : ℝ) : ℂ) := fun w _ ↦ by ring
  refine ⟨(i₂.sub i₁).congr_fun hpt measurableSet_Ioi, ?_⟩
  rw [e₁, e₂, ← integral_sub i₂ i₁]
  exact setIntegral_congr_fun measurableSet_Ioi hpt

theorem re_digamma_le_re_digamma {s₁ s₂ : ℂ} (h₁ : 0 < s₁.re) (h₂ : 0 < s₂.re)
    (h : ∀ w : ℝ, 0 < w → (cexp (-s₂ * w)).re ≤ (cexp (-s₁ * w)).re) :
    (digamma s₁).re ≤ (digamma s₂).re := by
  obtain ⟨hi, he⟩ := digamma_sub_digamma h₁ h₂
  have hre : (digamma s₂).re - (digamma s₁).re = ∫ w in Ioi (0 : ℝ),
      ((cexp (-s₁ * w) - cexp (-s₂ * w)) / ((1 - Real.exp (-w) : ℝ) : ℂ)).re := by
    rw [← sub_re, he]
    exact (integral_re hi).symm
  have hnn : 0 ≤ ∫ w in Ioi (0 : ℝ),
      ((cexp (-s₁ * w) - cexp (-s₂ * w)) / ((1 - Real.exp (-w) : ℝ) : ℂ)).re := by
    refine setIntegral_nonneg measurableSet_Ioi fun w hw ↦ ?_
    rw [div_ofReal_re, sub_re]
    exact div_nonneg (sub_nonneg.2 (h w hw)) (one_sub_rexp_neg_pos hw).le
  linarith

/-- **A5** -/
theorem digammaReal : DigammaReal := by
  refine ⟨fun x y hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hle ↦ ?_⟩
  · refine re_digamma_le_re_digamma (by simpa using hx) (by simpa using hx) fun w hw ↦ ?_
    rw [Complex.exp_re, Complex.exp_re]
    have e1 : (-((x : ℂ) + y * I) * w).re = -(x * w) := by simp
    have e2 : (-(x : ℂ) * w).re = -(x * w) := by simp
    have e3 : (-(x : ℂ) * w).im = 0 := by simp
    rw [e1, e2, e3, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  · have h₁ : 0 < (x₁ : ℂ).re := by simpa using hx₁
    have h₂ : 0 < (x₂ : ℂ).re := by simpa using hx₂
    refine re_digamma_le_re_digamma h₁ h₂ fun w hw ↦ ?_
    rw [Complex.exp_re, Complex.exp_re]
    have e1 : (-(x₂ : ℂ) * w).re = -(x₂ * w) := by simp
    have e2 : (-(x₁ : ℂ) * w).re = -(x₁ * w) := by simp
    have e3 : (-(x₂ : ℂ) * w).im = 0 := by simp
    have e4 : (-(x₁ : ℂ) * w).im = 0 := by simp
    rw [e1, e2, e3, e4, Real.cos_zero, mul_one, mul_one]
    exact Real.exp_le_exp.2 (by nlinarith)

/-! ### A2 -/

/-- **A2. The Poisson integral of `Re ψ(1/4 + iu/2)`** (proof of Proposition 2.2: the harmonic
extension to the upper half-plane): for `a > 0` and real `t`, the function
`u ↦ P_a(t - u) Re ψ(1/4 + iu/2)` is integrable, and
`(1/π) ∫ P_a(t - u) Re ψ(1/4 + iu/2) du = Re ψ(1/4 + a/2 + it/2)`. -/
def PoissonIntegralDigamma : Prop :=
  ∀ a : ℝ, 0 < a → ∀ t : ℝ,
    Integrable (fun u : ℝ ↦ a / (a ^ 2 + (t - u) ^ 2) * (Complex.digamma (1 / 4 + I * u / 2)).re) ∧
    (1 / π) * ∫ u : ℝ, a / (a ^ 2 + (t - u) ^ 2) * (Complex.digamma (1 / 4 + I * u / 2)).re =
      (Complex.digamma (1 / 4 + a / 2 + I * t / 2)).re

theorem integrable_poisson {a : ℝ} (ha : 0 < a) : Integrable fun x : ℝ ↦ a / (a ^ 2 + x ^ 2) := by
  have h : (fun x : ℝ ↦ a / (a ^ 2 + x ^ 2)) = fun x ↦ (1 / a) * (1 + (x / a) ^ 2)⁻¹ := by
    funext x
    field_simp
  rw [h]
  exact (integrable_inv_one_add_sq.comp_div ha.ne').const_mul _

theorem integrable_poisson_sub {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable fun u : ℝ ↦ a / (a ^ 2 + (t - u) ^ 2) :=
  (integrable_poisson ha).comp_sub_left t

/-- B1, rescaled: `∫ P_a(x) e^{ixθ} dx = π e^{-a|θ|}`. -/
theorem integral_poisson_mul_cexp {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∫ x : ℝ, ((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * cexp (I * x * θ) =
      ((π * Real.exp (-(a * |θ|)) : ℝ) : ℂ) := by
  have h := fourierPoissonKernel a ha (-θ / (2 * π))
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have e2 : -2 * π * a * |-θ / (2 * π)| = -(a * |θ|) := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    field_simp
  rw [e2] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  congr 2
  push_cast
  field_simp

theorem integral_poisson_sub_mul_cexp {a : ℝ} (ha : 0 < a) (t θ : ℝ) :
    ∫ u : ℝ, ((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (I * u * θ) =
      cexp (I * t * θ) * ((π * Real.exp (-(a * |θ|)) : ℝ) : ℂ) := by
  have h1 : ∫ u : ℝ, ((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (I * u * θ) =
      ∫ x : ℝ, cexp (I * t * θ) * (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * cexp (I * x * (-θ : ℝ))) := by
    rw [← integral_sub_left_eq_self (fun u : ℝ ↦ ((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) *
      cexp (I * u * θ)) volume t]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [sub_sub_cancel]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, integral_const_mul, integral_poisson_mul_cexp ha, abs_neg]

theorem integral_poisson_sub_mul_cos {a : ℝ} (ha : 0 < a) (t θ : ℝ) :
    ∫ u : ℝ, a / (a ^ 2 + (t - u) ^ 2) * Real.cos (u * θ) =
      π * Real.exp (-(a * |θ|)) * Real.cos (t * θ) := by
  have hint : Integrable fun u : ℝ ↦ ((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (I * u * θ) := by
    refine (integrable_poisson_sub ha t).ofReal.mul_bdd (c := 1) (by fun_prop) ?_
    refine Eventually.of_forall fun u ↦ ?_
    rw [show I * (u : ℂ) * θ = ((u * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have h := congrArg Complex.re (integral_poisson_sub_mul_cexp ha t θ)
  have h0 : (∫ u : ℝ, ((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (I * u * θ)).re =
      ∫ u : ℝ, RCLike.re (((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (I * u * θ)) :=
    (integral_re hint).symm
  rw [h0] at h
  have e1 : ∀ u : ℝ, RCLike.re (((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (I * u * θ)) =
      a / (a ^ 2 + (t - u) ^ 2) * Real.cos (u * θ) := fun u ↦ by
    rw [show I * (u : ℂ) * θ = ((u * θ : ℝ) : ℂ) * I by push_cast; ring]
    change (((a / (a ^ 2 + (t - u) ^ 2) : ℝ) : ℂ) * cexp (((u * θ : ℝ) : ℂ) * I)).re = _
    rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have e2 : (cexp (I * t * θ) * ((π * Real.exp (-(a * |θ|)) : ℝ) : ℂ)).re =
      π * Real.exp (-(a * |θ|)) * Real.cos (t * θ) := by
    rw [show I * (t : ℂ) * θ = ((t * θ : ℝ) : ℂ) * I by push_cast; ring, re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re]
    ring
  rw [e2] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ (e1 u).symm)

theorem integral_poisson_sub {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ u : ℝ, a / (a ^ 2 + (t - u) ^ 2) = π := by
  have h := integral_poisson_sub_mul_cos ha t 0
  simp only [mul_zero, Real.cos_zero, mul_one, abs_zero, neg_zero, Real.exp_zero] at h
  exact h

/-- `Re ψ(s₂) - Re ψ(s₁) = ∫_0^∞ Re(e^{-s₁w} - e^{-s₂w})/(1 - e^{-w}) dw`. -/
theorem re_digamma_sub_re_digamma {s₁ s₂ : ℂ} (h₁ : 0 < s₁.re) (h₂ : 0 < s₂.re) :
    IntegrableOn (fun w : ℝ ↦ (cexp (-s₁ * w) - cexp (-s₂ * w)).re / (1 - Real.exp (-w)))
        (Ioi 0) ∧
    (digamma s₂).re - (digamma s₁).re =
      ∫ w in Ioi (0 : ℝ), (cexp (-s₁ * w) - cexp (-s₂ * w)).re / (1 - Real.exp (-w)) := by
  obtain ⟨hi, he⟩ := digamma_sub_digamma h₁ h₂
  have hpt : ∀ w : ℝ, RCLike.re ((cexp (-s₁ * w) - cexp (-s₂ * w)) /
      ((1 - Real.exp (-w) : ℝ) : ℂ)) = (cexp (-s₁ * w) - cexp (-s₂ * w)).re /
        (1 - Real.exp (-w)) := fun w ↦ div_ofReal_re _ _
  refine ⟨IntegrableOn.congr_fun hi.re (fun w _ ↦ hpt w) measurableSet_Ioi, ?_⟩
  rw [← sub_re, he]
  have h2 : (∫ w in Ioi (0 : ℝ), (cexp (-s₁ * w) - cexp (-s₂ * w)) /
      ((1 - Real.exp (-w) : ℝ) : ℂ)).re = ∫ w in Ioi (0 : ℝ), RCLike.re ((cexp (-s₁ * w) -
        cexp (-s₂ * w)) / ((1 - Real.exp (-w) : ℝ) : ℂ)) := (integral_re hi).symm
  rw [h2]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- `e^{-w/4}/(1 - e^{-w})`. -/
def quarterKernel (w : ℝ) : ℝ := Real.exp (-(w / 4)) / (1 - Real.exp (-w))

theorem quarterKernel_pos {w : ℝ} (hw : 0 < w) : 0 < quarterKernel w :=
  div_pos (Real.exp_pos _) (one_sub_rexp_neg_pos hw)

theorem re_cexp_sub_cexp_line (u w : ℝ) :
    (cexp (-(1 / 4 : ℂ) * w) - cexp (-(1 / 4 + I * u / 2) * w)).re / (1 - Real.exp (-w)) =
      quarterKernel w * (1 - Real.cos (u * w / 2)) := by
  rw [sub_re, Complex.exp_re, Complex.exp_re, quarterKernel]
  have e1 : (-(1 / 4 : ℂ) * w).re = -(w / 4) := by simp; ring
  have e2 : (-(1 / 4 : ℂ) * w).im = 0 := by simp
  have e3 : (-(1 / 4 + I * u / 2) * (w : ℂ)).re = -(w / 4) := by simp; ring
  have e4 : (-(1 / 4 + I * u / 2) * (w : ℂ)).im = -(u * w / 2) := by simp; ring
  rw [e1, e2, e3, e4, Real.cos_zero, Real.cos_neg]
  ring

theorem re_cexp_sub_cexp_shift (a t w : ℝ) :
    (cexp (-(1 / 4 : ℂ) * w) - cexp (-(1 / 4 + a / 2 + I * t / 2) * w)).re /
        (1 - Real.exp (-w)) =
      quarterKernel w * (1 - Real.exp (-(a * (w / 2))) * Real.cos (t * (w / 2))) := by
  rw [sub_re, Complex.exp_re, Complex.exp_re, quarterKernel]
  have e1 : (-(1 / 4 : ℂ) * w).re = -(w / 4) := by simp; ring
  have e2 : (-(1 / 4 : ℂ) * w).im = 0 := by simp
  have e3 : (-(1 / 4 + a / 2 + I * t / 2) * (w : ℂ)).re = -(w / 4) + -(a * (w / 2)) := by
    simp; ring
  have e4 : (-(1 / 4 + a / 2 + I * t / 2) * (w : ℂ)).im = -(t * (w / 2)) := by simp; ring
  rw [e1, e2, e3, e4, Real.cos_zero, Real.cos_neg, Real.exp_add]
  ring

/-- **A2** -/
theorem poissonIntegralDigamma : PoissonIntegralDigamma := by
  intro a ha t
  set c := (digamma (1 / 4 : ℂ)).re with hc
  have hq : (0 : ℝ) < (1 / 4 : ℂ).re := by norm_num
  set P : ℝ → ℝ := fun u ↦ a / (a ^ 2 + (t - u) ^ 2) with hP
  have hP0 : ∀ u, 0 ≤ P u := fun u ↦ by simp only [hP]; positivity
  set K : ℝ → ℝ → ℝ := fun u w ↦ quarterKernel w * (1 - Real.cos (u * w / 2)) with hK
  -- `Re ψ(1/4 + iu/2) = ψ(1/4) + ∫ K(u, w) dw`
  have hline : ∀ u : ℝ, IntegrableOn (K u) (Ioi 0) ∧
      (digamma (1 / 4 + I * u / 2)).re = c + ∫ w in Ioi (0 : ℝ), K u w := by
    intro u
    have h2 : (0 : ℝ) < (1 / 4 + I * u / 2 : ℂ).re := by simp
    obtain ⟨hi, he⟩ := re_digamma_sub_re_digamma hq h2
    refine ⟨hi.congr_fun (fun w _ ↦ re_cexp_sub_cexp_line u w) measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ re_cexp_sub_cexp_line u w, ← he]
    ring
  -- the shifted point
  have h2' : (0 : ℝ) < (1 / 4 + a / 2 + I * t / 2 : ℂ).re := by
    have e : (1 / 4 + a / 2 + I * t / 2 : ℂ).re = 1 / 4 + a / 2 := by simp
    rw [e]
    positivity
  obtain ⟨hsi, hse⟩ := re_digamma_sub_re_digamma hq h2'
  -- the product function
  set F : ℝ × ℝ → ℝ := fun p ↦ P p.1 * K p.1 p.2 with hF
  have hFm : Measurable F := by
    simp only [hF, hP, hK, quarterKernel]
    fun_prop
  have hinner : ∀ w ∈ Ioi (0 : ℝ), ∫ u : ℝ, F (u, w) =
      π * ((cexp (-(1 / 4 : ℂ) * w) - cexp (-(1 / 4 + a / 2 + I * t / 2) * w)).re /
        (1 - Real.exp (-w))) := by
    intro w hw
    have hw' : (0 : ℝ) < w := hw
    rw [re_cexp_sub_cexp_shift]
    have i1 := integrable_poisson_sub ha t
    have i2 : Integrable fun u : ℝ ↦ a / (a ^ 2 + (t - u) ^ 2) * Real.cos (u * (w / 2)) :=
      i1.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have e : ∀ u : ℝ, F (u, w) = quarterKernel w * (a / (a ^ 2 + (t - u) ^ 2) -
        a / (a ^ 2 + (t - u) ^ 2) * Real.cos (u * (w / 2))) := fun u ↦ by
      simp only [hF, hP, hK]
      rw [show u * w / 2 = u * (w / 2) by ring]
      ring
    simp only [e]
    rw [integral_const_mul, integral_sub i1 i2, integral_poisson_sub ha t,
      integral_poisson_sub_mul_cos ha t, abs_of_pos (by positivity : (0 : ℝ) < w / 2)]
    ring
  have hFint : Integrable F (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun w hw ↦ ?_
      have i1 := integrable_poisson_sub ha t
      refine (i1.mul_bdd (c := quarterKernel w * 2)
        (g := fun u : ℝ ↦ quarterKernel w * (1 - Real.cos (u * w / 2))) (by fun_prop)
        (Eventually.of_forall fun u ↦ ?_)).congr (Eventually.of_forall fun u ↦ ?_)
      · have hq0 := (quarterKernel_pos (show (0 : ℝ) < w from hw)).le
        have hc1 := Real.neg_one_le_cos (u * w / 2)
        have hc2 := Real.cos_le_one (u * w / 2)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith
      · rfl
    · have hb := (hsi.const_mul π)
      refine hb.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun w hw ↦ ?_
      rw [← hinner w hw]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hq0 := (quarterKernel_pos (show (0 : ℝ) < w from hw)).le
      have hc2 := Real.cos_le_one (u * w / 2)
      simp only [hF, hK]
      rw [Real.norm_of_nonneg (mul_nonneg (hP0 u) (mul_nonneg hq0 (by linarith)))]
  -- the integrand of A2
  have hpt : ∀ u : ℝ, a / (a ^ 2 + (t - u) ^ 2) * (digamma (1 / 4 + I * u / 2)).re =
      c * P u + ∫ w in Ioi (0 : ℝ), F (u, w) := fun u ↦ by
    have h1 : ∫ w in Ioi (0 : ℝ), F (u, w) = P u * ∫ w in Ioi (0 : ℝ), K u w :=
      integral_const_mul (P u) (K u)
    rw [(hline u).2, h1]
    simp only [hP]
    ring
  have hint : Integrable fun u : ℝ ↦
      a / (a ^ 2 + (t - u) ^ 2) * (digamma (1 / 4 + I * u / 2)).re := by
    have := ((integrable_poisson_sub ha t).const_mul c).add hFint.integral_prod_left
    exact this.congr (Eventually.of_forall fun u ↦ (hpt u).symm)
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add
    ((integrable_poisson_sub ha t).const_mul c) hFint.integral_prod_left, integral_const_mul,
    integral_poisson_sub ha t]
  have hswap : ∫ u : ℝ, ∫ w in Ioi (0 : ℝ), F (u, w) =
      ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, F (u, w) := integral_integral_swap hFint
  rw [hswap, setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, ← hse]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end MertensNote.Inputs
