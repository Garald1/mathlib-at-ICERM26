/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Harald Helfgott
-/
module

public import Mathlib.NumberTheory.MertensNote.Digamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Classical inputs of the Mertens note: Binet's formula and Stirling's series (A3, A4)

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude,
version of 27 November 2026). This file proves its inputs A3 and A4, with the statements copied
verbatim; A1, A2 and A5 are in `Digamma.lean`. As there, `ψ = Complex.digamma = Γ'/Γ`.

* `binetDigamma : BinetDigamma` (A3). By A1, the Frullani integral and
  `∫_0^∞ e^{-zw} dw = 1/z`, `ψ(z) = log z - 1/(2z) - ∫_0^∞ e^{-zw} k(w) dw` for `Re z > 0`, with
  `k(w) = 1/2 - 1/w + 1/(e^w - 1)` (Binet's first formula, differentiated:
  `digamma_eq_log_sub_integral_binetKernel`). The partial fractions of `π cot πx` at
  `x = iw/(2π)` (Mathlib's `cot_series_rep'`) give
  `k(w) = ∑_{n ≥ 1} 2w/(w² + 4π²n²) = 2 ∫_0^∞ sin(wt)/(e^{2πt} - 1) dt`
  (`integral_sin_div_eq_binetKernel`). Fubini and `∫_0^∞ e^{-zw} sin(wt) dw = t/(t² + z²)` then
  give Binet's second formula, differentiated (`integral_cexp_neg_mul_binetKernel`).
* The moments `∫_0^∞ t^m dt/(e^{2πt} - 1) = ∑_{n ≥ 1} m!/(2πn)^{m+1}` (`hasSum_boseMoment`) are
  `1/24`, `1/240` and `1/504` for `m = 1, 3, 5` (`boseMoment_one`, `boseMoment_three`,
  `boseMoment_five`; `ζ(6) = π⁶/945` is `hasSum_zeta_six`).
* `stirlingBounds : StirlingBounds` (A4). The bounds for `ψ` follow from A3 at real `x > 0` and
  `1 - u ≤ 1/(1 + u) ≤ 1 - u + u²` for `u = t²/x²` (`digamma_bounds`). For `log Γ`: by the bounds
  for `ψ`, the function `log Γ(y) - S(y) - (1/(12y) - 1/(360y³))` is antitone on `(0, ∞)` and
  `log Γ(y) - S(y) - (1/(12y) - 1/(360y³) + 1/(1260y⁵))` is monotone; both tend to `0` along the
  integers, by Stirling's formula (Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi`).

Besides `Digamma.lean`, this file uses `Real.hasDerivAt_log_Gamma` and `Complex.digamma_ofReal`
from `Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean`, a file of this branch that is
not in Mathlib at IEANTN's pin.

## AI usage

This file was written by Claude (Anthropic) in November 2026. It compiles, but has not been
reviewed by a human.
-/

@[expose] public section

open Real Complex MeasureTheory Set Filter Topology
open scoped Nat

noncomputable section

namespace MertensNote.Inputs

/-! ## The statements -/

/-- **A3. Binet's second formula, differentiated** [WW27, §12.32] (Appendix A, proof of
Lemma 2.4): for `Re z > 0` the function `t ↦ t / ((t² + z²)(e^{2πt} - 1))` is integrable on `(0, ∞)`
and `ψ(z) = log z - 1/(2z) - 2 ∫₀^∞ t dt / ((t² + z²)(e^{2πt} - 1))` (principal logarithm);
moreover `∫₀^∞ t dt / (e^{2πt} - 1) = 1/24`. -/
def BinetDigamma : Prop :=
  (∀ z : ℂ, 0 < z.re →
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
        ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ))) (Set.Ioi 0) ∧
    Complex.digamma z = Complex.log z - 1 / (2 * z) -
      2 * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
        ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ))) ∧
  ∫ t in Set.Ioi (0 : ℝ), t / (Real.exp (2 * π * t) - 1) = 1 / 24

/-- **A4. Stirling's series with explicit remainders** for real `x > 0` (the series are enveloping;
this follows from A3; needed to evaluate `log Γ(1/4)` and `γ` in Lemma 2.5): with
`S(x) = (x - 1/2) log x - x + (1/2) log 2π`,
`1/(12x) - 1/(360x³) ≤ log Γ(x) - S(x) ≤ 1/(12x) - 1/(360x³) + 1/(1260x⁵)` and
`-1/(12x²) + 1/(120x⁴) - 1/(252x⁶) ≤ ψ(x) - log x + 1/(2x) ≤ -1/(12x²) + 1/(120x⁴)`. -/
def StirlingBounds : Prop :=
  ∀ x : ℝ, 0 < x →
    (1 / (12 * x) - 1 / (360 * x ^ 3) ≤
        Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) ∧
      Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2) ≤
        1 / (12 * x) - 1 / (360 * x ^ 3) + 1 / (1260 * x ^ 5)) ∧
    (-1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - 1 / (252 * x ^ 6) ≤
        (Complex.digamma x).re - Real.log x + 1 / (2 * x) ∧
      (Complex.digamma x).re - Real.log x + 1 / (2 * x) ≤ -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4))

/-! ### The moments `∫_0^∞ t^m/(e^{2πt} - 1) dt` -/

/-- `1/(e^{2πt} - 1) = ∑_{n ≥ 0} e^{-2π(n+1)t}` for `t > 0`. -/
theorem hasSum_rexp_neg_two_pi_mul {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ Real.exp (-(2 * π * ((n : ℝ) + 1)) * t))
      (1 / (Real.exp (2 * π * t) - 1)) := by
  set r := Real.exp (-(2 * π * t)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith)
  have h := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
  have hE : Real.exp (2 * π * t) = r⁻¹ := by rw [hr, Real.exp_neg, inv_inv]
  convert h using 1
  · funext n
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  · rw [hE]
    field_simp [(by linarith : (1 : ℝ) - r ≠ 0)]

theorem integrableOn_pow_mul_rexp_neg_mul (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-c * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := m) (p := 1)
    (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) le_rfl hc
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one, Real.rpow_natCast]

/-- `∫_0^∞ t^m e^{-ct} dt = m!/c^{m+1}`. -/
theorem integral_pow_mul_rexp_neg_mul (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-c * t) = m ! / c ^ (m + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := m + 1) (r := c) (by positivity) hc
  have e : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, e, Real.rpow_natCast, div_pow,
    one_pow] at h
  rw [div_eq_mul_one_div, mul_comm, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Real.rpow_natCast, neg_mul]

/-- `∑_{n ≥ 0} 1/(n + 1)^k` from `∑_{n ≥ 0} 1/n^k`. -/
theorem hasSum_one_div_nat_add_one_pow {k : ℕ} (hk : k ≠ 0) {a : ℝ}
    (h : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) a) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k) a := by
  have := (hasSum_nat_add_iff' 1).2 h
  simpa [zero_pow hk] using this

/-- `∫_0^∞ t^m/(e^{2πt} - 1) dt = ∑_{n ≥ 0} m!/(2π(n + 1))^{m+1}` for `m ≥ 1`. -/
theorem hasSum_boseMoment {m : ℕ} (hm : m ≠ 0) :
    HasSum (fun n : ℕ ↦ (m ! : ℝ) / (2 * π * ((n : ℝ) + 1)) ^ (m + 1))
      (∫ t in Ioi (0 : ℝ), t ^ m / (Real.exp (2 * π * t) - 1)) := by
  have hc : ∀ n : ℕ, 0 < 2 * π * ((n : ℝ) + 1) := fun n ↦ by positivity
  set F : ℕ → ℝ → ℝ := fun n t ↦ t ^ m * Real.exp (-(2 * π * ((n : ℝ) + 1)) * t) with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    integrableOn_pow_mul_rexp_neg_mul m (hc n)
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ = (m ! : ℝ) / (2 * π * ((n : ℝ) + 1)) ^ (m + 1) :=
    fun n ↦ by
      rw [← integral_pow_mul_rexp_neg_mul m (hc n)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      exact Real.norm_of_nonneg (by positivity)
  have hsum : Summable fun n : ℕ ↦ (m ! : ℝ) / (2 * π * ((n : ℝ) + 1)) ^ (m + 1) := by
    have h1 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (m + 1) := by
      have := (summable_nat_add_iff 1).2
        (Real.summable_one_div_nat_pow.2 (by omega : 1 < m + 1))
      simpa using this
    refine (h1.mul_left ((m ! : ℝ) / (2 * π) ^ (m + 1))).congr fun n ↦ ?_
    rw [show (2 * π * ((n : ℝ) + 1)) ^ (m + 1) = (2 * π) ^ (m + 1) * ((n : ℝ) + 1) ^ (m + 1) from
      mul_pow _ _ _]
    field_simp
  have h := hasSum_integral_of_summable_integral_norm hint (by simpa only [hnorm] using hsum)
  convert h using 1
  · funext n
    rw [hF, integral_pow_mul_rexp_neg_mul m (hc n)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [hF]
    rw [tsum_mul_left, (hasSum_rexp_neg_two_pi_mul ht).tsum_eq, mul_one_div]

theorem boseMoment_one :
    ∫ t in Ioi (0 : ℝ), t ^ 1 / (Real.exp (2 * π * t) - 1) = 1 / 24 := by
  refine (hasSum_boseMoment one_ne_zero).unique ?_
  have h := (hasSum_one_div_nat_add_one_pow two_ne_zero hasSum_zeta_two).mul_left
    (1 / (4 * π ^ 2))
  convert h using 1
  · funext n
    simp only [Nat.factorial_one, Nat.cast_one]
    field_simp
    ring
  · field_simp
    ring

theorem boseMoment_three :
    ∫ t in Ioi (0 : ℝ), t ^ 3 / (Real.exp (2 * π * t) - 1) = 1 / 240 := by
  refine (hasSum_boseMoment three_ne_zero).unique ?_
  have h := (hasSum_one_div_nat_add_one_pow four_ne_zero hasSum_zeta_four).mul_left
    (6 / (16 * π ^ 4))
  convert h using 1
  · funext n
    simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    field_simp
    ring
  · field_simp
    ring

theorem bernoulli'_five : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_five]

/-- `ζ(6) = π⁶/945`. -/
theorem hasSum_zeta_six : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) (π ^ 6 / 945) := by
  convert hasSum_zeta_nat (k := 3) three_ne_zero using 1
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six]
  norm_num [Nat.factorial]
  ring

theorem boseMoment_five :
    ∫ t in Ioi (0 : ℝ), t ^ 5 / (Real.exp (2 * π * t) - 1) = 1 / 504 := by
  refine (hasSum_boseMoment (by norm_num : (5 : ℕ) ≠ 0)).unique ?_
  have h := (hasSum_one_div_nat_add_one_pow (by norm_num : (6 : ℕ) ≠ 0) hasSum_zeta_six).mul_left
    (120 / (64 * π ^ 6))
  convert h using 1
  · funext n
    simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    field_simp
    ring
  · field_simp
    ring

/-! ### The kernel of Binet's first formula -/

/-- The kernel `1/2 - 1/w + 1/(e^w - 1)` of Binet's first formula. -/
def binetKernel (w : ℝ) : ℝ := 1 / 2 - 1 / w + 1 / (Real.exp w - 1)

/-- `cosh(w/2)/(2 sinh(w/2)) = 1/2 + 1/(e^w - 1)` for `w > 0`. -/
theorem cosh_div_two_mul_sinh {w : ℝ} (hw : 0 < w) :
    Real.cosh (w / 2) / (2 * Real.sinh (w / 2)) = 1 / 2 + 1 / (Real.exp w - 1) := by
  set E := Real.exp (w / 2) with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by linarith)
  have hw2 : Real.exp w = E ^ 2 := by rw [hE, ← Real.exp_nat_mul]; ring_nf
  rw [Real.cosh_eq, Real.sinh_eq, hw2, Real.exp_neg, ← hE]
  have h1 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : E - E⁻¹ ≠ 0 := by
    have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE1
    linarith
  have h0 : E ≠ 0 := by linarith
  field_simp
  ring

/-- `(i/2π) (1/(ai - c) + 1/(ai + c)) = a/(π(a² + c²))` for real `a ≠ 0` and `c`. -/
theorem I_div_two_pi_mul_cotTerm {a c : ℝ} (ha : a ≠ 0) :
    I / (2 * π) * (1 / ((a : ℂ) * I - c) + 1 / ((a : ℂ) * I + c)) =
      ((a / (π * (a ^ 2 + c ^ 2)) : ℝ) : ℂ) := by
  have h1 : (a : ℂ) * I - c ≠ 0 := fun h ↦ ha (by simpa using congrArg im h)
  have h2 : (a : ℂ) * I + c ≠ 0 := fun h ↦ ha (by simpa using congrArg im h)
  have h3 : (a : ℂ) ^ 2 + (c : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, ofReal_ne_zero]
    positivity
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_add_div _ _ h1 h2]
  have e : ((a : ℂ) * I - c) * ((a : ℂ) * I + c) = -((a : ℂ) ^ 2 + (c : ℂ) ^ 2) := by
    ring_nf
    rw [I_sq]
    ring
  rw [e]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The partial fractions of `coth`**: `1/2 - 1/w + 1/(e^w - 1) = ∑_{n ≥ 1} 2w/(w² + 4π²n²)`,
from the partial fractions of `π cot(πx)` at `x = iw/(2π)`. -/
theorem hasSum_binetKernel {w : ℝ} (hw : 0 < w) :
    HasSum (fun n : ℕ ↦ 2 * w / (w ^ 2 + (2 * π * ((n : ℝ) + 1)) ^ 2)) (binetKernel w) := by
  set a : ℝ := w / (2 * π) with ha
  have ha0 : 0 < a := by positivity
  set x : ℂ := (a : ℂ) * I with hx
  have hxH : 0 < x.im := by simpa [hx] using ha0
  have hz : x ∈ Complex.integerComplement :=
    UpperHalfPlane.coe_mem_integerComplement ⟨x, hxH⟩
  have h2 : HasSum (fun n : ℕ ↦ 1 / (x - (n + 1)) + 1 / (x + (n + 1)))
      (π * cot (π * x) - 1 / x) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have h3 := h2.mul_left (I / (2 * π))
  rw [← Complex.hasSum_ofReal]
  convert h3 using 1
  · funext n
    have e : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, hx, I_div_two_pi_mul_cotTerm ha0.ne', ofReal_inj, ha]
    field_simp
  · have hπx : (π : ℂ) * x = ((w / 2 : ℝ) : ℂ) * I := by
      rw [hx, ha]
      push_cast
      field_simp
    have hS : Real.sinh (w / 2) ≠ 0 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(w / 2)) < Real.exp (w / 2) := Real.exp_lt_exp.2 (by linarith)
      exact (div_pos (sub_pos.2 h1) two_pos).ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hπx, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cosh,
      ← ofReal_sinh, binetKernel, sub_add_eq_add_sub, ← cosh_div_two_mul_sinh hw, hx, ha]
    have hS' : (Real.sinh (w / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hS
    have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
    push_cast
    field_simp

theorem integrableOn_boseMoment {m : ℕ} (h : ∫ t in Ioi (0 : ℝ),
      t ^ m / (Real.exp (2 * π * t) - 1) ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ m / (Real.exp (2 * π * t) - 1)) (Ioi 0) :=
  Integrable.of_integral_ne_zero h

/-! ### `∫_0^∞ sin(wt)/(e^{2πt} - 1) dt = k(w)/2` -/

/-- `∫_0^∞ sin(wt) e^{-ct} dt = w/(w² + c²)`. -/
theorem integral_sin_mul_rexp_neg_mul (w : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.sin (w * t) * Real.exp (-c * t) = w / (w ^ 2 + c ^ 2) := by
  set d : ℂ := (c : ℂ) - w * I with hd
  have hd0 : 0 < d.re := by simp [hd, hc]
  have him : ∫ t in Ioi (0 : ℝ), (cexp (-d * t)).im = (∫ t in Ioi (0 : ℝ), cexp (-d * t)).im :=
    integral_im (integrableOn_cexp_neg_mul hd0)
  rw [integral_cexp_neg_mul hd0] at him
  have e1 : ∀ t : ℝ, (cexp (-d * t)).im = Real.sin (w * t) * Real.exp (-c * t) := fun t ↦ by
    rw [Complex.exp_im]
    simp only [hd, neg_mul, neg_re, neg_im, mul_re, mul_im, sub_re, sub_im, ofReal_re,
      ofReal_im, I_re, I_im]
    ring_nf
  have e2 : (1 / d).im = w / (w ^ 2 + c ^ 2) := by
    rw [one_div, inv_im, Complex.normSq_apply]
    simp only [hd, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    ring_nf
  simp_rw [e1] at him
  rw [him, e2]

/-- `∫_0^∞ sin(wt)/(e^{2πt} - 1) dt = ∑_{n ≥ 1} w/(w² + 4π²n²)`. -/
theorem hasSum_integral_sin_div (w : ℝ) :
    HasSum (fun n : ℕ ↦ w / (w ^ 2 + (2 * π * ((n : ℝ) + 1)) ^ 2))
      (∫ t in Ioi (0 : ℝ), Real.sin (w * t) / (Real.exp (2 * π * t) - 1)) := by
  have hc : ∀ n : ℕ, 0 < 2 * π * ((n : ℝ) + 1) := fun n ↦ by positivity
  set F : ℕ → ℝ → ℝ := fun n t ↦ Real.sin (w * t) * Real.exp (-(2 * π * ((n : ℝ) + 1)) * t)
    with hF
  have hbound : ∀ n, ∀ t ∈ Ioi (0 : ℝ),
      ‖F n t‖ ≤ |w| * (t ^ 1 * Real.exp (-(2 * π * ((n : ℝ) + 1)) * t)) := by
    intro n t (ht : 0 < t)
    have hs := Real.abs_sin_le_abs (x := w * t)
    rw [abs_mul, abs_of_pos ht] at hs
    have he := Real.exp_pos (-(2 * π * ((n : ℝ) + 1)) * t)
    rw [hF, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg he.le, pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs he.le
  have hdom : ∀ n : ℕ, IntegrableOn
      (fun t : ℝ ↦ |w| * (t ^ 1 * Real.exp (-(2 * π * ((n : ℝ) + 1)) * t))) (Ioi 0) :=
    fun n ↦ (integrableOn_pow_mul_rexp_neg_mul 1 (hc n)).const_mul |w|
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦ by
    refine Integrable.mono' (hdom n) ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall (hbound n)))
    exact (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hnorm : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ ≤ |w| / (2 * π * ((n : ℝ) + 1)) ^ 2 := fun n ↦
    calc ∫ t in Ioi (0 : ℝ), ‖F n t‖
        ≤ ∫ t in Ioi (0 : ℝ), |w| * (t ^ 1 * Real.exp (-(2 * π * ((n : ℝ) + 1)) * t)) :=
          setIntegral_mono_on (hint n).norm (hdom n) measurableSet_Ioi (hbound n)
      _ = |w| / (2 * π * ((n : ℝ) + 1)) ^ 2 := by
          rw [integral_const_mul, integral_pow_mul_rexp_neg_mul 1 (hc n)]
          simp only [Nat.factorial_one, Nat.cast_one, Nat.reduceAdd]
          ring
  have hsum : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) hnorm ?_
    refine ((hasSum_boseMoment one_ne_zero).summable.mul_left |w|).congr fun n ↦ ?_
    simp only [Nat.factorial_one, Nat.cast_one, Nat.reduceAdd]
    ring
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  convert h using 1
  · funext n
    simp only [hF]
    rw [integral_sin_mul_rexp_neg_mul w (hc n)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [hF]
    rw [tsum_mul_left, (hasSum_rexp_neg_two_pi_mul ht).tsum_eq, mul_one_div]

/-- `2 ∫_0^∞ sin(wt)/(e^{2πt} - 1) dt = 1/2 - 1/w + 1/(e^w - 1)` for `w > 0`. -/
theorem integral_sin_div_eq_binetKernel {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), Real.sin (w * t) / (Real.exp (2 * π * t) - 1) = binetKernel w / 2 := by
  refine (hasSum_integral_sin_div w).unique ?_
  convert (hasSum_binetKernel hw).div_const 2 using 1
  funext n
  ring

/-! ### Binet's second formula, differentiated -/

/-- `∫_0^∞ e^{-zw} sin(wt) dw = t/(t² + z²)` for `Re z > 0`. -/
theorem integral_cexp_neg_mul_sin {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    ∫ w in Ioi (0 : ℝ), cexp (-z * w) * (Real.sin (w * t) : ℂ) = t / (t ^ 2 + z ^ 2) := by
  have h1 : 0 < (z + t * I).re := by simpa using hz
  have h2 : 0 < (z - t * I).re := by simpa using hz
  have e : ∀ w : ℝ, cexp (-z * w) * (Real.sin (w * t) : ℂ) =
      I / 2 * (cexp (-(z + t * I) * w) - cexp (-(z - t * I) * w)) := fun w ↦ by
    have ea : cexp (-(z + t * I) * w) = cexp (-z * w) * cexp (-((w : ℂ) * t) * I) := by
      rw [← Complex.exp_add]
      ring_nf
    have eb : cexp (-(z - t * I) * w) = cexp (-z * w) * cexp ((w : ℂ) * t * I) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [ofReal_sin, ofReal_mul, Complex.sin, ea, eb]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub (integrableOn_cexp_neg_mul h1)
    (integrableOn_cexp_neg_mul h2), integral_cexp_neg_mul h1, integral_cexp_neg_mul h2]
  have n1 : z + t * I ≠ 0 := fun h ↦ by simp [h] at h1
  have n2 : z - t * I ≠ 0 := fun h ↦ by simp [h] at h2
  have hp : (z + t * I) * (z - t * I) = t ^ 2 + z ^ 2 := by
    ring_nf
    rw [I_sq]
    ring
  have n3 : (t : ℂ) ^ 2 + z ^ 2 ≠ 0 := by rw [← hp]; exact mul_ne_zero n1 n2
  rw [div_sub_div _ _ n1 n2, hp]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `∫_0^∞ e^{-zw} k(w) dw = 2 ∫_0^∞ t dt/((t² + z²)(e^{2πt} - 1))` for `Re z > 0`, by Fubini,
since `k(w) = 2 ∫_0^∞ sin(wt)/(e^{2πt} - 1) dt`. -/
theorem integral_cexp_neg_mul_binetKernel {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
        ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ))) (Ioi 0) ∧
    ∫ w in Ioi (0 : ℝ), cexp (-z * w) * (binetKernel w : ℂ) =
      2 * ∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) *
        ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ)) := by
  set g : ℝ → ℝ := fun t ↦ 1 / (Real.exp (2 * π * t) - 1) with hg
  set F : ℝ → ℝ → ℂ := fun w t ↦ cexp (-z * w) * ((Real.sin (w * t) * g t : ℝ) : ℂ) with hF
  have hA : Integrable (fun w : ℝ ↦ |w| * Real.exp (-z.re * w)) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_mul_rexp_neg_mul hz).congr_fun (fun w (hw : 0 < w) ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos hw]
  have h24 : ∫ t in Ioi (0 : ℝ), t ^ 1 / (Real.exp (2 * π * t) - 1) ≠ 0 := by
    rw [boseMoment_one]; norm_num
  have hB : Integrable (fun t : ℝ ↦ |t * g t|) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_boseMoment h24).abs.congr ?_
    refine Eventually.of_forall fun t ↦ ?_
    simp only [hg, pow_one, mul_one_div]
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (hA.mul_prod hB).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have : Measurable (Function.uncurry F) := by
        simp only [hF, hg, Function.uncurry_def]
        fun_prop
      exact this.aestronglyMeasurable
    · obtain ⟨w, t⟩ := p
      simp only [Function.uncurry_apply_pair, hF]
      rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_mul]
      have hre : (-z * (w : ℂ)).re = -z.re * w := by simp
      rw [hre]
      have hs := Real.abs_sin_le_abs (x := w * t)
      rw [abs_mul] at hs
      have he := Real.exp_pos (-z.re * w)
      calc Real.exp (-z.re * w) * (|Real.sin (w * t)| * |g t|)
          ≤ Real.exp (-z.re * w) * (|w| * |t| * |g t|) := by gcongr
        _ = |w| * Real.exp (-z.re * w) * |t * g t| := by rw [abs_mul]; ring
  -- the inner integrals
  have hin1 : ∀ w ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F w t =
      cexp (-z * w) * ((binetKernel w / 2 : ℝ) : ℂ) := fun w (hw : 0 < w) ↦ by
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, ← integral_sin_div_eq_binetKernel hw]
    simp only [hg, mul_one_div]
  have hin2 : ∀ t ∈ Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), F w t =
      (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ)) :=
    fun t _ ↦ by
      simp only [hF, hg, ofReal_mul]
      have e : ∀ w : ℝ, cexp (-z * w) * ((Real.sin (w * t) : ℂ) *
          ((1 / (Real.exp (2 * π * t) - 1) : ℝ) : ℂ)) = cexp (-z * w) * (Real.sin (w * t) : ℂ) *
          ((1 / (Real.exp (2 * π * t) - 1) : ℝ) : ℂ) := fun w ↦ by ring
      simp_rw [e]
      rw [integral_mul_const, integral_cexp_neg_mul_sin hz, ofReal_div, ofReal_one, mul_one_div,
        div_div]
  have hswap := integral_integral_swap hF_int
  refine ⟨?_, ?_⟩
  · have hI : IntegrableOn (fun t ↦ ∫ w in Ioi (0 : ℝ), F w t) (Ioi 0) :=
      hF_int.integral_prod_right
    exact hI.congr_fun (fun t ht ↦ hin2 t ht) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hin2] at hswap
    rw [← hswap, setIntegral_congr_fun measurableSet_Ioi hin1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    push_cast
    ring

/-- `k(w) = 1/(1 - e^{-w}) - 1/w - 1/2` for `w > 0`. -/
theorem binetKernel_eq {w : ℝ} (hw : 0 < w) :
    binetKernel w = 1 / (1 - Real.exp (-w)) - 1 / w - 1 / 2 := by
  have hE : 1 < Real.exp w := Real.one_lt_exp_iff.2 hw
  have h1 : Real.exp w - 1 ≠ 0 := by linarith
  have h2 : 1 - Real.exp (-w) ≠ 0 := (one_sub_rexp_neg_pos hw).ne'
  rw [binetKernel, Real.exp_neg]
  have h3 : 1 - (Real.exp w)⁻¹ = (Real.exp w - 1) / Real.exp w := by
    field_simp
  rw [h3]
  field_simp
  ring

/-- **Binet's first formula, differentiated**: `ψ(z) = log z - 1/(2z) - ∫_0^∞ e^{-zw} k(w) dw`
for `Re z > 0`, from A1, the Frullani integral and `∫_0^∞ e^{-zw} dw = 1/z`. -/
theorem digamma_eq_log_sub_integral_binetKernel {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = Complex.log z - 1 / (2 * z) -
      ∫ w in Ioi (0 : ℝ), cexp (-z * w) * (binetKernel w : ℂ) := by
  obtain ⟨hG, hψ⟩ := gaussIntegral z hz
  have hL := integrableOn_frullani hz
  have hE := (integrableOn_cexp_neg_mul hz).const_mul (1 / 2 : ℂ)
  have heq : ∀ w ∈ Ioi (0 : ℝ), cexp (-z * w) * (binetKernel w : ℂ) =
      (cexp (-(w : ℂ)) - cexp (-z * w)) / w - (((Real.exp (-w) / w : ℝ) : ℂ) -
        Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)) - 1 / 2 * cexp (-z * w) :=
    fun w (hw : 0 < w) ↦ by
      have h1 : ((1 - Real.exp (-w) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_sub_rexp_neg_pos hw).ne'
      have h2 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
      rw [binetKernel_eq hw, ← ofReal_neg, ← ofReal_exp]
      push_cast
      push_cast at h1
      field_simp
      ring
  have hLG : IntegrableOn (fun w : ℝ ↦ (cexp (-(w : ℂ)) - cexp (-z * w)) / w -
      (((Real.exp (-w) / w : ℝ) : ℂ) - Complex.exp (-z * w) / ((1 - Real.exp (-w) : ℝ) : ℂ)))
      (Ioi 0) := hL.sub hG
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hLG hE,
    integral_sub hL hG, integral_frullani hz, ← hψ, integral_const_mul,
    integral_cexp_neg_mul hz]
  ring

/-- **A3** -/
theorem binetDigamma : BinetDigamma := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · obtain ⟨hint, heq⟩ := integral_cexp_neg_mul_binetKernel hz
    exact ⟨hint, by rw [digamma_eq_log_sub_integral_binetKernel hz, heq]⟩
  · simpa only [pow_one] using boseMoment_one

/-! ### Stirling's series for `ψ` with explicit remainders -/

/-- The integrand `t/((t² + x²)(e^{2πt} - 1))` of Binet's second formula at real `x`. -/
def binetIntegrand (x t : ℝ) : ℝ := t / ((t ^ 2 + x ^ 2) * (Real.exp (2 * π * t) - 1))

/-- `ψ(x) - log x + 1/(2x) = -2 ∫_0^∞ t dt/((t² + x²)(e^{2πt} - 1))` for real `x > 0`. -/
theorem re_digamma_sub_log_add_eq {x : ℝ} (hx : 0 < x) :
    (Complex.digamma x).re - Real.log x + 1 / (2 * x) =
      -2 * ∫ t in Ioi (0 : ℝ), binetIntegrand x t := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have h := digamma_eq_log_sub_integral_binetKernel hx'
  rw [(integral_cexp_neg_mul_binetKernel hx').2] at h
  have e : ∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + (x : ℂ) ^ 2) *
      ((Real.exp (2 * π * t) - 1 : ℝ) : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), binetIntegrand x t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [binetIntegrand]
    push_cast
    ring
  have e2 : Complex.log x - 1 / (2 * x) - 2 * ((∫ t in Ioi (0 : ℝ), binetIntegrand x t : ℝ) : ℂ) =
      ((Real.log x - 1 / (2 * x) - 2 * ∫ t in Ioi (0 : ℝ), binetIntegrand x t : ℝ) : ℂ) := by
    rw [← ofReal_log hx.le]
    push_cast
    ring
  rw [h, e, e2, ofReal_re]
  ring

/-- `q/x² - q t²/x⁴ ≤ q/(t² + x²) ≤ q/x² - q t²/x⁴ + q t⁴/x⁶` with `q = t/(e^{2πt} - 1)`. -/
theorem binetIntegrand_bounds {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    t ^ 1 / (Real.exp (2 * π * t) - 1) / x ^ 2 - t ^ 3 / (Real.exp (2 * π * t) - 1) / x ^ 4 ≤
        binetIntegrand x t ∧
      binetIntegrand x t ≤ t ^ 1 / (Real.exp (2 * π * t) - 1) / x ^ 2 -
        t ^ 3 / (Real.exp (2 * π * t) - 1) / x ^ 4 +
        t ^ 5 / (Real.exp (2 * π * t) - 1) / x ^ 6 := by
  have hE : 0 < Real.exp (2 * π * t) - 1 := by
    have : 1 < Real.exp (2 * π * t) := Real.one_lt_exp_iff.2 (by positivity)
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = t / (Real.exp (2 * π * t) - 1) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ div_pos ht hE
  have hs : 0 < t ^ 2 + x ^ 2 := by positivity
  have e0 : t ^ 1 / (Real.exp (2 * π * t) - 1) = q := by rw [hq, pow_one]
  have e1 : binetIntegrand x t = q / (t ^ 2 + x ^ 2) := by
    rw [binetIntegrand, hq, div_div, mul_comm (Real.exp (2 * π * t) - 1)]
  have e3 : t ^ 3 / (Real.exp (2 * π * t) - 1) = q * t ^ 2 := by
    rw [hq]
    field_simp
  have e5 : t ^ 5 / (Real.exp (2 * π * t) - 1) = q * t ^ 4 := by
    rw [hq]
    field_simp
  rw [e0, e1, e3, e5]
  constructor
  · rw [← sub_nonneg]
    have e : q / (t ^ 2 + x ^ 2) - (q / x ^ 2 - q * t ^ 2 / x ^ 4) =
        q * t ^ 4 / (x ^ 4 * (t ^ 2 + x ^ 2)) := by
      field_simp
      ring
    rw [e]
    positivity
  · rw [← sub_nonneg]
    have e : q / x ^ 2 - q * t ^ 2 / x ^ 4 + q * t ^ 4 / x ^ 6 - q / (t ^ 2 + x ^ 2) =
        q * t ^ 6 / (x ^ 6 * (t ^ 2 + x ^ 2)) := by
      field_simp
      ring
    rw [e]
    positivity

theorem integrableOn_boseMoment_one :
    IntegrableOn (fun t : ℝ ↦ t ^ 1 / (Real.exp (2 * π * t) - 1)) (Ioi 0) :=
  integrableOn_boseMoment (by rw [boseMoment_one]; norm_num)

theorem integrableOn_boseMoment_three :
    IntegrableOn (fun t : ℝ ↦ t ^ 3 / (Real.exp (2 * π * t) - 1)) (Ioi 0) :=
  integrableOn_boseMoment (by rw [boseMoment_three]; norm_num)

theorem integrableOn_boseMoment_five :
    IntegrableOn (fun t : ℝ ↦ t ^ 5 / (Real.exp (2 * π * t) - 1)) (Ioi 0) :=
  integrableOn_boseMoment (by rw [boseMoment_five]; norm_num)

theorem integrableOn_binetIntegrand {x : ℝ} (hx : 0 < x) :
    IntegrableOn (binetIntegrand x) (Ioi 0) := by
  refine (integrableOn_boseMoment_one.div_const (x ^ 2)).mono' ?_
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) ↦ ?_))
  · have : Measurable (binetIntegrand x) := by
      unfold binetIntegrand
      fun_prop
    exact this.aestronglyMeasurable
  · have hE : 0 < Real.exp (2 * π * t) - 1 := by
      have : 1 < Real.exp (2 * π * t) := Real.one_lt_exp_iff.2 (by positivity)
      linarith
    rw [binetIntegrand, Real.norm_of_nonneg (by positivity), pow_one, div_div,
      mul_comm (Real.exp (2 * π * t) - 1)]
    gcongr
    nlinarith

/-- `1/(24x²) - 1/(240x⁴) ≤ ∫_0^∞ t dt/((t² + x²)(e^{2πt} - 1)) ≤
1/(24x²) - 1/(240x⁴) + 1/(504x⁶)`. -/
theorem integral_binetIntegrand_bounds {x : ℝ} (hx : 0 < x) :
    1 / 24 / x ^ 2 - 1 / 240 / x ^ 4 ≤ ∫ t in Ioi (0 : ℝ), binetIntegrand x t ∧
      ∫ t in Ioi (0 : ℝ), binetIntegrand x t ≤
        1 / 24 / x ^ 2 - 1 / 240 / x ^ 4 + 1 / 504 / x ^ 6 := by
  have i1 := integrableOn_boseMoment_one.div_const (x ^ 2)
  have i3 := integrableOn_boseMoment_three.div_const (x ^ 4)
  have i5 := integrableOn_boseMoment_five.div_const (x ^ 6)
  have hJ := integrableOn_binetIntegrand hx
  have hlow : IntegrableOn (fun t : ℝ ↦ t ^ 1 / (Real.exp (2 * π * t) - 1) / x ^ 2 -
      t ^ 3 / (Real.exp (2 * π * t) - 1) / x ^ 4) (Ioi 0) := i1.sub i3
  have hup : IntegrableOn (fun t : ℝ ↦ t ^ 1 / (Real.exp (2 * π * t) - 1) / x ^ 2 -
      t ^ 3 / (Real.exp (2 * π * t) - 1) / x ^ 4 +
      t ^ 5 / (Real.exp (2 * π * t) - 1) / x ^ 6) (Ioi 0) := hlow.add i5
  have vlow : ∫ t in Ioi (0 : ℝ), (t ^ 1 / (Real.exp (2 * π * t) - 1) / x ^ 2 -
      t ^ 3 / (Real.exp (2 * π * t) - 1) / x ^ 4) = 1 / 24 / x ^ 2 - 1 / 240 / x ^ 4 := by
    rw [integral_sub i1 i3, integral_div, integral_div, boseMoment_one, boseMoment_three]
  have vup : ∫ t in Ioi (0 : ℝ), (t ^ 1 / (Real.exp (2 * π * t) - 1) / x ^ 2 -
      t ^ 3 / (Real.exp (2 * π * t) - 1) / x ^ 4 +
      t ^ 5 / (Real.exp (2 * π * t) - 1) / x ^ 6) =
      1 / 24 / x ^ 2 - 1 / 240 / x ^ 4 + 1 / 504 / x ^ 6 := by
    rw [integral_add hlow i5, vlow, integral_div, boseMoment_five]
  constructor
  · rw [← vlow]
    exact setIntegral_mono_on hlow hJ measurableSet_Ioi fun t ht ↦ (binetIntegrand_bounds hx ht).1
  · rw [← vup]
    exact setIntegral_mono_on hJ hup measurableSet_Ioi fun t ht ↦ (binetIntegrand_bounds hx ht).2

/-- The bounds of A4 for `ψ`. -/
theorem digamma_bounds {x : ℝ} (hx : 0 < x) :
    -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - 1 / (252 * x ^ 6) ≤
        (Complex.digamma x).re - Real.log x + 1 / (2 * x) ∧
      (Complex.digamma x).re - Real.log x + 1 / (2 * x) ≤
        -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) := by
  rw [re_digamma_sub_log_add_eq hx]
  obtain ⟨h1, h2⟩ := integral_binetIntegrand_bounds hx
  constructor
  · have e : -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) - 1 / (252 * x ^ 6) =
        -2 * (1 / 24 / x ^ 2 - 1 / 240 / x ^ 4 + 1 / 504 / x ^ 6) := by
      field_simp
      ring
    rw [e]
    linarith
  · have e : -1 / (12 * x ^ 2) + 1 / (120 * x ^ 4) = -2 * (1 / 24 / x ^ 2 - 1 / 240 / x ^ 4) := by
      field_simp
      ring
    rw [e]
    linarith

/-! ### Stirling's series for `log Γ` with explicit remainders -/

/-- `log Γ(y) - S(y)`, where `S(y) = (y - 1/2) log y - y + (1/2) log 2π`. -/
def stirlingRem (y : ℝ) : ℝ :=
  Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y + Real.log (2 * π) / 2)

theorem hasDerivAt_stirlingRem {y : ℝ} (hy : 0 < y) :
    HasDerivAt stirlingRem ((Complex.digamma y).re - Real.log y + 1 / (2 * y)) y := by
  have h1 := Real.hasDerivAt_log_Gamma hy
  have h2 := ((((hasDerivAt_id y).sub_const (1 / 2)).mul (Real.hasDerivAt_log hy.ne')).sub
    (hasDerivAt_id y)).add_const (Real.log (2 * π) / 2)
  have h := h1.sub h2
  rw [Complex.digamma_ofReal hy, ofReal_re]
  convert h using 1
  simp only [id, one_mul]
  field_simp
  ring

/-- The derivative of `1/(c y^{k+1})`. -/
theorem hasDerivAt_one_div_mul_pow {c y : ℝ} (hc : c ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦ 1 / (c * y ^ (k + 1))) (-((k : ℝ) + 1) / (c * y ^ (k + 2))) y := by
  have h := ((hasDerivAt_pow (k + 1) y).const_mul c).inv (mul_ne_zero hc (pow_ne_zero _ hy))
  convert h using 1
  · funext y
    rw [one_div]
    rfl
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- `1/(12y) - 1/(360y³)` has derivative `-1/(12y²) + 1/(120y⁴)`. -/
theorem hasDerivAt_stirlingLower {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ 1 / (12 * y) - 1 / (360 * y ^ 3))
      (-1 / (12 * y ^ 2) + 1 / (120 * y ^ 4)) y := by
  have h := (hasDerivAt_one_div_mul_pow (by norm_num : (12 : ℝ) ≠ 0) hy 0).sub
    (hasDerivAt_one_div_mul_pow (by norm_num : (360 : ℝ) ≠ 0) hy 2)
  convert h using 1
  · funext y
    simp
  · push_cast
    field_simp
    ring

/-- `1/(12y) - 1/(360y³) + 1/(1260y⁵)` has derivative
`-1/(12y²) + 1/(120y⁴) - 1/(252y⁶)`. -/
theorem hasDerivAt_stirlingUpper {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ 1 / (12 * y) - 1 / (360 * y ^ 3) + 1 / (1260 * y ^ 5))
      (-1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) - 1 / (252 * y ^ 6)) y := by
  have h := (hasDerivAt_stirlingLower hy).add
    (hasDerivAt_one_div_mul_pow (by norm_num : (1260 : ℝ) ≠ 0) hy 4)
  convert h using 1
  push_cast
  field_simp
  ring

/-- `log Γ(n + 1) - S(n + 1) = log (stirlingSeq (n + 1)) - (1/2) log π`. -/
theorem stirlingRem_nat_add_one (m : ℕ) :
    stirlingRem ((m : ℝ) + 1) = Real.log (Stirling.stirlingSeq (m + 1)) - Real.log π / 2 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [Stirling.log_stirlingSeq_formula, stirlingRem, Real.Gamma_nat_eq_factorial,
    Nat.factorial_succ]
  push_cast
  rw [Real.log_mul hm.ne' hf.ne', Real.log_mul two_ne_zero hm.ne',
    Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

theorem tendsto_stirlingRem :
    Tendsto (fun m : ℕ ↦ stirlingRem ((m : ℝ) + 1)) atTop (𝓝 0) := by
  have h := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log
    (Real.sqrt_ne_zero'.2 Real.pi_pos)).sub_const (Real.log π / 2)
  rw [Real.log_sqrt Real.pi_pos.le, sub_self] at h
  refine h.congr fun m ↦ ?_
  rw [stirlingRem_nat_add_one]
  rfl

theorem tendsto_stirlingLower :
    Tendsto (fun m : ℕ ↦ 1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3)) atTop
      (𝓝 0) := by
  have hv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := (hv.div_const 12).sub ((hv.pow 3).div_const 360)
  rw [zero_div, zero_pow (by norm_num), zero_div, sub_zero] at h
  refine h.congr fun m ↦ ?_
  field_simp

theorem tendsto_stirlingUpper :
    Tendsto (fun m : ℕ ↦ 1 / (12 * ((m : ℝ) + 1)) - 1 / (360 * ((m : ℝ) + 1) ^ 3) +
      1 / (1260 * ((m : ℝ) + 1) ^ 5)) atTop (𝓝 0) := by
  have hv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := tendsto_stirlingLower.add ((hv.pow 5).div_const 1260)
  rw [zero_pow (by norm_num), zero_div, add_zero] at h
  refine h.congr fun m ↦ ?_
  field_simp

/-- **A4** -/
theorem stirlingBounds : StirlingBounds := by
  intro x hx
  refine ⟨⟨?_, ?_⟩, digamma_bounds hx⟩
  · -- `log Γ - S - (1/(12y) - 1/(360y³))` is antitone and tends to `0`
    set R : ℝ → ℝ := fun y ↦ stirlingRem y - (1 / (12 * y) - 1 / (360 * y ^ 3)) with hRdef
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt R ((Complex.digamma y).re - Real.log y +
        1 / (2 * y) - (-1 / (12 * y ^ 2) + 1 / (120 * y ^ 4))) y := fun y (hy : 0 < y) ↦
      (hasDerivAt_stirlingRem hy).sub (hasDerivAt_stirlingLower hy.ne')
    have hanti : AntitoneOn R (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Ioi]
        exact fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi]
        intro y hy
        rw [(hd y hy).deriv]
        linarith [(digamma_bounds (show 0 < y from hy)).2]
    have hlim : Tendsto (fun m : ℕ ↦ R ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_stirlingRem.sub tendsto_stirlingLower
      rw [sub_zero] at this
      exact this
    have h0 : 0 ≤ R x := by
      refine le_of_tendsto hlim (eventually_atTop.2 ⟨⌈x⌉₊, fun m hm ↦ ?_⟩)
      have hxm : x ≤ (m : ℝ) + 1 := by
        have := Nat.le_ceil x
        have : (⌈x⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact hanti hx (show (0 : ℝ) < (m : ℝ) + 1 by positivity) hxm
    simp only [hRdef, stirlingRem] at h0
    linarith
  · -- `log Γ - S - (1/(12y) - 1/(360y³) + 1/(1260y⁵))` is monotone and tends to `0`
    set R : ℝ → ℝ := fun y ↦ stirlingRem y -
      (1 / (12 * y) - 1 / (360 * y ^ 3) + 1 / (1260 * y ^ 5)) with hRdef
    have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt R ((Complex.digamma y).re - Real.log y +
        1 / (2 * y) - (-1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) - 1 / (252 * y ^ 6))) y :=
      fun y (hy : 0 < y) ↦ (hasDerivAt_stirlingRem hy).sub (hasDerivAt_stirlingUpper hy.ne')
    have hmono : MonotoneOn R (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Ioi]
        exact fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi]
        intro y hy
        rw [(hd y hy).deriv]
        linarith [(digamma_bounds (show 0 < y from hy)).1]
    have hlim : Tendsto (fun m : ℕ ↦ R ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_stirlingRem.sub tendsto_stirlingUpper
      rw [sub_zero] at this
      exact this
    have h0 : R x ≤ 0 := by
      refine ge_of_tendsto hlim (eventually_atTop.2 ⟨⌈x⌉₊, fun m hm ↦ ?_⟩)
      have hxm : x ≤ (m : ℝ) + 1 := by
        have := Nat.le_ceil x
        have : (⌈x⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact hmono hx (show (0 : ℝ) < (m : ℝ) + 1 by positivity) hxm
    simp only [hRdef, stirlingRem] at h0
    linarith

end MertensNote.Inputs
