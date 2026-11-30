/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Harald Helfgott
-/
module

public import Mathlib.NumberTheory.WeilExplicitFormula.PartialFractions
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # Classical inputs of the Mertens note: the zeta function (C1, C2)

The note is *Explicit bounds for the Mertens function under the Riemann hypothesis* (Claude,
version of 27 November 2026). This file proves its inputs C1 and C2, with the statements copied
verbatim.

* `sumReInvZeros` (C1): `∑_ρ Re(1/ρ) = 1 + γ/2 - (1/2) log 4π`, over the non-trivial zeros with
  multiplicity. By the partial fractions of `ξ'/ξ` (`PartialFractions.lean`), the function
  `ξ'/ξ(z) - ∑_ρ m_ρ (1/(z - ρ) - 1/(2 - ρ))` is constant off the zeros; comparing `z = 1` with
  `z = 0` and using `ξ'/ξ(1 - s) = -ξ'/ξ(s)` gives
  `∑_ρ m_ρ (1/ρ + 1/(1 - ρ)) = 2 ξ'/ξ(1)`. Both families of real parts are nonnegative, and they
  have the same sum by the symmetry `ρ ↦ 1 - ρ` of the zeros, with multiplicity. Finally
  `ξ'/ξ(1) = Λ₀(1) = (γ - log 4π)/2 + 1` (Mathlib's `completedRiemannZeta₀_one`), since
  `ξ(s) = (s (s - 1) Λ₀(s) + 1)/2`. No limit `w → 1` is needed.
* `zetaRightOfOne` (C2): `1/|ζ(s)| ≤ ζ(σ)/ζ(2σ)` by comparing partial Euler products,
  `|1 - p^{-s}| ≤ 1 + p^{-σ} = (1 - p^{-σ})⁻¹/(1 - p^{-2σ})⁻¹`; and `ζ(σ) ≤ σ/(σ - 1)` from
  Mathlib's `ZetaAsymptotics.zeta_limit_aux1`.

Here `zetaZeroesIn` and `zetaOrder` are the verbatim copies of IEANTN's in
`WeilExplicitFormula/Contour.lean`; in the task's statements they are IEANTN's.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology WeilExplicitFormula

noncomputable section

namespace MertensNote.Inputs

/-! ## C. The zeta function -/

/-- **C1** [Dav00, §12] (proof of Lemma 2.5): `∑_ρ Re(1/ρ) = 1 + γ/2 - (1/2) log 4π`, the sum over
the non-trivial zeros, counted with multiplicity. Every term is nonnegative and the family is
summable, so `HasSum` is the right notion. -/
def SumReInvZeros : Prop :=
  HasSum (fun ρ : zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ ↦
      (1 / (ρ : ℂ)).re * (zetaOrder (ρ : ℂ) : ℝ))
    (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * π) / 2)

/-- **C2** (proofs of Lemmas 2.5 and 4.1): for `Re s > 1`, `1/|ζ(s)| ≤ ζ(σ)/ζ(2σ)` with
`σ = Re s`; and `ζ(σ) ≤ σ/(σ - 1)` for real `σ > 1`. -/
def ZetaRightOfOne : Prop :=
  (∀ s : ℂ, 1 < s.re →
    1 / ‖riemannZeta s‖ ≤ (riemannZeta s.re).re / (riemannZeta (2 * s.re)).re) ∧
  ∀ σ : ℝ, 1 < σ → (riemannZeta σ).re ≤ σ / (σ - 1)

/-! ### C1 -/

/-- `ξ'/ξ(1) = Λ₀(1)`, since `ξ(s) = (s (s - 1) Λ₀(s) + 1)/2`. -/
theorem logDeriv_riemannXi_one : logDeriv riemannXi 1 = completedRiemannZeta₀ 1 := by
  have hd : HasDerivAt riemannXi (completedRiemannZeta₀ 1 / 2) 1 := by
    have h := ((((hasDerivAt_id (1 : ℂ)).mul ((hasDerivAt_id (1 : ℂ)).sub_const 1)).mul
      (differentiable_completedZeta₀ 1).hasDerivAt).add_const 1).div_const 2
    convert h using 1
    simp
  rw [logDeriv_apply, hd.deriv]
  simp [riemannXi]

theorem one_div_re_nonneg_of_mem {ρ : ℂ} (h : ρ ∈ zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) :
    0 ≤ (1 / ρ).re := by
  rw [one_div, inv_re]
  exact div_nonneg (mem_ntZeros.1 h).1.1.le (normSq_nonneg _)

theorem one_div_one_sub_re_nonneg_of_mem {ρ : ℂ}
    (h : ρ ∈ zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) : 0 ≤ (1 / (1 - ρ)).re := by
  rw [one_div, inv_re, sub_re, one_re]
  exact div_nonneg (by linarith [(mem_ntZeros.1 h).1.2]) (normSq_nonneg _)

/-- **C1** -/
theorem sumReInvZeros : SumReInvZeros := by
  unfold SumReInvZeros
  have h0 : (0 : ℂ) ∉ zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ := fun h ↦ by
    have := (mem_ntZeros.1 h).1.1
    simp at this
  have h1 : (1 : ℂ) ∉ zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ := fun h ↦ by
    have := (mem_ntZeros.1 h).1.2
    simp at this
  -- `S(1) - S(0) = ξ'/ξ(1) - ξ'/ξ(0) = 2 ξ'/ξ(1)`
  have hS : zeroSum 1 - zeroSum 0 = 2 * logDeriv riemannXi 1 := by
    have e1 := xiRemExt_eq h1
    have e0 := xiRemExt_eq h0
    rw [xiRemExt_eq_xiRemExt_two] at e1 e0
    have e := logDeriv_riemannXi_one_sub 0
    rw [sub_zero] at e
    rw [xiRem] at e1 e0
    linear_combination e1 - e0 - e
  set A : zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ → ℝ :=
    fun ρ ↦ (1 / (ρ : ℂ)).re * (zetaOrder (ρ : ℂ) : ℝ) with hA
  set B : zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ → ℝ :=
    fun ρ ↦ (1 / (1 - (ρ : ℂ))).re * (zetaOrder (ρ : ℂ) : ℝ) with hB
  have hA0 : ∀ ρ, 0 ≤ A ρ := fun ρ ↦
    mul_nonneg (one_div_re_nonneg_of_mem ρ.2) (zetaOrder_nonneg_of_mem_ntZeros ρ.2)
  have hB0 : ∀ ρ, 0 ≤ B ρ := fun ρ ↦
    mul_nonneg (one_div_one_sub_re_nonneg_of_mem ρ.2) (zetaOrder_nonneg_of_mem_ntZeros ρ.2)
  -- the real parts of `S(1) - S(0)`
  have hAB : HasSum (fun ρ ↦ A ρ + B ρ) (2 * (logDeriv riemannXi 1).re) := by
    have h := hasSum_re ((hasSum_zeroSum h1).sub (hasSum_zeroSum h0))
    rw [hS] at h
    have e2 : (2 * logDeriv riemannXi 1).re = 2 * (logDeriv riemannXi 1).re := by simp
    rw [e2] at h
    refine h.congr_fun fun ρ ↦ ?_
    simp only [hA, hB, zeroTerm]
    have e : (zetaOrder (ρ : ℂ) : ℂ) * (1 / (1 - (ρ : ℂ)) - 1 / (2 - ρ)) -
        (zetaOrder (ρ : ℂ) : ℂ) * (1 / (0 - (ρ : ℂ)) - 1 / (2 - ρ)) =
        (((zetaOrder (ρ : ℂ) : ℝ)) : ℂ) * (1 / ρ + 1 / (1 - ρ)) := by
      rw [zero_sub, one_div_neg_eq_neg_one_div, ofReal_intCast]
      ring
    rw [e, re_ofReal_mul, add_re]
    ring
  -- `B = A ∘ (ρ ↦ 1 - ρ)`
  have hBA : ∀ ρ, B ρ = A (oneSubEquiv ρ) := fun ρ ↦ by
    simp only [hA, hB, oneSubEquiv, Equiv.coe_fn_mk]
    rw [zetaOrder_one_sub_of_mem ρ.2]
  have hsA : Summable A :=
    Summable.of_nonneg_of_le hA0 (fun ρ ↦ le_add_of_nonneg_right (hB0 ρ)) hAB.summable
  have hsB : Summable B :=
    Summable.of_nonneg_of_le hB0 (fun ρ ↦ le_add_of_nonneg_left (hA0 ρ)) hAB.summable
  have htB : ∑' ρ, B ρ = ∑' ρ, A ρ := by
    rw [tsum_congr hBA]
    exact oneSubEquiv.tsum_eq A
  have htA : ∑' ρ, A ρ = (logDeriv riemannXi 1).re := by
    have := hAB.tsum_eq
    rw [hsA.tsum_add hsB, htB] at this
    linarith
  have hL : (logDeriv riemannXi 1).re =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * π) / 2 := by
    rw [logDeriv_riemannXi_one, completedRiemannZeta₀_one]
    have e : Complex.log (4 * (π : ℂ)) = ((Real.log (4 * π) : ℝ) : ℂ) := by
      rw [ofReal_log (by positivity)]
      push_cast
      rfl
    rw [e]
    simp only [add_re, div_re, sub_re, ofReal_re, one_re]
    norm_num
    ring
  rw [← hL, ← htA]
  exact hsA.hasSum

/-! ### C2 -/

/-- `Re ζ(σ) = ∑ (n + 1)^{-σ}` for real `σ > 1`. -/
theorem re_riemannZeta_ofReal {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta σ).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hσ)]
  have e : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (σ : ℂ) = ((1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := fun n ↦ by
    rw [ofReal_div, ofReal_one, ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [tsum_congr e, ← ofReal_tsum, ofReal_re]

/-- **C2** (ii): `ζ(σ) ≤ σ/(σ - 1)` for real `σ > 1`. -/
theorem re_riemannZeta_le {σ : ℝ} (hσ : 1 < σ) : (riemannZeta σ).re ≤ σ / (σ - 1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  have ht : 0 ≤ ZetaAsymptotics.term_tsum σ :=
    tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) σ
  rw [re_riemannZeta_ofReal hσ]
  have hσ1 : 0 < σ - 1 := by linarith
  have e : σ / (σ - 1) = 1 + 1 / (σ - 1) := by field_simp; ring
  rw [e]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ σ) ht]

/-- The partial Euler products of `ζ` at real `σ > 1`. -/
theorem tendsto_eulerProduct_real {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-σ))⁻¹) atTop
      (𝓝 (riemannZeta σ).re) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (riemannZeta_eulerProduct (s := σ) (by simpa using hσ))
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  have e : ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ =
      ((∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [ofReal_inv, ofReal_sub, ofReal_one, ofReal_cpow (Nat.cast_nonneg p), ofReal_neg,
      ofReal_natCast]
  rw [e, ofReal_re]

theorem rpow_neg_lt_one {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) : (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem one_le_re_riemannZeta {σ : ℝ} (hσ : 1 < σ) : 1 ≤ (riemannZeta σ).re := by
  refine ge_of_tendsto' (tendsto_eulerProduct_real hσ) fun n ↦ ?_
  calc (1 : ℝ) = ∏ p ∈ Nat.primesBelow n, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ _ := Finset.prod_le_prod (fun _ _ ↦ zero_le_one) fun p hp ↦ ?_
  have hp' := (Nat.mem_primesBelow.1 hp).2
  have hx0 : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by exact_mod_cast hp'.pos) _
  have hx := rpow_neg_lt_one hp' (by linarith : (0 : ℝ) < σ)
  exact (one_le_inv₀ (by linarith)).2 (by linarith)

theorem norm_one_sub_cpow_le {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖1 - (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ) ^ (-s.re) := by
  calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + (p : ℝ) ^ (-s.re) := by rw [norm_one, norm_natCast_cpow_of_pos hp.pos, neg_re]

theorem one_add_rpow_neg_eq {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    1 + (p : ℝ) ^ (-σ) = (1 - (p : ℝ) ^ (-σ))⁻¹ / (1 - (p : ℝ) ^ (-(2 * σ)))⁻¹ := by
  have hx := rpow_neg_lt_one hp hσ
  have hx0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have e : (p : ℝ) ^ (-(2 * σ)) = ((p : ℝ) ^ (-σ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    ring_nf
  rw [e]
  have h1 : 1 - (p : ℝ) ^ (-σ) ≠ 0 := by linarith
  have h2 : 1 - ((p : ℝ) ^ (-σ)) ^ 2 ≠ 0 := (by nlinarith : (0 : ℝ) < 1 - _ ^ 2).ne'
  field_simp
  ring

/-- **C2** (i): `1/|ζ(s)| ≤ ζ(σ)/ζ(2σ)` for `σ = Re s > 1`. -/
theorem one_div_norm_riemannZeta_le {s : ℂ} (hs : 1 < s.re) :
    1 / ‖riemannZeta s‖ ≤ (riemannZeta s.re).re / (riemannZeta (2 * s.re)).re := by
  have hσ : 0 < s.re := by linarith
  have h2σ : 1 < 2 * s.re := by linarith
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hf : Tendsto (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, ‖1 - (p : ℂ) ^ (-s)‖) atTop
      (𝓝 (1 / ‖riemannZeta s‖)) := by
    have h := ((riemannZeta_eulerProduct hs).norm).inv₀ (norm_ne_zero_iff.2 hζ)
    rw [one_div]
    refine h.congr fun n ↦ ?_
    rw [norm_prod, ← Finset.prod_inv_distrib]
    simp [norm_inv]
  have h2 := tendsto_eulerProduct_real h2σ
  have hpos := one_le_re_riemannZeta h2σ
  have e2 : ((2 * s.re : ℝ) : ℂ) = 2 * (s.re : ℂ) := by push_cast; ring
  rw [e2] at h2 hpos
  have hg := (tendsto_eulerProduct_real hs).div h2 (by linarith)
  refine le_of_tendsto_of_tendsto' hf hg fun n ↦ ?_
  rw [Pi.div_apply, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun p _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp' := (Nat.mem_primesBelow.1 hp).2
  rw [← one_add_rpow_neg_eq hp' hσ]
  exact norm_one_sub_cpow_le hp' s

/-- **C2** -/
theorem zetaRightOfOne : ZetaRightOfOne :=
  ⟨fun _ hs ↦ one_div_norm_riemannZeta_le hs, fun _ hσ ↦ re_riemannZeta_le hσ⟩

end MertensNote.Inputs
