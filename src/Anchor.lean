import XiWindow
import Mertens.SharpInvZetaHalf

open Complex Filter Littlewood Erdos985.Analytic

namespace Karatsuba

private theorem eventually_Chalf_le : ∀ᶠ L : ℝ in atTop, Mertens.Chalf L ≤ L := by
  let S := ∑' k : ℕ, 1 / ((k : ℝ) + 1)^2
  have h := Mertens.eventually_le_div_log_rpow 3 S (α := 1/2) (by norm_num) (by norm_num)
  filter_upwards [h, eventually_ge_atTop (Real.exp 2)] with L hb hL
  have hpos := (Real.exp_pos _).trans_le hL
  have hl := (Real.le_log_iff_exp_le hpos).2 hL
  rw [← Real.sqrt_eq_rpow] at hb
  have hroot := Real.sqrt_nonneg L
  have h₁ : Real.sqrt L ≤ Real.log L^2 * Real.sqrt L :=
    le_mul_of_one_le_left hroot (by nlinarith)
  have h₂ : L/Real.log L ≤ L := div_le_self hpos.le (by linarith)
  unfold Mertens.Chalf
  change _ + (Real.sqrt L + 1 + S) ≤ L
  linarith

/-- Uniform lower log norm and upper xi log derivative at horizontal offset
2/log log T. The input height can vary throughout the target interval. -/
theorem eventually_anchor_bounds (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ t ∈ Set.Icc T (T+1/Real.log T),
      let L := Real.log T
      let a := 2 / Real.log L
      (-(35*L) ≤ Real.log ‖riemannZeta (line t a)‖ ∧ xiSlope t a ≤ 48*L) := by
  obtain ⟨A,hA,hInv⟩ := Mertens.norm_inv_zeta_le_large_half hRH
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop eventually_Chalf_le,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (Real.exp 2) (max 60 A))] with T hT hc hL
  intro t ht
  let L := Real.log T
  let a := 2 / Real.log L
  have hExp : Real.exp 2 ≤ L := (le_max_left _ _).trans hL
  have h60 : 60 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hAL : A ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hl : 2 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).2 hExp
  have hlpos : 0 < Real.log L := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_one hlpos).2 hl
  have hsig : 1/2 < (1/2 : ℝ)+a := by linarith
  have hprod : 3/2 ≤ ((1/2 : ℝ)+a-1/2)*Real.log L := by
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hlpos.ne']; norm_num
  have ht₁ : 1 ≤ t := by linarith [ht.1]
  have hlog := log_arch_scale hT (by change 1 ≤ L; linarith) ht
  have hR := Mertens.norm_archR_le (s := line t a) (by rw [line_re]; linarith)
    (by rw [line_re]; linarith) (by rw [line_im, abs_of_nonneg (by linarith)]; exact ht₁)
  rw [line_im, abs_of_nonneg (by linarith)] at hR
  change Real.log (3+t) ≤ 2*L at hlog
  change Mertens.Chalf L ≤ L at hc
  change -(35*L) ≤ Real.log ‖riemannZeta (line t a)‖ ∧ xiSlope t a ≤ 48*L
  have hi := hInv t L (1/2+a) ht₁ hExp hsig (by linarith) hprod
  change ‖(riemannZeta (line t a))⁻¹‖ ≤ _ at hi
  have hn := Lindelof.riemannZeta_ne_zero_of_RH hRH (s := line t a) (by simpa using hsig)
    (line_ne_one (by linarith) a)
  have hh := Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero hn)) hi
  rw [norm_inv, Real.log_inv, Real.log_exp] at hh
  have hquot : (8*Mertens.Chalf L+12*Real.log (3+t)+60)/Real.log L ≤ 34*L := by
    apply (div_le_iff₀ hlpos).2
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 34*L)]
  refine ⟨by linarith, ?_⟩
  have hw := Mertens.re_logDeriv_xi_le_half hRH (x := L) ht₁ (by linarith) hsig hprod
  change xiSlope t a ≤ 6*Mertens.Chalf L/Real.log L + 6*‖archR (line t a)‖ at hw
  have hquot' : 6*Mertens.Chalf L/Real.log L ≤ 6*L := by
    apply (div_le_iff₀ hlpos).2
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 6*L)]
  linarith

end Karatsuba
