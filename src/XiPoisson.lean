import HorizontalLine
import Littlewood.XiSide

open Complex Filter Littlewood Erdos985.Analytic

namespace Karatsuba

noncomputable abbrev xiSlope (t u : ℝ) : ℝ :=
  (deriv xiZeta (line t u) / xiZeta (line t u)).re
noncomputable abbrev multiplicity (ρ : XiZero) : ℝ := analyticOrderNatAt xiZeta ρ

/-- The Poisson sum uses the positive analytic order of each actual xi zero. -/
theorem xi_poisson (hRH : RiemannHypothesis) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun ρ : XiZero => multiplicity ρ * (u / (u^2 + |t-(ρ : ℂ).im|^2))) (xiSlope t u) := by
  have h := hasSum_re_logDeriv_xi hRH (s := line t u) (by rw [line_re]; linarith)
  convert h using 1
  funext ρ
  rw [re_mult_div hRH, normSq_apply, sub_re, sub_im, line_re, line_im,
    Lindelof.xiZeta_zero_re_of_RH hRH ρ.property, sq_abs]
  simp only [add_sub_cancel_left]
  ring_nf

theorem xi_gap_to_zeta {t r : ℝ} (h : ∀ ρ : XiZero, r ≤ |t-(ρ : ℂ).im|) :
    ∀ γ : ℝ, riemannZeta ((1/2 : ℂ) + γ * I) = 0 → r ≤ |t-γ| := by
  intro γ hγ
  let z := (1/2 : ℂ) + γ * I
  have hz : z.re = 1/2 := by simp [z]
  have h0 : z ≠ 0 := by intro e; rw [e] at hz; norm_num at hz
  have h1 : z ≠ 1 := by intro e; rw [e] at hz; norm_num at hz
  change riemannZeta z = 0 at hγ
  rw [riemannZeta_def_of_ne_zero h0] at hγ
  have hΛ := (div_eq_zero_iff.mp hγ).resolve_right (Gammaℝ_ne_zero_of_re_pos (by rw [hz]; norm_num))
  have hξ : xiZeta z = 0 := by rw [xiZeta_eq h0 h1, hΛ, mul_zero]
  simpa [z] using h ⟨z,hξ⟩

end Karatsuba
