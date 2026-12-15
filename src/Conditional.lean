import Anchor
import ShortInterval

open Complex Filter Littlewood Erdos985.Analytic

namespace Karatsuba

/-- Horizontal transfer for a height separated from every xi zero. -/
theorem horizontal_transfer (hRH : RiemannHypothesis) {t a r : ℝ} (ht : 1 ≤ t)
    (hr : 0 < r) (hra : r ≤ a) (ha : a ≤ 1)
    (hgap : ∀ ρ : XiZero, r ≤ |t-(ρ : ℂ).im|) :
    Real.log ‖riemannZeta (line t a)‖ - Real.log ‖riemannZeta (line t 0)‖ ≤
      (4*a*xiSlope t a)*(Real.log (a+r)-Real.log r) + (Real.log (3+t)+5)*a := by
  have ha₀ := hr.trans_le hra
  have hcont := continuous_log_zeta_at_separated_height (a := a) hRH (by linarith : 0 < t)
    hr (xi_gap_to_zeta hgap)
  let D (u : ℝ) := (deriv riemannZeta (line t u) / riemannZeta (line t u)).re
  apply transfer_log_bound (f := fun u => Real.log ‖riemannZeta (line t u)‖) (f' := D) ha₀ hr
  · simpa [line] using hcont
  · intro u hu
    have hne := line_ne_one (by linarith : 0 < t) u
    have hz := Lindelof.riemannZeta_ne_zero_of_RH hRH (s := line t u)
      (by rw [line_re]; linarith [hu.1]) hne
    apply hasDerivAt_log_norm (F' := deriv riemannZeta (line t u)) _ hz
    exact hasDerivAt_zeta_horizontal (by linarith) u
  · intro u hu
    have hw := poisson_sum_le multiplicity (fun ρ : XiZero => |t-(ρ : ℂ).im|)
      (fun _ => Nat.cast_nonneg _) hr hra hu.1.le hu.2.le hgap
      (xi_poisson hRH t hu.1) (xi_poisson hRH t ha₀)
    have hne := line_ne_one (by linarith : 0 < t) u
    have hhalf : 1/2 < (line t u).re := by rw [line_re]; linarith [hu.1]
    have hder := logDeriv_riemannZeta_eq_archR (s := line t u) (by linarith) hne
      (Lindelof.riemannZeta_ne_zero_of_RH hRH hhalf hne)
    have harch := Mertens.norm_archR_le (s := line t u) (by linarith)
      (by rw [line_re]; linarith [hu.2]) (by rw [line_im, abs_of_nonneg (by linarith)]; exact ht)
    rw [line_im, abs_of_nonneg (by linarith)] at harch
    have habs := abs_re_le_norm (archR (line t u))
    have hneg := (abs_le.mp (habs.trans harch)).1
    dsimp only [D]
    rw [hder, sub_re]
    change xiSlope t u - _ ≤ _
    rw [div_mul_eq_mul_div] at hw
    linarith

theorem karatsuba_of_RH (hRH : RiemannHypothesis) : Target :=
  strong_short_interval_of_estimates (fun ρ : XiZero => (ρ : ℂ).im) xiSlope
    (eventually_xi_gap hRH) (eventually_anchor_bounds hRH)
    (fun h => xi_gap_to_zeta h) (fun ht hr hra ha hs => horizontal_transfer hRH ht hr hra ha hs)

end Karatsuba
