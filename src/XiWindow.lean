import HeightSelection
import XiPoisson
import Littlewood.Main

open Complex Filter Littlewood Erdos985.Analytic

namespace Karatsuba

/-- A single height in the registered interval stays away from every xi zero. -/
theorem eventually_xi_gap (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Set.Icc T (T + 1/Real.log T),
      ∀ ρ : XiZero, ((Real.log T)^3)⁻¹ ≤ |t-(ρ : ℂ).im| := by
  classical
  obtain ⟨B,hB⟩ := norm_logDeriv_zeta_two_le
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 30 (B+5))] with T hT hL
  let L := Real.log T
  have h30 : 30 ≤ L := (le_max_left _ _).trans hL
  have hB' : B+5 ≤ L := (le_max_right _ _).trans hL
  have hlog : Real.log (3+T) ≤ 2*L := by
    have h := Real.log_le_log (by linarith : 0 < 3+T) (show 3+T ≤ T^2 by nlinarith)
    simpa [L, Real.log_pow] using h
  have hw := re_logDeriv_xi_two_le hB (t := T) (by linarith)
  have hW : xiSlope T (3/2) ≤ 3*L := by
    have he : line T (3/2) = (2 : ℂ) + T * I := by norm_num [line]
    unfold xiSlope
    rw [he]
    linarith
  have hm (ρ : XiZero) : 1 ≤ multiplicity ρ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (PrincipalAux.xiZeta_order_ne_zero ρ.property)
  have hsum := xi_poisson hRH T (u := 3/2) (by norm_num)
  simp only [sq_abs] at hsum
  obtain ⟨F,hF,hcard⟩ := finite_window_of_poisson_sum (fun ρ : XiZero => T-(ρ : ℂ).im)
    multiplicity hm hsum
  apply separated_height_of_window (fun ρ : XiZero => (ρ : ℂ).im) F (D := 9) hF
  · linarith
  · linarith
  · linarith

end Karatsuba
