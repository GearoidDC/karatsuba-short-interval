import Karatsuba
import PoissonTransfer

open Complex

namespace Karatsuba

noncomputable abbrev line (t u : ℝ) : ℂ := ((1/2 + u : ℝ) : ℂ) + t * I

@[simp] theorem line_re (t u : ℝ) : (line t u).re = 1/2+u := by simp [line]
@[simp] theorem line_im (t u : ℝ) : (line t u).im = t := by simp [line]

theorem line_ne_one {t : ℝ} (ht : 0 < t) (u : ℝ) : line t u ≠ 1 := by
  intro e
  have h := congrArg im e
  rw [line_im] at h
  exact ht.ne' h

theorem hasDerivAt_zeta_horizontal {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun v => riemannZeta (line t v)) (deriv riemannZeta (line t u)) u := by
  have hd := HasDerivAt.comp_ofReal (e := fun z : ℂ => riemannZeta (z + t*I))
    ((differentiableAt_riemannZeta (line_ne_one ht u)).hasDerivAt.comp_add_const)
  exact hd.comp_const_add (1/2) u

theorem log_arch_scale {T t : ℝ} (hT : 4 ≤ T) (hL : 1 ≤ Real.log T)
    (ht : t ∈ Set.Icc T (T + 1 / Real.log T)) :
    Real.log (3+t) ≤ 2*Real.log T := by
  have h₁ : 1/Real.log T ≤ 1 := (div_le_one (by linarith)).2 hL
  have h₂ : 3+t ≤ T^2 := by nlinarith [ht.2, mul_nonneg (by linarith : 0 ≤ T-4) (by linarith : 0 ≤ T+1)]
  simpa [Real.log_pow] using Real.log_le_log (by linarith [ht.1] : 0 < 3+t) h₂

theorem transfer_lower_of_bounds {L a r W E f₀ fa : ℝ} (hL : 1 ≤ L)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hr : 0 < r)
    (hbud : a*(Real.log (a+r)-Real.log r) ≤ 8) (hW : W ≤ 48*L) (hE : E ≤ 7*L)
    (hlo : -(35*L) ≤ fa)
    (htrans : fa-f₀ ≤ (4*a*W)*(Real.log (a+r)-Real.log r)+E*a) :
    -(1600*L) ≤ f₀ := by
  have hpos : 0 ≤ a*(Real.log (a+r)-Real.log r) :=
    mul_nonneg ha (sub_nonneg.mpr (Real.log_le_log hr (by linarith)))
  have hx := mul_le_mul_of_nonneg_right hW hpos
  have hy := mul_le_mul_of_nonneg_left hbud (by linarith : 0 ≤ 48*L)
  have h₁ := mul_le_mul_of_nonneg_right hE ha
  have h₂ := mul_le_mul_of_nonneg_left ha₁ (by linarith : 0 ≤ 7*L)
  linarith

end Karatsuba
