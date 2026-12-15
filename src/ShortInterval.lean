import HorizontalLine

open Complex Filter

namespace Karatsuba

/-- Assemble a uniform gap, anchor estimates, and a horizontal log-loss
bound at the same height into the registered short-interval conclusion. -/
theorem strong_short_interval_of_estimates {ι : Type*} (γ : ι → ℝ) (xiSlope : ℝ → ℝ → ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, ∃ t ∈ Set.Icc T (T + 1/Real.log T),
      ∀ i, ((Real.log T)^3)⁻¹ ≤ |t-γ i|)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ t ∈ Set.Icc T (T+1/Real.log T),
      let L := Real.log T
      let a := 2 / Real.log L
      (-(35*L) ≤ Real.log ‖riemannZeta (line t a)‖ ∧ xiSlope t a ≤ 48*L))
    (hnz : ∀ {t r : ℝ}, (∀ i, r ≤ |t-γ i|) → ∀ x : ℝ, riemannZeta ((1/2 : ℂ) + x * I) = 0 → r ≤ |t-x|)
    (htransfer : ∀ {t a r : ℝ}, 1 ≤ t → 0 < r → r ≤ a → a ≤ 1 → (∀ i, r ≤ |t-γ i|) →
        Real.log ‖riemannZeta (line t a)‖ - Real.log ‖riemannZeta (line t 0)‖ ≤
        (4*a*xiSlope t a)*(Real.log (a+r)-Real.log r) + (Real.log (3+t)+5)*a) :
    Target := by
  have he : ∀ᶠ T : ℝ in atTop, ∃ t ∈ Set.Icc T (T + 1/Real.log T),
      T ^ (-(1600 : ℝ)) ≤ ‖riemannZeta ((1/2 : ℂ) + (t : ℂ)*I)‖ := by
    filter_upwards [hg, hb,
      eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 2)]
      with T hgap hanchor hT hExp
    obtain ⟨t,ht,hsep⟩ := hgap
    let L := Real.log T
    let a := 2 / Real.log L
    let r := (L^3)⁻¹
    have hL : 1 ≤ L := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hℓ : 2 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith)).2 hExp
    have hlpos : 0 < Real.log L := by linarith
    have ha : 0 < a := by dsimp [a]; positivity
    have ha₁ : a ≤ 1 := (div_le_one hlpos).2 hℓ
    have hr : 0 < r := by dsimp [r]; positivity
    have hpow : L ≤ L^3 := by calc
      L = L*1 := by ring
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by linarith)
      _ = _ := by ring
    have hra : r ≤ a := by
      dsimp [r,a]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hlpos]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
    have ht₁ : 1 ≤ t := by linarith [ht.1]
    obtain ⟨hlo,hup⟩ := hanchor t ht
    change -(35*L) ≤ Real.log ‖riemannZeta (line t a)‖ at hlo
    change xiSlope t a ≤ 48*L at hup
    have htrans := htransfer ht₁ hr hra ha₁ hsep
    have hbud := log_transfer_budget hL hℓ
    change a*(Real.log (a+r)-Real.log r) ≤ 8 at hbud
    have harch := log_arch_scale hT hL ht
    change Real.log (3+t) ≤ 2*L at harch
    have hfinal := transfer_lower_of_bounds hL ha.le ha₁ hr hbud hup
      (show Real.log (3+t)+5 ≤ 7*L by linarith) hlo htrans
    have hn : riemannZeta ((1/2 : ℂ) + t*I) ≠ 0 := by
      intro hz
      have h := hnz hsep t hz
      change r ≤ |t-t| at h
      simp [hr.not_ge] at h
    refine ⟨t,ht,rpow_neg_le_of_log_bound (by linarith) (norm_pos_iff.mpr hn) ?_⟩
    simpa [line,L] using hfinal
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp he
  exact ⟨1600, by norm_num, T₀,hT₀⟩

end Karatsuba
