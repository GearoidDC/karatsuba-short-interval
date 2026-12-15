import Karatsuba

namespace Karatsuba

/-- Convert a count in the unit window to a uniform separation from all
ordinates, including those outside the window. -/
theorem separated_height_of_window {ι : Type*} (γ : ι → ℝ) (F : Finset ι)
    {T D : ℝ} (hF : ∀ i, i ∈ F ↔ |T-γ i| ≤ 1) (hD : 2*D ≤ Real.log T)
    (hL : 2 ≤ Real.log T) (hn : (F.card : ℝ) ≤ D*Real.log T) :
    ∃ t ∈ Set.Icc T (T + 1/Real.log T), ∀ i, ((Real.log T)^3)⁻¹ ≤ |t-γ i| := by
  classical
  let L := Real.log T
  let e : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  obtain ⟨t,ht,hsep⟩ := exists_gap_of_unit_count (fun j => γ (e.symm j).val)
    (T := T) (D := D) (by linarith) hD hn
  refine ⟨t,ht,fun i => ?_⟩
  by_cases hi : i ∈ F
  · simpa using hsep (e ⟨i,hi⟩)
  · have hfar : 1 < |T-γ i| := lt_of_not_ge (fun h => hi ((hF i).2 h))
    have hhalf : 1/L ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hL
    have hr : (L^3)⁻¹ ≤ 1/2 := by
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      calc (2:ℝ) ≤ 2^3 := by norm_num
           _ ≤ L^3 := by gcongr
    have hdist : |T-t| ≤ 1/2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
      linarith [ht.2]
    linarith [abs_sub_le T t (γ i)]

end Karatsuba
