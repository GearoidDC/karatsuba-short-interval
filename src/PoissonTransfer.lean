module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

public section

/-! Real bounds for transporting a right-of-line estimate to a separated height. -/

namespace Karatsuba

/-- Extract a genuinely finite window and its cardinal bound from the zero
sum at real part 2. At offset 3/2 a zero within one unit contributes at
least 6/13 times its positive integral multiplicity. -/
theorem finite_window_of_poisson_sum {ι : Type*} (d m : ι → ℝ)
    (hm : ∀ i, 1 ≤ m i) {W : ℝ}
    (hW : HasSum (fun i => m i * ((3/2) / ((3/2)^2 + (d i)^2))) W) :
    ∃ F : Finset ι, (∀ i, i ∈ F ↔ |d i| ≤ 1) ∧ (F.card : ℝ) ≤ 3*W := by
  classical
  let w (i : ι) := m i * ((3/2) / ((3/2)^2 + (d i)^2))
  have hw : HasSum w W := hW
  have hn (i : ι) : 0 ≤ w i := by
    dsimp [w]
    exact mul_nonneg (by linarith [hm i]) (by positivity)
  have hsmall (i : ι) (hi : |d i| ≤ 1) : 1/3 ≤ w i := by
    have hs : (d i)^2 ≤ 1^2 := sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2
    dsimp [w]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith [hm i]
  have hfin : {i | ¬ w i < 1/3}.Finite := Filter.eventually_cofinite.mp
    (hw.summable.tendsto_cofinite_zero.eventually_lt_const (by norm_num))
  have hwin : {i | |d i| ≤ 1}.Finite :=
    hfin.subset fun i hi => not_lt_of_ge (hsmall i hi)
  refine ⟨hwin.toFinset, fun i => hwin.mem_toFinset, ?_⟩
  have h₁ := Finset.sum_le_sum (s := hwin.toFinset) fun i hi => hsmall i (hwin.mem_toFinset.mp hi)
  have h₂ := hw.summable.sum_le_tsum hwin.toFinset (fun i _ => hn i)
  rw [hw.tsum_eq] at h₂
  simp at h₁
  linarith

/-- Compare one zero's contribution to Re(ξ'/ξ) at offsets u and a.
Here d is the absolute distance of the zero's ordinate from the chosen height. -/
theorem poisson_kernel_le {a u r d : ℝ} (hr : 0 < r) (hra : r ≤ a)
    (hu : 0 ≤ u) (hua : u ≤ a) (hd : r ≤ d) :
    u / (u^2 + d^2) ≤ (4*a / (u+r)) * (a / (a^2 + d^2)) := by
  have ha := hr.trans_le hra
  have hdpos := hr.trans_le hd
  have h₁ : u*(u+r) ≤ 2*(u^2 + d^2) := by
    nlinarith [sq_nonneg (u-r), sq_le_sq' (by linarith : -d ≤ r) hd]
  have h₂ : u*(u+r) ≤ 2*a^2 := by
    nlinarith [mul_le_mul hua (add_le_add hua hra) (by positivity : 0 ≤ u+r) ha.le]
  have hb : u*(u+r)*(a^2+d^2) ≤ 4*a^2*(u^2+d^2) := by
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg a),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg d), mul_nonneg (sq_nonneg a) (sq_nonneg u)]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Sum the Poisson comparison with arbitrary nonnegative multiplicities.
The assumptions have exactly the shape obtained from a convergent log-derivative sum. -/
theorem poisson_sum_le {ι : Type*} (m d : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    {a u r Wu Wa : ℝ} (hr : 0 < r) (hra : r ≤ a) (hu : 0 ≤ u) (hua : u ≤ a)
    (hd : ∀ i, r ≤ d i)
    (hWu : HasSum (fun i => m i * (u / (u^2 + (d i)^2))) Wu)
    (hWa : HasSum (fun i => m i * (a / (a^2 + (d i)^2))) Wa) :
    Wu ≤ (4*a/(u+r)) * Wa := by
  apply hasSum_le _ hWu (hWa.mul_left (4*a/(u+r)))
  intro i
  calc m i * (u / (u^2 + (d i)^2)) ≤
      m i * ((4*a/(u+r)) * (a / (a^2 + (d i)^2))) :=
        mul_le_mul_of_nonneg_left (poisson_kernel_le hr hra hu hua (hd i)) (hm i)
    _ = _ := by ring

/-- Integrate a regularized reciprocal majorant. At the endpoint u=0 we
only need continuity, because the zero-sum formula holds for positive offsets. -/
theorem transfer_log_bound {f f' : ℝ → ℝ} {a r M B : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : ContinuousOn f (Set.Icc 0 a))
    (hf : ∀ u ∈ Set.Ioo 0 a, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ Set.Ioo 0 a, f' u ≤ M/(u+r) + B) :
    f a - f 0 ≤ M*(Real.log (a+r) - Real.log r) + B*a := by
  let g (u : ℝ) := f u - M*Real.log (u+r) - B*u
  have hg : ContinuousOn g (Set.Icc 0 a) :=
    (hc.sub (continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.log
      (fun u hu => ne_of_gt (add_pos_of_nonneg_of_pos hu.1 hr))))).sub
      (continuousOn_const.mul continuousOn_id)
  have hanti : AntitoneOn g (Set.Icc 0 a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a) hg
      (f' := fun u => f' u - M*(1/(u+r)) - B)
    · intro u hu
      rw [interior_Icc] at hu
      have hlog := ((hasDerivAt_id u).add_const r).log (by dsimp; linarith [hu.1])
      have h := ((hf u hu).sub (hlog.const_mul M)).sub ((hasDerivAt_id u).const_mul B)
      apply HasDerivAt.hasDerivWithinAt
      convert h using 1 <;> simp [g, Pi.sub_def]
    · intro u hu
      rw [interior_Icc] at hu
      have h := hbound u hu
      linarith [show M * (1/(u+r)) = M/(u+r) by ring]
  have h := hanti (Set.left_mem_Icc.mpr ha.le) (Set.right_mem_Icc.mpr ha.le) ha.le
  dsimp [g] at h
  simp only [zero_add, mul_zero, sub_zero] at h
  linarith

/-- For L=log T, a=2/log L and r=L⁻³, the cost multiplying the
anchored log derivative stays uniformly bounded as T tends to infinity. -/
theorem log_transfer_budget {L : ℝ} (hL : 1 ≤ L) (hℓ : 2 ≤ Real.log L) :
    (2 / Real.log L) * (Real.log (2 / Real.log L + (L^3)⁻¹) - Real.log ((L^3)⁻¹)) ≤ 8 := by
  have hlpos : 0 < Real.log L := by linarith
  have ha : 2 / Real.log L ≤ 1 := by rwa [div_le_one hlpos]
  have hr : (L^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hpos : 0 < 2 / Real.log L + (L^3)⁻¹ := by positivity
  have hlog := Real.log_le_log hpos (show 2 / Real.log L + (L^3)⁻¹ ≤ 2 by linarith)
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [Real.log_inv, Real.log_pow]
  push_cast
  calc _ ≤ (2 / Real.log L) * (4 * Real.log L) := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             linarith
       _ = 8 := by field_simp; norm_num

end Karatsuba
