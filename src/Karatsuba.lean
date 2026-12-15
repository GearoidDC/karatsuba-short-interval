module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Tactic

@[expose] public section

/-! Finite and real-variable steps for the short-interval lower bound. -/

namespace Karatsuba

/-- The proposition in the frozen catalogue declaration. -/
def Target : Prop :=
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖

/-- On a horizontal segment starting at a separated critical-line point,
the real logarithm of the zeta norm is continuous all the way to offset zero.
This consumes Mathlib's exact classical RH predicate. -/
theorem continuous_log_zeta_at_separated_height (hRH : RiemannHypothesis) {t r a : ℝ}
    (ht : 0 < t) (hr : 0 < r)
    (hgap : ∀ γ : ℝ, riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → r ≤ |t-γ|) :
    ContinuousOn (fun u : ℝ =>
      Real.log ‖riemannZeta (((1 / 2 : ℂ) + (u : ℂ)) + (t : ℂ) * Complex.I)‖) (Set.Icc 0 a) := by
  let s (u : ℝ) : ℂ := ((1 / 2 : ℂ) + (u : ℂ)) + (t : ℂ) * Complex.I
  have him (u : ℝ) : (s u).im = t := by simp [s]
  have hone (u : ℝ) : s u ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simpa using ht.ne' h'
  have hζ (u : ℝ) : riemannZeta (s u) ≠ 0 := by
    intro hz
    have htriv : ¬∃ n : ℕ, s u = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hh := congrArg Complex.im hn
      simp [him, ht.ne'] at hh
    have hline := hRH (s u) hz htriv (hone u)
    have hre : (s u).re = 1/2 + u := by simp [s]
    rw [hre] at hline
    obtain rfl : u = 0 := by linarith
    have h := hgap t (by simpa [s] using hz)
    simp [not_le_of_gt hr] at h
  have hs : Continuous s := by unfold s; fun_prop
  exact fun u _ => (((differentiableAt_riemannZeta (hone u)).continuousAt.comp
    hs.continuousAt).norm.log (norm_ne_zero_iff.mpr (hζ u))).continuousWithinAt

/-- With n forbidden ordinates, a forward grid of n+1 points spaced by 2r
has a point at distance at least r from every ordinate. Repetitions are allowed. -/
theorem exists_separated_height {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∃ t ∈ Set.Icc T (T + n * (2*r)), ∀ j, r ≤ |t - γ j| := by
  classical
  let x (i : Fin (n+1)) : ℝ := T + (i.val : ℝ) * (2*r)
  have mem (i : Fin (n+1)) : x i ∈ Set.Icc T (T + n * (2*r)) := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · dsimp [x]
      exact le_add_of_nonneg_right (by positivity)
    · dsimp [x]
      gcongr
  by_contra! h
  choose f hf using fun i => h (x i) (mem i)
  have ordered {i k : Fin (n+1)} (hik : i < k) : f i ≠ f k := by
    intro heq
    have hn : i.val + 1 ≤ k.val := hik
    have hv : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hn
    have hs := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2*r by positivity)
    have hi := (abs_lt.mp (hf i)).1
    have hk := (abs_lt.mp (hf k)).2
    rw [heq] at hi
    dsimp [x] at hi hk
    linarith
  have inj : Function.Injective f := by
    intro i k heq
    rcases lt_trichotomy i k with hlt | he | hgt
    · exact (ordered hlt heq).elim
    · exact he
    · exact (ordered hgt heq.symm).elim
  have hcard := Fintype.card_le_of_injective f inj
  simp at hcard

/-- A fixed-window count O(log T) gives a sufficient gap (log T)⁻³.
To apply this to all zeros, enumerate those with ordinates in [T-1,T+1]
and use the interval endpoints to exclude the others. -/
theorem exists_gap_of_unit_count {n : ℕ} (γ : Fin n → ℝ) {T D : ℝ}
    (hL : 0 < Real.log T) (hD : 2*D ≤ Real.log T)
    (hn : (n : ℝ) ≤ D*Real.log T) :
    ∃ t ∈ Set.Icc T (T + 1 / Real.log T), ∀ j, ((Real.log T)^3)⁻¹ ≤ |t - γ j| := by
  let L := Real.log T
  obtain ⟨t, ht, hsep⟩ := exists_separated_height γ T (r := (L^3)⁻¹) (by positivity)
  have hw : (n : ℝ)*(2*(L^3)⁻¹) ≤ 1/L := by
    change (n : ℝ) ≤ D*L at hn
    change 2*D ≤ L at hD
    calc (n : ℝ)*(2*(L^3)⁻¹) = (2*n)/L^3 := by ring
         _ ≤ L^2/L^3 := by
           apply div_le_div_of_nonneg_right _ (by positivity)
           nlinarith [mul_le_mul_of_nonneg_right hD hL.le]
         _ = 1/L := by field_simp
  exact ⟨t, ⟨ht.1, ht.2.trans (add_le_add_right hw T)⟩, hsep⟩

/-- Titchmarsh's window at the selected height can use a subset of the
ordinates in the larger fixed window. Each member can occur with multiplicity
by enumerating its copies in Fin n. -/
theorem sum_log_dist_ge {n : ℕ} (γ : Fin n → ℝ) (S : Finset (Fin n))
    {t r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hlog : -B ≤ Real.log r)
    (hsep : ∀ i, r ≤ |t - γ i|) :
    -((n : ℝ) * B) ≤ ∑ i ∈ S, Real.log |t - γ i| := by
  have hc : (S.card : ℝ) ≤ n := by exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin n))
  calc
    -((n : ℝ) * B) ≤ (S.card : ℝ) * (-B) := by nlinarith [mul_le_mul_of_nonneg_right hc hB]
    _ = ∑ _i ∈ S, (-B) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlog.trans (Real.log_le_log hr (hsep i))

theorem rpow_neg_le_of_log_bound {T A z : ℝ} (hT : 0 < T) (hz : 0 < z)
    (h : -(A * Real.log T) ≤ Real.log z) : T ^ (-A) ≤ z := by
  rw [Real.rpow_def_of_pos hT, ← Real.exp_log hz]
  apply Real.exp_le_exp.mpr
  linarith

/-- Combine the zero count and the real-part local log formula at a single T.
The lower estimate and nonvanishing must be supplied at *every separated
height* in the interval. Positivity is essential because Lean's log 0 = 0. -/
theorem witness_of_local_estimates {n : ℕ} (γ : Fin n → ℝ) {T r B A E : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hB : 0 ≤ B) (hlog : -B ≤ Real.log r)
    (hwidth : (n : ℝ) * (2*r) ≤ 1 / Real.log T)
    (hbudget : (n : ℝ) * B + E ≤ A * Real.log T)
    (hlocal : ∀ t ∈ Set.Icc T (T + 1 / Real.log T), (∀ i, r ≤ |t - γ i|) →
      ∃ S : Finset (Fin n),
        0 < ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ∧
        (∑ i ∈ S, Real.log |t - γ i|) - E ≤
          Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) :
    ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
      T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨t, ht, hsep⟩ := exists_separated_height γ T hr
  have hI : t ∈ Set.Icc T (T + 1 / Real.log T) :=
    ⟨ht.1, ht.2.trans (add_le_add_right hwidth T)⟩
  obtain ⟨S, hpos, hlower⟩ := hlocal t hI hsep
  refine ⟨t, hI, rpow_neg_le_of_log_bound hT hpos ?_⟩
  linarith [sum_log_dist_ge γ S hr hB hlog hsep]

/-- The two analytical inputs suffice with uniform constants K and C.
The radius (log T)⁻² and the exponent 2K+C are derived in the proof. -/
theorem target_of_count_and_log_formula {K C T₀ : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hdata : ∀ T ≥ T₀, ∃ (n : ℕ) (γ : Fin n → ℝ),
      (n : ℝ) * Real.log (Real.log T) ≤ K * Real.log T ∧
      ∀ t ∈ Set.Icc T (T + 1 / Real.log T),
        (∀ i, ((Real.log T) ^ 2)⁻¹ ≤ |t - γ i|) →
        ∃ S : Finset (Fin n),
          0 < ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ∧
          (∑ i ∈ S, Real.log |t - γ i|) - C * Real.log T ≤
            Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) : Target := by
  let b := max 1 (2*K)
  refine ⟨2*K+C, by linarith, max T₀ (Real.exp (Real.exp b)), ?_⟩
  intro T hT
  have ht := (le_max_right T₀ (Real.exp (Real.exp b))).trans hT
  have hpos := (Real.exp_pos _).trans_le ht
  have hL := (Real.le_log_iff_exp_le hpos).2 ht
  let L := Real.log T
  have hLpos : 0 < L := (Real.exp_pos _).trans_le hL
  have hb : b ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).2 hL
  have h₂ : 2*K ≤ Real.log L := (le_max_right _ _).trans hb
  obtain ⟨n, γ, hn, hlocal⟩ := hdata T ((le_max_left _ _).trans hT)
  change (n : ℝ) * Real.log L ≤ K * L at hn
  have hcount : 2*(n : ℝ) ≤ L := by
    apply le_of_mul_le_mul_right (a := K) _ hK
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  apply witness_of_local_estimates γ (r := (L ^ 2)⁻¹) (B := 2*Real.log L)
    (E := C*L) hpos (by positivity) (by linarith)
  · simp only [Real.log_inv, Real.log_pow]
    norm_num
  · change (n : ℝ) * (2 * (L^2)⁻¹) ≤ 1 / L
    calc (n : ℝ) * (2 * (L^2)⁻¹) = (2*n) / L^2 := by ring
         _ ≤ L / L^2 := div_le_div_of_nonneg_right hcount (sq_nonneg L)
         _ = 1 / L := by field_simp
  · change (n : ℝ) * (2 * Real.log L) + C * L ≤ (2*K+C)*L
    linarith
  · exact hlocal

end Karatsuba
