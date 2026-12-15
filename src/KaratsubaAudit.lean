module

import Karatsuba
import PoissonTransfer

/-! Statement guard copied from the frozen source, with its proof omitted. -/
example : Karatsuba.Target =
    (∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖) := rfl

#print axioms Karatsuba.continuous_log_zeta_at_separated_height
#print axioms Karatsuba.exists_separated_height
#print axioms Karatsuba.exists_gap_of_unit_count
#print axioms Karatsuba.sum_log_dist_ge
#print axioms Karatsuba.rpow_neg_le_of_log_bound
#print axioms Karatsuba.witness_of_local_estimates
#print axioms Karatsuba.target_of_count_and_log_formula
#print axioms Karatsuba.finite_window_of_poisson_sum
#print axioms Karatsuba.poisson_kernel_le
#print axioms Karatsuba.poisson_sum_le
#print axioms Karatsuba.transfer_log_bound
#print axioms Karatsuba.log_transfer_budget
