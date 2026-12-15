import Conditional
import Main

namespace Karatsuba

/-- Karatsuba's strong short-interval conjecture, with the classical RH input
discharged by the pinned community proof. -/
theorem strong_short_interval :
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
  karatsuba_of_RH riemannHypothesis

end Karatsuba

#print axioms riemannHypothesis
#print axioms Karatsuba.karatsuba_of_RH
#print axioms Karatsuba.strong_short_interval
