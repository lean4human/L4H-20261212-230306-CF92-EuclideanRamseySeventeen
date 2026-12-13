import Target
import RamseySeventeen.Avoidance
import RamseySeventeen.Finite
import RamseySeventeen.Interval

theorem wishpool_solution : wishpool_target_prop := by
  have avoidance : ∀ α : ℝ, 0 < α → ramseySeventeenScope (α^2) →
      euclideanRamseyAvoidance 3 17 α :=
    fun _ hα scope => RamseySeventeen.avoidance_of_scope RamseySeventeen.interval_bound hα scope
  exact ⟨avoidance, RamseySeventeen.finite_exceptions avoidance⟩
