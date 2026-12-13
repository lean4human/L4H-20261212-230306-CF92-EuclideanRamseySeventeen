import RamseyGap.Stability
import RamseySeventeen.Row1
import RamseySeventeen.Row2
import RamseySeventeen.Row3

namespace RamseySeventeen

private theorem bound_from {c d radius u : ℝ}
    (hc : ramseyMaxGap 37 17 c = d) (hd : d + 64*radius ≤ 9)
    (hu : |u-c| ≤ radius) : ramseyMaxGap 37 17 u ≤ 9 := by
  have h := RamseyGap.max_stability (p := 37) (m := 17) (by norm_num) (by decide) u c
  norm_num at h
  rw [hc] at h
  linarith only [(abs_le.mp h).2, hd, hu]

theorem interval_bound (u : ℝ) (hu : u ∈ Set.Icc ((7 : ℝ)/16) (179/400)) :
    ramseyMaxGap 37 17 u ≤ 9 := by
  obtain ⟨hl,hh⟩ := hu
  by_cases hu1 : u ≤ (177 : ℝ)/400
  · apply bound_from row1 (radius := (1 : ℝ)/400) (by norm_num)
    apply abs_le.mpr
    constructor <;> linarith only [hl, hu1]
  by_cases hu2 : u ≤ (713 : ℝ)/1600
  · apply bound_from row2 (radius := (3 : ℝ)/1600) (by norm_num)
    apply abs_le.mpr
    constructor <;> linarith only [hu1, hu2]
  · apply bound_from row3 (radius := (1 : ℝ)/960) (by norm_num)
    apply abs_le.mpr
    constructor <;> linarith only [hu2, hh]

end RamseySeventeen
