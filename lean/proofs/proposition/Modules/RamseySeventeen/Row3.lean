import RamseySeventeen.GapChecks

namespace RamseySeventeen

private theorem upper0 : gapCheck 37 67 150 134 15 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 37 67 150 134 15 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 37 67 150 134 15 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 37 67 150 134 15 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 37 67 150 134 15 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 37 67 150 134 15 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 37 67 150 134 15 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 37 67 150 134 15 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 37 67 150 134 15 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 37 67 150 134 15 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 37 67 150 134 15 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 37 67 150 134 15 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 37 67 150 134 15 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 37 67 150 134 15 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 37 67 150 134 15 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 37 67 150 134 15 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 37 67 150 134 15 16 = true := by
  decide +kernel

theorem row3 : ramseyMaxGap 37 17 (67/150) = 134/15 := by
  have upper : ∀ j : Fin 17, gapCheck 37 67 150 134 15 j.val = true := by
    intro j
    fin_cases j
    · exact upper0
    · exact upper1
    · exact upper2
    · exact upper3
    · exact upper4
    · exact upper5
    · exact upper6
    · exact upper7
    · exact upper8
    · exact upper9
    · exact upper10
    · exact upper11
    · exact upper12
    · exact upper13
    · exact upper14
    · exact upper15
    · exact upper16
  have lower : (134 : ℤ)*((150*(10-8) : ℕ) : ℤ) ≤
      (15 : ℤ)*gapTicks 37 67 150 17 8 10 1 := by
    decide +kernel
  simpa only [Nat.cast_ofNat] using le_antisymm
    (maximum_le 37 67 150 134 15 (by decide) (by decide) (by decide) upper)
    (maximum_ge 37 67 150 134 15 8 10 1 (by decide) (by decide) (by decide) (by decide) lower)

end RamseySeventeen
