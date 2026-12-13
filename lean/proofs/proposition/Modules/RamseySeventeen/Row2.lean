import RamseySeventeen.GapChecks

namespace RamseySeventeen

private theorem upper0 : gapCheck 37 111 250 222 25 0 = true := by
  decide +kernel

private theorem upper1 : gapCheck 37 111 250 222 25 1 = true := by
  decide +kernel

private theorem upper2 : gapCheck 37 111 250 222 25 2 = true := by
  decide +kernel

private theorem upper3 : gapCheck 37 111 250 222 25 3 = true := by
  decide +kernel

private theorem upper4 : gapCheck 37 111 250 222 25 4 = true := by
  decide +kernel

private theorem upper5 : gapCheck 37 111 250 222 25 5 = true := by
  decide +kernel

private theorem upper6 : gapCheck 37 111 250 222 25 6 = true := by
  decide +kernel

private theorem upper7 : gapCheck 37 111 250 222 25 7 = true := by
  decide +kernel

private theorem upper8 : gapCheck 37 111 250 222 25 8 = true := by
  decide +kernel

private theorem upper9 : gapCheck 37 111 250 222 25 9 = true := by
  decide +kernel

private theorem upper10 : gapCheck 37 111 250 222 25 10 = true := by
  decide +kernel

private theorem upper11 : gapCheck 37 111 250 222 25 11 = true := by
  decide +kernel

private theorem upper12 : gapCheck 37 111 250 222 25 12 = true := by
  decide +kernel

private theorem upper13 : gapCheck 37 111 250 222 25 13 = true := by
  decide +kernel

private theorem upper14 : gapCheck 37 111 250 222 25 14 = true := by
  decide +kernel

private theorem upper15 : gapCheck 37 111 250 222 25 15 = true := by
  decide +kernel

private theorem upper16 : gapCheck 37 111 250 222 25 16 = true := by
  decide +kernel

theorem row2 : ramseyMaxGap 37 17 (111/250) = 222/25 := by
  have upper : ∀ j : Fin 17, gapCheck 37 111 250 222 25 j.val = true := by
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
  have lower : (222 : ℤ)*((250*(10-8) : ℕ) : ℤ) ≤
      (25 : ℤ)*gapTicks 37 111 250 17 8 10 1 := by
    decide +kernel
  simpa only [Nat.cast_ofNat] using le_antisymm
    (maximum_le 37 111 250 222 25 (by decide) (by decide) (by decide) upper)
    (maximum_ge 37 111 250 222 25 8 10 1 (by decide) (by decide) (by decide) (by decide) lower)

end RamseySeventeen
