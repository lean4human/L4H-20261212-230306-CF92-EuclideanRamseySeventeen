import Target

namespace RamseySeventeen

theorem finite_exceptions
    (avoidance : ∀ α : ℝ, 0 < α → ramseySeventeenScope (α^2) → euclideanRamseyAvoidance 3 17 α) :
    {α : ℝ | 0 < α ∧ ¬euclideanRamseyAvoidance 3 17 α}.Finite := by
  classical
  let candidates : Finset ℝ := (Finset.range 37 ×ˢ Finset.range 1850).image
    (fun (a,b) => Real.sqrt ((a : ℝ)/b))
  apply candidates.finite_toSet.subset
  intro α hα
  obtain ⟨hpos, hfail⟩ := hα
  have hscope : ¬ ramseySeventeenScope (α^2) := fun h => hfail (avoidance α hpos h)
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational (fun h => hscope (Or.inl h))
  have hqp : (0 : ℝ) < q := hq ▸ pow_pos hpos 2
  have hqn : (0 : ℚ) < q := by exact_mod_cast hqp
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hqn.le
  let a := q.num.natAbs
  let b := q.den
  have ha : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum
  have hb : 0 < b := q.den_pos
  have hcop : a.Coprime b := q.reduced
  have hrat : α^2 = (a : ℝ)/b := by
    rw [hq, Rat.cast_def]
    exact congrArg (fun n : ℤ => (n : ℝ)/b) ha.symm
  have hap : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div] at hrat
    exact (pow_pos hpos 2).ne' hrat
  have hwidth : (a : ℝ) + (b : ℝ)/50 < 37 := by
    by_contra! h
    exact hscope (Or.inr (Or.inl ⟨a,b,hap,hb,hcop,hrat,h⟩))
  have hal : (a : ℝ) < 37 := by linarith only [hwidth, Nat.cast_nonneg (α := ℝ) b]
  have hbl : (b : ℝ) < 1850 := by linarith only [hwidth, Nat.cast_nonneg (α := ℝ) a]
  have hal' : a < 37 := by exact_mod_cast hal
  have hbl' : b < 1850 := by exact_mod_cast hbl
  change α ∈ candidates
  apply Finset.mem_image.mpr
  refine ⟨(a,b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hal',Finset.mem_range.mpr hbl'⟩, ?_⟩
  simp only
  rw [← hrat, Real.sqrt_sq_eq_abs, abs_of_pos hpos]

end RamseySeventeen
