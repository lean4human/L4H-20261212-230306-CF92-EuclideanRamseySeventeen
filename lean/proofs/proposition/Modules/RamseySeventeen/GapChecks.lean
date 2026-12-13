import RamseySeventeen.ExactGaps

namespace RamseySeventeen

def gapCheck (p u q num den j : ℕ) : Bool :=
  (List.range j).all fun i => (List.range (j-i)).all fun k =>
    decide ((den : ℤ) * gapTicks p u q 17 i j k ≤ (num : ℤ)*(q*(j-i) : ℕ))

private theorem tick_le (p u q num den i j k : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hden : 0 < den) (hij : i < j)
    (h : (den : ℤ)*gapTicks p u q 17 i j k ≤ (num : ℤ)*(q*(j-i) : ℕ)) :
    ramseyCircleGap p 17 ((u : ℝ)/q) ((p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ)) ≤
      (num : ℝ)/den := by
  rw [circleGap_ticks p u q 17 i j k hp hq hij]
  have hd : (0 : ℝ) < (q*(j-i) : ℕ) := by exact_mod_cast Nat.mul_pos hq (by omega : 0 < j-i)
  have he : (0 : ℝ) < den := by exact_mod_cast hden
  apply (div_le_div_iff₀ hd he).mpr
  rw [mul_comm _ (den : ℝ)]
  exact_mod_cast h

theorem maximum_le (p u q num den : ℕ) (hp : 2 ≤ p) (hq : 0 < q) (hden : 0 < den)
    (checks : ∀ j : Fin 17, gapCheck p u q num den j.val = true) :
    ramseyMaxGap p 17 ((u : ℝ)/q) ≤ (num : ℝ)/den := by
  obtain ⟨_,i,j,k,hi,hj,hk,he⟩ := RamseyGap.rational_max p 17 hp (by decide) ((u : ℚ)/q)
  push_cast only [Rat.cast_div, Rat.cast_natCast] at he
  rw [he]
  apply tick_le p u q num den i j k (by omega) hq hden hi
  have hc := checks ⟨j, hj⟩
  simp only [gapCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact hc i hi k hk

theorem maximum_ge (p u q num den i j k : ℕ) (hp : 0 < p) (hq : 0 < q) (hden : 0 < den)
    (hij : i < j)
    (h : (num : ℤ)*(q*(j-i) : ℕ) ≤ (den : ℤ)*gapTicks p u q 17 i j k) :
    (num : ℝ)/den ≤ ramseyMaxGap p 17 ((u : ℝ)/q) := by
  let beta := (p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hbound : BddAbove (Set.range (ramseyCircleGap (p : ℝ) 17 ((u : ℝ)/q))) := by
    refine ⟨ramseyCircleGap (p : ℝ) 17 ((u : ℝ)/q) 0 + 34*p, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hper := RamseyGap.periodic_gap hp' (by decide : 0 < (17 : ℕ)) ((u : ℝ)/q)
    have hres : ramseyCircleGap (p : ℝ) 17 ((u : ℝ)/q) (ramseyResidue p x) =
        ramseyCircleGap (p : ℝ) 17 ((u : ℝ)/q) x := hper.sub_int_mul_eq ⌊x/(p : ℝ)⌋
    rw [← hres]
    have hx := RamseyGap.residue_bounds hp' x
    have hd := RamseyGap.upper_change hp' (by decide : 0 < (17 : ℕ)) ((u : ℝ)/q) 0 (ramseyResidue p x)
    rw [zero_sub, abs_neg, abs_of_nonneg hx.1] at hd
    norm_num at hd
    linarith only [hd, hx.2]
  have hbeta : ramseyCircleGap (p : ℝ) 17 ((u : ℝ)/q) beta ≤ ramseyMaxGap p 17 ((u : ℝ)/q) :=
    le_csSup hbound (Set.mem_range_self beta)
  apply LE.le.trans _ hbeta
  dsimp [beta]
  rw [circleGap_ticks p u q 17 i j k hp hq hij]
  have hd : (0 : ℝ) < (q*(j-i) : ℕ) := by exact_mod_cast Nat.mul_pos hq (by omega : 0 < j-i)
  have he : (0 : ℝ) < den := by exact_mod_cast hden
  apply (div_le_div_iff₀ he hd).mpr
  rw [mul_comm _ (den : ℝ)]
  exact_mod_cast h

end RamseySeventeen
