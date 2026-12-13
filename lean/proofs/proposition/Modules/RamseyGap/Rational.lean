import RamseyGap.Collision

namespace RamseyGap

private theorem rational_sub {x y : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x)
    (hy : ∃ q : ℚ, (q : ℝ) = y) : ∃ q : ℚ, (q : ℝ) = x - y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a-b, Rat.cast_sub _ _⟩

private theorem rational_add {x y : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x)
    (hy : ∃ q : ℚ, (q : ℝ) = y) : ∃ q : ℚ, (q : ℝ) = x + y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a+b, Rat.cast_add _ _⟩

private theorem rational_fold (xs : List ℝ) (a : ℝ)
    (ha : ∃ q : ℚ, (q : ℝ) = a) (h : ∀ x ∈ xs, ∃ q : ℚ, (q : ℝ) = x) :
    ∃ q : ℚ, (q : ℝ) = xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    apply ih (max a x) _ (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases le_total a x with hax | hxa
    · rw [max_eq_right hax]
      exact h _ List.mem_cons_self
    · rwa [max_eq_left hxa]

private theorem rational_gap (p m : ℕ) (u b : ℚ) :
    ∃ q : ℚ, (q : ℝ) = ramseyCircleGap p m u b := by
  classical
  rw [gap_eq]
  let r k := ramseyResidue (p : ℝ) (phase (u : ℝ) (b : ℝ) k)
  let xs := ((Finset.range m).image r).sort (· ≤ ·)
  have hr (k : ℕ) : ∃ q : ℚ, (q : ℝ) = r k := by
    let z := ⌊phase (u : ℝ) (b : ℝ) k / (p : ℝ)⌋
    refine ⟨-u*(k : ℚ)^2 - b*k - (z : ℚ)*p, ?_⟩
    push_cast
    rfl
  have hxs (x : ℝ) (hx : x ∈ xs) : ∃ q : ℚ, (q : ℝ) = x := by
    obtain ⟨k, _, rfl⟩ : ∃ k < m, r k = x := by simpa [xs] using hx
    exact hr k
  have zero : ∃ q : ℚ, (q : ℝ) = 0 := ⟨0, Rat.cast_zero⟩
  have head : ∃ q : ℚ, (q : ℝ) = xs.headD 0 := by
    cases hx : xs with
    | nil => exact zero
    | cons a as => exact hxs a (by simp [hx])
  have tail : ∃ q : ℚ, (q : ℝ) = xs.getLastD 0 := by
    cases hx : xs with
    | nil => exact zero
    | cons a as =>
      apply hxs
      rw [hx, List.getLastD_cons]
      exact List.getLastD_mem_cons
  change ∃ q : ℚ, (q : ℝ) = ((xs.consecutivePairs.map fun e => e.2-e.1) ++
    [(p : ℝ) + xs.headD 0 - xs.getLastD 0]).foldl max 0
  apply rational_fold _ _ zero
  intro x hx
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.consecutivePairs] at hx
  rcases hx with ⟨⟨a, c⟩, hc, rfl⟩ | rfl
  · have hm := List.of_mem_zip hc
    exact rational_sub (hxs _ (List.mem_of_mem_tail hm.2)) (hxs _ hm.1)
  · exact rational_sub (rational_add ⟨p, Rat.cast_natCast p⟩ head) tail

theorem rational_max (p m : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m) (u : ℚ) :
    (∃ g : ℚ, (g : ℝ) = ramseyMaxGap p m u) ∧
      ∃ i j k : ℕ, i < j ∧ j < m ∧ k < j-i ∧ ramseyMaxGap p m u =
        ramseyCircleGap p m u ((p : ℝ)*k/(j-i : ℕ) - (u : ℝ)*(i+j : ℕ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm' : 0 < m := by omega
  obtain ⟨b, hb⟩ := exists_max hp' hm' (u : ℝ)
  have hmax (c : ℝ) : ramseyCircleGap p m u c ≤ ramseyCircleGap p m u b := by
    rw [← hb]
    apply le_csSup _ (Set.mem_range_self c)
    refine ⟨ramseyCircleGap p m u 0 + (2 * (m : ℝ)) * p, ?_⟩
    rintro _ ⟨x, rfl⟩
    have per := periodic_gap hp' hm' (u : ℝ)
    have hr : ramseyCircleGap p m u (ramseyResidue (p : ℝ) x) = ramseyCircleGap p m u x :=
      per.sub_int_mul_eq ⌊x / (p : ℝ)⌋
    rw [← hr]
    have hx := residue_bounds hp' x
    apply (upper_change hp' hm' (u : ℝ) 0 (ramseyResidue (p : ℝ) x)).trans
    rw [zero_sub, abs_neg, abs_of_nonneg hx.1]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx.2.le (by positivity)) _
  obtain ⟨i, hi, j, hj, hij, hc⟩ := at_max_collision hp' hm (u : ℝ) b hmax
  let d : ℕ := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have hd' : (d : ℝ) = (j : ℝ)-i := by simp [d, Nat.cast_sub hij.le]
  let z : ℤ := ⌊phase (u : ℝ) b i / (p : ℝ)⌋ - ⌊phase (u : ℝ) b j / (p : ℝ)⌋
  have hcross : (d : ℝ)*(b+(u : ℝ)*(i+j : ℕ)) = (p : ℝ)*(z : ℝ) := by
    unfold ramseyResidue at hc
    rw [hd']
    dsimp [phase, z] at *
    push_cast
    linear_combination hc
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb' : b = (p : ℝ)*(z : ℝ)/d - (u : ℝ)*(i+j : ℕ) := by
    apply eq_sub_iff_add_eq.mpr
    apply (eq_div_iff hd0).mpr
    linear_combination hcross
  let k := (z % (d : ℤ)).toNat
  have hdInt : (0 : ℤ) < d := by exact_mod_cast hd
  have hk0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg _ hdInt.ne'
  have hkcast : (k : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hk0
  have hk : k < d := by
    have h := Int.emod_lt_of_pos z hdInt
    rw [← hkcast] at h
    exact_mod_cast h
  have hzInt : (z / (d : ℤ)) * (d : ℤ) + (k : ℤ) = z := by
    rw [hkcast]
    exact Int.ediv_mul_add_emod z d
  have hz : ((z / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) + (k : ℝ) = (z : ℝ) := by
    exact_mod_cast hzInt
  let a := (p : ℝ)*k/d - (u : ℝ)*(i+j : ℕ)
  have ha : b - ((z / (d : ℤ) : ℤ) : ℝ)*(p : ℝ) = a := by
    dsimp [a]
    rw [hb']
    field_simp
    linear_combination -(p : ℝ) * hz
  have hbeta : ramseyCircleGap p m u a = ramseyCircleGap p m u b := by
    rw [← ha]
    exact (periodic_gap hp' hm' (u : ℝ)).sub_int_mul_eq (z / (d : ℤ))
  refine ⟨?_, i, j, k, hij, hj, hk, hb.trans hbeta.symm⟩
  let aRat : ℚ := (p : ℚ)*k/d - u*(i+j : ℕ)
  have hRat : (aRat : ℝ) = a := by
    dsimp [aRat, a]
    push_cast
    rfl
  obtain ⟨g,hg⟩ := rational_gap p m u aRat
  rw [hRat, hbeta, ← hb] at hg
  exact ⟨g, hg⟩

end RamseyGap
