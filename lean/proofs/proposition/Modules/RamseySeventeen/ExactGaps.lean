import RamseyGap.Rational

namespace RamseySeventeen

def phaseNumerator (p u q i j k x : ℕ) : ℤ :=
  -(u : ℤ) * (x : ℤ)^2 * ((j-i : ℕ) : ℤ) -
    ((p : ℤ)*q*k - (u : ℤ)*(i+j : ℕ)*((j-i : ℕ) : ℤ)) * x

def residueTicks (p u q i j k x : ℕ) : ℤ :=
  phaseNumerator p u q i j k x % ((p : ℤ)*((q*(j-i) : ℕ) : ℤ))

def sortedTicks (p u q m i j k : ℕ) : List ℤ :=
  List.insertionSort (· ≤ ·) (((List.range m).map (residueTicks p u q i j k)).dedup)

private theorem sortedTicks_eq (p u q m i j k : ℕ) :
    sortedTicks p u q m i j k = ((Finset.range m).image (residueTicks p u q i j k)).sort (· ≤ ·) := by
  let xs := ((List.range m).map (residueTicks p u q i j k)).dedup
  let ys := List.insertionSort (· ≤ ·) xs
  have perm : ys.Perm xs := List.perm_insertionSort _ _
  have hy : ys.Nodup := perm.nodup_iff.mpr (List.nodup_dedup _)
  have hsort : ys.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hset : ys.toFinset = (Finset.range m).image (residueTicks p u q i j k) := by
    ext x
    simpa only [List.mem_toFinset, Finset.mem_image, Finset.mem_range, xs, List.mem_dedup,
      List.mem_map, List.mem_range] using (perm.mem_iff : x ∈ ys ↔ x ∈ xs)
  change ys = _
  rw [← hset]
  exact ((List.toFinset_sort (· ≤ ·) hy).mpr hsort).symm

def gapTicks (p u q m i j k : ℕ) : ℤ :=
  let xs := sortedTicks p u q m i j k
  ((xs.consecutivePairs.map fun e => e.2-e.1) ++
    [(p : ℤ)*((q*(j-i) : ℕ) : ℤ) + xs.headD 0 - xs.getLastD 0]).foldl max 0

private theorem residue_cast (p u q i j k x : ℕ) (hp : 0 < p) (hq : 0 < q) (hij : i < j) :
    ramseyResidue (p : ℝ) (RamseyGap.phase ((u : ℝ)/q)
      ((p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ)) x) =
      (residueTicks p u q i j k x : ℝ) / (q*(j-i) : ℕ) := by
  let d := q*(j-i)
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.mul_pos hq (by omega))
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let v := phaseNumerator p u q i j k x
  let P := (p : ℤ)*(d : ℤ)
  have hP : 0 < P := by
    dsimp [P]
    exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast (show 0 < d from Nat.mul_pos hq (by omega)))
  let z := v/P
  have hv : (v : ℝ) = ((z : ℝ)*(p : ℝ)*(d : ℝ)) + ((v%P : ℤ) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.ediv_mul_add_emod v P)
    push_cast at h
    dsimp [z, P] at *
    push_cast at h
    linear_combination -h
  have hlow : (0 : ℝ) ≤ ((v%P : ℤ) : ℝ) := by exact_mod_cast (Int.emod_nonneg v hP.ne')
  have hhigh : ((v%P : ℤ) : ℝ) < (p : ℝ)*(d : ℝ) := by
    have h := Int.emod_lt_of_pos v hP
    exact_mod_cast h
  have hphase : RamseyGap.phase ((u : ℝ)/q) ((p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ)) x =
      (v : ℝ)/d := by
    dsimp [RamseyGap.phase, v, phaseNumerator]
    push_cast
    dsimp [d]
    push_cast
    have hdiff : ((j-i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show j-i ≠ 0 by omega)
    field_simp
  change ramseyResidue (p : ℝ) (RamseyGap.phase ((u : ℝ)/q)
    ((p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ)) x) = ((v%P : ℤ) : ℝ)/d
  rw [hphase]
  have hf : ⌊((v : ℝ)/d)/(p : ℝ)⌋ = z := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hp').mpr
      apply (le_div_iff₀ hd).mpr
      linarith only [hv,hlow]
    · apply (div_lt_iff₀ hp').mpr
      apply (div_lt_iff₀ hd).mpr
      linarith only [hv,hhigh]
  unfold ramseyResidue
  rw [hf]
  field_simp
  linear_combination hv

private theorem scale_pairs (d : ℝ) (xs : List ℤ) :
    ((xs.map (fun x : ℤ => (x : ℝ)/d)).consecutivePairs.map fun e => e.2-e.1) =
      (xs.consecutivePairs.map fun e => e.2-e.1).map (fun x : ℤ => (x : ℝ)/d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      change ((b : ℝ)/d - (a : ℝ)/d) :: _ = (((b-a : ℤ) : ℝ)/d) :: _
      rw [Int.cast_sub, sub_div]
      exact congrArg (List.cons _) ih

private theorem scale_fold {d : ℝ} (hd : 0 < d) (xs : List ℤ) (a : ℤ) :
    (xs.map (fun x : ℤ => (x : ℝ)/d)).foldl max ((a : ℝ)/d) =
      (xs.foldl max a : ℤ) / d := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hm : max ((a : ℝ)/d) ((x : ℝ)/d) = ((max a x : ℤ) : ℝ)/d := by
      rcases le_total a x with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hd.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hd.le)]
    rw [hm]
    exact ih (max a x)

theorem circleGap_ticks (p u q m i j k : ℕ) (hp : 0 < p) (hq : 0 < q) (hij : i < j) :
    ramseyCircleGap p m ((u : ℝ)/q) ((p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ)) =
      (gapTicks p u q m i j k : ℝ)/(q*(j-i) : ℕ) := by
  classical
  let d := q*(j-i)
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.mul_pos hq (by omega))
  let scale : ℤ ↪ ℝ := ⟨fun x => (x : ℝ)/d, by
    intro a b h
    change (a : ℝ)/d = (b : ℝ)/d at h
    exact_mod_cast (div_left_inj' hd.ne').mp h⟩
  let S := (Finset.range m).image (residueTicks p u q i j k)
  let f := RamseyGap.phase ((u : ℝ)/q) ((p : ℝ)*k/(j-i : ℕ) - ((u : ℝ)/q)*(i+j : ℕ))
  have hS : (Finset.range m).image (fun x => ramseyResidue (p : ℝ) (f x)) = S.map scale := by
    ext y
    simp only [S, Finset.mem_image, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨residueTicks p u q i j k x, ⟨x,hx,rfl⟩, (residue_cast p u q i j k x hp hq hij).symm⟩
    · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,residue_cast p u q i j k x hp hq hij⟩
  have hs : (S.sort (· ≤ ·)).map scale = (S.map scale).sort (· ≤ ·) := by
    apply Finset.map_sort
    intro a _ b _
    change a ≤ b ↔ (a : ℝ)/d ≤ (b : ℝ)/d
    rw [div_le_div_iff_of_pos_right hd]
    exact Int.cast_le.symm
  have sh (xs : List ℤ) :
      (xs.map scale).headD 0 = scale (xs.headD 0) := by
    cases xs with
    | nil => change (0 : ℝ) = ((0 : ℤ) : ℝ)/d; simp
    | cons => rfl
  have st (xs : List ℤ) :
      (xs.map scale).getLastD 0 = scale (xs.getLastD 0) := by
    induction xs with
    | nil => change (0 : ℝ) = ((0 : ℤ) : ℝ)/d; simp
    | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        simp only [List.map_cons, List.getLastD_cons] at *
        exact ih
  let xs := S.sort (· ≤ ·)
  have hw : (p : ℝ) + (xs.map scale).headD 0 - (xs.map scale).getLastD 0 =
      (((p : ℤ)*(d : ℤ) + xs.headD 0 - xs.getLastD 0 : ℤ) : ℝ)/d := by
    rw [sh, st]
    change (p : ℝ) + (xs.headD 0 : ℤ)/d - (xs.getLastD 0 : ℤ)/d = _
    push_cast
    field_simp
  rw [RamseyGap.gap_eq]
  unfold RamseyGap.family
  rw [hS, ← hs]
  change (((xs.map scale).consecutivePairs.map fun e => e.2-e.1) ++
    [(p : ℝ) + (xs.map scale).headD 0 - (xs.map scale).getLastD 0]).foldl max 0 = _
  rw [hw]
  change (((xs.map (fun x : ℤ => (x : ℝ)/d)).consecutivePairs.map fun e => e.2-e.1) ++
    [(((p : ℤ)*(d : ℤ) + xs.headD 0 - xs.getLastD 0 : ℤ) : ℝ)/d]).foldl max 0 = _
  rw [scale_pairs]
  simpa only [List.map_append, List.map_singleton, Int.cast_zero, zero_div,
    gapTicks, sortedTicks_eq, xs, S, d] using
    scale_fold hd ((xs.consecutivePairs.map fun e => e.2-e.1) ++
      [(p : ℤ)*(d : ℤ) + xs.headD 0 - xs.getLastD 0]) 0

end RamseySeventeen
