import RamseySeventeen.Definitions

namespace RamseyColor

def covers (p : ℝ) (points : Set ℝ) (d : ℝ) : Prop :=
  ∀ x : ℝ, ∃ s ∈ points, ∃ z : ℤ, x < s + z * p ∧ s + z * p ≤ x + d

private theorem fold_max_le (xs : List ℝ) (x d : ℝ) :
    xs.foldl max x ≤ d ↔ x ≤ d ∧ ∀ y ∈ xs, y ≤ d := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih => simp [ih, and_assoc]

private theorem pairs_cons (a b : ℝ) (xs : List ℝ) :
    (a :: b :: xs).consecutivePairs = (a, b) :: (b :: xs).consecutivePairs := rfl

private theorem linear_cover (a : ℝ) (xs : List ℝ) {x d : ℝ}
    (ha : a ≤ x) (hx : x < xs.getLastD a)
    (hg : ∀ e ∈ (a :: xs).consecutivePairs, e.2 - e.1 ≤ d) :
    ∃ s ∈ a :: xs, x < s ∧ s ≤ x + d := by
  induction xs generalizing a with
  | nil =>
    exact (not_lt_of_ge ha hx).elim
  | cons b xs ih =>
    rw [List.getLastD_cons] at hx
    rw [pairs_cons] at hg
    by_cases hb : x < b
    · refine ⟨b, by simp, hb, ?_⟩
      have hgap := hg (a, b) List.mem_cons_self
      dsimp at hgap
      linarith only [hgap, ha]
    · obtain ⟨s, hm, h₁, h₂⟩ := ih b (le_of_not_gt hb) hx
        (fun e he => hg e (List.mem_cons_of_mem _ he))
      exact ⟨s, List.mem_cons_of_mem _ hm, h₁, h₂⟩

private theorem gap_bound (a : ℝ) (xs : List ℝ) {p d : ℝ} (hp : 0 < p)
    (bound : (((a :: xs).consecutivePairs.map fun e => e.2 - e.1) ++
      [p + a - xs.getLastD a]).foldl max 0 ≤ d) :
    covers p {s | s ∈ a :: xs} d := by
  rw [fold_max_le] at bound
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at bound
  obtain ⟨_, hg⟩ := bound
  intro x
  have hpairs : ∀ e ∈ (a :: xs).consecutivePairs, e.2 - e.1 ≤ d :=
    fun e he => hg _ (Or.inl ⟨e, he, rfl⟩)
  have hwrap := hg _ (Or.inr rfl)
  let z : ℤ := ⌊(x - a) / p⌋
  let y := x - (z : ℝ) * p
  have hy : a ≤ y := by
    have := (le_div_iff₀ hp).mp (Int.floor_le ((x - a) / p))
    dsimp [y, z]
    linarith only [this]
  have hy' : y < a + p := by
    have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x - a) / p))
    dsimp [y, z]
    linarith only [this]
  by_cases h : y < xs.getLastD a
  · obtain ⟨s, hm, h₁, h₂⟩ := linear_cover a xs hy h hpairs
    exact ⟨s, hm, z, by dsimp [y] at h₁; linarith only [h₁],
      by dsimp [y] at h₂; linarith only [h₂]⟩
  · refine ⟨a, List.mem_cons_self, z + 1, ?_, ?_⟩
    · push_cast
      dsimp [y] at hy'
      linarith only [hy']
    · push_cast
      have h' := le_of_not_gt h
      dsimp [y] at h'
      linarith only [hwrap, h']

noncomputable def family (p : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k => ramseyResidue p (f k)).sort (· ≤ ·)
  exact ((xs.consecutivePairs.map fun e => e.2 - e.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

theorem family_le {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) (d : ℝ) :
    family p m f ≤ d →
      ∀ x : ℝ, ∃ k < m, ∃ z : ℤ, x < f k + z * p ∧ f k + z * p ≤ x + d := by
  classical
  let S := (Finset.range m).image fun k => ramseyResidue p (f k)
  let xs := S.sort (· ≤ ·)
  have hxs {y : ℝ} : y ∈ xs ↔ ∃ k < m, ramseyResidue p (f k) = y := by
    simp [xs, S]
  intro bound x
  have hcov : covers p {s | s ∈ xs} d := by
    change ((xs.consecutivePairs.map fun e => e.2 - e.1) ++
      [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 ≤ d at bound
    have h0 : ramseyResidue p (f 0) ∈ xs := hxs.mpr ⟨0, hm, rfl⟩
    cases hx : xs with
    | nil => simp [hx] at h0
    | cons a ys =>
      rw [hx] at bound
      simp only [List.headD_cons, List.getLastD_cons] at bound
      exact gap_bound a ys hp bound
  obtain ⟨s, hs, z, hl, hu⟩ := hcov x
  obtain ⟨k, hk, rfl⟩ := hxs.mp hs
  refine ⟨k, hk, z - ⌊f k / p⌋, ?_, ?_⟩
  all_goals
    push_cast
    unfold ramseyResidue at hl hu
    linarith only [hl, hu]

theorem family_bounded {p : ℝ} (hp : 0 < p) (m : ℕ) (f : ℕ → ℝ) :
    family p m f ≤ p := by
  classical
  let S := (Finset.range m).image fun k => ramseyResidue p (f k)
  let xs := S.sort (· ≤ ·)
  have sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have bounds {x : ℝ} (hx : x ∈ xs) : 0 ≤ x ∧ x < p := by
    have hx' : ∃ k < m, ramseyResidue p (f k) = x := by simpa [xs, S] using hx
    obtain ⟨k, _, rfl⟩ := hx'
    have hl := (le_div_iff₀ hp).mp (Int.floor_le (f k / p))
    have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (f k / p))
    unfold ramseyResidue
    constructor <;> linarith only [hl, hu]
  change ((xs.consecutivePairs.map fun e => e.2 - e.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 ≤ p
  rw [fold_max_le]
  refine ⟨hp.le, ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.consecutivePairs]
  intro y hy
  rcases hy with ⟨⟨a, b⟩, hab, rfl⟩ | rfl
  · have ha := (bounds (List.of_mem_zip hab).1).1
    have hb := (bounds (List.mem_of_mem_tail (List.of_mem_zip hab).2)).2
    linarith only [ha, hb]
  · cases hx : xs with
    | nil => simp
    | cons a tail =>
      have hne : xs ≠ [] := by simp [hx]
      have ha : a ∈ xs := by simp [hx]
      have h := sorted.rel_getLast ha
      rw [← hx, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
      have hh : xs.headD 0 = a := by simp [hx]
      rw [hh]
      linarith only [h]

end RamseyColor
