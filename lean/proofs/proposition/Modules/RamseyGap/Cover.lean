import RamseySeventeen.Definitions

namespace RamseyGap

def covers (p : ℝ) (points : Set ℝ) (d : ℝ) : Prop :=
  ∀ x : ℝ, ∃ s ∈ points, ∃ z : ℤ, x ≤ s + z * p ∧ s + z * p ≤ x + d

theorem residue_bounds {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ ramseyResidue p x ∧ ramseyResidue p x < p := by
  have h₁ := (le_div_iff₀ hp).mp (Int.floor_le (x / p))
  have h₂ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
  unfold ramseyResidue
  constructor <;> linarith only [h₁, h₂]

private theorem fold_max_le (xs : List ℝ) (x d : ℝ) :
    xs.foldl max x ≤ d ↔ x ≤ d ∧ ∀ y ∈ xs, y ≤ d := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih => simp [ih, and_assoc]

private theorem pairs_cons (a b : ℝ) (xs : List ℝ) :
    (a :: b :: xs).consecutivePairs = (a, b) :: (b :: xs).consecutivePairs := rfl

theorem last_upper (a : ℝ) (xs : List ℝ)
    (hs : (a :: xs).Pairwise (· ≤ ·)) {s : ℝ} (hm : s ∈ a :: xs) :
    s ≤ xs.getLastD a := by
  induction xs generalizing a with
  | nil =>
    have he : s = a := by simpa using hm
    exact he.le
  | cons b xs ih =>
    rw [List.getLastD_cons]
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp hm with rfl | h
    · exact hs.1 _ List.getLastD_mem_cons
    · exact ih b hs.2 h

theorem consecutive_empty (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·))
    {u v : ℝ} (huv : (u, v) ∈ xs.consecutivePairs) :
    u ∈ xs ∧ v ∈ xs ∧ ∀ s ∈ xs, s ≤ u ∨ v ≤ s := by
  induction xs with
  | nil => simp at huv
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.consecutivePairs] at huv
    | cons b xs =>
      rw [pairs_cons, List.mem_cons] at huv
      rw [List.pairwise_cons] at hs
      rcases huv with he | huv
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨by simp, by simp, ?_⟩
        intro s hm
        rcases List.mem_cons.mp hm with rfl | h
        · exact Or.inl le_rfl
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr le_rfl
          · exact Or.inr (List.pairwise_cons.mp hs.2 |>.1 s h)
      · obtain ⟨hu, hv, hempty⟩ := ih hs.2 huv
        refine ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, ?_⟩
        intro s hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl (hs.1 _ hu)
        · exact hempty s hm

private theorem linear_cover (a : ℝ) (xs : List ℝ) {x d : ℝ}
    (hd : 0 ≤ d) (ha : a ≤ x) (hx : x ≤ xs.getLastD a)
    (hg : ∀ e ∈ (a :: xs).consecutivePairs, e.2 - e.1 ≤ d) :
    ∃ s ∈ a :: xs, x ≤ s ∧ s ≤ x + d := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a, by simp, hx, ?_⟩
    linarith only [ha, hd]
  | cons b xs ih =>
    rw [List.getLastD_cons] at hx
    rw [pairs_cons] at hg
    by_cases hb : x ≤ b
    · refine ⟨b, by simp, hb, ?_⟩
      have hgap := hg (a, b) List.mem_cons_self
      dsimp at hgap
      linarith only [hgap, ha]
    · obtain ⟨s, hm, h₁, h₂⟩ := ih b (le_of_not_ge hb) hx
        (fun e he => hg e (List.mem_cons_of_mem _ he))
      exact ⟨s, List.mem_cons_of_mem _ hm, h₁, h₂⟩

private theorem gap_bound (a : ℝ) (xs : List ℝ) {p d : ℝ} (hp : 0 < p)
    (hs : (a :: xs).Pairwise (· ≤ ·)) (hspan : ∀ s ∈ a :: xs, s < a + p) :
    (((a :: xs).consecutivePairs.map fun e => e.2 - e.1) ++
      [p + a - xs.getLastD a]).foldl max 0 ≤ d ↔
      covers p {s | s ∈ a :: xs} d := by
  have hlo (s : ℝ) (hm : s ∈ a :: xs) : a ≤ s := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 _ hm
  rw [fold_max_le]
  simp only [List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨hd, hg⟩ x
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
    by_cases h : y ≤ xs.getLastD a
    · obtain ⟨s, hm, h₁, h₂⟩ := linear_cover a xs hd hy h hpairs
      exact ⟨s, hm, z, by dsimp [y] at h₁; linarith only [h₁],
        by dsimp [y] at h₂; linarith only [h₂]⟩
    · refine ⟨a, List.mem_cons_self, z + 1, ?_, ?_⟩
      · push_cast
        dsimp [y] at hy'
        linarith only [hy']
      · push_cast
        have h' := lt_of_not_ge h
        dsimp [y] at h'
        linarith only [hwrap, h']
  · intro H
    have hd : 0 ≤ d := by obtain ⟨s, _, z, h₁, h₂⟩ := H 0; linarith only [h₁, h₂]
    have hgap (u v : ℝ) (hu : a ≤ u) (hv : v ≤ a + p)
        (he : ∀ s ∈ a :: xs, s ≤ u ∨ v ≤ s) : v - u ≤ d := by
      by_contra! h
      let x := (u + v - d) / 2
      have hux : u < x := by dsimp [x]; linarith only [h]
      have hxv : x + d < v := by dsimp [x]; linarith only [h]
      obtain ⟨s, hm, z, h₁, h₂⟩ := H x
      have hS₁ := hlo s hm
      have hS₂ := hspan s hm
      have hz : z = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hz | hz
        · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
          have hmul := mul_le_mul_of_nonneg_right hz' hp.le
          linarith only [hmul, hS₂, h₁, hux, hu]
        · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
          have hmul := mul_le_mul_of_nonneg_right hz' hp.le
          linarith only [hmul, hS₁, h₂, hxv, hv]
      simp [hz] at h₁ h₂
      rcases he s hm with h' | h' <;> linarith only [h₁, h₂, h', hux, hxv]
    refine ⟨hd, ?_⟩
    intro y hy
    rcases hy with ⟨⟨u, v⟩, hm, rfl⟩ | rfl
    · obtain ⟨hu, hv, he⟩ := consecutive_empty _ hs hm
      exact hgap u v (hlo _ hu) (hspan _ hv).le he
    · exact hgap (xs.getLastD a) (p + a) (hlo _ List.getLastD_mem_cons)
        (by linarith only) (fun s hm => Or.inl (last_upper a xs hs hm))

end RamseyGap

namespace RamseyGap

noncomputable def family (p : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k => ramseyResidue p (f k)).sort (· ≤ ·)
  exact ((xs.consecutivePairs.map fun e => e.2 - e.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

theorem family_le {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) (d : ℝ) :
    family p m f ≤ d ↔
      ∀ x : ℝ, ∃ k < m, ∃ z : ℤ, x ≤ f k + z * p ∧ f k + z * p ≤ x + d := by
  classical
  let S := (Finset.range m).image fun k => ramseyResidue p (f k)
  let xs := S.sort (· ≤ ·)
  have hxs {y : ℝ} : y ∈ xs ↔ ∃ k < m, ramseyResidue p (f k) = y := by
    simp [xs, S]
  have hs : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hpos {y : ℝ} (hy : y ∈ xs) : 0 ≤ y ∧ y < p := by
    obtain ⟨k, _, rfl⟩ := hxs.mp hy
    exact residue_bounds hp _
  have hcover :
      covers p {s | s ∈ xs} d ↔
        ∀ x : ℝ, ∃ k < m, ∃ z : ℤ, x ≤ f k + z * p ∧ f k + z * p ≤ x + d := by
    constructor
    · intro H x
      obtain ⟨s, hs, z, h₁, h₂⟩ := H x
      obtain ⟨k, hk, rfl⟩ := hxs.mp hs
      refine ⟨k, hk, z - ⌊f k / p⌋, ?_, ?_⟩
      all_goals
        push_cast
        unfold ramseyResidue at h₁ h₂
        linarith only [h₁, h₂]
    · intro H x
      obtain ⟨k, hk, z, h₁, h₂⟩ := H x
      refine ⟨ramseyResidue p (f k), hxs.mpr ⟨k, hk, rfl⟩, z + ⌊f k / p⌋, ?_, ?_⟩
      all_goals
        push_cast
        unfold ramseyResidue
        linarith only [h₁, h₂]
  rw [← hcover]
  change ((xs.consecutivePairs.map fun e => e.2 - e.1) ++
    [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 ≤ d ↔ _
  have h0 : ramseyResidue p (f 0) ∈ xs := hxs.mpr ⟨0, hm, rfl⟩
  cases hx : xs with
  | nil => simp [hx] at h0
  | cons a ys =>
    have ha := (hpos (show a ∈ xs by simp [hx])).1
    rw [hx] at hs
    have hspan (y : ℝ) (hy : y ∈ a :: ys) : y < a + p := by
      have hy' := (hpos (hx ▸ hy)).2
      linarith only [ha, hy']
    simp only [List.headD_cons, List.getLastD_cons]
    exact gap_bound a ys hp hs hspan

theorem perturb {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (f g : ℕ → ℝ) (shift δ : ℝ)
    (h : ∀ k < m, shift ≤ g k - f k ∧ g k - f k ≤ shift + δ) :
    family p m g ≤ family p m f + δ := by
  apply (family_le hp hm g _).mpr
  intro x
  obtain ⟨k, hk, z, h₁, h₂⟩ := (family_le hp hm f _).mp le_rfl (x - shift)
  have ⟨hl, hu⟩ := h k hk
  exact ⟨k, hk, z, by linarith only [h₁, hl], by linarith only [h₂, hu]⟩

theorem family_congr {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (f g : ℕ → ℝ) (h : ∀ k < m, ∃ z : ℤ, g k = f k + z * p) :
    family p m g = family p m f := by
  have transport (f g : ℕ → ℝ) (h : ∀ k < m, ∃ z : ℤ, g k = f k + z * p) :
      family p m g ≤ family p m f := by
    apply (family_le hp hm g _).mpr
    intro x
    obtain ⟨k, hk, z, h₁, h₂⟩ := (family_le hp hm f _).mp le_rfl x
    obtain ⟨w, hw⟩ := h k hk
    refine ⟨k, hk, z - w, ?_, ?_⟩
    all_goals
      push_cast
      linarith only [hw, h₁, h₂]
  refine le_antisymm (transport _ _ h) (transport _ _ ?_)
  intro k hk
  obtain ⟨z, hz⟩ := h k hk
  refine ⟨-z, ?_⟩
  push_cast
  linarith only [hz]

end RamseyGap
