import RamseyGap.Attainment

open Filter
open scoped Topology

namespace RamseyGap

private theorem fold_max_mem (xs : List ℝ) (a : ℝ) :
    xs.foldl max a ∈ a :: xs := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (max a x)) with he | hm
    · rcases le_total a x with h | h
      · rw [max_eq_right h] at he
        simp [max_eq_right h, he]
      · rw [max_eq_left h] at he
        simp [max_eq_left h, he]
    · simp [hm]

private theorem fold_le (xs : List ℝ) (a d : ℝ) :
    xs.foldl max a ≤ d ↔ a ≤ d ∧ ∀ x ∈ xs, x ≤ d := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem exists_gap {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (f : ℕ → ℝ) (distinct : ∀ i < m, ∀ j < m,
      ramseyResidue p (f i) = ramseyResidue p (f j) → i = j) (hm2 : 2 ≤ m) :
    ∃ i < m, ∃ j < m, i ≠ j ∧
      ∃ e : ℝ, (e = 0 ∨ e = p) ∧
        family p m f = ramseyResidue p (f j) + e - ramseyResidue p (f i) ∧
        (∀ k < m, ramseyResidue p (f k) ≤ ramseyResidue p (f i) ∨
          ramseyResidue p (f j) + e ≤ ramseyResidue p (f k)) ∧
        (∀ k < m, ramseyResidue p (f j) + e ≤ ramseyResidue p (f k) + p) := by
  classical
  let r := fun k => ramseyResidue p (f k)
  let S := (Finset.range m).image r
  let xs := S.sort (· ≤ ·)
  have mem_xs (x : ℝ) : x ∈ xs ↔ ∃ k < m, r k = x := by simp [xs, S]
  have sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hm0 := (mem_xs (r 0)).mpr ⟨0, hm, rfl⟩
  have hm1 := (mem_xs (r 1)).mpr ⟨1, by omega, rfl⟩
  have hne : r 0 ≠ r 1 := by
    intro h
    have := distinct 0 hm 1 (by omega) h
    omega
  have rbound {x : ℝ} (hx : x ∈ xs) : 0 ≤ x ∧ x < p := by
    obtain ⟨k, _, rfl⟩ := (mem_xs x).mp hx
    exact residue_bounds hp _
  cases hx : xs with
  | nil => simp [hx] at hm0
  | cons a ys =>
    let z := ys.getLastD a
    have ha : a ∈ xs := by simp [hx]
    have hz : z ∈ xs := hx ▸ List.getLastD_mem_cons
    have hwrap : 0 < p + a - z := by linarith only [(rbound ha).1, (rbound hz).2]
    have hsorted : (a :: ys).Pairwise (· ≤ ·) := hx ▸ sorted
    let gaps := ((a :: ys).consecutivePairs.map fun e => e.2 - e.1) ++ [p + a - z]
    have hg : family p m f = gaps.foldl max 0 := by
      change ((xs.consecutivePairs.map fun e => e.2-e.1) ++
        [p + xs.headD 0 - xs.getLastD 0]).foldl max 0 = _
      rw [hx, List.headD_cons, List.getLastD_cons]
    have hpos : 0 < gaps.foldl max 0 := by
      have hh : p + a - z ≤ gaps.foldl max 0 :=
        ((fold_le gaps 0 _).mp le_rfl).2 _ (by simp [gaps])
      exact hwrap.trans_le hh
    have hmem : gaps.foldl max 0 ∈ gaps := by
      rcases List.mem_cons.mp (fold_max_mem gaps 0) with he | hmem
      · exact (hpos.ne' he).elim
      · exact hmem
    simp only [gaps, List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨⟨l, h⟩, hpair, hgap⟩ | hgap
    · obtain ⟨hl, hh, hsep⟩ := consecutive_empty _ hsorted hpair
      have hl' : l ∈ xs := hx ▸ hl
      have hh' : h ∈ xs := hx ▸ hh
      obtain ⟨i, hi, hri⟩ := (mem_xs l).mp hl'
      obtain ⟨j, hj, hrj⟩ := (mem_xs h).mp hh'
      refine ⟨i, hi, j, hj, ?_, 0, Or.inl rfl, ?_, ?_, ?_⟩
      · intro hij
        rw [← hri, ← hrj, hij] at hgap
        dsimp at hgap
        linarith only [hgap, hpos]
      · change family p m f = r j + 0 - r i
        rw [hg, hri, hrj, add_zero]
        exact hgap.symm
      · intro k hk
        change r k ≤ r i ∨ r j + 0 ≤ r k
        simpa only [hri, hrj, add_zero] using hsep (r k) (hx ▸ (mem_xs _).mpr ⟨k,hk,rfl⟩)
      · intro k _
        change r j + 0 ≤ r k + p
        rw [hrj, add_zero]
        have hk0 : 0 ≤ r k := (residue_bounds hp (f k)).1
        linarith only [(rbound hh').2, hk0]
    · obtain ⟨i, hi, hri⟩ := (mem_xs z).mp hz
      obtain ⟨j, hj, hrj⟩ := (mem_xs a).mp ha
      refine ⟨i, hi, j, hj, ?_, p, Or.inr rfl, ?_, ?_, ?_⟩
      · intro hij
        have he : a = z := by rw [← hrj, ← hri, hij]
        have same (w : ℝ) (hw : w ∈ xs) : w = z := by
          have hw' : w ∈ a :: ys := hx ▸ hw
          have hwU := last_upper a ys hsorted hw'
          have hwL : a ≤ w := by
            rcases List.mem_cons.mp hw' with rfl | hm
            · exact le_rfl
            · exact (List.pairwise_cons.mp hsorted).1 _ hm
          exact le_antisymm hwU (he ▸ hwL)
        exact hne ((same _ hm0).trans (same _ hm1).symm)
      · change family p m f = r j + p - r i
        rw [hg, hgap, hri, hrj, add_comm a p]
      · intro k hk
        left
        change r k ≤ r i
        rw [hri]
        exact last_upper a ys hsorted (hx ▸ (mem_xs _).mpr ⟨k,hk,rfl⟩)
      · intro k hk
        change r j + p ≤ r k + p
        rw [hrj]
        apply add_le_add_left
        have hmem : r k ∈ a :: ys := hx ▸ (mem_xs _).mpr ⟨k,hk,rfl⟩
        rcases List.mem_cons.mp hmem with he | hmem
        · exact he.ge
        · exact (List.pairwise_cons.mp hsorted).1 _ hmem

private theorem gap_lower {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (f : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (excl : ∀ k < m, ramseyResidue p (f k) ≤ a ∨ b ≤ ramseyResidue p (f k))
    (wrap : ∀ k < m, b ≤ ramseyResidue p (f k) + p) :
    b - a ≤ family p m f := by
  by_contra! h
  let x := (a+b-family p m f)/2
  obtain ⟨k,hk,z,hl,hu⟩ := (family_le hp hm f _).mp le_rfl x
  let r := ramseyResidue p (f k)
  let w := ⌊f k / p⌋ + z
  have he : f k + (z : ℝ)*p = r + (w : ℝ)*p := by
    dsimp [r,w,ramseyResidue]
    push_cast
    ring
  rw [he] at hl hu
  have hleft : a < r + (w : ℝ)*p := by dsimp [x] at hl; linarith only [h,hl]
  have hright : r + (w : ℝ)*p < b := by dsimp [x] at hu; linarith only [h,hu]
  rcases lt_trichotomy w 0 with hn | hz | hpw
  · have hn' : (w : ℝ) ≤ -1 := by exact_mod_cast (show w ≤ -1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hn' hp.le
    have hr := (residue_bounds hp (f k)).2
    change r < p at hr
    linarith only [hleft,ha,hmul,hr]
  · rw [hz, Int.cast_zero, zero_mul, add_zero] at hleft hright
    exact (excl k hk).elim (not_le_of_gt hleft) (not_le_of_gt hright)
  · have hp' : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
    have hmul := mul_le_mul_of_nonneg_right hp' hp.le
    have hr := wrap k hk
    change b ≤ r + p at hr
    linarith only [hright,hmul,hr]

private theorem lifted_residue {p : ℝ} (hp : 0 < p) (x : ℝ) (z : ℤ)
    (h0 : 0 ≤ x - (z : ℝ)*p) (hp' : x - (z : ℝ)*p < p) :
    ramseyResidue p x = x - (z : ℝ)*p := by
  have hz : ⌊x/p⌋ = z := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hp).mpr (by linarith only [h0]), (div_lt_iff₀ hp).mpr (by linarith only [hp'])⟩
  unfold ramseyResidue
  rw [hz]

theorem at_max_collision {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 2 ≤ m) (u b : ℝ)
    (hmax : ∀ c : ℝ, ramseyCircleGap p m u c ≤ ramseyCircleGap p m u b) :
    ∃ i < m, ∃ j < m, i < j ∧
      ramseyResidue p (phase u b i) = ramseyResidue p (phase u b j) := by
  by_contra! hn
  have hm0 : 0 < m := by omega
  have distinct (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m)
      (he : ramseyResidue p (phase u b i) = ramseyResidue p (phase u b j)) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hn i hi j hj h he).elim
    · exact h
    · exact (hn j hj i hi h he.symm).elim
  obtain ⟨i, hi, j, hj, hij, e, he, hgap, hexcl, hwrap⟩ :=
    exists_gap hp hm0 (phase u b) distinct hm
  let r := fun (k : ℕ) (c : ℝ) => phase u c k - (⌊phase u b k / p⌋ : ℝ) * p
  have at_b (k : ℕ) : r k b = ramseyResidue p (phase u b k) := rfl
  have zero (c : ℝ) : r 0 c = 0 := by simp [r, phase]
  have cts (k : ℕ) : Continuous (r k) := by
    dsimp [r, phase]
    fun_prop
  have ev_res : ∀ᶠ c in 𝓝 b, ∀ k ∈ Finset.range m, r k c = ramseyResidue p (phase u c k) := by
    rw [Finset.eventually_all]
    intro k hk
    by_cases hz : k = 0
    · subst k
      exact Eventually.of_forall (fun c => by simp [zero, phase, ramseyResidue])
    · have h := residue_bounds hp (phase u b k)
      have hr : 0 < r k b := by
        apply lt_of_le_of_ne
        · rw [at_b]; exact h.1
        · intro h0
          apply hz
          apply distinct k (Finset.mem_range.mp hk) 0 hm0
          rw [← at_b, ← at_b, zero, ← h0]
      have hlt : r k b < p := at_b k ▸ h.2
      filter_upwards [(continuousAt_const (y := (0 : ℝ))).eventually_lt (cts k).continuousAt hr,
        (cts k).continuousAt.eventually_lt (continuousAt_const (y := p)) hlt] with c h0 hp'
      exact (lifted_residue hp _ _ h0.le hp').symm
  have keep_le (a d : ℕ) (ha : a < m) (hd : d < m) (h : r a b ≤ r d b) :
      ∀ᶠ c in 𝓝 b, r a c ≤ r d c := by
    by_cases had : a = d
    · subst d
      exact Eventually.of_forall fun _ => le_rfl
    · have hlt : r a b < r d b := lt_of_le_of_ne h (fun h' => had
        (distinct a ha d hd (by simpa only [at_b] using h')))
      exact ((cts a).continuousAt.eventually_lt (cts d).continuousAt hlt).mono (fun _ h' => h'.le)
  have ev_excl : ∀ᶠ c in 𝓝 b, ∀ k ∈ Finset.range m, r k c ≤ r i c ∨ r j c + e ≤ r k c := by
    rw [Finset.eventually_all]
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rcases hexcl k hk' with hl | hr
    · have h := keep_le k i hk' hi (by simpa only [at_b] using hl)
      exact h.mono fun _ h' => Or.inl h'
    · rcases he with rfl | rfl
      · have h := keep_le j k hj hk' (by simpa only [at_b, add_zero] using hr)
        exact h.mono fun _ h' => Or.inr (by simpa only [add_zero] using h')
      · have h₁ := (residue_bounds hp (phase u b j)).1
        have h₂ := (residue_bounds hp (phase u b k)).2
        exact (by linarith only [h₁, h₂, hr] : False).elim
  have ev_wrap : ∀ᶠ c in 𝓝 b, ∀ k ∈ Finset.range m, r j c + e ≤ r k c + p := by
    rw [Finset.eventually_all]
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rcases he with rfl | rfl
    · filter_upwards [ev_res] with c h
      rw [h j (Finset.mem_range.mpr hj), h k hk, add_zero]
      have h₁ := (residue_bounds hp (phase u c j)).2
      have h₂ := (residue_bounds hp (phase u c k)).1
      linarith only [h₁, h₂]
    · have h := keep_le j k hj hk' (by simpa only [at_b, add_le_add_iff_right] using hwrap k hk')
      exact h.mono fun _ h' => add_le_add_left h' _
  have near : ∀ᶠ c in 𝓝 b, r j c + e - r i c ≤ r j b + e - r i b := by
    filter_upwards [ev_res, ev_excl, ev_wrap] with c hres hex hwr
    have hmax' := hmax c
    rw [gap_eq, gap_eq, hgap, ← at_b, ← at_b] at hmax'
    rw [hres j (Finset.mem_range.mpr hj), hres i (Finset.mem_range.mpr hi)]
    apply LE.le.trans _ hmax'
    apply gap_lower hp hm0 _ (residue_bounds hp (phase u c i)).1
    · intro k hk
      simpa only [hres k (Finset.mem_range.mpr hk), hres i (Finset.mem_range.mpr hi),
        hres j (Finset.mem_range.mpr hj)] using hex k (Finset.mem_range.mpr hk)
    · intro k hk
      simpa only [hres k (Finset.mem_range.mpr hk), hres j (Finset.mem_range.mpr hj)]
        using hwr k (Finset.mem_range.mpr hk)
  have near' : {c : ℝ | r j c + e - r i c ≤ r j b + e - r i b} ∈ 𝓝 b := near
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp near'
  have hplus : r j (b+δ/2) + e - r i (b+δ/2) ≤ r j b + e - r i b := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    linarith only [hδ]
  have hminus : r j (b-δ/2) + e - r i (b-δ/2) ≤ r j b + e - r i b := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [hδ]
  have slope_pos : 0 < (δ/2)*|(i : ℝ)-j| := by
    apply mul_pos (by positivity)
    apply abs_pos.mpr
    exact sub_ne_zero.mpr (by exact_mod_cast hij)
  dsimp [r, phase] at hplus hminus
  rcases le_total (i : ℝ) j with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at slope_pos
    nlinarith only [hminus, slope_pos]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at slope_pos
    nlinarith only [hplus, slope_pos]

end RamseyGap
