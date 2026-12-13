import RamseyGap.Cover

namespace RamseyGap

private def phase (u b : ℝ) (k : ℕ) : ℝ :=
  -u * (k : ℝ)^2 - b * k

private theorem gap_eq (p : ℝ) (m : ℕ) (u b : ℝ) :
    ramseyCircleGap p m u b = family p m (phase u b) := by
  classical
  have hcast : ((Finset.range m >>= fun k => pure (k : ℝ)) : Finset ℝ) =
      (Finset.range m).image (fun k : ℕ => (k : ℝ)) := by
    rw [bind_pure_comp, Finset.fmap_def]
  simp only [ramseyCircleGap, family, hcast, Finset.image_image, Function.comp_def,
    phase, List.consecutivePairs]

private theorem half_period_phase {p : ℝ} (hp : 0 < p) {m : ℕ}
    (hm : 0 < m) (u b : ℝ) :
    ramseyCircleGap p m (u + p/2) (b - p/2) = ramseyCircleGap p m u b := by
  rw [gap_eq, gap_eq]
  apply family_congr hp hm
  intro k _
  obtain ⟨z, hz⟩ := Int.even_mul_pred_self (k : ℤ)
  have hz' : (k : ℝ) * ((k : ℝ) - 1) = (z : ℝ) + (z : ℝ) := by exact_mod_cast hz
  refine ⟨-z, ?_⟩
  push_cast
  unfold phase
  linear_combination -p / 2 * hz'

theorem half_period {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ramseyMaxGap p m (u + p / 2) = ramseyMaxGap p m u := by
  unfold ramseyMaxGap
  congr 1
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b + p/2, ?_⟩
    have he := half_period_phase hp hm u (b + p/2)
    rw [add_sub_cancel_right] at he
    exact he.symm
  · rintro ⟨b, rfl⟩
    exact ⟨b - p/2, half_period_phase hp hm u b⟩

private theorem index_product {m k : ℕ} (hk : k < m) :
    (k : ℝ) * ((m - 1 : ℕ) - (k : ℝ)) ≤ (((m - 1)^2/4 : ℕ) : ℝ) := by
  let l := m - 1 - k
  have hkl : k + l = m - 1 := by dsimp [l]; omega
  have hn : 4 * (k * l) ≤ (m - 1)^2 := by
    rw [← hkl]
    have h : (4 : ℝ) * ((k : ℝ) * l) ≤ ((k : ℝ) + l)^2 := by
      nlinarith only [sq_nonneg ((k : ℝ) - l)]
    exact_mod_cast h
  have hnat : k * l ≤ (m - 1)^2/4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hh : (k : ℝ) + (l : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkl
  rw [← hh, add_sub_cancel_left]
  exact_mod_cast hnat

private theorem phase_le {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (u v b : ℝ) :
    ramseyCircleGap p m v (b - ((m-1 : ℕ) : ℝ) * (v-u)) ≤
      ramseyCircleGap p m u b + (((m-1)^2/4 : ℕ) : ℝ) * |u-v| := by
  rw [gap_eq, gap_eq]
  let C := (((m-1)^2/4 : ℕ) : ℝ)
  let θ := v-u
  let g := phase v (b - ((m-1 : ℕ) : ℝ) * θ)
  let f := phase u b
  change family p m g ≤ family p m f + C * |u-v|
  apply perturb hp hm f g (min 0 (C*θ)) (C*|u-v|)
  intro k hk
  let t := (k : ℝ) * (((m-1 : ℕ) : ℝ) - k)
  have ht₀ : 0 ≤ t := by
    dsimp [t]
    have hk' : (k : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ m-1 by omega)
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hk')
  have ht₁ : t ≤ C := index_product hk
  have he : g k - f k = θ * t := by dsimp [g, f, phase, θ, t]; ring
  have hC : 0 ≤ C := Nat.cast_nonneg _
  rw [he, abs_sub_comm]
  change min 0 (C*θ) ≤ θ*t ∧ θ*t ≤ min 0 (C*θ) + C*|θ|
  by_cases hθ : 0 ≤ θ
  · rw [min_eq_left (mul_nonneg hC hθ), abs_of_nonneg hθ, zero_add]
    exact ⟨mul_nonneg hθ ht₀, by nlinarith only [mul_le_mul_of_nonneg_left ht₁ hθ]⟩
  · have hθ' := le_of_not_ge hθ
    rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hC hθ'), abs_of_nonpos hθ']
    constructor
    · nlinarith only [mul_le_mul_of_nonpos_left ht₁ hθ']
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hθ' ht₀]

private theorem gap_bounded {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m)
    (u : ℝ) : BddAbove (Set.range (ramseyCircleGap p m u)) := by
  refine ⟨p, ?_⟩
  rintro _ ⟨b, rfl⟩
  rw [gap_eq, family_le hp hm]
  intro x
  let z := ⌈(x - phase u b 0) / p⌉
  refine ⟨0, hm, z, ?_, ?_⟩
  · have h := (div_le_iff₀ hp).mp (Int.le_ceil ((x - phase u b 0)/p))
    dsimp [z]
    linarith only [h]
  · have hz : (z : ℝ) < (x - phase u b 0 + p) / p := by
      rw [add_div, div_self hp.ne']
      exact Int.ceil_lt_add_one _
    have h := (lt_div_iff₀ hp).mp hz
    dsimp [z]
    linarith only [h]

private theorem max_le {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u v : ℝ) :
    ramseyMaxGap p m v ≤ ramseyMaxGap p m u + (((m-1)^2/4 : ℕ) : ℝ) * |u-v| := by
  unfold ramseyMaxGap
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨b, rfl⟩
  let c := b + ((m-1 : ℕ) : ℝ) * (v-u)
  have h := phase_le hp hm u v c
  have hc : c - ((m-1 : ℕ) : ℝ) * (v-u) = b := add_sub_cancel_right _ _
  rw [hc] at h
  have hu := le_csSup (gap_bounded hp hm u) (Set.mem_range_self c)
  exact h.trans (add_le_add_left hu _)

theorem max_stability {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u v : ℝ) :
    |ramseyMaxGap p m u - ramseyMaxGap p m v| ≤ (((m-1)^2/4 : ℕ) : ℝ) * |u-v| := by
  apply abs_le.mpr
  have huv := max_le hp hm u v
  have hvu := max_le hp hm v u
  rw [abs_sub_comm v u] at hvu
  constructor <;> linarith only [huv, hvu]

end RamseyGap
