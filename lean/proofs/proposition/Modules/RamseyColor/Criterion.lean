import RamseyColor.Cover

namespace RamseyColor

private theorem squared_norm {n : ℕ} (a d : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖a + k • d‖ ^ 2 = ‖d‖ ^ 2 * (k : ℝ) ^ 2 + (2 * inner ℝ a d) * k + ‖a‖ ^ 2 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ k, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem floor_lift {p : ℕ} (hp : 0 < p) (x : ℝ) :
    ∃ z e : ℤ, e = ⌊x⌋ % (p : ℤ) ∧ 0 ≤ e ∧ e < (p : ℤ) ∧
      (z : ℝ) * (p : ℝ) + e ≤ x ∧ x < (z : ℝ) * (p : ℝ) + e + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  let z := ⌊x⌋ / (p : ℤ)
  let e := ⌊x⌋ % (p : ℤ)
  have he : z * (p : ℤ) + e = ⌊x⌋ := by
    exact Int.ediv_mul_add_emod ⌊x⌋ (p : ℤ)
  have hz : (z : ℝ) * (p : ℝ) + e = (⌊x⌋ : ℝ) := by exact_mod_cast he
  exact ⟨z, e, rfl, Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp',
    hz ▸ Int.floor_le x, (hz ▸ Int.lt_floor_add_one x)⟩

private theorem color_of_interval {p s n : ℕ} (hsp : s < p)
    (a : EuclideanSpace ℝ (Fin n)) (z : ℤ) {red : Bool}
    (hl : (z : ℝ) * (p : ℝ) + (if red then 0 else (s : ℝ)) ≤ ‖a‖^2)
    (hu : ‖a‖^2 < (z : ℝ) * (p : ℝ) + (if red then (s : ℝ) else (p : ℝ))) :
    ramseySphericalColor p s a = red := by
  let x := ‖a‖^2
  let j := ⌊x - (z : ℝ) * (p : ℝ)⌋
  have hjl := Int.floor_le (x - (z : ℝ) * (p : ℝ))
  have hju := Int.lt_floor_add_one (x - (z : ℝ) * (p : ℝ))
  have hfloor : ⌊x⌋ = j + z * (p : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith only [hjl, hju]
  have hbounds : 0 ≤ j ∧ j < (p : ℤ) := by
    have hl' : (z : ℝ) * (p : ℝ) ≤ x := by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      cases red <;> simp at hl <;> linarith only [hl, hs0]
    have hu' : x < (z : ℝ) * (p : ℝ) + (p : ℝ) := by
      have hsp' : (s : ℝ) < p := by exact_mod_cast hsp
      cases red <;> simp at hu <;> linarith only [hu, hsp']
    have hj0 : (0 : ℤ) ≤ j := Int.le_floor.mpr (by push_cast; linarith only [hl'])
    have hjp : j < (p : ℤ) := by
      apply Int.floor_lt.mpr
      push_cast
      linarith only [hu']
    exact ⟨hj0, hjp⟩
  have hmod : ⌊x⌋ % (p : ℤ) = j := by
    rw [hfloor, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hbounds.1 hbounds.2]
  unfold ramseySphericalColor
  change decide (⌊x⌋ % (p : ℤ) < (s : ℤ)) = red
  rw [hmod]
  cases red
  · simp at hl
    have h : (s : ℤ) ≤ j := Int.le_floor.mpr (by push_cast; linarith only [hl])
    simp [not_lt_of_ge h]
  · simp at hu
    have h : j < (s : ℤ) := Int.floor_lt.mpr (by push_cast; linarith only [hu])
    simp [h]

private theorem gap_eq (p : ℝ) (m : ℕ) (u b : ℝ) :
    ramseyCircleGap p m u b = family p m (fun k => -u*(k : ℝ)^2-b*k) := by
  classical
  have hcast : ((Finset.range m >>= fun k => pure (k : ℝ)) : Finset ℝ) =
      (Finset.range m).image (fun k : ℕ => (k : ℝ)) := by
    rw [bind_pure_comp, Finset.fmap_def]
  simp only [ramseyCircleGap, family, hcast, Finset.image_image, Function.comp_def,
    List.consecutivePairs]

private theorem gap_le_max {p : ℝ} (hp : 0 < p) (m : ℕ) (u b : ℝ) :
    ramseyCircleGap p m u b ≤ ramseyMaxGap p m u := by
  apply le_csSup _ (Set.mem_range_self b)
  refine ⟨p, ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [gap_eq]
  exact family_bounded hp m _

theorem gap_avoids {p s n m : ℕ} (hp : 0 < p) (hs : s < p) (hm : 0 < m)
    (u : ℝ) (red : Bool)
    (hgap : ramseyMaxGap p m u ≤ if red then (s : ℝ) else (p : ℝ) - s) :
    ramseyAvoidsColor (ramseySphericalColor (n := n) p s) m u (!red) := by
  intro a d hd
  let b := 2 * inner ℝ a d
  let g := ‖a‖^2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h : family (p : ℝ) m (fun k => -u*(k : ℝ)^2-b*k) ≤
      if red then (s : ℝ) else (p : ℝ) - s := by
    rw [← gap_eq]
    exact (gap_le_max hp' m u b).trans hgap
  let x := g - (if red then (s : ℝ) else (p : ℝ))
  obtain ⟨k, hk, z, hl, hu⟩ := family_le hp' hm _ _ h x
  refine ⟨⟨k, hk⟩, ?_⟩
  have hn := squared_norm a d k
  rw [hd] at hn
  have he : ramseySphericalColor p s (a + k • d) = red := by
    apply color_of_interval hs _ z
    · cases red <;> simp_all [x, b, g] <;> linarith only [hu, hn]
    · cases red <;> simp_all [x, b, g] <;> linarith only [hl, hn]
  change ramseySphericalColor p s (a + k • d) ≠ !red
  rw [he]
  cases red <;> decide

theorem triple_avoids {p s n : ℕ} (hp : 0 < p) {R : ℝ}
    (hR : ramseyCongruentToInterval ((p : ℝ)/2) R (Set.Icc (s : ℝ) ((p : ℝ)/2-s))) :
    ramseyAvoidsColor (ramseySphericalColor (n := n) p s) 3 R true := by
  intro a d hd
  by_contra! hall
  obtain ⟨t, ht, w, hRw⟩ := hR
  obtain ⟨htl, htu⟩ := ht
  let X := ‖a‖^2
  let Y := ‖a + d‖^2
  let Z := ‖a + 2 • d‖^2
  have hX : ⌊X⌋ % (p : ℤ) < (s : ℤ) := by
    simpa [ramseySphericalColor, X] using hall (0 : Fin 3)
  have hY : ⌊Y⌋ % (p : ℤ) < (s : ℤ) := by
    simpa [ramseySphericalColor, Y] using hall (1 : Fin 3)
  have hZ : ⌊Z⌋ % (p : ℤ) < (s : ℤ) := by
    simpa [ramseySphericalColor, Z] using hall (2 : Fin 3)
  have h₁ := squared_norm a d 1
  have h₂ := squared_norm a d 2
  norm_num [one_nsmul] at h₁ h₂
  have hdiff : X - 2*Y + Z = 2*R := by
    dsimp [X, Y, Z]
    linarith only [h₁, h₂, hd]
  obtain ⟨qX, eX, heX, h0X, _, hlX, huX⟩ := floor_lift hp X
  obtain ⟨qY, eY, heY, h0Y, _, hlY, huY⟩ := floor_lift hp Y
  obtain ⟨qZ, eZ, heZ, h0Z, _, hlZ, huZ⟩ := floor_lift hp Z
  have hXs : (eX : ℝ) ≤ (s : ℝ) - 1 := by exact_mod_cast (show eX ≤ (s : ℤ)-1 by omega)
  have hYs : (eY : ℝ) ≤ (s : ℝ) - 1 := by exact_mod_cast (show eY ≤ (s : ℤ)-1 by omega)
  have hZs : (eZ : ℝ) ≤ (s : ℝ) - 1 := by exact_mod_cast (show eZ ≤ (s : ℤ)-1 by omega)
  have hX0 : (0 : ℝ) ≤ eX := by exact_mod_cast h0X
  have hY0 : (0 : ℝ) ≤ eY := by exact_mod_cast h0Y
  have hZ0 : (0 : ℝ) ≤ eZ := by exact_mod_cast h0Z
  let q := qX - 2*qY + qZ - w
  have hq :
      (q : ℝ)*(p : ℝ) + eX - 2*eY + eZ - 2 < 2*t ∧
      2*t < (q : ℝ)*(p : ℝ) + eX - 2*eY + eZ + 2 := by
    dsimp [q]
    push_cast
    constructor <;> linarith only [hlX, huX, hlY, huY, hlZ, huZ, hdiff, hRw]
  have hp' : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  by_cases h : q ≤ 0
  · have hq0 : (q : ℝ) ≤ 0 := by exact_mod_cast h
    have hmul := mul_nonpos_of_nonpos_of_nonneg hq0 hp'
    linarith only [hq.2, htl, hmul, hXs, hY0, hZs]
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hmul := mul_le_mul_of_nonneg_right hq1 hp'
    linarith only [hq.1, htu, hmul, hX0, hYs, hZ0]

end RamseyColor
