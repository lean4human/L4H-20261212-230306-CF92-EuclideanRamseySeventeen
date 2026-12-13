import RamseyGap.Cover

open scoped NNReal

namespace RamseyGap

def phase (u b : ℝ) (k : ℕ) : ℝ :=
  -u * (k : ℝ)^2 - b * k

theorem gap_eq (p : ℝ) (m : ℕ) (u b : ℝ) :
    ramseyCircleGap p m u b = family p m (phase u b) := by
  classical
  have hcast : ((Finset.range m >>= fun k => pure (k : ℝ)) : Finset ℝ) =
      (Finset.range m).image (fun k : ℕ => (k : ℝ)) := by
    rw [bind_pure_comp, Finset.fmap_def]
  simp only [ramseyCircleGap, family, hcast, Finset.image_image, Function.comp_def,
    phase, List.consecutivePairs]

theorem upper_change {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u b c : ℝ) :
    ramseyCircleGap p m u c ≤ ramseyCircleGap p m u b + (2 * (m : ℝ)) * |b - c| := by
  rw [gap_eq, gap_eq]
  let radius := (m : ℝ) * |b - c|
  have h := perturb hp hm (phase u b) (phase u c) (-radius) (radius + radius) ?_
  · dsimp [radius] at h
    linarith only [h]
  · intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.le
    have hd := mul_le_mul_of_nonneg_right hk' (abs_nonneg (b - c))
    have habs : |phase u c k - phase u b k| ≤ radius := by
      have he : phase u c k - phase u b k = (k : ℝ) * (b - c) := by unfold phase; ring
      rwa [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have habs' := abs_le.mp habs
    exact ⟨habs'.1, by linarith only [habs'.2]⟩

theorem continuous_gap {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    Continuous (ramseyCircleGap p m u) := by
  have hlip : LipschitzWith ((2 * m : ℕ) : ℝ≥0) (ramseyCircleGap p m u) := by
    apply LipschitzWith.of_dist_le_mul
    intro b c
    simp only [Real.dist_eq, Nat.cast_mul, Nat.cast_ofNat, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_ofNat]
    apply abs_le.mpr
    have h₁ := upper_change hp hm u b c
    have h₂ := upper_change hp hm u c b
    rw [abs_sub_comm c b] at h₂
    constructor <;> linarith only [h₁, h₂]
  exact hlip.continuous

theorem periodic_gap {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    Function.Periodic (ramseyCircleGap p m u) p := by
  intro b
  rw [gap_eq, gap_eq]
  apply family_congr hp hm
  intro k _
  refine ⟨-(k : ℤ), ?_⟩
  push_cast
  unfold phase
  ring

theorem exists_max {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ∃ β : ℝ, ramseyMaxGap p m u = ramseyCircleGap p m u β := by
  let g := ramseyCircleGap p m u
  have hc : Continuous g := continuous_gap hp hm u
  have hper : Function.Periodic g p := periodic_gap hp hm u
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hp.le) hc.continuousOn
  have hub (x : ℝ) : g x ≤ g b := by
    have hx := residue_bounds hp x
    have he : g (ramseyResidue p x) = g x := hper.sub_int_mul_eq ⌊x / p⌋
    rw [← he]
    exact hmax ⟨hx.1, hx.2.le⟩
  have hgreat : IsGreatest (Set.range g) (g b) :=
    ⟨Set.mem_range_self b, by rintro _ ⟨x, rfl⟩; exact hub x⟩
  exact ⟨b, hgreat.csSup_eq⟩

end RamseyGap
