import RamseyGap.Stability
import RamseyColor.Criterion
import RamseySeventeen.Rational
import RamseySeventeen.Irrational

namespace RamseySeventeen

private theorem from_coloring {α R U : ℝ} (hR : 0 < R) (hU : U = α^2*R)
    (red : ramseyCongruentToInterval (37/2) R (Set.Icc 9 (19/2)))
    (blue : ramseyMaxGap 37 17 U ≤ 9) :
    euclideanRamseyAvoidance 3 17 α := by
  intro n _
  let scale := Real.sqrt R
  let color := ramseySphericalColor (n := n) 37 9
  have hscale : 0 ≤ scale := Real.sqrt_nonneg _
  have hsq : scale^2 = R := Real.sq_sqrt hR.le
  have rescale (v : EuclideanSpace ℝ (Fin n)) :
      ‖scale • v‖^2 = R * ‖v‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale, mul_pow, hsq]
  have commute (a v : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
      scale • (a + j • v) = scale • a + j • (scale • v) := by
    rw [smul_add, smul_comm scale j v]
  have red' : ramseyCongruentToInterval (((37 : ℕ) : ℝ)/2) R
        (Set.Icc ((9 : ℕ) : ℝ) (((37 : ℕ) : ℝ)/2-((9 : ℕ) : ℝ))) := by
    convert red using 1; norm_num
  refine ⟨fun a => color (scale • a), ?_, ?_⟩
  · intro a v hv
    have hn : ‖scale • v‖^2 = R := by rw [rescale, hv]; ring
    obtain ⟨j, hj⟩ := RamseyColor.triple_avoids (n := n) (by decide) red'
      (scale • a) (scale • v) hn
    refine ⟨j, ?_⟩
    change color (scale • (a + j.val • v)) = false
    rw [commute]
    simpa [color] using hj
  · intro a v hv
    have hn : ‖scale • v‖^2 = U := by rw [rescale, hv, hU, mul_comm]
    have blue' : ramseyMaxGap ((37 : ℕ) : ℝ) 17 U ≤ ((9 : ℕ) : ℝ) := by
      simpa only [Nat.cast_ofNat] using blue
    obtain ⟨j, hj⟩ := RamseyColor.gap_avoids (n := n) (by decide) (by decide)
      (by decide) U true blue' (scale • a) (scale • v) hn
    refine ⟨j, ?_⟩
    change color (scale • (a + j.val • v)) = true
    rw [commute]
    simpa [color] using hj

private theorem blue_from
    (interval : ∀ u ∈ Set.Icc ((7 : ℝ)/16) (179/400), ramseyMaxGap 37 17 u ≤ 9)
    {U : ℝ} (h : ramseyCongruentToInterval (37/2) U (Set.Icc ((7 : ℝ)/16) (179/400))) :
    ramseyMaxGap 37 17 U ≤ 9 := by
  obtain ⟨u, hu, z, rfl⟩ := h
  have periodic : Function.Periodic (ramseyMaxGap 37 17) (37/2) :=
    RamseyGap.half_period (by norm_num) (by decide)
  rw [(periodic.int_mul z) u]
  exact interval u hu

theorem avoidance_of_scope
    (interval : ∀ u ∈ Set.Icc ((7 : ℝ)/16) (179/400), ramseyMaxGap 37 17 u ≤ 9)
    {α : ℝ} (hα : 0 < α) (scope : ramseySeventeenScope (α^2)) :
    euclideanRamseyAvoidance 3 17 α := by
  have hq : 0 < α^2 := pow_pos hα _
  rcases scope with hi | ⟨a,b,ha,hb,hab,he,hw⟩ | ⟨hl,hh⟩
  · obtain ⟨R,U,hR,_,_,_,red,blue,he⟩ := Ramsey.irrational_spacings
      (37/2) 9 (19/2) (11/25) (α^2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hq hi 0
    apply from_coloring hR he
    · obtain ⟨r,hr,z,hrz⟩ := red
      exact ⟨r, ⟨hr.1.le, hr.2.le⟩, z, hrz⟩
    · apply blue_from interval
      obtain ⟨u,hu,z,huz⟩ := blue
      have hu' : u = (11 : ℝ)/25 := hu
      subst u
      exact ⟨_, by norm_num [Set.mem_Icc], z, huz⟩
  · have width : (a : ℝ)*(19/2-9)+(b : ℝ)*(179/400-7/16) ≥ 37/2 := by
      linarith only [hw]
    obtain ⟨k,r,hr,blue⟩ :=
      (Ramsey.rational_spacings (37/2) 9 (19/2) (7/16) (179/400) a b
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hab).2 width
    let R : ℝ := (37/2)*k.val+r
    have hR : 0 < R := by
      have hk : 0 ≤ ((k.val : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp [R]
      linarith only [hr.1, hk]
    apply from_coloring (U := (a : ℝ)/b*R) hR (by rw [he])
    · exact ⟨r, hr, k.val, by dsimp [R]; push_cast; ring⟩
    · exact blue_from interval blue
  · let R := max 9 ((7/16 : ℝ)/(α^2))
    have hR : 0 < R := (by norm_num : (0 : ℝ) < 9).trans_le (le_max_left _ _)
    have hr : R ∈ Set.Icc (9 : ℝ) (19/2) := by
      refine ⟨le_max_left _ _, max_le (by norm_num) ((div_le_iff₀ hq).mpr ?_)⟩
      linarith only [hl]
    apply from_coloring (U := α^2*R) hR rfl
    · exact ⟨R, hr, 0, by simp⟩
    · apply interval
      constructor
      · have h := (div_le_iff₀ hq).mp (le_max_right 9 ((7/16 : ℝ)/(α^2)))
        linarith only [h]
      · change α^2 * max 9 ((7/16 : ℝ)/(α^2)) ≤ 179/400
        rw [mul_max_of_nonneg _ _ hq.le]
        apply max_le
        · linarith only [hh]
        · rw [mul_div_cancel₀ _ hq.ne']
          norm_num

end RamseySeventeen
