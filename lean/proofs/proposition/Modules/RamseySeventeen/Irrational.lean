import RamseySeventeen.Definitions

def ramseyIrrationalSpacings : Prop :=
  ∀ T A B u₀ q : ℝ, 0 < A → A < B → B < T → 0 < u₀ → 0 < q → Irrational q →
    ∀ bound : ℝ, ∃ R U : ℝ, 0 < R ∧ 0 < U ∧ bound < R ∧ bound < U ∧
      ramseyCongruentToInterval T R (Set.Ioo A B) ∧
      ramseyCongruentToInterval T U {u₀} ∧ U = q*R

theorem Ramsey.irrational_spacings : ramseyIrrationalSpacings := by
  intro T A B u₀ q hA hAB hB hu hq hqi bound
  have hT : 0 < T := lt_trans hA (hAB.trans hB)
  let _ : Fact (0 < T) := ⟨hT⟩
  let π : ℝ → AddCircle T := fun x => ↑x
  let a := T / q
  have hai : Irrational (a / T) := by
    have he : a / T = q⁻¹ := by dsimp [a]; field_simp
    rw [he]
    exact hqi.inv
  have hdZ : DenseRange (fun n : ℤ => n • π a) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hai
  have hdN : DenseRange (fun n : ℕ => n • π a) := denseRange_zsmul_iff_nsmul.mp hdZ
  obtain ⟨K, hK⟩ := exists_nat_gt (max bound (q * bound) / T)
  let start := (u₀ + K * T) / q
  let I := π '' Set.Ioo A B
  have hπ : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hI : IsOpen I := hπ _ isOpen_Ioo
  let translate : AddCircle T → AddCircle T := fun x => π start + x
  have htrans : Continuous translate := by
    exact continuous_const.add (continuous_id : Continuous (fun x : AddCircle T => x))
  have hOpen : IsOpen (translate ⁻¹' I) := hI.preimage htrans
  have hNonempty : (translate ⁻¹' I).Nonempty := by
    let mid := (A + B) / 2
    have hmid : mid ∈ Set.Ioo A B := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    refine ⟨π mid - π start, ?_⟩
    change π start + (π mid - π start) ∈ I
    rw [add_comm, sub_add_cancel]
    exact ⟨mid, hmid, rfl⟩
  obtain ⟨v, hv⟩ := Dense.inter_open_nonempty hdN _ hOpen hNonempty
  obtain ⟨k, rfl⟩ := hv.2
  obtain ⟨r, hr, hrv⟩ := hv.1
  let U : ℝ := u₀ + ((K + k : ℕ) : ℝ) * T
  let R := U / q
  have hR : R = start + k • a := by
    simp only [R, U, start, a, Nat.cast_add, nsmul_eq_mul]
    ring
  have hcong : π R = π r := by
    rw [hR]
    change ((start + k • a : ℝ) : AddCircle T) = _
    rw [AddCircle.coe_add, AddCircle.coe_nsmul]
    exact hrv.symm
  have hzero : ((R - r : ℝ) : AddCircle T) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr hcong
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := T)).mp hzero
  have hz' : R = r + (z : ℝ) * T := by
    rw [zsmul_eq_mul] at hz
    linarith only [hz]
  have hK' : max bound (q * bound) < (K : ℝ) * T := (div_lt_iff₀ hT).mp hK
  have hKU : (K : ℝ) * T < U := by
    simp only [U, Nat.cast_add, add_mul]
    have hk : (0 : ℝ) ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT.le
    linarith only [hu, hk]
  have hU : 0 < U := by
    have hnonneg : (0 : ℝ) ≤ ((K + k : ℕ) : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT.le
    dsimp [U]
    linarith only [hu, hnonneg]
  have hUbound : bound < U := ((le_max_left _ _).trans_lt hK').trans hKU
  have hRbound : bound < R := by
    apply (lt_div_iff₀ hq).mpr
    rw [mul_comm bound q]
    exact ((le_max_right _ _).trans_lt hK').trans hKU
  refine ⟨R, U, div_pos hU hq, hU, hRbound, hUbound, ⟨r, hr, z, hz'⟩, ?_, ?_⟩
  · exact ⟨u₀, rfl, ((K + k : ℕ) : ℤ), by simp [U]⟩
  · dsimp [R]
    field_simp
