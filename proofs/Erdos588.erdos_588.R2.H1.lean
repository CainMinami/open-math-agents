import OMAReductions.R_Erdos588_erdos_588_R2

-- Credit: @Oceanswave
/-! Homogeneous projective `ℝ³` lift, star cap, and pair packing (`Erdos588.erdos_588.R2.H1`). -/

section

open EuclideanGeometry Matrix

private lemma plane_param {w : Fin 3 → ℝ} (hD : w 0 * w 0 + w 1 * w 1 ≠ 0) {a p : ℝ²}
    (ha : w 0 * a 0 + w 1 * a 1 + w 2 = 0) (hp : w 0 * p 0 + w 1 * p 1 + w 2 = 0) :
    ∃ r : ℝ, p = r • !₂[-w 1, w 0] + a := by
  rw [← sq, ← sq] at hD
  refine ⟨(w 0 * (p 1 - a 1) - w 1 * (p 0 - a 0)) / (w 0 ^ 2 + w 1 ^ 2), ?_⟩
  ext i; fin_cases i <;> simp <;> field_simp
  · linear_combination w 0 * (hp - ha)
  · linear_combination w 1 * (hp - ha)

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R2.H1 := by
  classical
  intro k hk S hnc
  simp only [← vec3_dotProduct]
  let lift : ℝ² → (Fin 3 → ℝ) := fun p => ![p 0, p 1, 1]
  have hlinj : lift.Injective := fun p q h => by
    ext i; fin_cases i; exacts [congrFun h 0, congrFun h 1]
  let V := S.image lift
  have hV0 : ∀ v ∈ V, v ≠ 0 := Finset.forall_mem_image.mpr fun p _ h => one_ne_zero (congrFun h 2)
  have hVind : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v := by
    simp only [V, Finset.forall_mem_image]
    intro p _ q _ huv t ht
    have : t = 1 := by simpa [lift] using (congrFun ht 2).symm
    exact huv (by simpa [this] using ht)
  have hVfilter (w : Fin 3 → ℝ) : (V.filter fun v => w ⬝ᵥ v = 0).card =
      (S.filter fun p => w 0 * p 0 + w 1 * p 1 + w 2 = 0).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hlinj]; simp only [vec3_dotProduct]; simp [lift]
  let Lfin := (S.offDiag.image fun ab => line[ℝ, ab.1, ab.2]).filter fun L => (S.filter (· ∈ L)).card = k
  have hex : ∀ L ∈ Lfin, ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔ w 0 * p 0 + w 1 * p 1 + w 2 = 0 := fun L hL => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL).1
    replace hab : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    let w : Fin 3 → ℝ := ![a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0]
    have hD : w 0 * w 0 + w 1 * w 1 ≠ 0 := fun h => by
      obtain ⟨h0, h1⟩ := mul_self_add_mul_self_eq_zero.mp h
      replace h0 : a 1 - b 1 = 0 := h0
      replace h1 : b 0 - a 0 = 0 := h1
      exact hab (by ext i; fin_cases i <;> dsimp <;> linarith)
    refine ⟨w, fun h => hD (by simp [h]), fun p => ?_⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp [w, AffineMap.lineMap_apply_module]; ring
    · intro hp
      obtain ⟨r, rfl⟩ := plane_param hD (a := a) (by simp [w]; ring) hp
      refine ⟨-r, ?_⟩
      ext i; fin_cases i <;> simp [w, AffineMap.lineMap_apply_module'] <;> ring
  choose! wOf hw0 hiff using hex
  let W := Lfin.image wOf
  have hWk : ∀ w ∈ W, w ≠ 0 ∧ (V.filter fun v => w ⬝ᵥ v = 0).card = k :=
    Finset.forall_mem_image.mpr fun L hL => ⟨hw0 L hL, by
      simpa only [hVfilter, ← hiff L hL] using (Finset.mem_filter.mp hL).2⟩
  have hWind : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 := by
    simp only [W, Finset.forall_mem_image]
    intro a ha b hb hne t ht
    have ht0 : t ≠ 0 := fun h => hw0 a ha (by simp [ht, h])
    refine hne (congrArg wOf (SetLike.ext fun p => ?_))
    simp only [hiff a ha, hiff b hb, ht, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_add, mul_eq_zero, ht0, false_or]
  have hmeet : ∀ w1 ∈ W, ∀ w2 ∈ W, ∀ u ∈ V, ∀ v ∈ V, u ≠ v → w1 ⬝ᵥ u = 0 → w1 ⬝ᵥ v = 0 →
      w2 ⬝ᵥ u = 0 → w2 ⬝ᵥ v = 0 → w1 = w2 := by
    intro w1 hw1 w2 hw2 u hu v hv huv h1u h1v h2u h2v
    have hc : v ⨯₃ u ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr
      ((LinearIndependent.pair_iff' (hV0 v hv)).mpr fun a h => hVind u hu v hv huv a h.symm)
    have key : ∀ w : Fin 3 → ℝ, w ⬝ᵥ u = 0 → w ⬝ᵥ v = 0 → ∃ s : ℝ, s • (v ⨯₃ u) = w := fun w h h' => by
      by_contra! hs
      refine crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' hc).mpr hs) ?_
      simp [cross_cross_eq_smul_sub_smul, dotProduct_comm _ w, h, h']
    obtain ⟨s, rfl⟩ := key w1 h1u h1v
    obtain ⟨t, rfl⟩ := key w2 h2u h2v
    by_contra hne
    have ht : t ≠ 0 := fun h => (hWk _ hw2).1 (by simp [h])
    exact hWind _ hw1 _ hw2 hne (s / t) (by rw [smul_smul, div_mul_cancel₀ s ht])
  have hstar : ∀ v ∈ V, (k - 1) * (W.filter fun w => w ⬝ᵥ v = 0).card ≤ V.card - 1 := fun v hv => by
    rw [mul_comm, ← Finset.card_erase_of_mem hv, ← mul_one (V.erase v).card]
    refine Finset.card_mul_le_card_mul (fun w u => w ⬝ᵥ u = 0) (fun w h => ?_)
      fun u hu => Finset.card_le_one.mpr fun a ha b hb => ?_
    · rw [Finset.mem_filter] at h
      rw [Finset.bipartiteAbove, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, h.2⟩), (hWk w h.1).2]
    · simp only [Finset.bipartiteBelow, Finset.mem_filter] at ha hb
      exact hmeet a ha.1.1 b hb.1.1 u (Finset.mem_of_mem_erase hu) v hv (Finset.ne_of_mem_erase hu) ha.2 ha.1.2 hb.2 hb.1.2
  refine ⟨V, W, Finset.card_image_of_injective S hlinj, hV0, hVind, fun w h => ?_, hWk, hWind, hstar, ?_, ?_⟩
  · rw [hVfilter]
    by_contra! hgt
    obtain ⟨Z, hZ, hZk⟩ := Finset.exists_subset_card_eq hgt
    refine hnc Z (fun p hp => (Finset.mem_filter.mp (hZ hp)).1) Z.finite_toSet (by rwa [Set.ncard_coe_finset])
      (Collinear.subset (s₂ := {p : ℝ² | w 0 * p 0 + w 1 * p 1 + w 2 = 0})
        (fun p hp => (Finset.mem_filter.mp (hZ hp)).2) ?_)
    rcases Set.eq_empty_or_nonempty {p : ℝ² | w 0 * p 0 + w 1 * p 1 + w 2 = 0} with h' | ⟨a, ha⟩
    · rw [h']; exact collinear_empty ℝ ℝ²
    refine (collinear_iff_of_mem ha).mpr ⟨_, fun p => plane_param (fun h' => h ?_) ha⟩
    obtain ⟨h0, h1⟩ := mul_self_add_mul_self_eq_zero.mp h'
    ext i; fin_cases i <;> simp_all
  · have h : ∑ w ∈ W, (V.filter fun v => w ⬝ᵥ v = 0).card = ∑ v ∈ V, (W.filter fun w => w ⬝ᵥ v = 0).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    rw [Finset.sum_const_nat fun w hw => (hWk w hw).2] at h
    refine le_of_eq_of_le ?_ (Finset.sum_le_card_nsmul _ _ _ hstar)
    rw [← Finset.mul_sum, ← h]; ring
  · rw [Finset.card_image_of_injOn fun a ha b hb h => SetLike.ext fun p => by rw [hiff a ha, hiff b hb, h], ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ Lfin.finite_toSet
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hL⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩, ?_⟩
    rw [← hL, ← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1; ext; simp [and_comm]

end
