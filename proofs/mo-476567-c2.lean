import OMAStatements.S_mo_476567_c2

namespace OMA.S_mo_476567_c2

open scoped RealInnerProductSpace

private lemma dist_eq_iff_norm_sq_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : dist a b = dist a c ↔ ‖b - a‖ ^ 2 = ‖c - a‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev a b, norm_sub_rev a c]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : 0 ≤ ‖b - a‖ := norm_nonneg _
    have h2 : 0 ≤ ‖c - a‖ := norm_nonneg _
    nlinarith

private lemma inner_sub_eq_zero_of_dist_eq {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q x y : E}
    (hp : dist p x = dist p y) (hq : dist q x = dist q y) :
    ⟪x - y, p - q⟫ = 0 := by
  have h1 : ‖x - p‖ ^ 2 = ‖y - p‖ ^ 2 := (dist_eq_iff_norm_sq_eq p x y).mp hp
  have h2 : ‖x - q‖ ^ 2 = ‖y - q‖ ^ 2 := (dist_eq_iff_norm_sq_eq q x y).mp hq
  rw [norm_sub_sq_real, norm_sub_sq_real] at h1 h2
  have hsub : ⟪x, p - q⟫ - ⟪y, p - q⟫ = 0 := by
    rw [inner_sub_right, inner_sub_right]
    linarith
  rw [inner_sub_left]
  exact hsub

private lemma part1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (m : ℕ) (p : Fin m → E) :
    Function.Injective (fun x : E => fun i => dist (p i) x) ↔
      affineSpan ℝ (Set.range p) = ⊤ := by
  constructor
  · intro hinj
    have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨x, y, hxy⟩ := exists_pair_ne E
      apply hxy
      apply hinj
      ext i
      exact Fin.elim0 i
    let i0 : Fin m := ⟨0, hm⟩
    have hW : vectorSpan ℝ (Set.range p) = ⊤ := by
      by_contra hne
      have horth : (vectorSpan ℝ (Set.range p))ᗮ ≠ ⊥ := by
        intro hbot
        apply hne
        have htop := congrArg Submodule.orthogonal hbot
        rw [Submodule.orthogonal_orthogonal] at htop
        rw [htop, eq_top_iff]
        intro u _
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [(Submodule.mem_bot ℝ).mp hw, inner_zero_left]
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
      let x := p i0 + v
      let y := p i0 - v
      have hxy : x ≠ y := by
        intro h
        have hv2 : (2 : ℝ) • v = 0 := by
          have : (p i0 + v) - (p i0 - v) = 0 := sub_eq_zero.mpr h
          rw [show (p i0 + v) - (p i0 - v) = (2 : ℝ) • v by module] at this
          exact this
        exact hv0 ((smul_eq_zero.mp hv2).resolve_left (by norm_num))
      apply hxy
      apply hinj
      ext i
      rw [dist_eq_iff_norm_sq_eq]
      have hmem : p i0 - p i ∈ vectorSpan ℝ (Set.range p) :=
        vsub_mem_vectorSpan ℝ (Set.mem_range_self i0) (Set.mem_range_self i)
      have hinner : ⟪p i0 - p i, v⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hv _ hmem
      have hx : x - p i = (p i0 - p i) + v := by dsimp [x]; abel
      have hy : y - p i = (p i0 - p i) - v := by dsimp [y]; abel
      rw [hx, hy, norm_add_sq_real, norm_sub_sq_real (p i0 - p i) v, hinner]
      ring
    rw [eq_top_iff]
    intro x _
    have hx : x -ᵥ p i0 ∈ (affineSpan ℝ (Set.range p)).direction := by
      rw [direction_affineSpan, hW]
      trivial
    have hmem0 : p i0 ∈ affineSpan ℝ (Set.range p) :=
      subset_affineSpan ℝ _ (Set.mem_range_self i0)
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hx hmem0
    simpa [vsub_vadd] using hadd
  · intro hspan x y hxy
    have hW : vectorSpan ℝ (Set.range p) = ⊤ := by
      rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
    have horth : x - y ∈ (vectorSpan ℝ (Set.range p))ᗮ := by
      rw [vectorSpan_def, Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
        dsimp only
        rw [vsub_eq_sub, real_inner_comm]
        exact inner_sub_eq_zero_of_dist_eq (congrFun hxy i) (congrFun hxy j)
      · exact inner_zero_left _
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha
        rw [inner_smul_left, ha, mul_zero]
    rw [hW, Submodule.mem_orthogonal] at horth
    have hself : ⟪x - y, x - y⟫ = 0 := horth (x - y) trivial
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private lemma part2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (m : ℕ) (p : Fin m → E)
    (hinj : Function.Injective (fun x : E => fun i => dist (p i) x)) :
    Module.finrank ℝ E + 1 ≤ m := by
  classical
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := (part1 m p).mp hinj
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have h1 : Set.range p = ∅ := Set.range_eq_empty p
    rw [h1] at hspan
    simp at hspan
  let i0 : Fin m := ⟨0, hm⟩
  have hW : vectorSpan ℝ (Set.range p) = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  let S : Finset E := (Finset.univ.erase i0).image (fun i => p i - p i0)
  have htop : Submodule.span ℝ (S : Set E) = ⊤ := by
    rw [eq_top_iff, ← hW, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub]
    have hmem : ∀ k : Fin m, p k - p i0 ∈ Submodule.span ℝ (S : Set E) := by
      intro k
      by_cases hk : k = i0
      · subst hk; simp
      · apply Submodule.subset_span
        simp only [S, Finset.coe_image, Finset.coe_erase, Finset.coe_univ, Set.mem_image,
          Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact ⟨k, hk, rfl⟩
    have heq : p i - p j = (p i - p i0) - (p j - p i0) := by abel
    rw [heq]
    exact Submodule.sub_mem _ (hmem i) (hmem j)
  have hle : Module.finrank ℝ E ≤ S.card := by
    have h1 := finrank_span_le_card (R := ℝ) (s := (S : Set E))
    rw [htop, finrank_top] at h1
    simpa [Fintype.card_coe] using h1
  have hcard : S.card ≤ m - 1 := by
    calc S.card ≤ (Finset.univ.erase i0).card := Finset.card_image_le
      _ = m - 1 := by simp [Finset.card_erase_of_mem]
  omega

end OMA.S_mo_476567_c2

theorem OMA.solution : type_of% @OMA.S_mo_476567_c2.main :=
  fun _ _ _ _ _ m p => ⟨OMA.S_mo_476567_c2.part1 m p, OMA.S_mo_476567_c2.part2 m p⟩
