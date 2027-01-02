import OMAStatements.S_mo_445443_c2

open Set Topology
namespace OMA.S_mo_445443_c2

private def cell (p r t : ℝ) (i : ℤ) : Set ℝ :=
  Ioo (p + (i + t) * r) (p + (i + t + 1) * r)

private lemma cell_unique {p r t x : ℝ} (hr : 0 < r) {i j : ℤ}
    (hi : x ∈ cell p r t i) (hj : x ∈ cell p r t j) : i = j := by
  have aux : ∀ {a b : ℤ}, x ∈ cell p r t a → x ∈ cell p r t b → ¬ a < b := by
    intro a b ha hb h
    have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_of_lt h
    have hle : (a + t + 1) * r ≤ (b + t) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    exact (not_lt_of_ge (add_le_add_right hle p)) (hb.1.trans ha.2)
  exact le_antisymm (le_of_not_gt (aux hj hi)) (le_of_not_gt (aux hi hj))

private lemma cell_or_edge (p r t x : ℝ) (hr : 0 < r) :
    (∃ i, x ∈ cell p r t i) ∨ ∃ i : ℤ, x = p + (i + t) * r := by
  let i := ⌊(x - p) / r - t⌋
  have h₁ : (i : ℝ) ≤ (x - p) / r - t := Int.floor_le _
  have h₂ : (x - p) / r - t < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hl : (i + t) * r ≤ x - p := (le_div_iff₀ hr).mp (by linarith)
  have hu : x - p < (i + t + 1) * r := (div_lt_iff₀ hr).mp (by linarith)
  rcases lt_or_eq_of_le hl with h | h
  · exact Or.inl ⟨i, by constructor <;> linarith⟩
  · exact Or.inr ⟨i, by linarith⟩

private lemma edges_disjoint {p r x : ℝ} (hr : 0 < r)
    (h : ∃ i : ℤ, x = p + (i + (0 : ℝ)) * r)
    (k : ∃ j : ℤ, x = p + (j + (1 / 2 : ℝ)) * r) : False := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  have e := mul_right_cancel₀ hr.ne' (add_left_cancel (hi.symm.trans hj))
  have e' : 2 * i = 2 * j + 1 := by
    exact_mod_cast (show (2 : ℝ) * i = 2 * j + 1 by linarith)
  omega

private noncomputable def grid (r : ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  (k.1 / 2 * r, k.2 / 2 * r)

private lemma shift_grid {K : Set (ℝ × ℝ)} (hc : IsClosed K)
    (h : interior K = ∅) (r : ℝ) :
    ∃ p : ℝ × ℝ, ∀ k, p + grid r k ∉ K := by
  let G := fun k => (fun p => p + grid r k) ⁻¹' Kᶜ
  have ho : ∀ k, IsOpen (G k) := fun k =>
    hc.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hd : ∀ k, Dense (G k) := fun k =>
    (interior_eq_empty_iff_dense_compl.mp h).preimage (isOpenMap_add_right _)
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨p, mem_iInter.mp hp⟩

private def tile (p : ℝ × ℝ) (r t : ℝ) (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  cell p.1 r t k.1 ×ˢ cell p.2 r t k.2

private lemma tile_cover {p z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hz : ∀ k, z ≠ p + grid r k) :
    ∃ t : ℝ, (t = 0 ∨ t = 1/2) ∧ ∃ k, z ∈ tile p r t k := by
  by_contra! h
  have miss (t : ℝ) (ht : t = 0 ∨ t = 1/2) :
      (∃ i : ℤ, z.1 = p.1 + (i + t) * r) ∨ (∃ j : ℤ, z.2 = p.2 + (j + t) * r) := by
    rcases cell_or_edge p.1 r t z.1 hr with ⟨i, hi⟩ | h₁
    · rcases cell_or_edge p.2 r t z.2 hr with ⟨j, hj⟩ | h₂
      · exact (h t ht (i, j) ⟨hi, hj⟩).elim
      · exact Or.inr h₂
    · exact Or.inl h₁
  rcases miss 0 (.inl rfl) with hx | hy <;>
    rcases miss (1/2) (.inr rfl) with hx' | hy'
  · exact edges_disjoint hr hx hx'
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy'
    apply hz (2*i, 2*j+1)
    apply Prod.ext
    · simp only [Prod.fst_add, grid, hi]
      push_cast
      ring
    · simp only [Prod.snd_add, grid, hj]
      push_cast
      ring
  · obtain ⟨i, hi⟩ := hx'
    obtain ⟨j, hj⟩ := hy
    apply hz (2*i+1, 2*j)
    apply Prod.ext
    · simp only [Prod.fst_add, grid, hi]
      push_cast
      ring
    · simp only [Prod.snd_add, grid, hj]
      push_cast
      ring
  · exact edges_disjoint hr hy hy'

private lemma cell_dist {p r t x y : ℝ} {i : ℤ}
    (hx : x ∈ cell p r t i) (hy : y ∈ cell p r t i) : dist x y < r := by
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma tile_dist {p x y : ℝ × ℝ} {r t : ℝ} {k : ℤ × ℤ}
    (hx : x ∈ tile p r t k) (hy : y ∈ tile p r t k) : dist x y < r := by
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨cell_dist hx.1 hy.1, cell_dist hx.2 hy.2⟩

private lemma tile_unique {p x : ℝ × ℝ} {r t : ℝ} {k l : ℤ × ℤ} (hr : 0 < r)
    (hx : x ∈ tile p r t k) (hy : x ∈ tile p r t l) : k = l :=
  Prod.ext (cell_unique hr hx.1 hy.1) (cell_unique hr hx.2 hy.2)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {e : X → ℝ × ℝ}

private lemma mesh (he : IsEmbedding e) {U : Set (Set X)}
    (ho : ∀ u ∈ U, IsOpen u) (hc : ∀ x, ∃ u ∈ U, x ∈ u) :
    ∃ r > 0, ∀ x : X, ∃ u ∈ U, ∀ y : X, dist (e y) (e x) < r → y ∈ u := by
  choose W hW hpre using fun u : U => he.isInducing.isOpen_iff.mp (ho u.1 u.2)
  have hw : range e ⊆ ⋃ u, W u := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu, hx⟩ := hc x
    apply mem_iUnion.mpr
    refine ⟨⟨u, hu⟩, ?_⟩
    change x ∈ e ⁻¹' W ⟨u, hu⟩
    rwa [hpre]
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric (isCompact_range he.continuous) hW hw
  refine ⟨r, hr, fun x => ?_⟩
  obtain ⟨u, hu⟩ := h (e x) (mem_range_self x)
  refine ⟨u.1, u.2, fun y hy => ?_⟩
  rw [← hpre u]
  exact hu (Metric.mem_ball.mpr hy)

/- 两组开方格各自两两不交，平移后它们在平面像上合成一个重数至多为 2 的细化。 -/
private lemma image_interior (he : IsEmbedding e) (hd : CoveringDimGE2 X) :
    (interior (range e)).Nonempty := by
  by_contra h
  obtain ⟨U, _, ho, hc, hdim⟩ := hd
  obtain ⟨r, hr, hmesh⟩ := mesh he ho hc
  obtain ⟨p, hp⟩ := shift_grid (isCompact_range he.continuous).isClosed
    (not_nonempty_iff_eq_empty.mp h) r
  let V : Set (Set X) := {v | v.Nonempty ∧ ∃ t : ℝ, (t = 0 ∨ t = 1/2) ∧
    ∃ k, v = e ⁻¹' tile p r t k}
  have vo : ∀ v ∈ V, IsOpen v := by
    rintro _ ⟨_, t, _, k, rfl⟩
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage he.continuous
  have vc : ∀ x, ∃ v ∈ V, x ∈ v := by
    intro x
    have hx : ∀ k, e x ≠ p + grid r k := fun k hk => hp k ⟨x, hk⟩
    obtain ⟨t, ht, k, htk⟩ := tile_cover hr hx
    exact ⟨e ⁻¹' tile p r t k, ⟨⟨x, htk⟩, t, ht, k, rfl⟩, htk⟩
  have vr : ∀ v ∈ V, ∃ u ∈ U, v ⊆ u := by
    rintro _ ⟨⟨x, hx⟩, t, _, k, rfl⟩
    obtain ⟨u, hu, hsub⟩ := hmesh x
    exact ⟨u, hu, fun y hy => hsub y (tile_dist hy hx)⟩
  obtain ⟨x, a, ha, b, hb, c, hc', hxa, hxb, hxc, hab, hac, hbc⟩ := hdim V vo vc vr
  obtain ⟨_, s, hs, i, rfl⟩ := ha
  obtain ⟨_, t, ht, j, rfl⟩ := hb
  obtain ⟨_, u, hu, k, rfl⟩ := hc'
  have diff {v w : ℝ} {m n : ℤ × ℤ}
      (hm : e x ∈ tile p r v m) (hn : e x ∈ tile p r w n)
      (hne : e ⁻¹' tile p r v m ≠ e ⁻¹' tile p r w n) : v ≠ w := by
    rintro rfl
    exact hne (by rw [tile_unique hr hm hn])
  have hst := diff hxa hxb hab
  have hsu := diff hxa hxc hac
  have htu := diff hxb hxc hbc
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases hu with rfl | rfl <;> contradiction

private lemma coord_dist {r : ℝ} (hr : 0 < r) (a : ℝ) (s : Icc (0 : ℝ) 1) :
    dist (a + (r / 2) * s.val) a < r := by
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg
    (mul_nonneg (by positivity) s.property.1)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) s.property.2) (by linarith)

omit [CompactSpace X] in
private lemma square_in_image (he : IsEmbedding e) (hi : (interior (range e)).Nonempty) :
    ∃ f : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → X, IsEmbedding f := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let g : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ × ℝ :=
    fun q => (p.1 + (r / 2) * q.1.val, p.2 + (r / 2) * q.2.val)
  have hg : ∀ q, g q ∈ range e := by
    intro q
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨coord_dist hr _ _, coord_dist hr _ _⟩
  choose f hf using hg
  have hfg : e ∘ f = g := funext hf
  refine ⟨f, he.of_comp_iff.mp ?_⟩
  rw [hfg]
  have hcont : Continuous g := by unfold g; fun_prop
  have hne : r / 2 ≠ 0 := by positivity
  apply IsClosedEmbedding.isEmbedding
  apply hcont.isClosedEmbedding
  intro a b h
  have hh := Prod.mk.inj h
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ hne (add_left_cancel hh.1)))
    (Subtype.ext (mul_left_cancel₀ hne (add_left_cancel hh.2)))

end OMA.S_mo_445443_c2

open OMA.S_mo_445443_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_445443_c2.main := by
  intro X _ _ _ _ _ hplanar hd
  obtain ⟨e, he⟩ := hplanar
  exact square_in_image he (image_interior he hd)
