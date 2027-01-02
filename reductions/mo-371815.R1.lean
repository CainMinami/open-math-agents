import OMAStatements.S_mo_371815

-- Reduction mo-371815.R1 of Homotopical characterization of manifolds
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_371815_R1

open Set Metric Filter Topology OMA.S_mo_371815
open scoped Classical

-- For each open W, D W is intended to record the odd local degrees off the
-- image of the frontier. A map with totally disconnected fibers should
-- detect odd degree on a smaller patch in every nonempty open set.
def H1 : Prop :=
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X],
      coveringDimensionLE X 4 →
      (∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ U : Set X,
        IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace ↥U ∧
        Nonempty (ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →
    ∀ f : C(X, EuclideanSpace ℝ (Fin 4)), ∃ D : Set X → Set (EuclideanSpace ℝ (Fin 4)),
      (∀ W, IsOpen W → IsOpen (D W) ∧ D W ⊆ f '' W \ f '' frontier W) ∧
      (∀ W A B, IsOpen W → IsOpen A → IsOpen B → A ⊆ W → B ⊆ W → Disjoint A B →
        ∀ y, y ∉ f '' frontier W → (∀ p ∈ W, f p = y → p ∈ A ∪ B) →
          (y ∈ D W ↔ ¬ (y ∈ D A ↔ y ∈ D B))) ∧
      (∀ A, IsOpen A → A.Nonempty → (∀ y, IsTotallyDisconnected (A ∩ f ⁻¹' {y})) →
        ∃ B, IsOpen B ∧ B ⊆ A ∧ (D B).Nonempty) ∧
      (∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ContractibleSpace ↥U → f x = 0 →
        ∀ e : ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ p : ↥(U \ {x}), ∃ r : ℝ, 0 < r ∧ f p = r • (e.toFun p : EuclideanSpace ℝ (Fin 4))) →
        ∀ V, IsOpen V → x ∈ V → closure V ⊆ U → (0 : EuclideanSpace ℝ (Fin 4)) ∈ D V)

-- Choose a direction on a punctured neighborhood and a scalar height.
-- On an inner neighborhood V the joint levels must be totally disconnected.
-- Only a dense set of heights, then a dense set of directions, is tested
-- for the bound of two points. Openness of the joint map will be proved.
def H2 : Prop :=
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X],
      (coveringDimensionLE X 4 ∧ ¬ coveringDimensionLE X 3) →
      (∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ U : Set X,
        IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace ↥U ∧
        Nonempty (ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →
    ∀ x : X, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace ↥U ∧
      ∃ (e : ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (r : C(X, ℝ)),
        (∀ z ∈ U \ {x}, 0 < r z) ∧ (∀ z ∉ U \ {x}, r z = 0) ∧
        (let L := fun (t : ℝ) (s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
          {p : X | p ∈ V ∧ r p = t ∧ ∃ h : p ∈ U \ {x}, e.toFun ⟨p, h⟩ = s}
        (∀ t s, IsTotallyDisconnected (L t s)) ∧
        Dense {t | Dense {s | ∀ a ∈ L t s, ∀ b ∈ L t s, ∀ c ∈ L t s,
          a = b ∨ a = c ∨ b = c}})

variable {X : Type*} [TopologicalSpace X] {U V : Set X}
  {f : C(X, EuclideanSpace ℝ (Fin 4))} {D : Set X → Set (EuclideanSpace ℝ (Fin 4))}

-- Extending by zero works even when the directions have no boundary limit.
lemma make_radial [T1Space X] {x : X} (hu : IsOpen U)
    (e : ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (r : C(X, ℝ))
    (hr : ∀ z ∈ U \ {x}, 0 < r z) (hz : ∀ z ∉ U \ {x}, r z = 0) :
    ∃ f : C(X, EuclideanSpace ℝ (Fin 4)), f x = 0 ∧
      ∀ p : ↥(U \ {x}), f p = r p • (e.toFun p : EuclideanSpace ℝ (Fin 4)) := by
  let g := fun p : X =>
    if h : p ∈ U \ {x} then r p • (e.toFun ⟨p, h⟩ : EuclideanSpace ℝ (Fin 4)) else (0 : EuclideanSpace ℝ (Fin 4))
  have hnorm (p : X) : ‖g p‖ = r p := by
    by_cases h : p ∈ U \ {x}
    · simp only [g, dif_pos h, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs,
        abs_of_pos (hr p h), mul_one]
    · simp [g, hz p h]
  have hon : ContinuousOn g (U \ {x}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have gc : Continuous (fun p : ↥(U \ {x}) => r p • (e.toFun p : EuclideanSpace ℝ (Fin 4))) :=
      (r.continuous.comp continuous_subtype_val).smul
        (continuous_subtype_val.comp e.toFun.continuous)
    apply gc.congr
    intro p
    change _ = g p
    rw [show g p = r p • (e.toFun p : EuclideanSpace ℝ (Fin 4)) from dif_pos p.property]
  have cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ U \ {x}
    · exact hon.continuousAt ((hu.sdiff isClosed_singleton).mem_nhds hp)
    · change Tendsto g (𝓝 p) (𝓝 (g p))
      rw [show g p = 0 from dif_neg hp, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [hnorm, hz p hp] using (show Tendsto r (𝓝 p) (𝓝 (r p)) from
        r.continuous.continuousAt)
  exact ⟨⟨g, cont⟩, dif_neg (by simp), fun p => dif_pos p.property⟩

lemma polar_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s t : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : a • (s : EuclideanSpace ℝ (Fin 4)) = b • (t : EuclideanSpace ℝ (Fin 4))) : a = b ∧ s = t := by
  have eq := congrArg norm h
  simp only [norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs, abs_of_pos ha,
    abs_of_pos hb, mul_one] at eq
  subst b
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => a⁻¹ • v) h
  exact ⟨rfl, Subtype.ext (by simpa only [inv_smul_smul₀ ha.ne'] using h')⟩

lemma dense_radial (P : EuclideanSpace ℝ (Fin 4) → Prop) (hz : P 0)
    (h : Dense {t : ℝ | Dense {s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) |
      0 < t → P (t • (s : EuclideanSpace ℝ (Fin 4)))}}) :
    Dense {y | P y} := by
  rw [dense_iff_inter_open]
  intro B hB hne
  obtain ⟨v, hv⟩ := hne
  by_cases h0 : v = 0
  · exact ⟨v, hv, h0.symm ▸ hz⟩
  let s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)⟩
  have hs : ‖v‖ • (s : EuclideanSpace ℝ (Fin 4)) = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr h0) v
  obtain ⟨t, ⟨ht, htB⟩, ht'⟩ := h.inter_open_nonempty
    (Ioi 0 ∩ (fun r : ℝ => r • (s : EuclideanSpace ℝ (Fin 4))) ⁻¹' B)
    (isOpen_Ioi.inter (hB.preimage (by fun_prop)))
    ⟨‖v‖, norm_pos_iff.mpr h0, show ‖v‖ • (s : EuclideanSpace ℝ (Fin 4)) ∈ B from hs.symm ▸ hv⟩
  change Dense {u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | 0 < t → P (t • (u : EuclideanSpace ℝ (Fin 4)))} at ht'
  obtain ⟨u, hu, htp⟩ := ht'.inter_open_nonempty
    ((fun u : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => t • (u : EuclideanSpace ℝ (Fin 4))) ⁻¹' B)
    (hB.preimage (by fun_prop)) ⟨s, htB⟩
  exact ⟨_, hu, htp ht⟩

-- For positive height, polar coordinates recover both joint level labels.
-- The fiber at zero in V contains at most the center.
lemma radial_fibers {x : X} (hvu : V ⊆ U)
    (e : ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (r : C(X, ℝ))
    (hr : ∀ z ∈ U \ {x}, 0 < r z)
    (hfx : f x = 0) (hf : ∀ p : ↥(U \ {x}), f p = r p • (e.toFun p : EuclideanSpace ℝ (Fin 4)))
    (hle : let L := fun (t : ℝ) (s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
      {p : X | p ∈ V ∧ r p = t ∧ ∃ h : p ∈ U \ {x}, e.toFun ⟨p, h⟩ = s}
    (∀ t s, IsTotallyDisconnected (L t s)) ∧
    Dense {t | Dense {s | ∀ a ∈ L t s, ∀ b ∈ L t s, ∀ c ∈ L t s,
      a = b ∨ a = c ∨ b = c}}) :
    (∀ y, IsTotallyDisconnected (V ∩ f ⁻¹' {y})) ∧
    Dense {y : EuclideanSpace ℝ (Fin 4) | ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
      f a = y → f b = y → f c = y → a = b ∨ a = c ∨ b = c} := by
  let L := fun (t : ℝ) (s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
    {p : X | p ∈ V ∧ r p = t ∧ ∃ h : p ∈ U \ {x}, e.toFun ⟨p, h⟩ = s}
  have h0 (p : X) (hp : p ∈ V) (h : f p = 0) : p = x := by
    by_contra ne
    have hu : p ∈ U \ {x} := ⟨hvu hp, ne⟩
    have hz := congrArg norm ((hf ⟨p, hu⟩).symm.trans h)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hr p hu),
      norm_eq_of_mem_sphere, mul_one, norm_zero] at hz
    exact (hr p hu).ne' hz
  have lift (t : ℝ) (s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ht : 0 < t) (p : X) (hp : p ∈ V)
      (h : f p = t • (s : EuclideanSpace ℝ (Fin 4))) : p ∈ L t s := by
    have ne : p ≠ x := by
      rintro rfl
      have hz := congrArg norm (h.symm.trans hfx)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        norm_eq_of_mem_sphere, mul_one, norm_zero] at hz
      exact ht.ne' hz
    have hu : p ∈ U \ {x} := ⟨hvu hp, ne⟩
    obtain ⟨eq, es⟩ := polar_unique (hr p hu) ht ((hf ⟨p, hu⟩).symm.trans h)
    exact ⟨hp, eq, hu, es⟩
  constructor
  · intro y
    by_cases hy : y = 0
    · subst y
      intro T hT _ a ha b hb
      exact (h0 a (hT ha).1 (hT ha).2).trans (h0 b (hT hb).1 (hT hb).2).symm
    let s : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)⟩
    have eq : ‖y‖ • (s : EuclideanSpace ℝ (Fin 4)) = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
    intro T hT
    exact hle.1 ‖y‖ s T (fun p hp => lift ‖y‖ s (norm_pos_iff.mpr hy) p
      (hT hp).1 (Eq.trans (show f p = y from (hT hp).2) eq.symm))
  · apply dense_radial
    · exact fun a ha b hb _ _ ea eb _ => Or.inl ((h0 a ha ea).trans (h0 b hb eb).symm)
    · apply hle.2.mono
      intro t ht
      change Dense {s | ∀ a ∈ L t s, ∀ b ∈ L t s, ∀ c ∈ L t s,
        a = b ∨ a = c ∨ b = c} at ht
      refine ht.mono ?_
      intro s hts hpos a ha b hb c hc ea eb ec
      exact hts a (lift t s hpos a ha ea) b (lift t s hpos b hb eb) c (lift t s hpos c hc ec)

-- If two disjoint patches are odd at the same value, their union is even.
-- The rest of an odd region must therefore contribute a third odd patch.
-- Openness would give a whole open set of triple values.
lemma no_two_odd (hd : ∀ W, IsOpen W → IsOpen (D W) ∧ D W ⊆ f '' W \ f '' frontier W)
    (ha : ∀ W A B, IsOpen W → IsOpen A → IsOpen B → A ⊆ W → B ⊆ W → Disjoint A B →
      ∀ y, y ∉ f '' frontier W → (∀ p ∈ W, f p = y → p ∈ A ∪ B) →
        (y ∈ D W ↔ ¬ (y ∈ D A ↔ y ∈ D B)))
    (ht : Dense {y : EuclideanSpace ℝ (Fin 4) | ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      f a = y → f b = y → f c = y → a = b ∨ a = c ∨ b = c})
    (hv : IsOpen V) (hvu : V ⊆ U) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hab : Disjoint A B)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ D V) (ya : y ∈ D A) (yb : y ∈ D B) : False := by
  let R := V \ closure (A ∪ B)
  have hr : IsOpen R := hv.sdiff isClosed_closure
  have hAB := hA.union hB
  have hmiss : y ∉ f '' frontier (A ∪ B) := by
    rintro ⟨p, hp, rfl⟩
    rcases frontier_union_subset A B hp with h | h
    · exact ((hd A hA).2 ya).2 ⟨p, h.1, rfl⟩
    · exact ((hd B hB).2 yb).2 ⟨p, h.2, rfl⟩
  have even : y ∉ D (A ∪ B) := fun h =>
    (ha _ A B hAB hA hB subset_union_left subset_union_right hab y hmiss
      (fun _ h _ => h)).mp h (iff_of_true ya yb)
  have cov : ∀ p ∈ V, f p = y → p ∈ (A ∪ B) ∪ R := by
    intro p hp hpy
    by_cases h : p ∈ A ∪ B
    · exact Or.inl h
    · exact Or.inr ⟨hp, fun hc => hmiss
        ⟨p, ⟨hc, fun hi => h (interior_subset hi)⟩, hpy⟩⟩
  have sep : Disjoint (A ∪ B) R := Set.disjoint_left.mpr
    (fun _ hp hr' => hr'.2 (subset_closure hp))
  have yr : y ∈ D R := by
    by_contra hn
    exact (ha _ _ _ hv hAB hr (union_subset hAV hBV) sdiff_subset sep y
      ((hd V hv).2 hy).2 cov).mp hy (iff_of_false even hn)
  obtain ⟨t, ⟨⟨ta, tb⟩, tr⟩, hthin⟩ := ht.inter_open_nonempty _
    (((hd A hA).1.inter (hd B hB).1).inter (hd R hr).1) ⟨y, ⟨ya, yb⟩, yr⟩
  obtain ⟨a, aA, ea⟩ := ((hd A hA).2 ta).1
  obtain ⟨b, bB, eb⟩ := ((hd B hB).2 tb).1
  obtain ⟨c, cR, ec⟩ := ((hd R hr).2 tr).1
  rcases hthin a (hvu (hAV aA)) b (hvu (hBV bB)) c (hvu cR.1) ea eb ec with h | h|h
  · exact disjoint_left.mp hab aA (h.symm ▸ bB)
  · exact disjoint_left.mp sep (Or.inl aA) (h.symm ▸ cR)
  · exact disjoint_left.mp sep (Or.inr bB) (h.symm ▸ cR)

lemma two_pieces [CompactSpace X] [T2Space X] {F : Set X} (hc : IsClosed F)
    (hl : IsTotallyDisconnected F) {p q : X} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ p ∈ A ∧ q ∈ B ∧ F ⊆ A ∪ B := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hc.isCompact
  let : TotallyDisconnectedSpace F := totallyDisconnectedSpace_subtype_iff.mpr hl
  have hne' : (⟨p, hp⟩ : F) ≠ ⟨q, hq⟩ := fun h => hne (congrArg Subtype.val h)
  obtain ⟨T, hT, pt, qt⟩ := exists_isClopen_of_totally_separated hne'
  have hsep := normal_separation (hc.isClosedMap_subtype_val _ hT.isClosed)
    (hc.isClosedMap_subtype_val _ hT.isOpen.isClosed_compl)
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  obtain ⟨A, B, hA, hB, hTA, hTB, hAB⟩ := hsep
  refine ⟨A, B, hA, hB, hAB, hTA ⟨_, pt, rfl⟩, hTB ⟨_, qt, rfl⟩, ?_⟩
  intro z hz
  by_cases ht : (⟨z, hz⟩ : F) ∈ T
  · exact Or.inl (hTA ⟨_, ht, rfl⟩)
  · exact Or.inr (hTB ⟨⟨z, hz⟩, ht, rfl⟩)

-- Separate two points of the compact fiber by a clopen partition.
-- One side is odd. On the other side find an odd patch close enough
-- in the target that the first side and the whole region stay odd.
lemma odd_unique [CompactSpace X] [T2Space X]
    (hd : ∀ W, IsOpen W → IsOpen (D W) ∧ D W ⊆ f '' W \ f '' frontier W)
    (ha : ∀ W A B, IsOpen W → IsOpen A → IsOpen B → A ⊆ W → B ⊆ W → Disjoint A B →
      ∀ y, y ∉ f '' frontier W → (∀ p ∈ W, f p = y → p ∈ A ∪ B) →
        (y ∈ D W ↔ ¬ (y ∈ D A ↔ y ∈ D B)))
    (ht : Dense {y : EuclideanSpace ℝ (Fin 4) | ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      f a = y → f b = y → f c = y → a = b ∨ a = c ∨ b = c})
    (ho : ∀ A, IsOpen A → A ⊆ U → A.Nonempty →
      ∃ B, IsOpen B ∧ B ⊆ A ∧ (D B).Nonempty)
    (hl : ∀ y, IsTotallyDisconnected (U ∩ f ⁻¹' {y}))
    (hv : IsOpen V) (hvu : closure V ⊆ U) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ D V) :
    ∀ p ∈ V, ∀ q ∈ V, f p = y → f q = y → p = q := by
  intro p hp q hq ep eq
  by_contra hne
  have hvu' := (subset_closure : V ⊆ closure V).trans hvu
  let F := closure V ∩ f ⁻¹' {y}
  have hc : IsClosed F := isClosed_closure.inter (isClosed_singleton.preimage f.continuous)
  have htF : IsTotallyDisconnected F := by
    intro s hs
    exact hl y s (hs.trans (inter_subset_inter_left _ hvu))
  obtain ⟨L, R, hL, hR, hLR, pL, qR, hcov⟩ := two_pieces hc htF
    (show p ∈ F from ⟨subset_closure hp, ep⟩) (show q ∈ F from ⟨subset_closure hq, eq⟩) hne
  have sep : Disjoint (V ∩ L) (V ∩ R) := hLR.mono inter_subset_right inter_subset_right
  have parity := (ha V (V ∩ L) (V ∩ R) hv (hv.inter hL) (hv.inter hR)
    inter_subset_left inter_subset_left sep y ((hd V hv).2 hy).2 (by
      intro z hz ez
      rcases hcov ⟨subset_closure hz, ez⟩ with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩)).mp hy
  have step (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hav : A ⊆ V) (hbv : B ⊆ V)
      (hab : Disjoint A B) (da : y ∈ D A) (zy : y ∈ f '' B) : False := by
    obtain ⟨z, hz, ez⟩ := zy
    obtain ⟨C, hC, hcb, t, dt⟩ := ho (B ∩ f ⁻¹' (D V ∩ D A))
      (hB.inter (((hd V hv).1.inter (hd A hA).1).preimage f.continuous))
      (inter_subset_left.trans (hbv.trans hvu')) ⟨z, hz, show f z ∈ D V ∩ D A by rw [ez]; exact ⟨hy, da⟩⟩
    obtain ⟨w, hw, rfl⟩ := ((hd C hC).2 dt).1
    have cb : C ⊆ B := hcb.trans inter_subset_left
    exact no_two_odd hd ha ht hv hvu' hA hC hav (cb.trans hbv) (hab.mono_right cb)
      (hcb hw).2.1 (hcb hw).2.2 dt
  by_cases dl : y ∈ D (V ∩ L)
  · exact step _ _ (hv.inter hL) (hv.inter hR) inter_subset_left inter_subset_left sep
      dl ⟨q, ⟨hq, qR⟩, eq⟩
  · have dr : y ∈ D (V ∩ R) := by
      by_contra hn
      exact parity (iff_of_false dl hn)
    exact step _ _ (hv.inter hR) (hv.inter hL) inter_subset_left inter_subset_left sep.symm
      dr ⟨p, ⟨hp, pL⟩, ep⟩

-- On the part lying over odd values, restriction to any open neighborhood
-- of the unique preimage preserves parity. This gives the open mapping step.
lemma odd_chart [CompactSpace X] [T2Space X]
    (hd : ∀ W, IsOpen W → IsOpen (D W) ∧ D W ⊆ f '' W \ f '' frontier W)
    (ha : ∀ W A B, IsOpen W → IsOpen A → IsOpen B → A ⊆ W → B ⊆ W → Disjoint A B →
      ∀ y, y ∉ f '' frontier W → (∀ p ∈ W, f p = y → p ∈ A ∪ B) →
        (y ∈ D W ↔ ¬ (y ∈ D A ↔ y ∈ D B)))
    (ht : Dense {y : EuclideanSpace ℝ (Fin 4) | ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      f a = y → f b = y → f c = y → a = b ∨ a = c ∨ b = c})
    (ho : ∀ A, IsOpen A → A ⊆ U → A.Nonempty →
      ∃ B, IsOpen B ∧ B ⊆ A ∧ (D B).Nonempty)
    (hl : ∀ y, IsTotallyDisconnected (U ∩ f ⁻¹' {y}))
    (hv : IsOpen V) (hvu : closure V ⊆ U) {x : X} (hx : x ∈ V) (hxD : f x ∈ D V) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ e.source := by
  let W := V ∩ f ⁻¹' (D V)
  have hw : IsOpen W := hv.inter ((hd V hv).1.preimage f.continuous)
  have hxw : x ∈ W := ⟨hx, hxD⟩
  have uniq := fun {y} (hy : y ∈ D V) => odd_unique hd ha ht ho hl hv hvu hy
  let g : W → (EuclideanSpace ℝ (Fin 4)) := fun z => f z
  have gc : Continuous g := f.continuous.comp continuous_subtype_val
  have gi : Function.Injective g := by
    intro p q he
    exact Subtype.ext (uniq p.property.2 _ p.property.1 _ q.property.1 rfl he.symm)
  have go : IsOpenMap g := by
    intro T hT
    let A := (Subtype.val : W → X) '' T
    have hA : IsOpen A := hw.isOpenMap_subtype_val _ hT
    have hav : A ⊆ V := by
      rintro _ ⟨p,-, rfl⟩
      exact p.property.1
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨p, hp, rfl⟩
    have hy : g p ∈ D V := p.property.2
    have hfiber : ∀ z ∈ V, f z = g p → z ∈ A ∪ ∅ := by
      intro z hz ez
      exact Or.inl ⟨p, hp, uniq hy _ p.property.1 _ hz rfl ez⟩
    have ne : g p ∉ D ∅ := fun h => by
      obtain ⟨z, hz,-⟩ := ((hd _ isOpen_empty).2 h).1
      exact hz
    have yA : g p ∈ D A := by
      by_contra n
      exact (ha V A ∅ hv hA isOpen_empty hav (empty_subset _) (by simp) _
        ((hd V hv).2 hy).2 hfiber).mp hy (iff_of_false n ne)
    refine ⟨D A, ?_,(hd A hA).1, yA⟩
    intro t ht'
    obtain ⟨_, ⟨q, hq, rfl⟩, eq⟩ := ((hd A hA).2 ht').1
    exact ⟨q, hq, eq⟩
  let : Nonempty W := ⟨⟨x, hxw⟩⟩
  let i := hw.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let j := (IsOpenEmbedding.of_continuous_injective_isOpenMap gc gi go).toOpenPartialHomeomorph _
  refine ⟨i.symm.trans j, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · change x ∈ i.target
    simp only [i, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨_, hxw⟩, rfl⟩
  · simp [j]

-- Distances from a dense sequence realize a small copy of a compact
-- metrizable space. This lets both auxiliary results live in Type.
lemma small_copy (Z : Type*) [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [Nonempty Z] :
    ∃ T : Set (ℕ → ℝ), Nonempty (Z ≃ₜ T) := by
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let F := fun z : Z => fun n : ℕ => dist z (TopologicalSpace.denseSeq Z n)
  have hf : Continuous F := continuous_pi fun _ => continuous_id.dist continuous_const
  have hi : Function.Injective F := by
    intro a b h
    have he : (fun z => dist a z) = (fun z => dist b z) :=
      (TopologicalSpace.denseRange_denseSeq Z).equalizer (continuous_const.dist continuous_id)
        (continuous_const.dist continuous_id) h
    exact dist_eq_zero.mp ((congrFun he b).trans (dist_self b))
  exact ⟨range F, ⟨(hf.isClosedEmbedding hi).isEmbedding.toHomeomorph⟩⟩

lemma move_cover {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {n : ℕ}
    (h : coveringDimensionLE X n) : coveringDimensionLE Y n := by
  intro C hC hcov
  obtain ⟨R, ho, hr, hs, hc⟩ := h (C.image (fun A => e ⁻¹' A))
    (by
      intro W hW
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hW
      exact (hC A hA).preimage e.continuous)
    (by
      intro x
      obtain ⟨A, hA, hx⟩ := hcov (e x)
      exact ⟨_, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hx⟩)
  refine ⟨R.image (fun B => e.symm ⁻¹' B), ?_, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
    exact (ho B hB).preimage e.symm.continuous
  · intro y
    obtain ⟨B, hB, hy⟩ := hr (e.symm y)
    exact ⟨_, Finset.mem_image.mpr ⟨B, hB, rfl⟩, hy⟩
  · intro W hW
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨P, hP, hbp⟩ := hs B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨A, hA, ?_⟩
    intro y hy
    have : e (e.symm y) ∈ A := hbp hy
    simpa using this
  · intro y
    rw [Finset.filter_image]
    exact Finset.card_image_le.trans (hc (e.symm y))

lemma move_basis {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : ∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ U : Set X,
        IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace ↥U ∧
        Nonempty (ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ∀ (y : Y) (V : Set Y), V ∈ 𝓝 y → ∃ U : Set Y,
        IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧ ContractibleSpace ↥U ∧
        Nonempty (ContinuousMap.HomotopyEquiv ↥(U \ {y}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro y V hv
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨U, hu, hx, hs, hc, ⟨a⟩⟩ := h x (e ⁻¹' V) (e.continuous.continuousAt.preimage_mem_nhds hv)
  refine ⟨e '' U, e.isOpenMap U hu, mem_image_of_mem e hx, image_subset_iff.mpr hs,
    (e.image U).contractibleSpace_iff.mp hc, ?_⟩
  have he : e '' (U \ {x}) = e '' U \ {e x} := by
    rw [image_sdiff e.injective, image_singleton]
  exact ⟨((e.image (U \ {x})).trans (Homeomorph.setCongr he)).symm.toHomotopyEquiv.trans a⟩

lemma pull_charts {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (a : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) := by
  let c := fun x : X => e.toOpenPartialHomeomorph.trans (a.chartAt (e x))
  refine ⟨⟨range c, c, ?_, fun x => ⟨x, rfl⟩⟩⟩
  intro x
  exact ⟨mem_univ x, a.mem_chart_source (e x)⟩
lemma charts_small (deg : H1) (levels : H2) :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X],
      (coveringDimensionLE X 4 ∧ ¬ coveringDimensionLE X 3) →
      (∀ (x : X) (V : Set X), V ∈ 𝓝 x → ∃ U : Set X,
        IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace ↥U ∧
        Nonempty (ContinuousMap.HomotopyEquiv ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) := by
  intro X _ _ _ dim basis
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have charts (x : X) : ∃ c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ c.source := by
    obtain ⟨U, V, hu, hv, hx, hvu, hc, e, r, hr, hz, hlev⟩ := levels X dim basis x
    obtain ⟨f, hfx, hf⟩ := make_radial hu e r hr hz
    obtain ⟨hl, ht⟩ := radial_fibers hvu e r hr hfx hf hlev
    obtain ⟨hdg, hd, ha, hloc, hdeg⟩ := deg X dim.1 basis f
    obtain ⟨W, hw, hxw, hwv,-⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton hv (singleton_subset_iff.mpr hx)
    have hx' := singleton_subset_iff.mp hxw
    have hi : (0 : EuclideanSpace ℝ (Fin 4)) ∈ hdg W :=
      hdeg x U hu (hvu hx) hc hfx e (fun p => ⟨r p, hr _ p.property, hf p⟩)
        W hw hx' (hwv.trans hvu)
    refine odd_chart hd ha ht ?_ hl hw hwv hx' (hfx.symm ▸ hi)
    intro A hA hav hn
    apply hloc A hA hn
    intro y T hT
    exact hl y T (hT.trans (inter_subset_inter hav Subset.rfl))
  choose c h using charts
  exact ⟨⟨range c, c, h, fun x => ⟨x, rfl⟩⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_371815.main := by
  intro deg levels X _ _ _ dim basis
  apply Exists.intro 4
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨⟨∅, isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  | inr h =>
    obtain ⟨T, ⟨e⟩⟩ := small_copy X
    let : CompactSpace T := e.compactSpace
    have hd : coveringDimensionLE T 4 ∧ ¬ coveringDimensionLE T 3 :=
      ⟨move_cover e dim.1, fun h3 => dim.2 (move_cover e.symm h3)⟩
    obtain ⟨a⟩ := charts_small deg levels T hd (move_basis e basis)
    exact pull_charts e a

end OMA.R_mo_371815_R1
