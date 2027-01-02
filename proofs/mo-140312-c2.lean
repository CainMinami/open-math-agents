import OMAStatements.S_mo_140312_c2

-- Problem: Linearly Lindelöf spaces with Lindelöf degree of uncountable cofinality
-- Upstream: open-math-agents statements/mo-140312-c2.lean (declaration OMA.S_mo_140312_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.LL

open Set
open Cardinal hiding univ

def LinLin (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (ι : Type) [LinearOrder ι], (∀ s : Set ι, s.Countable → BddAbove s) →
    ∀ V : ι → Set Y, Monotone V → (∀ i, IsOpen (V i)) → ⋃ i, V i = univ → ∃ i, V i = univ

abbrev X (T : Type) : Type := {x : T → Bool // #{t | x t = true} < #T}

lemma weight {T : Type} [Infinite T] {J : Type} (V : J → Set (X T)) (hV : ∀ j, IsOpen (V j))
    (hc : ⋃ j, V j = univ) : ∃ J' : Set J, #J' ≤ #T ∧ ⋃ j ∈ J', V j = univ := by
  classical
  let N : Finset T × Finset T → Set (X T) := fun p => {y | ∀ t ∈ p.1, (y.1 t = true ↔ t ∈ p.2)}
  choose g hg using fun p : {p // ∃ j, N p ⊆ V j} => p.2
  refine ⟨range g, mk_range_le.trans ((mk_subtype_le _).trans (by simp [mk_finset_of_infinite])),
    eq_univ_iff_forall.2 fun x => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.ge (mem_univ x))
  obtain ⟨W, hW, h⟩ := isOpen_induced_iff.1 (hV j)
  obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 hW x.1 (h.ge hj)
  have hp : ∃ j, N (F, F.filter (x.1 ·)) ⊆ V j := ⟨j, fun y hy => h.le (hF fun t (ht : t ∈ F) => by
    have := hy t ht
    simp [ht] at this
    exact this ▸ (hu t ht).2)⟩
  exact mem_iUnion₂.2 ⟨_, mem_range_self ⟨_, hp⟩, hg ⟨_, hp⟩ fun t (ht : t ∈ F) => by simp [ht]⟩

lemma compactK {T : Type} (E : Set T) (hE : #E < #T) :
    IsCompact (Subtype.val ⁻¹' univ.pi fun t => {b | b = true → t ∈ E} : Set (X T)) := by
  rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
  · exact isCompact_univ_pi fun t => (toFinite _).isCompact
  · exact fun x hx => ⟨⟨x, (mk_le_mk_of_subset fun t ht => hx t trivial ht).trans_lt hE⟩, rfl⟩

lemma linlin_X {T : Type} [Infinite T] (c : ℕ → Cardinal.{0}) (hT : #T = ⨆ n, c n)
    (hc : StrictMono c) : LinLin (X T) := by
  intro ι _ hι V hmono hV hcov
  obtain ⟨J, hJ, hJc⟩ := weight V hV hcov
  obtain ⟨e⟩ : #J ≤ sum c := hJ.trans (hT.trans_le (ciSup_le' (le_sum c)))
  have h1 : ∀ n, c n < #T := fun n =>
    hT ▸ (hc n.lt_succ_self).trans_le (le_ciSup bddAbove_of_small _)
  by_contra! hne
  choose x hx using fun i => (ne_univ_iff_exists_notMem _).1 (hne i)
  choose m hm using fun i => exists_lt_of_lt_ciSup' ((x i).2.trans_eq hT)
  let f : J → ℕ × ℕ := fun j => ((e j).1, m j)
  obtain ⟨p, hp⟩ : ∃ p, ∀ b : ι, ∃ j : J, f j = p ∧ b < j := by
    by_contra! h
    choose g hg using h
    obtain ⟨B, hB⟩ := hι _ (countable_range g)
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (hJc.ge (mem_univ (x B)))
    exact hx B (hmono ((hg _ ⟨j, hj⟩ rfl).trans (hB (mem_range_self _))) hjx)
  have hE : #(⋃ j ∈ f ⁻¹' {p}, {t | (x j).1 t = true}) < #T := by
    have hK : #(f ⁻¹' {p}) ≤ c p.1 := (mk_le_mk_of_subset (t := e ⁻¹' range (Sigma.mk p.1))
      fun j (hj : f j = p) => by subst hj; exact ⟨_, rfl⟩).trans
      ((mk_preimage_of_injective _ _ e.injective).trans (mk_range_le.trans (mk_out _).le))
    refine (mk_biUnion_le _ _).trans_lt
      (mul_lt_of_lt (aleph0_le_mk T) (hK.trans_lt (h1 _)) ((ciSup_le' fun j => ?_).trans_lt (h1 p.2)))
    exact (hm _).le.trans_eq (congrArg (fun q => c q.2) (j.2 : f j = p))
  obtain ⟨b, -⟩ := hι ∅ countable_empty
  have : Nonempty ι := ⟨b⟩
  obtain ⟨i, hi⟩ := (compactK _ hE).elim_directed_cover V hV ((subset_univ _).trans hcov.ge)
    hmono.directed_le
  obtain ⟨j, hj, hij⟩ := hp i
  exact hx j (hmono hij.le (hi fun t _ ht => mem_iUnion₂.2 ⟨j, hj, ht⟩))

lemma cof_of_linlin {Y : Type} [TopologicalSpace Y] (hY : LinLin Y) (C : Set (Set Y))
    (hC : ∀ U ∈ C, IsOpen U) (hcov : ⋃₀ C = univ) :
    ∃ S ⊆ C, ⋃₀ S = univ ∧ (#S).ord.cof ≤ ℵ₀ := by
  obtain ⟨S, ⟨hSC, hS⟩, hm⟩ := (InvImage.wf (fun S : Set (Set Y) => #S) wellFounded_lt).has_min
    {S | S ⊆ C ∧ ⋃₀ S = univ} ⟨C, Subset.rfl, hcov⟩
  refine ⟨S, hSC, hS, ?_⟩
  by_contra! hcof
  have hinf : ℵ₀ ≤ #S := hcof.le.trans (Ordinal.cof_ord_le _)
  obtain ⟨e⟩ := Cardinal.eq.1 (mk_ord_toType #S)
  obtain ⟨i, hi⟩ := hY (#S).ord.ToType (fun s hs => by
    obtain ⟨a, ha⟩ := not_isCofinal_iff.1 fun h : IsCofinal s =>
      ((Order.cof_le h).trans hs.le_aleph0).not_gt (by simpa using hcof)
    exact ⟨a, fun b hb => (ha b hb).le⟩) (accumulate fun j => (e j).1) monotone_accumulate
    (fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ => hC _ (hSC (e j).2))
    (by rw [iUnion_accumulate, e.surjective.iUnion_comp Subtype.val, ← sUnion_eq_iUnion, hS])
  refine hm ((fun j => (e j).1) '' Iic i) ⟨image_subset_iff.2 fun j _ => hSC (e j).2,
    (sUnion_image _ _).trans hi⟩ (mk_image_le.trans_lt ?_)
  rw [← Iio_insert]
  exact mk_insert_le.trans_lt
    (add_lt_of_lt hinf (mk_Iio_toType_ord_lt i) (one_lt_aleph0.trans_le hinf))

/-- one-point Lindelofication of the disjoint sum -/
abbrev Y {I : Type} (T : I → Type) : Type := Option (Σ i, X (T i))

instance {I : Type} (T : I → Type) : TopologicalSpace (Y T) where
  IsOpen U := IsOpen (some ⁻¹' U) ∧
    (none ∈ U → {i | ¬ ∀ x : X (T i), some ⟨i, x⟩ ∈ U}.Countable)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun h => ((hU.2 h.1).union (hV.2 h.2)).mono fun i hi => ?_⟩
    by_contra h
    rw [mem_union, not_or] at h
    exact hi fun x => ⟨not_not.1 h.1 x, not_not.1 h.2 x⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun ⟨U, hU, h⟩ => ((hS U hU).2 h).mono ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · intro i hi h'
      exact hi fun x => ⟨U, hU, h' x⟩

lemma open_sl {I : Type} {T : I → Type} {U : Set (Σ i, X (T i))} (hU : IsOpen U) :
    IsOpen (some '' U : Set (Y T)) :=
  ⟨by rwa [preimage_image_eq _ (Option.some_injective _)], by simp⟩

lemma open_co {I : Type} {T : I → Type} (i : I) :
    IsOpen ((some '' range (Sigma.mk i))ᶜ : Set (Y T)) := by
  refine ⟨?_, fun _ => (countable_singleton i).mono fun j hj => by_contra fun (h : j ≠ i) =>
    hj fun x => by simp [h]⟩
  rw [preimage_compl, preimage_image_eq _ (Option.some_injective _)]
  exact isClosed_range_sigmaMk.isOpen_compl

instance {I : Type} (T : I → Type) : T2Space (Y T) := by
  have key : ∀ p : Σ i, X (T i), ∃ u v : Set (Y T), IsOpen u ∧ IsOpen v ∧ none ∈ u ∧ some p ∈ v ∧
      Disjoint u v := fun p =>
    ⟨_, _, open_co p.1, open_sl isOpen_range_sigmaMk, by simp, mem_image_of_mem _ ⟨_, rfl⟩,
      disjoint_compl_left⟩
  refine ⟨fun a b hab => ?_⟩
  rcases a with _ | a <;> rcases b with _ | b
  · exact absurd rfl hab
  · exact key b
  · obtain ⟨u, v, hu, hv, hn, ha, h⟩ := key a
    exact ⟨v, u, hv, hu, ha, hn, h.symm⟩
  · obtain ⟨u, v, hu, hv, ha, hb, h⟩ := t2_separation fun e => hab (congrArg _ e)
    exact ⟨_, _, open_sl hu, open_sl hv, mem_image_of_mem _ ha, mem_image_of_mem _ hb,
      (disjoint_image_iff (Option.some_injective _)).2 h⟩

lemma linlin_Y {I : Type} {T : I → Type} (hT : ∀ i, LinLin (X (T i))) : LinLin (Y T) := by
  intro ι _ hι V hmono hV hcov
  have key : ∀ i, ∃ j, ∀ x : X (T i), some ⟨i, x⟩ ∈ V j := fun i => by
    obtain ⟨j, hj⟩ := hT i ι hι (fun j => Sigma.mk (β := fun i => X (T i)) i ⁻¹' (some ⁻¹' V j))
      (fun a b hab => preimage_mono (preimage_mono (hmono hab)))
      (fun j => (hV j).1.preimage continuous_sigmaMk)
      (by rw [← preimage_iUnion, ← preimage_iUnion, hcov, preimage_univ, preimage_univ])
    exact ⟨j, eq_univ_iff_forall.1 hj⟩
  choose g hg using key
  obtain ⟨j0, hj0⟩ := mem_iUnion.1 (hcov.ge (mem_univ none))
  obtain ⟨B, hB⟩ := hι _ ((((hV j0).2 hj0).image g).insert j0)
  refine ⟨B, eq_univ_iff_forall.2 fun y => ?_⟩
  rcases y with _ | ⟨i, x⟩
  · exact hmono (hB (mem_insert _ _)) hj0
  · by_cases h : ∀ x : X (T i), some ⟨i, x⟩ ∈ V j0
    · exact hmono (hB (mem_insert _ _)) (h x)
    · exact hmono (hB (mem_insert_of_mem _ ⟨i, h, rfl⟩)) (hg i x)

lemma upper {I : Type} {T : I → Type} [∀ i, Infinite (T i)] {κ : Cardinal.{0}} (h0 : ℵ₀ ≤ κ)
    (hI : #I ≤ κ) (hTκ : ∀ i, #(T i) ≤ κ) (C : Set (Set (Y T)))
    (hC : ∀ U ∈ C, IsOpen U) (hcov : ⋃₀ C = univ) :
    ∃ S ⊆ C, ⋃₀ S = univ ∧ #S ≤ κ := by
  choose J hJ hJc using fun i => weight (T := T i) (fun j : C => Sigma.mk (β := fun i => X (T i)) i ⁻¹' (some ⁻¹' j.1))
    (fun j => (hC _ j.2).1.preimage continuous_sigmaMk)
    (by rw [← preimage_iUnion, ← preimage_iUnion, ← sUnion_eq_iUnion, hcov, preimage_univ,
      preimage_univ])
  obtain ⟨U0, hU0, h⟩ := hcov.ge (mem_univ none)
  refine ⟨insert U0 (⋃ i, Subtype.val '' J i),
    insert_subset hU0 (iUnion_subset fun i => Subtype.coe_image_subset _ _),
    eq_univ_iff_forall.2 fun y => ?_, mk_insert_le.trans (add_le_of_le h0
      ((mk_iUnion_le _).trans (mul_le_of_le h0 hI (ciSup_le' fun i =>
        mk_image_le.trans ((hJ i).trans (hTκ i))))) (one_le_aleph0.trans h0))⟩
  rcases y with _ | ⟨i, x⟩
  · exact ⟨U0, mem_insert _ _, h⟩
  · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 ((hJc i).ge (mem_univ x))
    exact ⟨j.1, mem_insert_of_mem _ (mem_iUnion.2 ⟨i, j, hj, rfl⟩), hx⟩

lemma lower {I : Type} {T : I → Type} [∀ i, Infinite (T i)] {μ : Cardinal.{0}}
    (h : ∀ C : Set (Set (Y T)), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
      ∃ S ⊆ C, ⋃₀ S = univ ∧ #S ≤ μ) (i : I) : #(T i) ≤ μ := by
  classical
  by_contra! hlt
  let U : T i → Set (Y T) := fun t => some '' (Sigma.mk i '' {x | x.1 t = false})
  have hmemU : ∀ (x : X (T i)) t, some ⟨i, x⟩ ∈ U t ↔ x.1 t = false := fun x t =>
    (Option.some_injective _).mem_set_image.trans sigma_mk_injective.mem_set_image
  obtain ⟨S, hS, hSc, hSμ⟩ := h (insert (some '' range (Sigma.mk i))ᶜ (range U)) (by
    rintro V (rfl | ⟨t, rfl⟩)
    · exact open_co i
    · exact open_sl (isOpenMap_sigmaMk _ ((isOpen_discrete ({false} : Set Bool)).preimage
        ((continuous_apply t).comp continuous_subtype_val :
          Continuous fun x : X (T i) => x.1 t)))) (by
    refine eq_univ_iff_forall.2 fun y => ?_
    by_cases hy : y ∈ some '' range (Sigma.mk i)
    · obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
      obtain ⟨t, ht⟩ : ∃ t, x.1 t = false := by
        by_contra! h
        have : {t | x.1 t = true} = univ := eq_univ_iff_forall.2 fun t => by simpa using h t
        exact x.2.ne (by rw [this, mk_univ])
      exact ⟨U t, mem_insert_of_mem _ ⟨t, rfl⟩, (hmemU x t).2 ht⟩
    · exact ⟨_, mem_insert _ _, hy⟩)
  choose f hf using fun V : ↥(S ∩ range U) => mem_range.1 V.2.2
  let x : X (T i) := ⟨fun t => decide (t ∈ range f), by
    simp only [decide_eq_true_eq]
    exact (mk_range_le.trans (mk_le_mk_of_subset inter_subset_left)).trans_lt (hSμ.trans_lt hlt)⟩
  obtain ⟨V, hV, hxV⟩ := hSc.ge (mem_univ (some ⟨i, x⟩))
  rcases hS hV with rfl | ⟨t, rfl⟩
  · exact hxV ⟨_, ⟨x, rfl⟩, rfl⟩
  · let W : ↥(S ∩ range U) := ⟨_, hV, t, rfl⟩
    rw [show U t = U (f W) from (hf W).symm, hmemU] at hxV
    exact Bool.false_ne_true (hxV.symm.trans (decide_eq_true (mem_range_self W)))

end OMA.LL

open OMA.LL Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_140312_c2.main := by
  have hlim : Order.IsSuccLimit (Ordinal.omega 1) := isSuccLimit_omega 1
  let o : (Ordinal.omega 1).ToType → Ordinal := fun i => i.toOrd
  let T := fun i => (⨆ n : ℕ, ℵ_ (o i + n)).out
  have hle : ∀ i (n : ℕ), ℵ_ (o i + n) ≤ #(T i) := fun i n =>
    (le_ciSup bddAbove_of_small n).trans_eq (mk_out _).symm
  have : ∀ i, Infinite (T i) := fun i => infinite_iff.2 ((aleph0_le_aleph _).trans (hle i 0))
  refine ⟨Y T, inferInstance, inferInstance, cof_of_linlin (linlin_Y fun i => linlin_X _
    (mk_out _) fun a b h => aleph_lt_aleph.2 (by simpa using h)), ?_⟩
  rw [(?_ : IsLeast _ (ℵ_ (Ordinal.omega 1))).csInf_eq, ord_aleph, Ordinal.cof_omega hlim,
    cof_omega_one]
  · exact aleph0_lt_aleph_one
  refine ⟨upper (aleph0_le_aleph _) ?_ fun i => ?_, fun κ hκ => ?_⟩
  · simp [Order.one_le_iff_pos, Ordinal.omega_pos]
  · refine (mk_out _).trans_le (ciSup_le' fun n => aleph_le_aleph.2 ?_)
    exact (Ordinal.isPrincipal_add_omega 1 i.toOrd.2
      ((Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one)).le
  · rw [aleph_limit hlim]
    refine ciSup_le' fun a => le_trans ?_ ((hle (.mk a) 0).trans (lower hκ _))
    simp [o]
