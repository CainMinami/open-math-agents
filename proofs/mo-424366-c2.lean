import OMAStatements.S_mo_424366_c2

namespace OMA.S_mo_424366_c2_proof

open OMA.S_mo_424366_c2
open Classical

private def IsIndep {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

private def IsTriFree {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)

private noncomputable def indepSets {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun I => IsIndep G I)

private noncomputable def Z {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (indepSets G U).card

private noncomputable def S {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : ℕ :=
  ∑ I ∈ indepSets G U, I.card

private noncomputable def nbhd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  U.filter (fun u => G.Adj v u)

private noncomputable def closedNbhd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  insert v (nbhd G U v)

private noncomputable def outerSets {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) : Finset (Finset V) :=
  indepSets G (U \ closedNbhd G U v)

private noncomputable def avail {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) (A : Finset V) : Finset V :=
  (nbhd G U v).filter (fun u => ∀ a ∈ A, ¬ G.Adj u a)

private lemma avail_subset_nbhd {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) (A : Finset V) :
    avail G U v A ⊆ nbhd G U v :=
  Finset.filter_subset _ _

private lemma mem_indepSets {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U I : Finset V} :
    I ∈ indepSets G U ↔ I ⊆ U ∧ IsIndep G I := by
  simp [indepSets]

private lemma empty_mem_indepSets {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    (∅ : Finset V) ∈ indepSets G U := by
  rw [mem_indepSets]
  exact ⟨Finset.empty_subset U, fun a ha => (Finset.notMem_empty a ha).elim⟩

private lemma Z_pos {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    0 < Z G U :=
  Finset.card_pos.mpr ⟨∅, empty_mem_indepSets G U⟩

private lemma Z_le_two_pow {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    Z G U ≤ 2 ^ U.card := by
  calc Z G U ≤ U.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ U.card := Finset.card_powerset U

private lemma Z_le_S_add_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    Z G U ≤ S G U + 1 := by
  have hmem : (∅ : Finset V) ∈ indepSets G U := empty_mem_indepSets G U
  have hcard : Z G U = ((indepSets G U).erase ∅).card + 1 := by
    rw [Z, Finset.card_erase_add_one hmem]
  rw [hcard]
  have hle : ((indepSets G U).erase ∅).card ≤ ∑ I ∈ (indepSets G U).erase ∅, I.card := by
    calc ((indepSets G U).erase ∅).card
        = ∑ _I ∈ (indepSets G U).erase ∅, 1 := by simp
      _ ≤ ∑ I ∈ (indepSets G U).erase ∅, I.card := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hne : I ≠ ∅ := (Finset.mem_erase.mp hI).1
          exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hsub : ∑ I ∈ (indepSets G U).erase ∅, I.card ≤ S G U :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  omega

private lemma indepSets_of_isIndep {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} (hU : IsIndep G U) :
    indepSets G U = U.powerset := by
  ext I
  rw [mem_indepSets, Finset.mem_powerset]
  exact ⟨fun h => h.1, fun hsub => ⟨hsub, fun a ha b hb => hU a (hsub ha) b (hsub hb)⟩⟩

private lemma Z_of_isIndep {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} (hU : IsIndep G U) :
    Z G U = 2 ^ U.card := by
  rw [Z, indepSets_of_isIndep hU, Finset.card_powerset]

private lemma two_mul_S_of_isIndep {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} (hU : IsIndep G U) :
    2 * S G U = U.card * 2 ^ U.card := by
  rw [S, indepSets_of_isIndep hU]
  have hbij : ∑ I ∈ U.powerset, (U \ I).card = ∑ I ∈ U.powerset, I.card := by
    refine Finset.sum_bij (fun I _ => U \ I) ?_ ?_ ?_ ?_
    · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro I₁ hI₁ I₂ hI₂ h
      rw [Finset.mem_powerset] at hI₁ hI₂
      have h' := congrArg (fun X => U \ X) h
      simpa [Finset.sdiff_sdiff_eq_self hI₁, Finset.sdiff_sdiff_eq_self hI₂] using h'
    · intro J hJ
      rw [Finset.mem_powerset] at hJ
      exact ⟨U \ J, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hJ⟩
    · intro _ _; rfl
  have hsum : ∑ I ∈ U.powerset, (I.card + (U \ I).card) = ∑ _I ∈ U.powerset, U.card := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.mem_powerset] at hI
    have hdisj : Disjoint I (U \ I) := Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hI]
  rw [Finset.sum_add_distrib, hbij] at hsum
  simp only [Finset.sum_const, Finset.card_powerset, smul_eq_mul] at hsum
  linarith

private lemma fiber_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U)
    (A : Finset V) (hA : A ∈ outerSets G U v) :
    (indepSets G U).filter (fun I => I \ closedNbhd G U v = A) =
      insert (insert v A) ((indepSets G (avail G U v A)).image (fun J => A ∪ J)) := by
  rw [outerSets, mem_indepSets] at hA
  rcases hA with ⟨hAsub, hAind⟩
  have hA_U : A ⊆ U := hAsub.trans Finset.sdiff_subset
  have hA_disj : Disjoint A (closedNbhd G U v) :=
    Finset.disjoint_left.mpr fun a ha => (Finset.mem_sdiff.mp (hAsub ha)).2
  have hv_not_nbhd : v ∉ nbhd G U v := by
    simp [nbhd]
  have hA_no_v : ∀ a ∈ A, ¬ G.Adj v a := by
    intro a ha hadj
    have h1 : a ∈ closedNbhd G U v :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA_U ha, hadj⟩)
    exact Finset.disjoint_left.mp hA_disj ha h1
  ext I
  simp only [Finset.mem_filter, mem_indepSets, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨⟨hIU, hIind⟩, hproj⟩
    by_cases hvI : v ∈ I
    · left
      ext x
      simp only [Finset.mem_insert]
      constructor
      · intro hxI
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          rw [← hproj, Finset.mem_sdiff]
          refine ⟨hxI, ?_⟩
          intro hxcl
          rw [closedNbhd, Finset.mem_insert] at hxcl
          rcases hxcl with rfl | hxnb
          · exact hxv rfl
          · exact hIind v hvI x hxI (Finset.mem_filter.mp hxnb).2
      · rintro (rfl | hxA)
        · exact hvI
        · rw [← hproj] at hxA
          exact (Finset.mem_sdiff.mp hxA).1
    · right
      refine ⟨I ∩ nbhd G U v, ?_, ?_⟩
      · refine ⟨?_, fun a ha b hb =>
          hIind a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1⟩
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huI, hunb⟩
        rw [avail, Finset.mem_filter]
        refine ⟨hunb, fun a ha => ?_⟩
        rw [← hproj] at ha
        exact hIind u huI a (Finset.mem_sdiff.mp ha).1
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (hxA | ⟨hxI, _⟩)
          · rw [← hproj] at hxA
            exact (Finset.mem_sdiff.mp hxA).1
          · exact hxI
        · intro hxI
          by_cases hxcl : x ∈ closedNbhd G U v
          · right
            rw [closedNbhd, Finset.mem_insert] at hxcl
            rcases hxcl with rfl | hxnb
            · exact (hvI hxI).elim
            · exact ⟨hxI, hxnb⟩
          · left
            rw [← hproj]
            exact Finset.mem_sdiff.mpr ⟨hxI, hxcl⟩
  · rintro (rfl | ⟨J, ⟨hJsub, hJind⟩, rfl⟩)
    · refine ⟨⟨Finset.insert_subset hv hA_U, ?_⟩, ?_⟩
      · intro a ha b hb
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact G.loopless.irrefl _
        · exact hA_no_v b hb
        · exact fun h => hA_no_v a ha h.symm
        · exact hAind a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxA, hxnot⟩
          · exact (hxnot (Finset.mem_insert_self x _)).elim
          · exact hxA
        · intro hxA
          exact ⟨Or.inr hxA, Finset.disjoint_left.mp hA_disj hxA⟩
    · have hJ_nb : J ⊆ nbhd G U v := hJsub.trans (Finset.filter_subset _ _)
      have hJ_U : J ⊆ U := hJ_nb.trans (Finset.filter_subset _ _)
      have hJ_cl : J ⊆ closedNbhd G U v := hJ_nb.trans (Finset.subset_insert _ _)
      refine ⟨⟨Finset.union_subset hA_U hJ_U, ?_⟩, ?_⟩
      · intro a ha b hb
        rw [Finset.mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hAind a ha b hb
        · exact fun h => (Finset.mem_filter.mp (hJsub hb)).2 a ha h.symm
        · exact (Finset.mem_filter.mp (hJsub ha)).2 b hb
        · exact hJind a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxJ, hxnot⟩
          · exact hxA
          · exact (hxnot (hJ_cl hxJ)).elim
        · intro hxA
          exact ⟨Or.inl hxA, Finset.disjoint_left.mp hA_disj hxA⟩

private lemma fiber_identities {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U)
    (A : Finset V) (hA : A ∈ outerSets G U v) :
    let F := (indepSets G U).filter (fun I => I \ closedNbhd G U v = A)
    F.card = 1 + Z G (avail G U v A) ∧
    (F.filter (fun I => v ∈ I)).card = 1 ∧
    ∑ I ∈ F, (I ∩ nbhd G U v).card = S G (avail G U v A) := by
  intro F
  have hF : F = insert (insert v A) ((indepSets G (avail G U v A)).image (fun J => A ∪ J)) :=
    fiber_eq G U v hv A hA
  rw [outerSets, mem_indepSets] at hA
  have hA_disj : Disjoint A (closedNbhd G U v) :=
    Finset.disjoint_left.mpr fun a ha => (Finset.mem_sdiff.mp (hA.1 ha)).2
  have hv_not_A : v ∉ A :=
    fun hvA => Finset.disjoint_left.mp hA_disj hvA (Finset.mem_insert_self v _)
  have hv_not_avail : v ∉ avail G U v A := by
    simp [avail, nbhd]
  have hA_disj_nb : Disjoint A (nbhd G U v) :=
    Disjoint.mono_right (Finset.subset_insert _ _) hA_disj
  have hnotmem : insert v A ∉ (indepSets G (avail G U v A)).image (fun J => A ∪ J) := by
    rw [Finset.mem_image]
    rintro ⟨J, hJ, hEq⟩
    have hv_in : v ∈ A ∪ J := hEq ▸ Finset.mem_insert_self v A
    rw [Finset.mem_union] at hv_in
    rcases hv_in with hvA | hvJ
    · exact hv_not_A hvA
    · exact hv_not_avail ((mem_indepSets.mp hJ).1 hvJ)
  have hinj : Set.InjOn (fun J => A ∪ J) (indepSets G (avail G U v A) : Set (Finset V)) := by
    intro J₁ hJ₁ J₂ hJ₂ hEq
    have hdisj1 : Disjoint A J₁ :=
      Disjoint.mono_right ((mem_indepSets.mp hJ₁).1.trans (Finset.filter_subset _ _)) hA_disj_nb
    have hdisj2 : Disjoint A J₂ :=
      Disjoint.mono_right ((mem_indepSets.mp hJ₂).1.trans (Finset.filter_subset _ _)) hA_disj_nb
    have h1 := congrArg (fun X => X \ A) hEq
    simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using h1
  refine ⟨?_, ?_, ?_⟩
  · rw [hF, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj, Z]
    omega
  · have hfilt : F.filter (fun I => v ∈ I) = {insert v A} := by
      ext I
      rw [hF, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨J, hJ, rfl⟩, hvI⟩
        · rfl
        · rw [Finset.mem_union] at hvI
          rcases hvI with hvA | hvJ
          · exact (hv_not_A hvA).elim
          · exact (hv_not_avail ((mem_indepSets.mp hJ).1 hvJ)).elim
      · rintro rfl
        exact ⟨Or.inl rfl, Finset.mem_insert_self v A⟩
    rw [hfilt, Finset.card_singleton]
  · rw [hF, Finset.sum_insert hnotmem, Finset.sum_image hinj]
    have hzero : (insert v A ∩ nbhd G U v).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert] at hx
      rcases hx with ⟨rfl | hxA, hxnb⟩
      · exact (G.loopless.irrefl x) (Finset.mem_filter.mp hxnb).2
      · exact Finset.disjoint_left.mp hA_disj_nb hxA hxnb
    rw [hzero, zero_add, S]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJ_nb : J ⊆ nbhd G U v := (mem_indepSets.mp hJ).1.trans (Finset.filter_subset _ _)
    have hEq : (A ∪ J) ∩ nbhd G U v = J := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hA_disj_nb,
        Finset.empty_union, Finset.inter_eq_left.mpr hJ_nb]
    rw [hEq]

private lemma global_identities {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) :
    Z G U = ∑ A ∈ outerSets G U v, (1 + Z G (avail G U v A)) ∧
    ((indepSets G U).filter (fun I => v ∈ I)).card = ∑ _A ∈ outerSets G U v, 1 ∧
    ∑ I ∈ indepSets G U, (I ∩ nbhd G U v).card = ∑ A ∈ outerSets G U v, S G (avail G U v A) := by
  have hmaps : ∀ I ∈ indepSets G U, I \ closedNbhd G U v ∈ outerSets G U v := by
    intro I hI
    rw [outerSets, mem_indepSets]
    rw [mem_indepSets] at hI
    exact ⟨Finset.sdiff_subset_sdiff hI.1 (Finset.Subset.refl _),
      fun a ha b hb => hI.2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Z, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.card_eq_sum_ones]
    exact (fiber_identities G U v hv A hA).1
  · have hmaps' : ∀ I ∈ (indepSets G U).filter (fun I => v ∈ I),
        I \ closedNbhd G U v ∈ outerSets G U v :=
      fun I hI => hmaps I (Finset.mem_filter.mp hI).1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps']
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.card_eq_sum_ones]
    have hcomm : ((indepSets G U).filter (fun I => v ∈ I)).filter (fun I => I \ closedNbhd G U v = A) =
        ((indepSets G U).filter (fun I => I \ closedNbhd G U v = A)).filter (fun I => v ∈ I) := by
      ext I; simp [and_comm, and_left_comm]
    rw [hcomm]
    exact (fiber_identities G U v hv A hA).2.1
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun A hA => (fiber_identities G U v hv A hA).2.2

private lemma master_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (D c k : ℕ)
    (hdeg : ∀ w ∈ U, (nbhd G U w).card ≤ D)
    (hpt : ∀ v ∈ U, ∀ A ∈ outerSets G U v,
      k * (1 + Z G (avail G U v A)) ≤ c * D + c * S G (avail G U v A)) :
    U.card * k * Z G U ≤ 2 * c * D * S G U := by
  have hvertex : ∀ v ∈ U,
      k * Z G U ≤ c * D * ((indepSets G U).filter (fun I => v ∈ I)).card +
        c * ∑ I ∈ indepSets G U, (I ∩ nbhd G U v).card := by
    intro v hv
    obtain ⟨hZ, hvcard, hN⟩ := global_identities G U v hv
    rw [hZ, hvcard, hN, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A hA => ?_
    simpa [mul_one] using hpt v hv A hA
  have hsum := Finset.sum_le_sum hvertex
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h1 : ∑ v ∈ U, ((indepSets G U).filter (fun I => v ∈ I)).card = S G U := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, S]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIU : I ⊆ U := (mem_indepSets.mp hI).1
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hIU]
  have h2 : ∑ v ∈ U, ∑ I ∈ indepSets G U, (I ∩ nbhd G U v).card ≤ D * S G U := by
    rw [Finset.sum_comm, S, Finset.mul_sum]
    refine Finset.sum_le_sum fun I hI => ?_
    have hIU : I ⊆ U := (mem_indepSets.mp hI).1
    have hstep : ∑ v ∈ U, (I ∩ nbhd G U v).card = ∑ w ∈ I, (nbhd G U w).card := by
      calc ∑ v ∈ U, (I ∩ nbhd G U v).card
          = ∑ v ∈ U, ∑ w ∈ I, if G.Adj v w then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.card_filter]
              congr 1
              ext w
              simp only [Finset.mem_inter, Finset.mem_filter, nbhd]
              exact ⟨fun ⟨hwI, _, hadj⟩ => ⟨hwI, hadj⟩, fun ⟨hwI, hadj⟩ => ⟨hwI, hIU hwI, hadj⟩⟩
        _ = ∑ w ∈ I, ∑ v ∈ U, if G.Adj v w then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ I, (nbhd G U w).card := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [nbhd, Finset.card_filter]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases h : G.Adj v w
              · simp [h, h.symm]
              · have h' : ¬ G.Adj w v := fun hwv => h hwv.symm
                simp [h, h']
    rw [hstep]
    calc ∑ w ∈ I, (nbhd G U w).card ≤ ∑ _w ∈ I, D :=
          Finset.sum_le_sum fun w hw => hdeg w (hIU hw)
      _ = D * I.card := by simp [mul_comm]
  rw [h1] at hsum
  have hbound : c * D * S G U + c * ∑ v ∈ U, ∑ I ∈ indepSets G U, (I ∩ nbhd G U v).card ≤
      2 * c * D * S G U := by
    have h2' := Nat.mul_le_mul_left c h2
    linarith
  calc U.card * k * Z G U = U.card * (k * Z G U) := by ring
    _ ≤ c * D * S G U + c * ∑ v ∈ U, ∑ I ∈ indepSets G U, (I ∩ nbhd G U v).card := hsum
    _ ≤ 2 * c * D * S G U := hbound

private lemma triFree_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) (hk : 1 ≤ k) (hU : IsTriFree G U) (hcard : k * 2 ^ k ≤ U.card) :
    k * Z G U ≤ 4 * S G U := by
  have hUpos : 0 < U.card := lt_of_lt_of_le (Nat.mul_pos hk (Nat.pos_of_ne_zero (by positivity))) hcard
  have hmaster : U.card * k * Z G U ≤ 2 * 2 * U.card * S G U := by
    refine master_bound G U U.card 2 k ?_ ?_
    · intro w _
      exact Finset.card_le_card (Finset.filter_subset _ _)
    · intro v hv A _
      set W := avail G U v A
      have hW_ind : IsIndep G W := by
        intro a ha b hb hadj
        have ha' : a ∈ nbhd G U v := (Finset.mem_filter.mp ha).1
        have hb' : b ∈ nbhd G U v := (Finset.mem_filter.mp hb).1
        exact hU v hv a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1
          ⟨(Finset.mem_filter.mp ha').2, hadj, (Finset.mem_filter.mp hb').2⟩
      rw [Z_of_isIndep hW_ind, two_mul_S_of_isIndep hW_ind]
      set r := W.card
      by_cases hr : r ≤ k
      · have hpow : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hr
        have h1pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        nlinarith
      · have hkr : k ≤ r := by omega
        have h1 : k ≤ 2 * U.card := by
          have h1pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          nlinarith
        have h2 : k * 2 ^ r ≤ r * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hkr
        linarith
  have hmaster' : U.card * (k * Z G U) ≤ U.card * (4 * S G U) := by linarith
  exact Nat.le_of_mul_le_mul_left hmaster' hUpos

private lemma nbhd_triFree_of_no_K4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnoK4 : ¬ ∃ s : Finset V, s.card = 4 ∧ G.IsClique (s : Set V)) (v : V) :
    IsTriFree G (nbhd G Finset.univ v) := by
  intro a ha b hb c hc ⟨hab, hbc, hac⟩
  have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
  have hvb : G.Adj v b := (Finset.mem_filter.mp hb).2
  have hvc : G.Adj v c := (Finset.mem_filter.mp hc).2
  have hne_va : v ≠ a := G.ne_of_adj hva
  have hne_vb : v ≠ b := G.ne_of_adj hvb
  have hne_vc : v ≠ c := G.ne_of_adj hvc
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  refine hnoK4 ⟨{v, a, b, c}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]
    · simp [hne_va, hne_vb, hne_vc]
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim

private lemma hasK4OrTriFree_quad (n : ℕ) : HasK4OrTriFree (4 * n * n) n := by
  by_cases hn : n = 0
  · subst hn
    intro G
    right
    exact ⟨∅, rfl, fun a ha => (Finset.notMem_empty a ha).elim⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  intro G
  by_contra h
  rcases not_or.mp h with ⟨hnoK4, hnoTri⟩
  have hdeg : ∀ w ∈ (Finset.univ : Finset (Fin (4 * n * n))),
      (nbhd G Finset.univ w).card ≤ n := by
    intro w _
    by_contra hgt
    have hgt' : n < (nbhd G Finset.univ w).card := Nat.lt_of_not_ge hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt')
    have htri := nbhd_triFree_of_no_K4 G hnoK4 w
    exact hnoTri ⟨t, ht_card, fun a ha b hb c hc => htri a (ht_sub ha) b (ht_sub hb) c (ht_sub hc)⟩
  have hmaster : (Finset.univ : Finset (Fin (4 * n * n))).card * 1 * Z G Finset.univ ≤
      2 * 2 * n * S G Finset.univ := by
    refine master_bound G Finset.univ n 2 1 hdeg ?_
    intro v _ A _
    have hZS := Z_le_S_add_one G (avail G Finset.univ v A)
    omega
  have hS_lt : S G Finset.univ < n * Z G Finset.univ := by
    calc S G Finset.univ = ∑ I ∈ indepSets G Finset.univ, I.card := rfl
      _ < ∑ _I ∈ indepSets G Finset.univ, n := by
          refine Finset.sum_lt_sum_of_nonempty ⟨∅, empty_mem_indepSets G Finset.univ⟩ fun I hI => ?_
          by_contra hge
          have hge' : n ≤ I.card := Nat.le_of_not_lt hge
          obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge'
          have hIind := (mem_indepSets.mp hI).2
          exact hnoTri ⟨t, ht_card, fun a ha b hb c _ ⟨hab, _, _⟩ => hIind a (ht_sub ha) b (ht_sub hb) hab⟩
      _ = n * Z G Finset.univ := by simp [Z, mul_comm]
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hmaster
  have h1 : 4 * n * n * Z G Finset.univ ≤ 4 * n * S G Finset.univ := by linarith
  have h2 : 4 * n * S G Finset.univ < 4 * n * (n * Z G Finset.univ) :=
    Nat.mul_lt_mul_of_pos_left hS_lt (by positivity)
  nlinarith

private lemma hasK4OrTriFree_subquad (k n m : ℕ) (hk : 1 ≤ k)
    (hn : k * 2 ^ (k * 2 ^ k) ≤ n) (hm : 16 * n * n ≤ m * k) :
    HasK4OrTriFree m n := by
  have hn1 : 1 ≤ n := by
    have h1 : 1 ≤ 2 ^ (k * 2 ^ k) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  intro G
  by_contra h
  rcases not_or.mp h with ⟨hnoK4, hnoTri⟩
  have hdeg : ∀ w ∈ (Finset.univ : Finset (Fin m)),
      (nbhd G Finset.univ w).card ≤ n := by
    intro w _
    by_contra hgt
    have hgt' : n < (nbhd G Finset.univ w).card := Nat.lt_of_not_ge hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hgt')
    have htri := nbhd_triFree_of_no_K4 G hnoK4 w
    exact hnoTri ⟨t, ht_card, fun a ha b hb c hc => htri a (ht_sub ha) b (ht_sub hb) c (ht_sub hc)⟩
  have hmaster : (Finset.univ : Finset (Fin m)).card * k * Z G Finset.univ ≤
      2 * 8 * n * S G Finset.univ := by
    refine master_bound G Finset.univ n 8 k hdeg ?_
    intro v _ A _
    set W := avail G Finset.univ v A
    by_cases hW : W.card ≤ k * 2 ^ k
    · have hZle : Z G W ≤ 2 ^ (k * 2 ^ k) :=
        (Z_le_two_pow G W).trans (Nat.pow_le_pow_right (by norm_num) hW)
      have h1pow : 1 ≤ 2 ^ (k * 2 ^ k) := Nat.one_le_pow _ 2 (by norm_num)
      nlinarith
    · have hWcard : k * 2 ^ k ≤ W.card := by omega
      have hWtri : IsTriFree G W := by
        have hnb := nbhd_triFree_of_no_K4 G hnoK4 v
        have hsub : W ⊆ nbhd G Finset.univ v := avail_subset_nbhd G Finset.univ v A
        exact fun a ha b hb c hc => hnb a (hsub ha) b (hsub hb) c (hsub hc)
      have htriB : k * Z G W ≤ 4 * S G W := triFree_bound G W k hk hWtri hWcard
      have hZpos : 1 ≤ Z G W := Z_pos G W
      nlinarith
  have hS_lt : S G Finset.univ < n * Z G Finset.univ := by
    calc S G Finset.univ = ∑ I ∈ indepSets G Finset.univ, I.card := rfl
      _ < ∑ _I ∈ indepSets G Finset.univ, n := by
          refine Finset.sum_lt_sum_of_nonempty ⟨∅, empty_mem_indepSets G Finset.univ⟩ fun I hI => ?_
          by_contra hge
          have hge' : n ≤ I.card := Nat.le_of_not_lt hge
          obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge'
          have hIind := (mem_indepSets.mp hI).2
          exact hnoTri ⟨t, ht_card, fun a ha b hb c _ ⟨hab, _, _⟩ => hIind a (ht_sub ha) b (ht_sub hb) hab⟩
      _ = n * Z G Finset.univ := by simp [Z, mul_comm]
  simp only [Finset.card_univ, Fintype.card_fin] at hmaster
  have hZpos : 0 < Z G Finset.univ := Z_pos G Finset.univ
  have h1 : 16 * n * n * Z G Finset.univ ≤ m * k * Z G Finset.univ :=
    Nat.mul_le_mul_right _ hm
  have h2 : 16 * n * S G Finset.univ < 16 * n * (n * Z G Finset.univ) :=
    Nat.mul_lt_mul_of_pos_left hS_lt (by positivity)
  nlinarith

private theorem main_proof :
    (∀ n : ℕ, HasK4OrTriFree (minimalM n) n) ∧
    Filter.Tendsto (fun n : ℕ => (minimalM n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  constructor
  · intro n
    exact Nat.sInf_mem (s := {m : ℕ | HasK4OrTriFree m n}) ⟨4 * n * n, hasK4OrTriFree_quad n⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (32 / ε)
    have hk1 : 1 ≤ k := by
      have hpos : (0 : ℝ) < 32 / ε := div_pos (by norm_num) hε
      have : (0 : ℝ) < (k : ℝ) := lt_trans hpos hk
      exact Nat.pos_of_ne_zero (by exact_mod_cast ne_of_gt this)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
    let N := max (k * 2 ^ (k * 2 ^ k)) (max N₁ 1)
    refine ⟨N, fun n hn => ?_⟩
    have hn_k : k * 2 ^ (k * 2 ^ k) ≤ n := le_trans (le_max_left _ _) hn
    have hn_N1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    let m := (16 * n * n + k - 1) / k
    have hm_mul : 16 * n * n ≤ m * k := by
      have hdiv : m * k + (16 * n * n + k - 1) % k = 16 * n * n + k - 1 := by
        dsimp [m]
        rw [mul_comm]
        exact Nat.div_add_mod (16 * n * n + k - 1) k
      have hmod : (16 * n * n + k - 1) % k < k := Nat.mod_lt _ hk1
      omega
    have hmin_le : minimalM n ≤ m :=
      Nat.sInf_le (s := {m : ℕ | HasK4OrTriFree m n}) (hasK4OrTriFree_subquad k n m hk1 hn_k hm_mul)
    have hm_le_real : (m : ℝ) ≤ (16 * (n : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [le_div_iff₀ hkpos]
      have hmk : m * k ≤ 16 * n * n + k := by
        have hle : m * k ≤ 16 * n * n + k - 1 := Nat.div_mul_le_self (16 * n * n + k - 1) k
        omega
      have hmkR : (m : ℝ) * (k : ℝ) ≤ (16 * n * n + k : ℕ) := by exact_mod_cast hmk
      push_cast at hmkR
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hnonneg : 0 ≤ (minimalM n : ℝ) / (n : ℝ) ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hle1 : (minimalM n : ℝ) / (n : ℝ) ^ 2 ≤ (m : ℝ) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmin_le) (le_of_lt hn2_pos)
    have hle2 : (m : ℝ) / (n : ℝ) ^ 2 ≤ 16 / (k : ℝ) + 1 / (n : ℝ) ^ 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      calc (m : ℝ) / (n : ℝ) ^ 2
          ≤ ((16 * (n : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hm_le_real (le_of_lt hn2_pos)
        _ = 16 / (k : ℝ) + 1 / (n : ℝ) ^ 2 := by field_simp
    have hlt1 : 16 / (k : ℝ) < ε / 2 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [div_lt_iff₀ hkpos]
      have h' := (div_lt_iff₀ hε).mp hk
      linarith
    have hlt2 : 1 / (n : ℝ) ^ 2 < ε / 2 := by
      have hn_ge_N1 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_N1
      have h2_lt : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN₁ hn_ge_N1
      have h2_lt' := (div_lt_iff₀ hε).mp h2_lt
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2_lt_n2 : 2 < ε * (n : ℝ) ^ 2 := by nlinarith
      rw [div_lt_iff₀ hn2_pos]
      linarith
    linarith

end OMA.S_mo_424366_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_424366_c2.main :=
  OMA.S_mo_424366_c2_proof.main_proof
