-- Credit: @CainMinami
import OMAReductions.R_aharoni_berger_ziv_common_independent_set_cover_R1_H2_R1

open scoped BigOperators

private lemma ncard_sum_split {n d : ℕ} (X : Set (Fin n ⊕ Fin d)) :
    X.ncard = (Sum.inl ⁻¹' X).ncard + (Sum.inr ⁻¹' X).ncard := by
  have hdecomp : X = (Sum.inl '' (Sum.inl ⁻¹' X)) ∪ (Sum.inr '' (Sum.inr ⁻¹' X)) := by
    ext x
    cases x <;> simp
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' X)) (Sum.inr '' (Sum.inr ⁻¹' X)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  conv_lhs => rw [hdecomp]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma build_matroid {n d r : ℕ} (M : Matroid (Fin n)) :
    ∃ N : Matroid (Fin n ⊕ Fin d), N.E = Set.univ ∧
      ∀ X, N.Indep X ↔ M.Indep (Sum.inl ⁻¹' X) ∧ X.ncard ≤ r := by
  let P : Set (Fin n ⊕ Fin d) → Prop := fun X => M.Indep (Sum.inl ⁻¹' X) ∧ X.ncard ≤ r
  let IM : IndepMatroid (Fin n ⊕ Fin d) :=
    IndepMatroid.ofFinite (E := Set.univ) Set.finite_univ P
      (by
        exact ⟨by simp, by simp⟩)
      (by
        intro I J hJ hIJ
        exact ⟨hJ.1.subset (Set.preimage_mono hIJ),
          (Set.ncard_le_ncard hIJ (Set.toFinite J)).trans hJ.2⟩)
      (by
        intro I J hI hJ hlt
        have hcard_ins : ∀ e, e ∉ I → (insert e I).ncard ≤ r := by
          intro e heI
          rw [Set.ncard_insert_of_notMem heI (Set.toFinite I)]
          omega
        by_cases hright : ∃ b : Fin d, Sum.inr b ∈ J ∧ Sum.inr b ∉ I
        · obtain ⟨b, hbJ, hbI⟩ := hright
          refine ⟨Sum.inr b, hbJ, hbI, ?_, hcard_ins _ hbI⟩
          have hpre : Sum.inl ⁻¹' insert (Sum.inr b) I = Sum.inl ⁻¹' I := by
            ext a
            simp
          rw [hpre]
          exact hI.1
        · push Not at hright
          have hsub_r : Sum.inr ⁻¹' J ⊆ Sum.inr ⁻¹' I := fun b hb => hright b hb
          have hle_r : (Sum.inr ⁻¹' J).ncard ≤ (Sum.inr ⁻¹' I).ncard :=
            Set.ncard_le_ncard hsub_r (Set.toFinite _)
          have hI_sp := ncard_sum_split I
          have hJ_sp := ncard_sum_split J
          have hlt_l : (Sum.inl ⁻¹' I).ncard < (Sum.inl ⁻¹' J).ncard := by omega
          have hlt_enc : (Sum.inl ⁻¹' I).encard < (Sum.inl ⁻¹' J).encard := by
            rw [← (Set.toFinite (Sum.inl ⁻¹' I)).cast_ncard_eq,
              ← (Set.toFinite (Sum.inl ⁻¹' J)).cast_ncard_eq]
            exact Nat.cast_lt.mpr hlt_l
          obtain ⟨a, ⟨haJ, haI⟩, haInd⟩ := hI.1.exists_insert_of_encard_lt hJ.1 hlt_enc
          refine ⟨Sum.inl a, haJ, haI, ?_, hcard_ins _ haI⟩
          have hpre : Sum.inl ⁻¹' insert (Sum.inl a) I = insert a (Sum.inl ⁻¹' I) := by
            ext x
            simp
          rw [hpre]
          exact haInd)
      (fun _ _ => Set.subset_univ _)
  exact ⟨IM.matroid, rfl, fun _ => Iff.rfl⟩

private lemma sum_ncard_eq_of_partition {k n : ℕ} (I : Fin k → Set (Fin n))
    (hdisj : Pairwise (Function.onFun Disjoint I)) (hcov : (⋃ j, I j) = Set.univ) :
    ∑ j : Fin k, (I j).ncard = n := by
  let s : Fin k → Finset (Fin n) := fun j => (Set.toFinite (I j)).toFinset
  have hcard : ∀ j, (I j).ncard = (s j).card := fun j =>
    Set.ncard_eq_toFinset_card (I j) (Set.toFinite (I j))
  simp_rw [hcard]
  have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) s := by
    intro a _ b _ hab
    change Disjoint (s a) (s b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact Set.disjoint_left.mp (hdisj hab)
      ((Set.Finite.mem_toFinset _).mp hxa) ((Set.Finite.mem_toFinset _).mp hxb)
  rw [← Finset.card_biUnion hpd]
  have hbi : Finset.univ.biUnion s = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hx : x ∈ ⋃ j, I j := by rw [hcov]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
  rw [hbi, Finset.card_univ, Fintype.card_fin]

private lemma rebalance_partition {k n r : ℕ} (M : Matroid (Fin n)) (hn : n ≤ k * r)
    (I : Fin k → Set (Fin n)) (hI : ∀ j, M.Indep (I j))
    (hdisj : Pairwise (Function.onFun Disjoint I)) (hcov : (⋃ j, I j) = Set.univ) :
    ∃ I' : Fin k → Set (Fin n),
      (∀ j, M.Indep (I' j)) ∧ Pairwise (Function.onFun Disjoint I') ∧
      (⋃ j, I' j) = Set.univ ∧ ∀ j, (I' j).ncard ≤ r := by
  suffices h : ∀ m (J : Fin k → Set (Fin n)),
      (∑ j : Fin k, ((J j).ncard - r)) = m →
      (∀ j, M.Indep (J j)) → Pairwise (Function.onFun Disjoint J) → (⋃ j, J j) = Set.univ →
      ∃ I' : Fin k → Set (Fin n),
        (∀ j, M.Indep (I' j)) ∧ Pairwise (Function.onFun Disjoint I') ∧
        (⋃ j, I' j) = Set.univ ∧ ∀ j, (I' j).ncard ≤ r from
    h _ I rfl hI hdisj hcov
  intro m
  induction m with
  | zero =>
    intro J hm hJ hJd hJc
    refine ⟨J, hJ, hJd, hJc, fun j => ?_⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hm) j (Finset.mem_univ j)
    omega
  | succ m ih =>
    intro J hm hJ hJd hJc
    have hex1 : ∃ j₁ : Fin k, r < (J j₁).ncard := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin k, ((J j).ncard - r) = 0 :=
        Finset.sum_eq_zero (fun j _ => Nat.sub_eq_zero_of_le (hall j))
      omega
    obtain ⟨j₁, hj₁⟩ := hex1
    have hsumJ : ∑ j : Fin k, (J j).ncard = n := sum_ncard_eq_of_partition J hJd hJc
    have hex2 : ∃ j₂ : Fin k, (J j₂).ncard < r := by
      by_contra hall
      push Not at hall
      have hlt : ∑ _j : Fin k, r < ∑ j : Fin k, (J j).ncard :=
        Finset.sum_lt_sum (fun j _ => hall j) ⟨j₁, Finset.mem_univ j₁, hj₁⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      omega
    obtain ⟨j₂, hj₂⟩ := hex2
    have hne12 : j₁ ≠ j₂ := by
      intro h
      subst h
      omega
    have hlt_enc : (J j₂).encard < (J j₁).encard := by
      rw [← (Set.toFinite (J j₂)).cast_ncard_eq, ← (Set.toFinite (J j₁)).cast_ncard_eq]
      exact Nat.cast_lt.mpr (by omega)
    obtain ⟨x, ⟨hx₁, hx₂⟩, hxInd⟩ := (hJ j₂).exists_insert_of_encard_lt (hJ j₁) hlt_enc
    let J' : Fin k → Set (Fin n) := fun j =>
      if j = j₁ then J j₁ \ {x}
      else if j = j₂ then insert x (J j₂)
      else J j
    have hJ'_ind : ∀ j, M.Indep (J' j) := by
      intro j
      dsimp only [J']
      split_ifs
      · exact (hJ j₁).subset Set.sdiff_subset
      · exact hxInd
      · exact hJ j
    have hJ'_mem_x : ∀ j, x ∈ J' j ↔ j = j₂ := by
      intro j
      dsimp only [J']
      split_ifs with h1 h2
      · subst h1
        simp [hne12]
      · subst h2
        simp
      · constructor
        · intro hxj
          exact False.elim (Set.disjoint_left.mp (hJd (Ne.symm h1)) hx₁ hxj)
        · intro h
          exact False.elim (h2 h)
    have hJ'_mem_ne : ∀ y, y ≠ x → ∀ j, y ∈ J' j ↔ y ∈ J j := by
      intro y hy j
      dsimp only [J']
      split_ifs with h1 h2
      · subst h1
        simp [hy]
      · subst h2
        simp [hy]
      · rfl
    have hJ'_disj : Pairwise (Function.onFun Disjoint J') := by
      intro a b hab
      change Disjoint (J' a) (J' b)
      rw [Set.disjoint_left]
      intro y hya hyb
      by_cases hyx : y = x
      · subst hyx
        have ha : a = j₂ := (hJ'_mem_x a).mp hya
        have hb : b = j₂ := (hJ'_mem_x b).mp hyb
        exact hab (ha.trans hb.symm)
      · exact Set.disjoint_left.mp (hJd hab)
          ((hJ'_mem_ne y hyx a).mp hya) ((hJ'_mem_ne y hyx b).mp hyb)
    have hJ'_cov : (⋃ j, J' j) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hyx : y = x
      · subst hyx
        exact ⟨j₂, (hJ'_mem_x j₂).mpr rfl⟩
      · have hy : y ∈ ⋃ j, J j := by rw [hJc]; trivial
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        exact ⟨j, (hJ'_mem_ne y hyx j).mpr hj⟩
    have hm' : (∑ j : Fin k, ((J' j).ncard - r)) = m := by
      have hcard1 : (J' j₁).ncard = (J j₁).ncard - 1 := by
        simp only [J', ite_true]
        exact Set.ncard_sdiff_singleton_of_mem hx₁
      have hcard2 : (J' j₂).ncard = (J j₂).ncard + 1 := by
        simp only [J', hne12.symm, ite_false, ite_true]
        exact Set.ncard_insert_of_notMem hx₂ (Set.toFinite _)
      have hrest : ∑ j ∈ Finset.univ.erase j₁, ((J' j).ncard - r) =
          ∑ j ∈ Finset.univ.erase j₁, ((J j).ncard - r) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hne1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        by_cases h2 : j = j₂
        · subst h2
          omega
        · simp only [J', hne1, h2, ite_false]
      have hs1 := (Finset.add_sum_erase Finset.univ (fun j => (J' j).ncard - r) (Finset.mem_univ j₁)).symm
      have hs2 := (Finset.add_sum_erase Finset.univ (fun j => (J j).ncard - r) (Finset.mem_univ j₁)).symm
      omega
    exact ih J' hm' hJ'_ind hJ'_disj hJ'_cov

private lemma partition_fin_of_sum_eq {k d : ℕ} (c : Fin k → ℕ)
    (hsum : ∑ j : Fin k, c j = d) :
    ∃ D : Fin k → Set (Fin d),
      (∀ j, (D j).ncard = c j) ∧ Pairwise (Function.onFun Disjoint D) ∧
      (⋃ j, D j) = Set.univ := by
  let S : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, if h : i < k then c ⟨i, h⟩ else 0
  have hS0 : S 0 = 0 := by simp [S]
  have hSsucc : ∀ j : Fin k, S (j.val + 1) = S j.val + c j := by
    intro j
    simp [S, Finset.sum_range_succ, j.isLt]
  have hSk : S k = d := by
    rw [← hsum]
    have h1 := Fin.sum_univ_eq_sum_range (fun i => if h : i < k then c ⟨i, h⟩ else 0) k
    have h2 : (∑ i : Fin k, if h : i.val < k then c ⟨i.val, h⟩ else 0) = ∑ i : Fin k, c i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [i.isLt]
    exact h1.symm.trans h2
  have hSmono : Monotone S := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => Nat.zero_le _)
  let D : Fin k → Set (Fin d) := fun j => {y : Fin d | S j.val ≤ y.val ∧ y.val < S (j.val + 1)}
  refine ⟨D, ?_, ?_, ?_⟩
  · intro j
    let f : Fin (c j) → Fin d := fun t =>
      ⟨S j.val + t.val, by
        have hle : S (j.val + 1) ≤ S k := hSmono (Nat.succ_le_of_lt j.isLt)
        have hsucc := hSsucc j
        omega⟩
    have hrange : Set.range f = D j := by
      ext y
      simp only [Set.mem_range, D, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩
        have hsucc := hSsucc j
        exact ⟨Nat.le_add_right _ _, by dsimp [f]; omega⟩
      · rintro ⟨h1, h2⟩
        have hsucc := hSsucc j
        refine ⟨⟨y.val - S j.val, by omega⟩, Fin.ext ?_⟩
        dsimp [f]
        omega
    have hinj : Function.Injective f := by
      intro t₁ t₂ h
      have hval : S j.val + t₁.val = S j.val + t₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  · intro j₁ j₂ hne
    change Disjoint (D j₁) (D j₂)
    rw [Set.disjoint_left]
    rintro y ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    have hvalne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hvalne with hlt | hgt
    · have := hSmono (show j₁.val + 1 ≤ j₂.val by omega)
      omega
    · have := hSmono (show j₂.val + 1 ≤ j₁.val by omega)
      omega
  · have hcov_aux : ∀ m ≤ k, ∀ v < S m, ∃ (i : ℕ) (hi : i < m), S i ≤ v ∧ v < S (i + 1) := by
      intro m
      induction m with
      | zero => intro _ v hv; omega
      | succ m ih =>
        intro hm v hv
        by_cases hle : S m ≤ v
        · exact ⟨m, Nat.lt_succ_self m, hle, hv⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih (Nat.le_of_succ_le hm) v (by omega)
          exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi, h1, h2⟩ := hcov_aux k le_rfl y.val (by omega)
    exact ⟨⟨i, hi⟩, h1, h2⟩

theorem OMA.solution : OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1_H2_R1.H1 := by
  intro k n d r M _ hndr _ ⟨I₀, hI₀_ind, hI₀_disj, hI₀_cov⟩
  obtain ⟨N, hNE, hNind⟩ := build_matroid (d := d) (r := r) M
  obtain ⟨I, hI_ind, hI_disj, hI_cov, hI_le⟩ :=
    rebalance_partition (r := r) M (by omega) I₀ hI₀_ind hI₀_disj hI₀_cov
  have hsum_I : ∑ j : Fin k, (I j).ncard = n := sum_ncard_eq_of_partition I hI_disj hI_cov
  have hsum_rem : ∑ j : Fin k, (r - (I j).ncard) = d := by
    have hadd : (∑ j : Fin k, (I j).ncard) + (∑ j : Fin k, (r - (I j).ncard)) = k * r := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ j : Fin k, ((I j).ncard + (r - (I j).ncard)) = ∑ _j : Fin k, r :=
        Finset.sum_congr rfl (fun j _ => by have := hI_le j; omega)
      rw [hcongr]
      simp [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨D, hD_card, hD_disj, hD_cov⟩ := partition_fin_of_sum_eq (fun j => r - (I j).ncard) hsum_rem
  let P : Fin k → Set (Fin n ⊕ Fin d) := fun j => (Sum.inl '' I j) ∪ (Sum.inr '' D j)
  refine ⟨N, hNE, hNind, P, ?_, ?_, ?_⟩
  · intro j
    have hpre_l : Sum.inl ⁻¹' P j = I j := by
      ext a
      simp [P]
    have hpre_r : Sum.inr ⁻¹' P j = D j := by
      ext b
      simp [P]
    have hcard_P : (P j).ncard = r := by
      rw [ncard_sum_split, hpre_l, hpre_r, hD_card j]
      have := hI_le j
      omega
    have hP_ind : N.Indep (P j) := (hNind (P j)).mpr ⟨by rw [hpre_l]; exact hI_ind j, by omega⟩
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨hP_ind, fun X hX hPX => ?_⟩
    have hX_le : X.ncard ≤ r := ((hNind X).mp hX).2
    have hEq : P j = X := Set.eq_of_subset_of_ncard_le hPX (by omega) (Set.toFinite X)
    exact hEq.symm.subset
  · intro j₁ j₂ hne
    change Disjoint (P j₁) (P j₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    cases x with
    | inl a =>
      simp only [P, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false] at hx₁ hx₂
      exact Set.disjoint_left.mp (hI_disj hne) hx₁ hx₂
    | inr b =>
      simp only [P, Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or] at hx₁ hx₂
      exact Set.disjoint_left.mp (hD_disj hne) hx₁ hx₂
  · rw [hNE]
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with
    | inl a =>
      have ha : a ∈ ⋃ j, I j := by rw [hI_cov]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      exact ⟨j, Or.inl ⟨a, hj, rfl⟩⟩
    | inr b =>
      have hb : b ∈ ⋃ j, D j := by rw [hD_cov]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
      exact ⟨j, Or.inr ⟨b, hj, rfl⟩⟩
