import OMAStatements.S_mo_335360_c2

open scoped Classical Pointwise
open MulAction Finset Subgroup

namespace FrobeniusCount

-- 按轨道求和。若每点的权重都是其稳定子阶的倍数，则每条轨道贡献群阶的倍数。
private theorem orbit_dvd (A X : Type) [Group A] [Finite A] [Fintype X] [MulAction A X]
    (f : X → ℕ) (hi : ∀ a : A, ∀ x, f (a • x) = f x)
    (hd : ∀ x, Nat.card (stabilizer A x) ∣ f x) :
    Nat.card A ∣ ∑ x, f x := by
  let := Fintype.ofFinite (orbitRel.Quotient A X)
  let : ∀ w : orbitRel.Quotient A X, Fintype (orbit A w.out) :=
    fun _ => Fintype.ofFinite _
  rw [← (selfEquivSigmaOrbits A X).symm.sum_comp f, Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro w _
  change Nat.card A ∣ ∑ x : orbit A w.out, f x.val
  have he (x : orbit A w.out) : f x.val = f w.out := by
    obtain ⟨a, ha⟩ := x.property
    rw [← ha, hi]
  simp only [he, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card,
    ← Nat.card_congr (orbitProdStabilizerEquivGroup A w.out), Nat.card_prod]
  exact Nat.mul_dvd_mul_left _ (hd w.out)

variable {G : Type} [Group G]

private def liftSet (K : Subgroup G) (T : Set (G ⧸ K)) : Set G :=
  (QuotientGroup.mk ⁻¹' T : Set G)⁻¹

private theorem lift_card (K : Subgroup G) (T : Set (G ⧸ K)) :
    (liftSet K T).ncard = Nat.card K * T.ncard := by
  rw [liftSet, Set.ncard_inv, ← Nat.card_coe_set_eq,
    Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K T), Nat.card_prod]
  rfl

private theorem lift_iff (K : Subgroup G) (S : Set G) :
    K ≤ stabilizer G S ↔ ∃ T, liftSet K T = S := by
  constructor
  · intro hs
    refine ⟨QuotientGroup.mk '' S⁻¹, ?_⟩
    ext x
    change (∃ y, y⁻¹ ∈ S ∧ (QuotientGroup.mk y : G ⧸ K) = QuotientGroup.mk x⁻¹) ↔ x ∈ S
    constructor
    · rintro ⟨y, hy, e⟩
      have h := QuotientGroup.eq.mp e
      have he := (mem_stabilizer_set.mp (hs h)) x
      simpa only [smul_eq_mul, mul_assoc, inv_mul_cancel, mul_one, hy, true_iff] using he
    · exact fun hx => ⟨x⁻¹, by simpa using hx, rfl⟩
  · rintro ⟨T, rfl⟩ a ha
    refine mem_stabilizer_set.mpr fun b => ?_
    change (QuotientGroup.mk (a * b)⁻¹ : G ⧸ K) ∈ T ↔ QuotientGroup.mk b⁻¹ ∈ T
    rw [mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (K.inv_mem ha)]

private theorem stab_dvd (S : Set G) : Nat.card (stabilizer G S) ∣ S.ncard := by
  obtain ⟨T, h⟩ := (lift_iff (stabilizer G S) S).mp le_rfl
  exact ⟨T.ncard, (congrArg Set.ncard h).symm.trans (lift_card _ _)⟩

private theorem sum_pred {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (∑ x, if p x then 1 else 0) = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

variable [Fintype G]

-- 对商集的子集取逆像再取逆，得到所有由 K 固定的子集。
private theorem fixed_sum (K : Subgroup G) (n : ℕ) :
    (∑ S : Set G, if S.ncard = n ∧ K ≤ stabilizer G S then 1 else 0) =
    if Nat.card K ∣ n then (Nat.card G / Nat.card K).choose (n / Nat.card K) else 0 := by
  have hk : 0 < Nat.card K := Nat.card_pos
  by_cases h : Nat.card K ∣ n
  · rw [if_pos h, sum_pred]
    let D := {T : Set (G ⧸ K) | T ⊆ Set.univ ∧ T.ncard = n / Nat.card K}
    have hi : Function.Injective (liftSet K) := by
      intro T U e
      apply Set.preimage_injective.mpr QuotientGroup.mk_surjective
      exact inv_injective e
    have he : {S : Set G | S.ncard = n ∧ K ≤ stabilizer G S} = liftSet K '' D := by
      ext S
      constructor
      · rintro ⟨hn, hs⟩
        obtain ⟨T, rfl⟩ := (lift_iff K S).mp hs
        exact ⟨T, ⟨Set.subset_univ _, by rw [← hn, lift_card, Nat.mul_div_cancel_left _ hk]⟩, rfl⟩
      · rintro ⟨T, ⟨_, ht⟩, rfl⟩
        exact ⟨by rw [lift_card, ht, Nat.mul_div_cancel' h], (lift_iff K _).mpr ⟨T, rfl⟩⟩
    change {S : Set G | S.ncard = n ∧ K ≤ stabilizer G S}.ncard = _
    rw [he, Set.ncard_image_of_injective _ hi]
    have heq : Nat.card G / Nat.card K = Nat.card (G ⧸ K) := by
      rw [← K.card_mul_index, Nat.mul_div_cancel_left _ hk, K.index_eq_card]
    rw [heq, ← Set.ncard_univ (α := G ⧸ K)]
    exact Set.ncard_powerset_ncard (Set.finite_univ) _
  · rw [if_neg h]
    apply sum_eq_zero
    intro S _
    apply if_neg
    rintro ⟨rfl, hs⟩
    exact h ((card_dvd_of_le hs).trans (stab_dvd S))

omit [Fintype G] in
private theorem card_stab_smul (a : G) (S : Set G) :
    Nat.card (stabilizer G (a • S)) = Nat.card (stabilizer G S) :=
  (Nat.card_congr (stabilizerEquivStabilizer (show a • S = a • S from rfl)).toEquiv).symm

omit [Fintype G] in
private theorem norm_iff (H : Subgroup G) (a : normalizer (H : Set G)) (S : Set G) :
    H ≤ stabilizer G ((a : G) • S) ↔ H ≤ stabilizer G S := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  constructor
  · intro h g hg
    have hh := h ((mem_normalizer_iff.mp a.property g).mp hg)
    change MulAut.conj (a : G) g ∈ _ at hh
    rwa [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at hh
  · intro h g hg
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    apply h
    simpa using (mem_normalizer_iff.mp (a⁻¹).property g).mp hg

private theorem norm_dvd (H : Subgroup G) (n : ℕ) :
    Nat.card G ∣ (normalizer (H : Set G)).index *
      ∑ S : Set G, if S.ncard = n ∧ H ≤ stabilizer G S then Nat.card (stabilizer G S) else 0 := by
  let N := normalizer (H : Set G)
  rw [← N.index_mul_card]
  apply Nat.mul_dvd_mul_left
  apply orbit_dvd N
  · intro a S
    change (if ((a : G) • S).ncard = n ∧ H ≤ stabilizer G ((a : G) • S)
      then Nat.card (stabilizer G ((a : G) • S)) else 0) = _
    rw [norm_iff H a, Set.ncard_smul_set, card_stab_smul]
  · intro S
    split
    · exact (stabilizer G S).card_comap_dvd_of_injective N.subtype N.subtype_injective
    · exact dvd_zero _

variable (C : Type) [CommGroup C] [Fintype C] [IsCyclic C]

-- 在循环群中，给定阶 q 的子群包含在 L 中当且仅当 q 整除 |L|。
private theorem cyclic_sum (q n : ℕ) (hq : q ∣ Nat.card C) :
    (∑ S : Set C, if S.ncard = n ∧ q ∣ Nat.card (stabilizer C S) then 1 else 0) =
    if q ∣ n then (Nat.card C / q).choose (n / q) else 0 := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
  let K := zpowers (a ^ (Nat.card C / q))
  have hk : Nat.card K = q := by
    unfold K
    rw [Nat.card_zpowers, ← ha]
    exact orderOf_pow_orderOf_div (by rw [ha]; exact Nat.card_pos.ne') (by rwa [ha])
  have he (L : Subgroup C) : q ∣ Nat.card L ↔ K ≤ L := by
    constructor
    · intro h
      have hi : L.index ∣ Nat.card C / q := by
        have heq : Nat.card C / Nat.card L = L.index := by
          rw [← L.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
        exact heq ▸ Nat.div_dvd_div_left (card_subgroup_dvd_card L) h
      obtain ⟨k, hk'⟩ := hi
      apply zpowers_le.mpr
      rw [hk', pow_mul]
      exact L.pow_mem (L.pow_index_mem a) k
    · intro h
      rw [← hk]
      exact card_dvd_of_le h
  have hf := fixed_sum K n
  rw [hk] at hf
  refine Eq.trans ?_ hf
  apply sum_congr rfl
  intro S _
  simp only [he]

private noncomputable def count (H : Subgroup G) (m : ℕ) : ℕ :=
  Nat.card {g : G // Nat.card (H ⊔ zpowers g : Subgroup G) ∣ m}

-- 固定 g 时，两边都是某个固定阶子群所固定的 n 元子集数。
-- 交换求和次序，一边出现原群的稳定子，另一边出现待求的计数函数。
private theorem transfer_sum (hc : Nat.card C = Nat.card G) (H : Subgroup G) (n : ℕ) :
    (∑ S : Set G, if S.ncard = n ∧ H ≤ stabilizer G S then Nat.card (stabilizer G S) else 0) =
    ∑ S : Set C, if S.ncard = n then count H (Nat.card (stabilizer C S)) else 0 := by
  calc
    _ = ∑ S : Set G, ∑ g : G,
        if S.ncard = n ∧ H ⊔ zpowers g ≤ stabilizer G S then 1 else 0 := by
      apply sum_congr rfl
      intro S _
      by_cases h : S.ncard = n ∧ H ≤ stabilizer G S
      · simp only [h.1, sup_le_iff, h.2, zpowers_le, true_and, if_true]
        rw [sum_pred]
      · simp only [sup_le_iff, ← and_assoc, h, false_and, if_false, sum_const_zero]
    _ = ∑ S : Set C, ∑ g : G,
        if S.ncard = n ∧ Nat.card (H ⊔ zpowers g : Subgroup G) ∣ Nat.card (stabilizer C S)
          then 1 else 0 := by
      rw [sum_comm, sum_comm (s := (univ : Finset (Set C)))]
      apply sum_congr rfl
      intro g _
      rw [fixed_sum, cyclic_sum C _ n (by rw [hc]; exact card_subgroup_dvd_card _), hc]
    _ = _ := by
      apply sum_congr rfl
      intro S _
      by_cases h : S.ncard = n
      · simp only [h, true_and, if_true, count, sum_pred]
      · simp [h]

-- 将稳定子阶小于 n 的项合并为余项。它们在每条轨道上的和由归纳假设控制。
private theorem induction_step (hc : Nat.card C = Nat.card G) (H : Subgroup G) (n : ℕ)
    (hn : n ∣ Nat.card G)
    (ih : ∀ m < n, m ∣ Nat.card G → m ∣ (normalizer (H : Set G)).index * count H m) :
    n ∣ (normalizer (H : Set G)).index * count H n := by
  let F (m : ℕ) := (normalizer (H : Set G)).index * count H m
  let d (S : Set C) := Nat.card (stabilizer C S)
  have hn' : n ∣ Nat.card C := hc.symm ▸ hn
  have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hn Nat.card_pos
  have htotal : Nat.card C ∣ ∑ S : Set C, if S.ncard = n then F (d S) else 0 := by
    have h := norm_dvd H n
    rw [transfer_sum C hc, Finset.mul_sum] at h
    simp only [mul_ite, mul_zero] at h
    rw [hc]
    exact h
  let R (S : Set C) := if S.ncard = n ∧ d S < n then F (d S) else 0
  have hR : Nat.card C ∣ ∑ S, R S := by
    apply orbit_dvd C
    · intro a S
      simp only [R, d, Set.ncard_smul_set, card_stab_smul]
    · intro S
      unfold R
      split
      · rename_i h
        exact ih (d S) h.2 (by rw [← hc]; exact card_subgroup_dvd_card _)
      · exact dvd_zero _
  -- 阶为 n 的稳定子对应恰好 |C| / n 个子集，每个都是同一子群的陪集。
  have htop : (∑ S : Set C, if S.ncard = n ∧ n ∣ d S then 1 else 0) = Nat.card C / n := by
    have h := cyclic_sum C n n hn'
    rw [if_pos (dvd_refl _), Nat.div_self hnpos, Nat.choose_one_right] at h
    exact h
  have hsplit : (∑ S : Set C, if S.ncard = n then F (d S) else 0) =
      Nat.card C / n * F n + ∑ S, R S := by
    rw [← htop, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    by_cases hs : S.ncard = n
    · have hd : d S ∣ n := hs ▸ stab_dvd S
      rcases (Nat.le_of_dvd hnpos hd).eq_or_lt with he | hl
      · simp [R, hs, he]
      · have hnd : ¬ n ∣ d S := fun h => hl.not_ge (Nat.le_of_dvd (show 0 < d S from Nat.card_pos) h)
        simp [R, hs, hl, hnd]
    · simp [R, hs]
  rw [hsplit] at htotal
  have hmain := (Nat.dvd_add_iff_left hR).mpr htotal
  have hmul := Nat.div_mul_cancel hn'
  have hpos : 0 < Nat.card C / n := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hn') hnpos
  apply Nat.dvd_of_mul_dvd_mul_left hpos
  rw [hmul]
  exact hmain

private theorem full_count (hc : Nat.card C = Nat.card G) (H : Subgroup G) (n : ℕ)
    (hn : n ∣ Nat.card G) :
    n ∣ (normalizer (H : Set G)).index * count H n := by
  induction n using Nat.strong_induction_on with
  | h n ih => exact induction_step C hc H n hn ih

end FrobeniusCount

theorem OMA.solution : type_of% @OMA.S_mo_335360_c2.main := by
  intro G _ _ H n hn
  let _ := Fintype.ofFinite G
  let _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let C := Multiplicative (ZMod (Nat.card G))
  have hc : Nat.card C = Nat.card G :=
    (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod _)
  exact FrobeniusCount.full_count C hc H n hn

