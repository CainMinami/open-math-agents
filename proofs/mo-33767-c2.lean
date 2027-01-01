import OMAStatements.S_mo_33767_c2

namespace OMA.S_mo_33767_c2

open Subgroup

private lemma class_eq {G K : Type} [Group G] [Group K] (e : G ≃* K) :
    isoClass G = isoClass K := by
  ext X
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

private lemma equiv_of_class_eq {G K : Type} [Group G] [Group K]
    (h : isoClass G = isoClass K) : Nonempty (G ≃* K) := by
  change GrpCat.of K ∈ isoClass G
  rw [h]
  exact ⟨MulEquiv.refl K⟩

private lemma finite_classes (n : ℕ) : (classes n).Finite := by
  let table (L : Group (Fin n)) : Fin n → Fin n → Fin n := L.mul
  let : Finite (Group (Fin n)) := Finite.of_injective table (fun _ _ h => Group.ext h)
  let f (L : Group (Fin n)) : Set GrpCat.{0} := @isoClass (Fin n) L
  apply (Set.finite_range f).subset
  rintro C ⟨G, hG, h, rfl⟩
  let e := (Finite.equivFinOfCardEq h).symm
  refine ⟨e.group, ?_⟩
  let : Group (Fin n) := e.group
  exact class_eq (G := Fin n) (K := G) e.mulEquiv

private lemma count_pos {n : ℕ} (hn : 0 < n) : 0 < (classes n).ncard := by
  let : NeZero n := ⟨hn.ne'⟩
  apply (Set.ncard_pos (finite_classes n)).mpr
  exact ⟨_, GrpCat.of (Multiplicative (ZMod n)), inferInstance, Nat.card_zmod n, rfl⟩

private lemma rep_spec {n : ℕ} (A : ↥(classes n)) :
    Finite (rep A) ∧ Nat.card (rep A) = n ∧ isoClass (rep A) = A.val :=
  Classical.choose_spec A.property

private lemma representative (G : Type) [Group G] [Finite G] {n : ℕ} (h : Nat.card G = n) :
    ∃ A : ↥(classes n), Nonempty (G ≃* rep A) := by
  let A : ↥(classes n) := ⟨isoClass G, GrpCat.of G, inferInstance, h, rfl⟩
  exact ⟨A, equiv_of_class_eq (rep_spec A).2.2.symm⟩

private lemma product_mem {U V : Type} [Group U] [Group V] [Finite U] [Finite V]
    {a b : ℕ} (hu : Nat.card U = a) (hv : Nat.card V = b) (φ : V →* MulAut U) :
    isoClass (SemidirectProduct U V φ) ∈ products a b := by
  obtain ⟨A, ⟨e⟩⟩ := representative U hu
  obtain ⟨B, ⟨f⟩⟩ := representative V hv
  exact Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨B,
    ⟨_, (class_eq (SemidirectProduct.congr' (φ₁ := φ) e f)).symm⟩⟩⟩

private lemma split_forward {n : ℕ} (hn : 0 < n) : hallClasses n ⊆ splitClasses n := by
  rintro _ ⟨G, hG, h, rfl, H, hN, ha, hb, hc⟩
  have hp : (Nat.card H, H.index) ∈ splits n :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨H.card_mul_index.trans h, hn.ne'⟩, ha, hb, hc⟩
  obtain ⟨K, hk⟩ := exists_right_complement'_of_coprime hc
  refine Set.mem_iUnion₂.mpr ⟨_, hp, ?_⟩
  rw [← class_eq (SemidirectProduct.mulEquivSubgroup hk)]
  exact product_mem rfl hk.symm.index_eq_card.symm _

private lemma split_backward {n : ℕ} : splitClasses n ⊆ hallClasses n := by
  intro C h
  obtain ⟨⟨a,b⟩, hp, hC⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨hprod, ha, hb, hc⟩ := Finset.mem_filter.mp hp
  have hab : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hprod).1
  obtain ⟨A, hA⟩ := Set.mem_iUnion.mp hC
  obtain ⟨B, φ, rfl⟩ := Set.mem_iUnion.mp hA
  let S := SemidirectProduct (rep A) (rep B) φ
  let f : S →* rep B := SemidirectProduct.rightHom
  have hs : Nat.card S = n := by
    rw [SemidirectProduct.card, (rep_spec A).2.1, (rep_spec B).2.1, hab]
  have hi : f.ker.index = b := by
    rw [index_ker, MonoidHom.range_eq_top.mpr
      (show Function.Surjective f from SemidirectProduct.rightHom_surjective),
      card_top, (rep_spec B).2.1]
  have hk : Nat.card f.ker = a := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < b from lt_trans Nat.zero_lt_one hb)
    have hm := f.ker.card_mul_index
    rw [hi, hs] at hm
    exact hm.trans hab.symm
  have hn : 0 < n := hab ▸ Nat.mul_pos (lt_trans Nat.zero_lt_one ha) (lt_trans Nat.zero_lt_one hb)
  have : Finite S := Nat.finite_of_card_ne_zero (hs.trans_ne hn.ne')
  refine ⟨GrpCat.of S, inferInstance, hs, rfl, f.ker, inferInstance, ?_⟩
  change 1 < Nat.card f.ker ∧ 1 < f.ker.index ∧ Nat.Coprime (Nat.card f.ker) f.ker.index
  rw [hk, hi]
  exact ⟨ha, hb, hc⟩

private lemma double_card {G : Type} [Group G] [Finite G] {H K : Subgroup G}
    (hlt : H < K) : Nat.card H * 2 ≤ Nat.card K := by
  obtain ⟨k, hk⟩ := card_dvd_of_le hlt.le
  have h2 : 2 ≤ k := by
    by_contra! h
    have hle : Nat.card K ≤ Nat.card H := by
      rw [hk]
      simpa using Nat.mul_le_mul_left (Nat.card H) (show k ≤ 1 by omega)
    exact hlt.ne (eq_of_le_of_card_ge hlt.le hle)
  exact (Nat.mul_le_mul_left _ h2).trans_eq hk.symm

/-- 每次加入生成子群外的元素，其阶至少翻倍。 -/
private lemma small_generators (G : Type) [Group G] [Finite G] :
    ∃ s : Finset G, closure (s : Set G) = ⊤ ∧ s.card ≤ Nat.log 2 (Nat.card G) := by
  classical
  let _ := Fintype.ofFinite G
  let good (s : Finset G) := 2 ^ s.card ≤ Nat.card (closure (s : Set G))
  have he : good ∅ := by simp [good]
  obtain ⟨s, hs, hmax⟩ := (Finset.univ.filter good).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  have hpow : 2 ^ s.card ≤ Nat.card (closure (s : Set G)) := (Finset.mem_filter.mp hs).2
  refine ⟨s, ?_, Nat.le_log_of_pow_le (by decide) (hpow.trans (card_le_card_group _))⟩
  by_contra h
  obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr h)
  have hxs : x ∉ s := fun hmem => hx (subset_closure hmem)
  have hlt : closure (s : Set G) < closure (↑(insert x s) : Set G) := by
    rw [Finset.coe_insert]
    exact lt_of_le_not_ge (closure_mono (Set.subset_insert x _))
      (fun hle => hx (hle (subset_closure (Set.mem_insert x _))))
  have ht : good (insert x s) := by
    unfold good
    rw [Finset.card_insert_of_notMem hxs, pow_succ]
    exact (Nat.mul_le_mul_right 2 hpow).trans (double_card hlt)
  have hi := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  rw [Finset.card_insert_of_notMem hxs] at hi
  exact Nat.not_succ_le_self _ hi

/-- 记录每个补群生成元在每个核生成元上的作用。 -/
private lemma action_bound (U V : Type) [Group U] [Group V] [Finite U] [Finite V] :
    (Set.range fun φ : V →* MulAut U => isoClass (SemidirectProduct U V φ)).ncard ≤
      Nat.card U ^ (Nat.log 2 (Nat.card U) * Nat.log 2 (Nat.card V)) := by
  obtain ⟨s, hs, hsc⟩ := small_generators U
  obtain ⟨t, ht, htc⟩ := small_generators V
  let record (φ : V →* MulAut U) (z : ↥s × ↥t) := φ z.2.val z.1.val
  have inj : Function.Injective record := by
    intro φ ψ h
    apply MonoidHom.eq_of_eqOn_dense ht
    intro v hv
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense hs
    intro u hu
    exact congrFun h (⟨u, hu⟩, ⟨v, hv⟩)
  have : Finite (V →* MulAut U) := Finite.of_injective record inj
  rw [← Nat.card_coe_set_eq]
  refine (Finite.card_range_le _).trans ((Nat.card_le_card_of_injective record inj).trans ?_)
  rw [Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card (α := ↥s),
    Nat.card_eq_fintype_card (α := ↥t), Fintype.card_coe, Fintype.card_coe]
  exact Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul hsc htc)

private lemma union_bound {ι α : Type*} [Fintype ι] (s : ι → Set α) (k : ℕ)
    (h : ∀ i, (s i).ncard ≤ k) : (⋃ i, s i).ncard ≤ Nat.card ι * k := by
  refine (Set.ncard_iUnion_le_of_fintype s).trans ?_
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

private lemma products_bound (a b : ℕ) :
    (products a b).ncard ≤ (classes a).ncard * (classes b).ncard *
      a ^ (Nat.log 2 a * Nat.log 2 b) := by
  let _ := (finite_classes a).fintype
  let _ := (finite_classes b).fintype
  rw [mul_assoc, ← Nat.card_coe_set_eq (classes a), ← Nat.card_coe_set_eq (classes b)]
  unfold products
  apply union_bound
  intro A
  apply union_bound
  intro B
  have := (rep_spec A).1
  have := (rep_spec B).1
  have h := action_bound (rep A) (rep B)
  rw [(rep_spec A).2.1, (rep_spec B).2.1] at h
  exact h

private lemma upper (n : ℕ) :
    (splitClasses n).ncard ≤ ∑ p ∈ splits n,
      (classes p.1).ncard * (classes p.2).ncard * p.1 ^ (Nat.log 2 p.1 * Nat.log 2 p.2) :=
  ((splits n).set_ncard_biUnion_le (fun p => products p.1 p.2)).trans
    (Finset.sum_le_sum fun p _ => products_bound p.1 p.2)

/-- 互素性强迫第一个因子到另一侧第二个因子的同态为平凡同态。 -/
private lemma recover_left {U V U' V' : Type} [Group U] [Group V] [Group U'] [Group V']
    [Finite U'] (e : U × V ≃* U' × V') (hu : Nat.card U = Nat.card U')
    (hc : Nat.Coprime (Nat.card U) (Nat.card V')) : Nonempty (U ≃* U') := by
  let f := e.toMonoidHom.comp (MonoidHom.inl U V)
  let g := (MonoidHom.snd U' V').comp f
  have trivial_snd (x : U) : (f x).2 = 1 := by
    change g x = 1
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc
      ((orderOf_map_dvd g x).trans (_root_.orderOf_dvd_natCard x))
      (_root_.orderOf_dvd_natCard (g x)))
  let l := (MonoidHom.fst U' V').comp f
  have inj : Function.Injective l := by
    intro x y he
    have hxy : f x = f y := Prod.ext he ((trivial_snd x).trans (trivial_snd y).symm)
    exact congrArg Prod.fst (e.injective hxy)
  exact ⟨MulEquiv.ofBijective l ((Nat.bijective_iff_injective_and_card l).mpr ⟨inj, hu⟩)⟩

private lemma pair_inj {a b : ℕ} (hc : a.Coprime b) :
    Function.Injective (fun z : ↥(classes a) × ↥(classes b) =>
      isoClass (rep z.1 × rep z.2)) := by
  rintro ⟨A,B⟩ ⟨C,D⟩ he
  obtain ⟨e⟩ := equiv_of_class_eq he
  have : Finite (rep C) := (rep_spec C).1
  have : Finite (rep D) := (rep_spec D).1
  obtain ⟨u⟩ := recover_left e ((rep_spec A).2.1.trans (rep_spec C).2.1.symm)
    (by rw [(rep_spec A).2.1, (rep_spec D).2.1]; exact hc)
  obtain ⟨v⟩ := recover_left ((MulEquiv.prodComm.trans e).trans MulEquiv.prodComm)
    ((rep_spec B).2.1.trans (rep_spec D).2.1.symm)
    (by rw [(rep_spec B).2.1, (rep_spec C).2.1]; exact hc.symm)
  apply Prod.ext
  · exact Subtype.ext ((rep_spec A).2.2.symm.trans ((class_eq u).trans (rep_spec C).2.2))
  · exact Subtype.ext ((rep_spec B).2.2.symm.trans ((class_eq v).trans (rep_spec D).2.2))

private lemma hall_subset (n : ℕ) : hallClasses n ⊆ classes n := by
  rintro C ⟨G, hf, hg, he, _⟩
  exact ⟨G, hf, hg, he⟩

private lemma lower {n : ℕ} (p : ℕ × ℕ) (hp : p ∈ splits n) :
    (classes p.1).ncard * (classes p.2).ncard ≤ (hallClasses n).ncard := by
  have hc := (Finset.mem_filter.mp hp).2.2.2
  have : Finite ↥(hallClasses n) := ((finite_classes n).subset (hall_subset n)).to_subtype
  have hmem (z : ↥(classes p.1) × ↥(classes p.2)) :
      isoClass (rep z.1 × rep z.2) ∈ hallClasses n := by
    apply split_backward
    refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
    exact Set.mem_iUnion.mpr ⟨z.1, Set.mem_iUnion.mpr ⟨z.2,
      ⟨1, class_eq SemidirectProduct.mulEquivProd⟩⟩⟩
  let F (z : ↥(classes p.1) × ↥(classes p.2)) : ↥(hallClasses n) := ⟨_, hmem z⟩
  have hi : Function.Injective F := fun _ _ h => pair_inj hc (congrArg Subtype.val h)
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective F hi

private lemma exponent_bound {a b n : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a * b = n) :
    Nat.log 2 a * Nat.log 2 b ≤ (Nat.log 2 n) ^ 2 / 4 := by
  have hsum : Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self 2 (Nat.zero_lt_one.trans ha).ne')
      (Nat.pow_log_le_self 2 (Nat.zero_lt_one.trans hb).ne')).trans_eq hab
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  refine le_trans ?_ (Nat.pow_le_pow_left hsum 2)
  nlinarith [sq_nonneg ((Nat.log 2 a : ℤ) - (Nat.log 2 b : ℤ))]

private lemma uniform_upper {n : ℕ} (hn : 0 < n) :
    (splitClasses n).ncard ≤ maxPairs n * n ^ ((Nat.log 2 n) ^ 2 / 4 + 1) := by
  have hs : (splits n).card ≤ n := by
    refine (Finset.card_le_card (Finset.filter_subset _ n.divisorsAntidiagonal)).trans ?_
    rw [← Nat.map_div_right_divisors, Finset.card_map]
    exact Nat.card_divisors_le_self _
  let d := (Nat.log 2 n) ^ 2 / 4
  refine (upper n).trans ?_
  calc
    _ ≤ ∑ _p ∈ splits n, maxPairs n * n ^ d := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hm, ha, hb, _⟩ := Finset.mem_filter.mp hp
      have he := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have hl := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hm)
      exact Nat.mul_le_mul (Finset.le_sup (f := fun q : ℕ × ℕ =>
        (classes q.1).ncard * (classes q.2).ncard) hp)
          ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hn (exponent_bound ha hb he)))
    _ = (splits n).card * (maxPairs n * n ^ d) := by simp
    _ ≤ n * (maxPairs n * n ^ d) := Nat.mul_le_mul_right _ hs
    _ = maxPairs n * n ^ (d + 1) := by rw [pow_succ]; ac_rfl

/-- 把每个 n 阶群与 n+1 阶循环群作直积，得到阶数至多为 n³ 的群。 -/
private lemma count_embed {n : ℕ} (hn : 2 ≤ n) :
    (classes n).ncard ≤ (hallClasses (n * (n+1))).ncard := by
  have hp : (n,n+1) ∈ splits (n * (n+1)) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨rfl, by positivity⟩, hn, ?_, ?_⟩
    · change 1 < n + 1
      omega
    · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact (Nat.le_mul_of_pos_right _ (count_pos (Nat.succ_pos n))).trans (lower _ hp)

private lemma transfer (k : ℕ) :
    growthBound (fun n => (hallClasses n).ncard) k ↔
    growthBound (fun n => (classes n).ncard) k := by
  constructor
  · rintro ⟨C,N,h⟩
    refine ⟨3 * C * 6 ^ k, max N 2, ?_⟩
    intro n hn
    obtain ⟨hN, h2⟩ := max_le_iff.mp hn
    have hpos : 0 < n := by omega
    have hbig : N ≤ n * (n + 1) := hN.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hpoly : n * (n + 1) ≤ n ^ 3 := by
      rw [pow_succ', sq]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    have hlog : Nat.log 2 (n * (n+1)) ≤ 6 * Nat.log 2 n := by
      have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hp : n ^ 3 < 2 ^ ((Nat.log 2 n).succ * 3) := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left hpow (by decide)
      have hlt := Nat.log_lt_of_lt_pow (by positivity : n * (n+1) ≠ 0) (hpoly.trans_lt hp)
      have := Nat.log_pos (by decide : 1 < 2) h2
      omega
    refine (count_embed h2).trans ((h _ hbig).trans ?_)
    calc
      _ ≤ (n ^ 3) ^ (C * (6 * Nat.log 2 n) ^ k) :=
        (Nat.pow_le_pow_left hpoly _).trans
          (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog k)))
      _ = n ^ (3 * C * 6 ^ k * Nat.log 2 n ^ k) := by
        rw [← pow_mul, mul_pow]
        congr 1
        ac_rfl
  · rintro ⟨C,N,h⟩
    exact ⟨C,N,fun n hn =>
      (Set.ncard_le_ncard (hall_subset n) (finite_classes n)).trans (h n hn)⟩

private lemma prime_zero {p : ℕ} (hp : p.Prime) : fraction p = 0 := by
  have hempty : hallClasses p = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨G, hf, hg, _, H, _, ha, hb, _⟩
    have he := H.card_mul_index.trans hg
    have hd : Nat.card H ∣ p := ⟨_, he.symm⟩
    have heq := (hp.dvd_iff_eq ha.ne').mp hd
    have h1 : H.index = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card H from Nat.zero_lt_one.trans ha)
      rw [he, mul_one, heq]
    exact hb.ne' h1
  simp [fraction, hempty]

private lemma twice_prime_one {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : fraction (p * 2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he : hallClasses (p * 2) = classes (p * 2) := by
    refine Set.Subset.antisymm (hall_subset _) ?_
    rintro _ ⟨G, hf, hg, rfl⟩
    obtain ⟨H, hh⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 1)
      (by rw [pow_one, hg]; exact dvd_mul_right _ _)
    rw [pow_one] at hh
    have hi : H.index = 2 := by
      have hm := H.card_mul_index.trans hg
      rw [hh] at hm
      exact Nat.eq_of_mul_eq_mul_left hp.pos hm
    refine ⟨G, hf, hg, rfl, H, normal_of_index_eq_two hi, ?_⟩
    rw [hh, hi]
    exact ⟨hp.one_lt, by decide, Nat.coprime_two_right.mpr (hp.odd_of_ne_two h2.ne')⟩
  rw [fraction, he]
  exact div_self (Nat.cast_ne_zero.mpr (count_pos (Nat.mul_pos hp.pos (by decide : 0 < 2))).ne')

end OMA.S_mo_33767_c2

open OMA.S_mo_33767_c2

theorem OMA.solution : type_of% @OMA.S_mo_33767_c2.main := by
  constructor
  · intro n hn
    have hc := Set.Subset.antisymm (split_forward hn) split_backward
    refine ⟨finite_classes n, count_pos hn, hc, ?_, lower, ?_, ?_, ?_⟩
    · rw [fraction, hc]
    · exact Finset.sup_le (fun p hp => lower p hp)
    · rw [hc]
      exact uniform_upper hn
    · rw [hc]
      exact upper n
  · refine ⟨transfer, ?_⟩
    intro N
    obtain ⟨p, hN, hp⟩ := Nat.exists_infinite_primes (N + 3)
    exact ⟨p, p * 2, by omega, by omega, prime_zero hp, twice_prime_one hp (by omega)⟩
