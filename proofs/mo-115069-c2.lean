import OMAStatements.S_mo_115069_c2

namespace OMA.S_mo_115069_c2

open Finset Module

/- 取一组行基。在基行上修正指定的权重 w，使它消去所有列。
   另取非零的 g 同时消去各列且在基行上为零。 -/
private lemma weights {I J : Type} [Fintype I] [Fintype J]
    (v : I → J → ℝ) (w : I → ℝ) (h : 2 * Fintype.card J < Fintype.card I) :
    ∃ f g : I → ℝ, (∀ j, ∑ i, f i * v i j = 0) ∧ (∀ j, ∑ i, g i * v i j = 0) ∧
      g ≠ 0 ∧ ∀ i, f i = w i ∨ g i = 0 := by
  classical
  obtain ⟨K, a, ha, he, hi⟩ := exists_linearIndependent' ℝ v
  let := Fintype.ofInjective a ha
  have hc := hi.fintype_card_le_finrank
  rw [finrank_pi] at hc
  have hm : ∑ i, w i • v i ∈ Submodule.span ℝ (Set.range (v ∘ a)) := by
    rw [he, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨w, rfl⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  let L : (I → ℝ) →ₗ[ℝ] ((J → ℝ) × (K → ℝ)) :=
    { toFun := fun g => (∑ i, g i • v i, g ∘ a)
      map_add' := by intros; simp [add_smul, sum_add_distrib, Function.comp_def]; rfl
      map_smul' := by intros; simp [mul_smul, Finset.smul_sum, Function.comp_def]; rfl }
  have hl : finrank ℝ ((J → ℝ) × (K → ℝ)) < finrank ℝ (I → ℝ) := by
    rw [finrank_prod, finrank_pi, finrank_pi, finrank_pi]
    omega
  obtain ⟨g, hg, hne⟩ := (Submodule.ne_bot_iff L.ker).mp
    (LinearMap.ker_ne_bot_of_finrank_lt hl)
  have hz : (∑ i, g i • v i, g ∘ a) = ((0 : J → ℝ), (0 : K → ℝ)) :=
    LinearMap.mem_ker.mp hg
  refine ⟨fun i => w i - ∑ k, if a k = i then d k else 0, g, ?_, ?_, hne, ?_⟩
  · intro j
    simp only [sub_mul, sum_sub_distrib, Finset.sum_mul]
    rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset K))]
    have hj := congrFun hd j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hj
    simp [ite_mul, hj]
  · intro j
    simpa using congrFun (congrArg Prod.fst hz) j
  · intro i
    by_cases hx : ∃ k, a k = i
    · obtain ⟨k, rfl⟩ := hx
      exact Or.inr (congrFun (congrArg Prod.snd hz) k)
    · push Not at hx
      left
      simp [hx]

variable {α : Type} [DecidableEq α]

private def low (U : Finset α) :=
  (range (U.card / 3 + 1)).biUnion fun j => U.powersetCard j

private lemma low_card (U : Finset α) :
    (low U).card ≤ ∑ j ∈ range (U.card / 3 + 1), U.card.choose j := by
  unfold low
  exact card_biUnion_le.trans (by simp)

private def bit (A : Finset α) (i : α) : ℝ := if i ∈ A then 1 else 0

private def fac (A B C : Finset α) (i : α) : ℝ := 2 - bit A i - bit B i - bit C i

private def vanish {I : Type} [Fintype I] (U : Finset α) (a : I → Finset α)
    (f : I → ℝ) : Prop :=
  ∀ P : Finset α, P ⊆ U → P.card ≤ U.card / 3 → ∑ i, f i * ∏ t ∈ P, bit (a i) t = 0

/- 逐点展开乘积。P,Q,R 记录已分配给三个变量的坐标。 -/
private lemma contract {I : Type} [Fintype I] {U : Finset α} {a : I → Finset α}
    {f g : I → ℝ} (hf : vanish U a f) (hg : vanish U a g) :
    (∑ i, ∑ j, ∑ k, f i * g j * g k * ∏ t ∈ U, fac (a i) (a j) (a k) t) = 0 := by
  let M (p : I → ℝ) (P : Finset α) (i : I) := p i * ∏ t ∈ P, bit (a i) t
  let term (T P Q R : Finset α) (i j k : I) :=
    M f P i * M g Q j * M g R k * ∏ t ∈ T, fac (a i) (a j) (a k) t
  suffices aux : ∀ T : Finset α, T ⊆ U → ∀ P Q R : Finset α,
      P ⊆ U \ T → Q ⊆ U \ T → R ⊆ U \ T →
      T.card + P.card + Q.card + R.card ≤ U.card →
      (∑ i, ∑ j, ∑ k, term T P Q R i j k) = 0 by
    simpa [term, M] using aux U (Subset.refl _) ∅ ∅ ∅
      (empty_subset _) (empty_subset _) (empty_subset _) (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ P Q R hp hq hr hc
    simp only [sdiff_empty] at hp hq hr
    simp only [term, prod_empty, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    rcases show P.card ≤ U.card / 3 ∨ Q.card ≤ U.card / 3 ∨ R.card ≤ U.card / 3
        from by omega with h | h | h
    · have he : ∑ i, M f P i = 0 := hf P hp h
      simp [he]
    · have he : ∑ i, M g Q i = 0 := hg Q hq h
      simp [he]
    · have he : ∑ i, M g R i = 0 := hg R hr h
      simp [he]
  | @insert x T hx ih =>
    intro ht P Q R hp hq hr hc
    rw [card_insert_of_notMem hx] at hc
    have sub (S : Finset α) (hs : S ⊆ U \ insert x T) :
        x ∉ S ∧ S ⊆ U \ T ∧ insert x S ⊆ U \ T := by
      have hs' : S ⊆ U \ T := hs.trans (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))
      exact ⟨fun h => (mem_sdiff.mp (hs h)).2 (mem_insert_self _ _), hs',
        insert_subset (mem_sdiff.mpr ⟨ht (mem_insert_self _ _), hx⟩) hs'⟩
    obtain ⟨xp, p, p'⟩ := sub _ hp
    obtain ⟨xq, q, q'⟩ := sub _ hq
    obtain ⟨xr, r, r'⟩ := sub _ hr
    specialize ih ((subset_insert x T).trans ht)
    have e (i j k : I) : term (insert x T) P Q R i j k =
        2 * term T P Q R i j k - term T (insert x P) Q R i j k -
          term T P (insert x Q) R i j k - term T P Q (insert x R) i j k := by
      simp only [term, M, prod_insert hx, prod_insert xp, prod_insert xq, prod_insert xr]
      unfold fac
      ring
    simp only [e, sum_sub_distrib, ← Finset.mul_sum]
    rw [ih _ _ _ p q r (by omega),
      ih _ _ _ p' q r (by rw [card_insert_of_notMem xp]; omega),
      ih _ _ _ p q' r (by rw [card_insert_of_notMem xq]; omega),
      ih _ _ _ p q r' (by rw [card_insert_of_notMem xr]; omega)]
    norm_num

private lemma diagonal {U : Finset α} {s : ℕ} {F : Finset (Finset α)}
    (hF : ∀ A ∈ F, A ⊆ U ∧ A.card = s) (hn : ¬ HasThree F)
    (i j k : ↥F) (h : ∏ t ∈ U, fac i.val j.val k.val t ≠ 0) :
    i = j ∧ i = k := by
  have he (t : α) (ht : t ∈ U) :
      (t ∈ i.val ∧ t ∈ j.val ↔ t ∈ i.val ∧ t ∈ k.val) ∧
      (t ∈ i.val ∧ t ∈ j.val ↔ t ∈ j.val ∧ t ∈ k.val) := by
    have hh := prod_ne_zero_iff.mp h t ht
    revert hh
    by_cases hi : t ∈ i.val <;> by_cases hj : t ∈ j.val <;> by_cases hk : t ∈ k.val <;>
      norm_num [fac, bit, hi, hj, hk]
  have e₁ : i.val ∩ j.val = i.val ∩ k.val := by
    ext t
    simp only [mem_inter]
    by_cases ht : t ∈ U
    · exact (he t ht).1
    · simp [mt (@(hF _ i.property).1 t) ht]
  have e₂ : i.val ∩ j.val = j.val ∩ k.val := by
    ext t
    simp only [mem_inter]
    by_cases ht : t ∈ U
    · exact (he t ht).2
    · simp [mt (@(hF _ j.property).1 t) ht]
  have eq (x y : ↥F) (hs : x.val ⊆ y.val) : x = y :=
    Subtype.ext (eq_of_subset_of_card_le hs (by rw [(hF _ x.property).2, (hF _ y.property).2]))
  by_cases hij : i = j
  · subst j
    rw [inter_self] at e₁
    exact ⟨rfl, eq i k (inter_eq_left.mp e₁.symm)⟩
  by_cases hik : i = k
  · subst k
    rw [inter_self] at e₁
    exact ⟨eq i j (inter_eq_left.mp e₁), rfl⟩
  by_cases hjk : j = k
  · subst k
    rw [inter_self] at e₂
    exact (hij (eq j i (inter_eq_right.mp e₂)).symm).elim
  exact (hn ⟨_, i.property, _, j.property, _, k.property, mt Subtype.ext hij,
    mt Subtype.ext hik, mt Subtype.ext hjk, e₁, e₂⟩).elim

private lemma finite_bound (U : Finset α) (s : ℕ) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A ⊆ U ∧ A.card = s)
    (hc : 2 * (∑ j ∈ range (U.card / 3 + 1), U.card.choose j) < F.card) : HasThree F := by
  classical
  by_contra hn
  let D (i : ↥F) := ∏ t ∈ U, fac i.val i.val i.val t
  have hd (i : ↥F) : D i ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t _
    by_cases ht : t ∈ i.val <;> norm_num [fac, bit, ht]
  let v (i : ↥F) (j : ↥(low U)) := ∏ t ∈ j.val, bit i.val t
  have hc' : 2 * Fintype.card ↥(low U) < Fintype.card ↥F := by
    simp only [Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (low_card U)) hc
  obtain ⟨f, g, hf, hg, hne, hfg⟩ := weights v (fun i => (D i)⁻¹) hc'
  have hv (p : ↥F → ℝ) (hp : ∀ j, ∑ i, p i * v i j = 0) :
      vanish U (fun i : ↥F => i.val) p := by
    intro P hp' hpc
    exact hp ⟨P, mem_biUnion.mpr ⟨P.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨hp', rfl⟩⟩⟩
  have hzero := contract (hv f hf) (hv g hg)
  have hs : (∑ i, g i ^ 2) = 0 := by
    rw [← hzero]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · rw [sum_eq_single i]
      · change g i ^ 2 = f i * g i * g i * D i
        rcases hfg i with h | h
        · rw [h]
          field_simp [hd i]
        · simp [h]
      · intro k _ hk
        rw [show (∏ t ∈ U, fac i.val i.val k.val t) = 0 from
          Classical.byContradiction fun h => hk (diagonal hF hn i i k h).2.symm, mul_zero]
      · simp
    · intro j _ hj
      apply sum_eq_zero
      intro k _
      rw [show (∏ t ∈ U, fac i.val j.val k.val t) = 0 from
        Classical.byContradiction fun h => hj (diagonal hF hn i j k h).1.symm, mul_zero]
    · simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact (sum_pos' (fun j _ => sq_nonneg (g j))
    ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩).ne' hs

/- 每个点的度数是删去此点后的族的大小。 -/
private lemma link {F : Finset (Finset α)} (hn : ¬ HasThree F) (x : α) :
    ¬ HasThree ((F.filter fun A => x ∈ A).image fun A => A.erase x) := by
  rintro ⟨A', ha', B', hb', C', hc', hab, hac, hbc, he, he'⟩
  obtain ⟨A, ha, rfl⟩ := mem_image.mp ha'
  obtain ⟨B, hb, rfl⟩ := mem_image.mp hb'
  obtain ⟨C, hc, rfl⟩ := mem_image.mp hc'
  obtain ⟨ha, xa⟩ := mem_filter.mp ha
  obtain ⟨hb, xb⟩ := mem_filter.mp hb
  obtain ⟨hc, xc⟩ := mem_filter.mp hc
  refine hn ⟨A, ha, B, hb, C, hc, fun h => hab (h ▸ rfl), fun h => hac (h ▸ rfl),
    fun h => hbc (h ▸ rfl), ?_, ?_⟩
  · simpa only [insert_inter_distrib, insert_erase xa, insert_erase xb, insert_erase xc]
      using congrArg (insert x) he
  · simpa only [insert_inter_distrib, insert_erase xa, insert_erase xb, insert_erase xc]
      using congrArg (insert x) he'

private lemma incidences {F : Finset (Finset α)} {N : ℕ}
    (hd : ∀ x : α, (F.filter fun A => x ∈ A).card ≤ N) (T : Finset α) :
    ∑ A ∈ F, (A ∩ T).card ≤ T.card * N := by
  calc
    _ = ∑ A ∈ F, ∑ x ∈ T, if x ∈ A then 1 else 0 := by
      apply sum_congr rfl
      intro A _
      rw [sum_boole, filter_mem_eq_inter, inter_comm]
      simp
    _ = ∑ x ∈ T, (F.filter fun A => x ∈ A).card := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]
    _ ≤ T.card * N := by
      simpa only [smul_eq_mul] using sum_le_card_nsmul T _ N (fun x _ => hd x)

/- 一个极大不交子族至多有两个成员，其并与每个成员相交。 -/
private lemma cover {F : Finset (Finset α)} {s : ℕ}
    (hc : ∀ A ∈ F, A.card = s + 1) (hn : ¬ HasThree F) :
    ∃ T : Finset α, T.card ≤ 2 * (s + 1) ∧ ∀ A ∈ F, 1 ≤ (A ∩ T).card := by
  have ne (A) (ha : A ∈ F) : A ≠ ∅ := card_pos.mp (by rw [hc A ha]; omega) |>.ne_empty
  by_cases hd : ∃ A ∈ F, ∃ B ∈ F, A ∩ B = ∅
  · obtain ⟨A, ha, B, hb, hab⟩ := hd
    refine ⟨A ∪ B, (card_union_le _ _).trans (by rw [hc A ha, hc B hb, two_mul]), ?_⟩
    intro C hc'
    by_contra! h
    have hz : C ∩ (A ∪ B) = ∅ := card_eq_zero.mp (by omega)
    have hac : A ∩ C = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨xa, xc⟩ := mem_inter.mp hx
      have hm := mem_inter.mpr ⟨xc, mem_union_left B xa⟩
      rw [hz] at hm
      exact notMem_empty _ hm
    have hbc : B ∩ C = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨xb, xc⟩ := mem_inter.mp hx
      have hm := mem_inter.mpr ⟨xc, mem_union_right A xb⟩
      rw [hz] at hm
      exact notMem_empty _ hm
    refine hn ⟨A, ha, B, hb, C, hc', ?_, ?_, ?_, hab.trans hac.symm, hab.trans hbc.symm⟩
    · rintro rfl
      exact ne A ha (by simpa using hab)
    · rintro rfl
      exact ne A ha (by simpa using hac)
    · rintro rfl
      exact ne B hb (by simpa using hbc)
  · by_cases h : F.Nonempty
    · obtain ⟨B, hb⟩ := h
      refine ⟨B, by rw [hc B hb]; omega, fun A ha => ?_⟩
      exact card_pos.mpr (nonempty_iff_ne_empty.mpr fun he => hd ⟨A, ha, B, hb, he⟩)
    · simp only [not_nonempty_iff_eq_empty] at h
      exact ⟨∅, by simp, by simp [h]⟩

private lemma explicit_base (u : ℕ) : BaseAt u (2 * (u.sqrt + 1)) := by
  intro α inst U hu s F hF hlarge
  by_contra hn
  apply hlarge.not_ge
  clear hlarge
  let b := 2 * (u.sqrt + 1)
  change F.card ≤ b ^ s
  induction s generalizing F with
  | zero =>
    rw [pow_zero]
    exact card_le_one.mpr fun A ha B hb =>
      (card_eq_zero.mp (hF A ha).2).trans (card_eq_zero.mp (hF B hb).2).symm
  | succ s ih =>
    have hd (x : α) : (F.filter fun A => x ∈ A).card ≤ b ^ s := by
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) ↑(F.filter fun A => x ∈ A) := by
        intro A ha B hb he
        simpa only [insert_erase (mem_filter.mp ha).2, insert_erase (mem_filter.mp hb).2]
          using congrArg (insert x) he
      rw [← card_image_of_injOn hinj]
      refine ih _ ?_ (link hn x)
      intro A ha
      obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨hb, hx⟩ := mem_filter.mp hb
      exact ⟨(erase_subset _ _).trans (hF B hb).1, by
        rw [card_erase_of_mem hx, (hF B hb).2, Nat.add_sub_cancel]⟩
    rw [pow_succ, mul_comm]
    by_cases h : s ≤ u.sqrt
    · obtain ⟨T, ht, hit⟩ := cover (s := s) (fun A ha => (hF A ha).2) hn
      calc
        F.card = ∑ _A ∈ F, 1 := by simp
        _ ≤ ∑ A ∈ F, (A ∩ T).card := sum_le_sum hit
        _ ≤ T.card * b ^ s := incidences hd T
        _ ≤ b * b ^ s := Nat.mul_le_mul_right _ (by unfold b; omega)
    · have ht : U.card ≤ b * (s + 1) := by
        exact hu.trans ((Nat.lt_succ_sqrt u).le.trans
          (Nat.mul_le_mul (by unfold b; omega) (by omega)))
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
      calc
        _ = ∑ A ∈ F, (A ∩ U).card := by
          rw [sum_congr rfl (g := fun _ => s + 1) (fun A ha => by
            rw [inter_eq_left.mpr (hF A ha).1, (hF A ha).2]), sum_const, smul_eq_mul]
        _ ≤ U.card * b ^ s := incidences hd U
        _ ≤ (b * (s + 1)) * b ^ s := Nat.mul_le_mul_right _ ht
        _ = _ := by rw [mul_right_comm]

end OMA.S_mo_115069_c2

open OMA.S_mo_115069_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_115069_c2.main := by
  classical
  refine ⟨fun _ _ => finite_bound, ?_⟩
  have hex (u : ℕ) : ∃ b : ℕ, 1 ≤ b ∧ BaseAt u b :=
    ⟨_, by show 1 ≤ 2 * (u.sqrt + 1); omega, explicit_base u⟩
  let c (u : ℕ) := Nat.find (hex u)
  have hmin (u : ℕ) : IsLeast {b : ℕ | 1 ≤ b ∧ BaseAt u b} (c u) :=
    ⟨Nat.find_spec (hex u), fun _ hb => Nat.find_min' (hex u) hb⟩
  have hm : Monotone c := by
    intro i j hij
    obtain ⟨hj, hbase⟩ := (hmin j).1
    exact (hmin i).2 ⟨hj, fun α _ U hu => hbase α U (hu.trans hij)⟩
  refine ⟨c, hm, fun u => ⟨hmin u, (hmin u).2 ⟨by omega, explicit_base u⟩⟩, ?_⟩
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨r, hr⟩ := hL.bddAbove_range
    obtain ⟨b, hb⟩ := exists_nat_gt r
    have hb' (u : ℕ) : c u ≤ b := by
      have h : (c u : ℝ) ≤ b := (hr (Set.mem_range_self u)).trans hb.le
      exact_mod_cast h
    refine ⟨b, (hmin 0).1.1.trans (hb' 0), ?_⟩
    intro α inst s F hF hc
    let U := F.biUnion id
    apply (hmin U.card).1.2 α U le_rfl s F
    · exact fun A ha => ⟨fun x hx => Finset.mem_biUnion.mpr ⟨A, ha, hx⟩, hF A ha⟩
    · exact lt_of_le_of_lt (Nat.pow_le_pow_left (hb' _) _) hc
  · rintro ⟨b, hb, h⟩
    have hm' : Monotone (fun u => (c u : ℝ)) := by
      intro i j hij
      exact Nat.cast_le.mpr (hm hij)
    refine ⟨_, tendsto_atTop_ciSup hm' ⟨(b : ℝ), ?_⟩⟩
    rintro _ ⟨u, rfl⟩
    have hle : c u ≤ b := (hmin u).2 ⟨hb, fun α _ _ _ s F hF =>
      h α s F (fun A ha => (hF A ha).2)⟩
    exact Nat.cast_le.mpr hle
