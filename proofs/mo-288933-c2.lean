import OMAStatements.S_mo_288933_c2

open Filter Topology Polynomial
namespace OMA.S_mo_288933_c2

private theorem term_unique (t u : Term) (a b : List ℕ) :
    t.code ++ a = u.code ++ b ↔ t = u ∧ a = b := by
  induction t generalizing u a b <;> cases u <;>
    simp_all [Term.code, List.append_assoc, and_assoc] <;> omega

private theorem formula_unique (p q : Formula) (a b : List ℕ) :
    p.code ++ a = q.code ++ b ↔ p = q ∧ a = b := by
  induction p generalizing q a b <;> cases q <;>
    simp_all [Formula.code, List.append_assoc, term_unique, and_assoc]

private theorem code_inj : Function.Injective Formula.code := by
  intro p q h
  exact ((formula_unique p q [] []).mp (by rw [h])).1

private def words (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => insert [] (((Finset.range m) ×ˢ words m n).image fun z => z.1 :: z.2)

private theorem in_words {m n : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a < m)
    (hl : l.length ≤ n) : l ∈ words m n := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [words, this]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons a l =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,l), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (h a (by simp)),
        ih l (fun x hx => h x (by simp [hx])) (by simpa using hl)⟩

private theorem words_bound (m n : ℕ) : (words m n).card ≤ (m+1)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h : 1 ≤ (m + 1)^n := Nat.one_le_pow n (m+1) (Nat.succ_pos m)
    rw [words, pow_succ', add_mul, one_mul]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add _ h
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left m ih

private theorem image_sub (k n : ℕ) :
    Formula.code '' S k n ⊆ (words (14+k) n : Set (List ℕ)) := by
  rintro _ ⟨p, hp, rfl⟩
  exact in_words _ hp.2.1 hp.2.2

theorem finite_S (k n : ℕ) : (S k n).Finite :=
  ((Finset.finite_toSet _).subset (image_sub k n)).of_finite_image code_inj.injOn

private theorem count_bound (k n : ℕ) : (S k n).ncard ≤ (14 + k + 1)^n := by
  have h := Set.ncard_le_ncard (image_sub k n) (Finset.finite_toSet _)
  rw [Set.ncard_image_of_injective _ code_inj, Set.ncard_coe_finset] at h
  exact h.trans (words_bound _ _)

private def truth : Formula := .eq .zero .zero

private theorem truth_mem (k n : ℕ) (hn : 3 ≤ n) : truth ∈ S k n := by
  simp [truth, S, Formula.free, Term.free, Formula.code, Term.code]
  omega

private theorem count_pos (k n : ℕ) (hn : 3 ≤ n) : 0 < (S k n).ncard :=
  (Set.ncard_pos (finite_S k n)).mpr ⟨_, truth_mem k n hn⟩

/- 用 ℤ 和按最高次项排序的 ℤ[X] 分离 PA⁻ 的两个模型。 -/
private theorem integers : DiscreteCone (fun x : ℤ => 0 < x) := by
  refine ⟨lt_irrefl _, zero_lt_one, fun x => ?_, fun x y => add_pos,
    fun x y => mul_pos, fun x hx => ?_⟩ <;> omega

private theorem polynomials : DiscreteCone (fun p : ℤ[X] => 0 < p.leadingCoeff) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro p
    rcases lt_trichotomy 0 p.leadingCoeff with h|h|h
    · exact .inl h
    · exact .inr (.inl (leadingCoeff_eq_zero.mp h.symm))
    · exact .inr (.inr (by simpa using h))
  · intro p q hp hq
    rcases lt_trichotomy p.degree q.degree with h|h|h
    · rwa [leadingCoeff_add_of_degree_lt h]
    · rw [leadingCoeff_add_of_degree_eq h (add_pos hp hq).ne']
      exact add_pos hp hq
    · rwa [leadingCoeff_add_of_degree_lt' h]
  · intro p q hp hq
    rw [leadingCoeff_mul]
    exact mul_pos hp hq
  · intro p hp
    change p = 1 ∨ 0 < (p-1).leadingCoeff
    by_cases h : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h, leadingCoeff_C] at hp
      rw [eq_C_of_natDegree_eq_zero h]
      by_cases hc : p.coeff 0 = 1
      · left
        rw [hc, map_one]
      · right
        have e : C (p.coeff 0) - 1 = C (p.coeff 0 - 1) := by simp
        rw [e, leadingCoeff_C]
        omega
    · right
      rw [leadingCoeff_sub_of_degree_lt]
      · exact hp
      · rw [degree_one]
        exact natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)

private def parityBody : Formula :=
  .ex 1 (.disj (.eq (.var 0) (.add (.var 1) (.var 1)))
    (.eq (.var 0) (.succ (.add (.var 1) (.var 1)))))

private def parity : Formula := .all 0 parityBody

private theorem parity_mem {k : ℕ} (hk : 2 ≤ k) : parity ∈ S k parity.code.length := by
  simp [S, parity, parityBody, Formula.free, Term.free, Formula.code, Term.code,
    Finset.ext_iff]
  grind

private theorem parity_iff {R : Type} [CommRing R] (P : R → Prop) (x : R) :
    parityBody.Holds P (Function.update (fun _ => 0) 0 x) ↔
      ∃ y, InDomain P y ∧ (x = y+y ∨ x = y+y+1) := by
  simp [parityBody, Formula.Holds, Term.val]

private theorem parity_PA : Proves true parity := by
  intro R inst P h ind
  apply ind rfl parityBody (fun _ => 0) 0 (fun _ => Or.inl rfl)
  · exact (parity_iff P 0).mpr ⟨0, .inl rfl, .inl (by simp)⟩
  · intro x _ hx
    obtain ⟨y, hy, e|e⟩ := (parity_iff P x).mp hx
    · exact (parity_iff P _).mpr ⟨y, hy, .inr (by rw [e])⟩
    · have hy' : InDomain P (y+1) := by
        right
        rcases hy with rfl|hy
        · simpa using h.2.1
        · exact h.2.2.2.1 _ _ hy h.2.1
      exact (parity_iff P _).mpr ⟨y+1, hy', .inl (by rw [e]; ring)⟩

private theorem parity_not_easy : ¬ Decides false parity := by
  rintro (hp|hp)
  · have h := hp ℤ[X] _ polynomials (by simp)
    have hx := h X (Or.inr (by simp))
    obtain ⟨y, _, e⟩ := (parity_iff _ _).mp hx
    have hodd : (1 : ℤ) ≠ y.coeff 1 + y.coeff 1 := by omega
    apply hodd
    rcases e with e|e <;>
      simpa [coeff_add, coeff_one] using congrArg (fun p : ℤ[X] => p.coeff 1) e
  · apply hp ℤ _ integers (by simp)
    intro x hx
    apply (parity_iff _ _).mpr
    refine ⟨x / 2, ?_, ?_⟩
    · unfold InDomain at *
      omega
    · omega

/- 固定 p，映射 q ↦ p ∧ (0 = 0 ∨ q) 保持 p 在每个模型中的真值。 -/
private def pad (p q : Formula) : Formula := .conj p (.disj truth q)

private def cost (p : Formula) : ℕ := p.code.length + truth.code.length + 2

private theorem pad_inj (p : Formula) : Function.Injective (pad p) := by
  intro q r h
  simpa [pad] using h

private theorem pad_mem {k m n : ℕ} {p q : Formula} (hp : p ∈ S k m) (hq : q ∈ S k n) :
    pad p q ∈ S k (n + cost p) := by
  have ht := truth_mem k 3 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [pad, Formula.free, hp.1, hq.1, ht.1, Finset.union_empty]
  · intro a ha
    simp only [pad, Formula.code, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl|ha|rfl|ha|ha
    · omega
    · exact hp.2.1 _ ha
    · omega
    · exact ht.2.1 _ ha
    · exact hq.2.1 _ ha
  · simp only [pad, cost, Formula.code, List.length_cons, List.length_append]
    have := hq.2.2
    omega

private theorem pad_decides (b : Bool) (p q : Formula) :
    Decides b (pad p q) ↔ Decides b p := by
  simp only [Decides, Proves, pad, truth, Formula.Holds, Term.val, true_or, and_true]

private theorem strengthens (p : Formula) : Decides false p → Decides true p := by
  have liftProof (q : Formula) (h : Proves false q) : Proves true q :=
    fun R _ P hc _ => h R P hc (by simp)
  exact Or.imp (liftProof p) (liftProof (.neg p))

private theorem gap (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    (I k (n + cost parity)).ncard + (E k (n + cost parity)).ncard + (S k n).ncard ≤
      (S k (n + cost parity)).ncard := by
  let m := n + cost parity
  let T := pad parity '' S k n
  have fi : (I k m).Finite := (finite_S k m).subset (fun _ h => h.1)
  have fe : (E k m).Finite := (finite_S k m).subset (fun _ h => h.1)
  have ft : T.Finite := (finite_S k n).image _
  have h₁ : Disjoint (I k m) (E k m) := by
    exact Set.disjoint_left.mpr fun p hi he => hi.2 (strengthens p he.2)
  have h₂ : Disjoint (I k m ∪ E k m) T := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨q, _, rfl⟩
    rcases h with hi|he
    · exact hi.2 ((pad_decides _ _ _).mpr (.inl parity_PA))
    · exact parity_not_easy ((pad_decides _ _ _).mp he.2)
  have hs : (I k m ∪ E k m) ∪ T ⊆ S k m := by
    rintro _ ((hi|he)|⟨q, hq, rfl⟩)
    · exact hi.1
    · exact he.1
    · exact pad_mem (parity_mem hk) hq
  have hc := Set.ncard_le_ncard hs (finite_S k m)
  rw [Set.ncard_union_eq h₂ (fi.union fe) ft, Set.ncard_union_eq h₁ fi fe,
    show T.ncard = (S k n).ncard from Set.ncard_image_of_injective _ (pad_inj parity)] at hc
  exact hc

/- 若 f(n+c) 至少为 |S(n)| / |S(n+c)|，则 f 不能趋于零。
否则沿等差数列，句子数最终比任意固定指数增长得更快。 -/
private theorem no_vanishing (k c : ℕ) (f : ℕ → ℝ)
    (hl : ∀ n ≥ 3, ((S k n).ncard : ℝ) ≤ f (n+c) * (S k (n+c)).ncard) :
    ¬ Tendsto f atTop (𝓝 0) := by
  intro hlim
  let A (n : ℕ) := ((S k n).ncard : ℝ)
  let r : ℝ := ((14 + k + 1 : ℕ) : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have upper (n : ℕ) : A n ≤ r ^ n := by
    unfold A r
    exact_mod_cast count_bound k n
  have hd : 0 < 2 * r ^ c := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2
    (1 / (2 * r^c)) (by positivity))
  let M := N + 3
  have grow (n : ℕ) (hn : M ≤ n) : (2 * r^c) * A n ≤ A (n+c) := by
    have hn3 : 3 ≤ n := by unfold M at hn; omega
    have hb : f (n+c) ≤ 1 / (2 * r^c) := (hN (n+c) (by unfold M at hn; omega)).le
    calc
      _ ≤ (2 * r^c) * (1 / (2 * r^c) * A (n+c)) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        exact (hl n hn3).trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
      _ = _ := by rw [← mul_assoc, mul_one_div_cancel hd.ne', one_mul]
  have lower (i : ℕ) : (2 * r^c)^i ≤ A (M + c*i) := by
    induction i with
    | zero =>
      rw [mul_zero, add_zero, pow_zero]
      have hm : 1 ≤ (S k M).ncard := count_pos k M (by unfold M; omega)
      unfold A
      exact_mod_cast hm
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hd.le).trans (grow _ (Nat.le_add_right _ _))
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (r^M) (show (1 : ℝ) < 2 by norm_num)
  have h := (lower i).trans (upper _)
  rw [mul_pow, pow_add, pow_mul] at h
  exact (not_le_of_gt hi) (le_of_mul_le_mul_right h (by positivity))

/-- 第一个极限成立当且仅当这张变量表能写出的每个闭句都由 PA 判定。 -/
theorem first_iff (k : ℕ) :
    Tendsto (fun n => ((I k n).ncard : ℝ) / (S k n).ncard) atTop (𝓝 0) ↔
      ∀ m, ∀ p ∈ S k m, Decides true p := by
  constructor
  · intro h m p hp
    by_contra hi
    refine no_vanishing k (cost p) _ ?_ h
    intro n hn
    have hpos : (0 : ℝ) < (S k (n + cost p)).ncard := by
      exact_mod_cast count_pos k _ (by omega : 3 ≤ n + cost p)
    have hfin : (I k (n + cost p)).Finite :=
      (finite_S k _).subset (fun _ hq => hq.1)
    have hsub : pad p '' S k n ⊆ I k (n + cost p) := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨pad_mem hp hq, fun he => hi ((pad_decides _ _ _).mp he)⟩
    have hc := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_image_of_injective _ (pad_inj p)] at hc
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hc
  · intro h
    have hI (n : ℕ) : I k n = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun p hp => hp.2 (h n p hp.1)
    simp [hI]

/-- 一个 PA 独立句只用到有限多个变量名。由此，第一个猜想对所有充分大的
变量表均失败，恰好等价于完整语言中的 PA 不完备性。 -/
theorem first_large_iff :
    (∀ᶠ k : ℕ in atTop,
      ¬ Tendsto (fun n => ((I k n).ncard : ℝ) / (S k n).ncard) atTop (𝓝 0)) ↔
      ∃ p : Formula, p.free = ∅ ∧ ¬ Decides true p := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists
    rw [first_iff] at hk
    push Not at hk
    obtain ⟨m, p, hp, hi⟩ := hk
    exact ⟨p, hp.1, hi⟩
  · rintro ⟨p, hp, hi⟩
    filter_upwards [eventually_ge_atTop (p.code.toFinset.sup id)] with k hk
    intro lim
    apply hi
    apply (first_iff k).mp lim p.code.length p
    refine ⟨hp, fun a ha => ?_, le_rfl⟩
    have ha' : a ≤ p.code.toFinset.sup id :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr ha)
    omega

/-- 第二个极限对每个含至少两个变量名的固定字母表都不成立。 -/
theorem not_second (k : ℕ) (hk : 2 ≤ k) :
    ¬ Tendsto (fun n => (((I k n).ncard : ℝ) + (E k n).ncard) / (S k n).ncard)
      atTop (𝓝 1) := by
  intro h
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at ht
  refine no_vanishing k (cost parity) _ ?_ ht
  intro n hn
  let m := n + cost parity
  have hpos : (0 : ℝ) < (S k m).ncard := by
    exact_mod_cast count_pos k m (by unfold m; omega)
  change ((S k n).ncard : ℝ) ≤
    (1 - (((I k m).ncard : ℝ) + (E k m).ncard) / (S k m).ncard) * (S k m).ncard
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', le_sub_iff_add_le']
  exact_mod_cast gap k hk n

end OMA.S_mo_288933_c2

open OMA.S_mo_288933_c2

theorem OMA.solution : type_of% @OMA.S_mo_288933_c2.main := by
  intro k hk
  exact ⟨fun n => ⟨finite_S k n, count_pos k n⟩, first_iff k, not_second k hk⟩
