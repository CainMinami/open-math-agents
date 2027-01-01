import OMAStatements.S_arxiv_2006_09216_c2

namespace OMA.P_arxiv_2006_09216_c2

open OMA.S_arxiv_2006_09216_c2 Polynomial BigOperators

/-! ## Section 1: Descending positive lists and parent Theorem 4.1 -/

/-- Sum of a list of naturals equals the sum over `Finset.range l.length`. -/
lemma list_sum_eq_sum_range (l : List ℕ) :
    l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', add_comm, ih]
    simp

/-- `getLastD` on a nonempty list equals the last element. -/
lemma getLastD_eq_getElem {l : List ℕ} (h : 0 < l.length) (d : ℕ) :
    l.getLastD d = l[l.length - 1]'(by omega) := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      simpa using ih (by simp)

/-- `count a l = l.length` when every element equals `a`. -/
lemma count_eq_length_of_forall {l : List ℕ} {a : ℕ} (h : ∀ x ∈ l, x = a) :
    l.count a = l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb : b = a := h b (by simp)
    have ht : t.count a = t.length := ih (fun x hx => h x (by simp [hx]))
    subst hb; simp [ht]

/-- If some element of `l` differs from `a`, then `l.count a < l.length`. -/
lemma count_lt_length_of_exists_ne {l : List ℕ} {a : ℕ} {x : ℕ} (hx : x ∈ l) (hne : x ≠ a) :
    l.count a < l.length := by
  induction l with
  | nil => simp at hx
  | cons b t ih =>
    simp only [List.count_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · have := List.count_le_length (a := a) (l := t)
      have hbeq : (x == a) = false := beq_false_of_ne hne
      simp [hbeq]; omega
    · have := ih ht
      split_ifs <;> omega

/-- Two descending lists that are permutations of each other are equal. -/
lemma eq_of_perm_pairwise_ge : ∀ {l1 l2 : List ℕ},
    l1.Perm l2 → l1.Pairwise (· ≥ ·) → l2.Pairwise (· ≥ ·) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => by simpa using hp.length_eq
  | _ :: _, [], hp, _, _ => by simpa using hp.length_eq
  | a :: t1, b :: t2, hp, h1, h2 => by
    have hab : a = b := by
      have ha : a ∈ b :: t2 := hp.subset (by simp)
      have hb : b ∈ a :: t1 := hp.symm.subset (by simp)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have hle1 := (List.pairwise_cons.mp h1).1 b hb'
          have hle2 := (List.pairwise_cons.mp h2).1 a ha'
          omega
    subst hab
    congr 1
    exact eq_of_perm_pairwise_ge (hp.cons_inv) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

/-- A list of positive natural numbers sorted in weakly descending order. -/
def IsDescPos (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

instance (l : List ℕ) : Decidable (IsDescPos l) := by
  unfold IsDescPos; infer_instance

lemma isDescPos_partsDesc {n : ℕ} (p : n.Partition) : IsDescPos (partsDesc p) := by
  refine ⟨?_, ?_⟩
  · exact Multiset.pairwise_sort p.parts (· ≥ ·)
  · intro x hx
    rw [partsDesc, Multiset.mem_sort] at hx
    exact p.parts_pos hx

lemma sum_partsDesc {n : ℕ} (p : n.Partition) : (partsDesc p).sum = n := by
  rw [partsDesc, ← Multiset.sum_coe, Multiset.sort_eq]
  exact p.parts_sum

lemma length_partsDesc {n : ℕ} (p : n.Partition) :
    (partsDesc p).length = Multiset.card p.parts := by
  rw [partsDesc, Multiset.length_sort]

lemma count_partsDesc {n : ℕ} (p : n.Partition) (x : ℕ) :
    (partsDesc p).count x = p.parts.count x := by
  rw [partsDesc, ← Multiset.coe_count, Multiset.sort_eq]

lemma mem_partsDesc {n : ℕ} (p : n.Partition) (x : ℕ) :
    x ∈ partsDesc p ↔ x ∈ p.parts := by
  rw [partsDesc, Multiset.mem_sort]

lemma nodup_partsDesc {n : ℕ} (p : n.Partition) :
    (partsDesc p).Nodup ↔ p.parts.Nodup := by
  rw [partsDesc, ← Multiset.coe_nodup, Multiset.sort_eq]

/-- Build a `Nat.Partition n` from a descending positive list summing to `n`. -/
def descToPartition {n : ℕ} (l : List ℕ) (h : IsDescPos l) (hs : l.sum = n) : n.Partition where
  parts := Multiset.ofList l
  parts_pos := fun hx => h.2 _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hs

lemma sort_of_pairwise_ge {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) :
    (Multiset.ofList l).sort (· ≥ ·) = l := by
  refine eq_of_perm_pairwise_ge ?_ (Multiset.pairwise_sort _ _) hp
  exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList l) (· ≥ ·))

lemma partsDesc_descToPartition {n : ℕ} (l : List ℕ) (h : IsDescPos l) (hs : l.sum = n) :
    partsDesc (descToPartition l h hs) = l :=
  sort_of_pairwise_ge h.1

lemma descToPartition_partsDesc {n : ℕ} (p : n.Partition) :
    descToPartition (partsDesc p) (isDescPos_partsDesc p) (sum_partsDesc p) = p :=
  Nat.Partition.ext (Multiset.sort_eq p.parts (· ≥ ·))

/-- Transfer cardinality of a filtered `Finset n.Partition` to a `Finset` of descending lists. -/
lemma card_filter_partition_eq {n : ℕ} (P : n.Partition → Prop) [DecidablePred P]
    (Q : List ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ p : n.Partition, P p ↔ Q (partsDesc p))
    (S : Finset (List ℕ))
    (hS : ∀ l : List ℕ, l ∈ S ↔ IsDescPos l ∧ l.sum = n ∧ Q l) :
    (Finset.univ.filter P).card = S.card := by
  refine Finset.card_bij (fun p _ => partsDesc p) ?_ ?_ ?_
  · intro p hp
    exact (hS _).mpr ⟨isDescPos_partsDesc p, sum_partsDesc p, (hPQ p).mp (Finset.mem_filter.mp hp).2⟩
  · intro p1 _ p2 _ heq
    have h1 := descToPartition_partsDesc p1
    have h2 := descToPartition_partsDesc p2
    rw [← h1, ← h2]
    exact Nat.Partition.ext (congrArg Multiset.ofList heq)
  · intro l hl
    rcases (hS l).mp hl with ⟨hd, hs, hq⟩
    refine ⟨descToPartition l hd hs, ?_, partsDesc_descToPartition l hd hs⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ _).mpr ?_⟩
    rwa [partsDesc_descToPartition]

/-- Pairwise monotonicity on indices of a descending list. -/
lemma getElem_ge_of_le {l : List ℕ} (hp : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[j]'hj ≤ l[i]'hi := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

lemma pairwise_ge_of_getElem {l : List ℕ}
    (h : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → l[j]'hj ≤ l[i]'hi) :
    l.Pairwise (· ≥ ·) :=
  List.pairwise_iff_getElem.mpr h

lemma pairwise_ge_of_adj {l : List ℕ}
    (h : ∀ (i : ℕ) (hi : i + 1 < l.length), l[i + 1]'hi ≤ l[i]'(by omega)) :
    l.Pairwise (· ≥ ·) := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
  have hd : ∀ d : ℕ, (hd : i + d < l.length) → l[i + d]'hd ≤ l[i]'hi := by
    intro d; induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      exact le_trans (h (i + d) (by omega)) (ih (by omega))
  have := hd (j - i) (by omega)
  simpa [Nat.add_sub_of_le hij.le] using this

lemma isGordonB_two_iff {i : ℕ} {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) :
    isGordonB 2 i l ↔ l.count 1 ≤ i - 1 ∧ l.Nodup ∧ ∀ x ∈ l, x + 1 ∉ l := by
  unfold isGordonB
  constructor
  · rintro ⟨hc, hg⟩
    simp only [show (2 : ℕ) - 1 = 1 by rfl] at hg
    refine ⟨hc, ?_, ?_⟩
    · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
      have h1 := hg ⟨a, ha⟩ (show a + 1 < l.length by omega); dsimp only at h1
      have h2 := getElem_ge_of_le hp (by omega : a + 1 < l.length) hb (by omega)
      omega
    · intro x hx hx1
      rcases List.mem_iff_getElem.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_iff_getElem.mp hx1 with ⟨b, hb, hbx⟩
      by_cases hba : b < a
      · have h1 := hg ⟨b, hb⟩ (show b + 1 < l.length by omega); dsimp only at h1
        have h2 := getElem_ge_of_le hp (by omega : b + 1 < l.length) ha (by omega)
        omega
      · have hge := getElem_ge_of_le hp ha hb (by omega)
        omega
  · rintro ⟨hc, hnd, hnc⟩
    refine ⟨hc, fun j hj => ?_⟩
    have hj' : j.val + 1 < l.length := by omega
    have hle := getElem_ge_of_le hp j.isLt hj' (by omega)
    have hne : l[j.val + 1]'hj' ≠ l[j.val]'j.isLt := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j.val + 1, hj'⟩) (a₂ := ⟨j.val, j.isLt⟩) heq
      have hv := congrArg Fin.val this; dsimp at hv; omega
    have hne1 : l[j.val]'j.isLt ≠ l[j.val + 1]'hj' + 1 := by
      intro heq
      exact hnc (l[j.val + 1]'hj') (List.getElem_mem hj') (heq ▸ List.getElem_mem j.isLt)
    have hidx : l[j.val + (2 - 1)]'hj = l[j.val + 1]'hj' := rfl
    rw [hidx]; omega

/-- Auxiliary: every element of a `Nat.Partition n` is at most `n`, and length is at most `n`. -/
lemma length_le_sum_of_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp; omega

lemma mem_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) x hx

/-- Finite ambient superset containing all descending positive lists of sum `n`. -/
def allDescPos (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ.image (fun p : n.Partition => partsDesc p))

lemma mem_allDescPos {n : ℕ} {l : List ℕ} :
    l ∈ allDescPos n ↔ IsDescPos l ∧ l.sum = n := by
  constructor
  · intro hl
    rcases Finset.mem_image.mp hl with ⟨p, _, rfl⟩
    exact ⟨isDescPos_partsDesc p, sum_partsDesc p⟩
  · rintro ⟨hd, hs⟩
    exact Finset.mem_image.mpr ⟨descToPartition l hd hs, Finset.mem_univ _, partsDesc_descToPartition l hd hs⟩

/-- Sum of `2 * j` over `j ∈ range m` equals `m * (m - 1)`. -/
lemma sum_two_mul_range (m : ℕ) :
    ∑ j ∈ Finset.range m, 2 * j = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Parent Theorem 4.1 verbatim: `c k i m n = b k i m n` for `1 ≤ k`, `i ∈ {1, 2}`. -/
theorem parent_thm41 (n m k i : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) :
    c k i m n = b k i m n := by
  let SC := (allDescPos n).filter (fun l => l.length = m ∧ ∀ x ∈ l, m + k - i < x)
  let SB := (allDescPos n).filter (fun l => l.length = m ∧ (∀ x ∈ l, k ≤ x) ∧
      l.count k ≤ i - 1 ∧ isGordonB 2 i l)
  have hcardC : c k i m n = SC.card := by
    refine card_filter_partition_eq (fun p => Multiset.card p.parts = m ∧ ∀ x ∈ p.parts, m + k - i < x)
      (fun l => l.length = m ∧ ∀ x ∈ l, m + k - i < x) (fun p => ?_) SC (fun l => ?_)
    · simp only [length_partsDesc, mem_partsDesc]
    · simp only [SC, Finset.mem_filter, mem_allDescPos]; tauto
  have hcardB : b k i m n = SB.card := by
    refine card_filter_partition_eq
      (fun p => Multiset.card p.parts = m ∧ (∀ x ∈ p.parts, k ≤ x) ∧
        p.parts.count k ≤ i - 1 ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x + 1 ∉ p.parts)
      (fun l => l.length = m ∧ (∀ x ∈ l, k ≤ x) ∧ l.count k ≤ i - 1 ∧ isGordonB 2 i l)
      (fun p => ?_) SB (fun l => ?_)
    · simp only [length_partsDesc, mem_partsDesc, count_partsDesc,
        isGordonB_two_iff (isDescPos_partsDesc p).1, nodup_partsDesc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨h1, h2, h3, ?_, h4, h5⟩
        by_cases hk1 : k = 1
        · subst hk1; exact h3
        · have h1n : 1 ∉ p.parts := fun hmem => by have := h2 1 hmem; omega
          simp [Multiset.count_eq_zero.mpr h1n]
      · rintro ⟨h1, h2, h3, _, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
    · simp only [SB, Finset.mem_filter, mem_allDescPos]; tauto
  rw [hcardC, hcardB]
  -- Bijection `l ↦ l.mapIdx (fun j x => x + (m - 1) - 2 * j)` from `SC` to `SB`.
  let fwd : List ℕ → List ℕ := fun l => l.mapIdx (fun j x => x + (m - 1) - 2 * j)
  let bwd : List ℕ → List ℕ := fun l => l.mapIdx (fun j x => x + 2 * j - (m - 1))
  refine Finset.card_bij (fun l _ => fwd l) ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hl_all, hlen, hmin⟩
    rcases mem_allDescPos.mp hl_all with ⟨⟨hpair, hpos⟩, hsum⟩
    have hfl : (fwd l).length = m := by simp [fwd, hlen]
    have hge_elem : ∀ (j : ℕ) (hj : j < l.length),
        k + (2 - i) + 2 * (m - 1 - j) ≤ l[j] + (m - 1) - 2 * j := fun j hj => by
      have hm1 := hmin l[j] (List.getElem_mem hj)
      rcases hi with rfl | rfl <;> omega
    have hf_get : ∀ (j : ℕ) (hj : j < m),
        (fwd l)[j]'(by omega) = l[j]'(by omega) + (m - 1) - 2 * j := fun j hj => by
      simp [fwd]
    have hf_pair : (fwd l).Pairwise (· ≥ ·) := by
      refine pairwise_ge_of_adj fun j hj => ?_
      rw [hf_get (j + 1) (by omega), hf_get j (by omega)]
      have hle := getElem_ge_of_le hpair (by omega : j < l.length) (by omega : j + 1 < l.length) (by omega)
      have hm1 := hmin l[j + 1] (List.getElem_mem _)
      rcases hi with rfl | rfl <;> omega
    have hf_pos : ∀ x ∈ fwd l, 0 < x := by
      intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [hf_get j (by omega)]
      have := hge_elem j (by omega); omega
    have hf_sum : (fwd l).sum = n := by
      have h1 : (fwd l).sum + ∑ j ∈ Finset.range m, 2 * j =
          l.sum + ∑ j ∈ Finset.range m, (m - 1) := by
        have hLHS : (fwd l).sum = ∑ j ∈ Finset.range m, (l.getD j 0 + (m - 1) - 2 * j) := by
          rw [list_sum_eq_sum_range, hfl]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (fwd l).length),
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < l.length)]
          exact hf_get j hj'
        have hL : l.sum = ∑ j ∈ Finset.range m, l.getD j 0 := by
          rw [list_sum_eq_sum_range, hlen]
        rw [hLHS, hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hm1 := hmin l[j] (List.getElem_mem (by omega))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < l.length)]
        change l[j] + (m - 1) - 2 * j + 2 * j = l[j] + (m - 1)
        rcases hi with rfl | rfl <;> omega
      rw [sum_two_mul_range, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at h1
      omega
    have hf_k : ∀ x ∈ fwd l, k ≤ x := by
      intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [hf_get j (by omega)]
      have := hge_elem j (by omega); omega
    have hf_g : isGordonB 2 i (fwd l) := by
      refine ⟨?_, fun j hj => ?_⟩
      · rcases hi with rfl | rfl
        · have hnc : k ∉ fwd l := by
            intro hk_mem; rcases List.mem_iff_getElem.mp hk_mem with ⟨j, hj, hkj⟩
            rw [hf_get j (by omega)] at hkj
            have := hge_elem j (by omega); omega
          have h0 : (fwd l).count 1 ≤ 0 := by
            by_cases hk1 : k = 1
            · subst hk1; simp [List.count_eq_zero.mpr hnc]
            · have : 1 ∉ fwd l := fun h1 => by have := hf_k 1 h1; omega
              simp [List.count_eq_zero.mpr this]
          exact h0
        · rw [show (2 : ℕ) - 1 = 1 by rfl]
          have : (fwd l).Nodup := by
            refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
            rw [hf_get a (by omega), hf_get b (by omega)]
            have hle := getElem_ge_of_le hpair (by omega : a < l.length) (by omega : b < l.length) (by omega)
            have hm1 := hmin (l[b]'(by omega)) (List.getElem_mem (by omega))
            omega
          have hc1 : (fwd l).count 1 = if 1 ∈ fwd l then 1 else 0 := List.Nodup.count this
          rw [hc1]; split_ifs <;> omega
      · simp only [show (2 : ℕ) - 1 = 1 by rfl] at hj ⊢
        rw [hf_get (j.val + 1) (by omega), hf_get j.val (by omega)]
        have hle := getElem_ge_of_le hpair (by omega : j.val < l.length) (by omega : j.val + 1 < l.length) (by omega)
        have hm1 := hmin (l[j.val + 1]'(by omega)) (List.getElem_mem (by omega))
        rcases hi with rfl | rfl <;> omega
    have hf_ck : (fwd l).count k ≤ i - 1 := by
      rcases hi with rfl | rfl
      · have hnc : k ∉ fwd l := by
          intro hk_mem; rcases List.mem_iff_getElem.mp hk_mem with ⟨j, hj, hkj⟩
          rw [hf_get j (by omega)] at hkj
          have := hge_elem j (by omega); omega
        simp [List.count_eq_zero.mpr hnc]
      · have hnd : (fwd l).Nodup := (isGordonB_two_iff hf_pair).mp hf_g |>.2.1
        rw [List.Nodup.count hnd]; split_ifs <;> omega
    exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hf_pair, hf_pos⟩, hf_sum⟩,
      hfl, hf_k, hf_ck, hf_g⟩
  · intro l1 hl1 l2 hl2 heq
    have h1 := (Finset.mem_filter.mp hl1).2
    have h2 := (Finset.mem_filter.mp hl2).2
    refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
    have hg := congrArg (fun l => l[j]?) heq
    simp only [fwd, List.getElem?_mapIdx, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at hg
    have hm1 := h1.2 l1[j] (List.getElem_mem hj1)
    have hm2 := h2.2 l2[j] (List.getElem_mem hj2)
    rcases hi with rfl | rfl <;> omega
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy_all, hlen, hyk, hyck, hyg⟩
    rcases mem_allDescPos.mp hy_all with ⟨⟨hpair, hpos⟩, hsum⟩
    have hy_step : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≤ b →
        y[b]'(by omega) + 2 * (b - a) ≤ y[a]'(by omega) := by
      intro a b ha hb hab
      have hd : ∀ d : ℕ, (hd : a + d < m) →
          y[a + d]'(by omega) + 2 * d ≤ y[a]'(by omega) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := hyg.2 ⟨a + d, by omega⟩ (by simp; omega); dsimp only at h1
          have h2 := ih (by omega)
          have h1' : y[a + (d + 1)]'(by omega) + 2 ≤ y[a + d]'(by omega) := h1
          omega
      have := hd (b - a) (by omega)
      simpa [Nat.add_sub_of_le hab] using this
    have hy_last : ∀ (j : ℕ) (hj : j < m),
        k + (2 - i) + 2 * (m - 1 - j) ≤ y[j]'(by omega) := fun j hj => by
      have hs := hy_step j (m - 1) hj (by omega) (by omega)
      have hlast : k + (2 - i) ≤ y[m - 1]'(by omega) := by
        have hk0 := hyk y[m - 1] (List.getElem_mem _)
        rcases hi with rfl | rfl
        · have hne : y[m - 1]'(by omega) ≠ k := fun he => by
            have := List.count_pos_iff.mpr (he ▸ List.getElem_mem (by omega : m - 1 < y.length))
            omega
          omega
        · omega
      omega
    refine ⟨bwd y, ?_, ?_⟩
    · have hbl : (bwd y).length = m := by simp [bwd, hlen]
      have hb_get : ∀ (j : ℕ) (hj : j < m),
          (bwd y)[j]'(by omega) = y[j]'(by omega) + 2 * j - (m - 1) := fun j hj => by
        simp [bwd]
      have hb_min : ∀ x ∈ bwd y, m + k - i < x := by
        intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        rw [hb_get j (by omega)]
        have := hy_last j (by omega)
        rcases hi with rfl | rfl <;> omega
      have hb_pair : (bwd y).Pairwise (· ≥ ·) := by
        refine pairwise_ge_of_adj fun j hj => ?_
        rw [hb_get (j + 1) (by omega), hb_get j (by omega)]
        have h1 := hyg.2 ⟨j, by omega⟩ (by simp; omega)
        have h2 := hy_last (j + 1) (by omega)
        simp only [show (2 : ℕ) - 1 = 1 by rfl] at h1
        rcases hi with rfl | rfl <;> omega
      have hb_pos : ∀ x ∈ bwd y, 0 < x := fun x hx => by
        have := hb_min x hx; omega
      have hb_sum : (bwd y).sum = n := by
        have h1 : (bwd y).sum + ∑ j ∈ Finset.range m, (m - 1) =
            y.sum + ∑ j ∈ Finset.range m, 2 * j := by
          have hLHS : (bwd y).sum = ∑ j ∈ Finset.range m, (y.getD j 0 + 2 * j - (m - 1)) := by
            rw [list_sum_eq_sum_range, hbl]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (bwd y).length),
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < y.length)]
            exact hb_get j hj'
          have hY : y.sum = ∑ j ∈ Finset.range m, y.getD j 0 := by
            rw [list_sum_eq_sum_range, hlen]
          rw [hLHS, hY, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have := hy_last j hj'
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < y.length)]
          change y[j] + 2 * j - (m - 1) + (m - 1) = y[j] + 2 * j
          rcases hi with rfl | rfl <;> omega
        rw [sum_two_mul_range, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at h1
        omega
      exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hb_pair, hb_pos⟩, hb_sum⟩, hbl, hb_min⟩
    · refine List.ext_getElem (by simp [fwd, bwd, hlen]) fun j hj1 hj2 => ?_
      simp only [fwd, bwd, List.getElem_mapIdx]
      have := hy_last j (by simp [fwd, bwd, hlen] at hj1; omega)
      rcases hi with rfl | rfl <;> omega

/-! ## Section 2: General Gordon counts `bGen` satisfy Andrews' system -/

/-- Set of descending lists counted by `bGen r i m n`. -/
def setB (r i m n : ℕ) : Finset (List ℕ) :=
  (allDescPos n).filter (fun l => l.length = m ∧ isGordonB r i l)

lemma bGen_eq_card_setB (r i m n : ℕ) : bGen r i m n = (setB r i m n).card :=
  card_filter_partition_eq
    (fun p => Multiset.card p.parts = m ∧ isGordonB r i (partsDesc p))
    (fun l => l.length = m ∧ isGordonB r i l)
    (fun p => by simp only [length_partsDesc])
    (setB r i m n) (fun l => by simp only [setB, Finset.mem_filter, mem_allDescPos]; tauto)

lemma bGen_zero_zero (r i : ℕ) : bGen r i 0 0 = 1 := by
  rw [bGen_eq_card_setB]
  have h : setB r i 0 0 = {[]} := by
    ext l; simp only [setB, Finset.mem_filter, mem_allDescPos, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
    · rintro rfl; exact ⟨⟨⟨by simp, by simp⟩, by simp⟩, rfl, by simp [isGordonB]⟩
  rw [h, Finset.card_singleton]

lemma bGen_zero_pos (r i n : ℕ) (hn : 0 < n) : bGen r i 0 n = 0 := by
  rw [bGen_eq_card_setB, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨ha, hlen, _⟩
  have hnil := List.eq_nil_of_length_eq_zero hlen
  have hs := (mem_allDescPos.mp ha).2
  rw [hnil, List.sum_nil] at hs; omega

lemma bGen_pos_zero (r i m : ℕ) (hm : 0 < m) : bGen r i m 0 = 0 := by
  rw [bGen_eq_card_setB, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨ha, hlen, _⟩
  have := length_le_sum_of_pos (mem_allDescPos.mp ha).1.2
  have hs := (mem_allDescPos.mp ha).2
  omega

lemma bGen_gt (r i m n : ℕ) (hmn : n < m) : bGen r i m n = 0 := by
  rw [bGen_eq_card_setB, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨ha, hlen, _⟩
  have := length_le_sum_of_pos (mem_allDescPos.mp ha).1.2
  have hs := (mem_allDescPos.mp ha).2
  omega

/-- Subtract `1` from every element of a list. -/
def decAll (l : List ℕ) : List ℕ := l.map (· - 1)
/-- Add `1` to every element of a list. -/
def incAll (l : List ℕ) : List ℕ := l.map (· + 1)

lemma sum_decAll {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) : (decAll l).sum + l.length = l.sum := by
  induction l with
  | nil => simp [decAll]
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [decAll, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢; omega

lemma sum_incAll (l : List ℕ) : (incAll l).sum = l.sum + l.length := by
  induction l with
  | nil => simp [incAll]
  | cons a t ih =>
    simp only [incAll, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

lemma count_one_decAll {l : List ℕ} : (decAll l).count 1 = l.count 2 := by
  induction l with
  | nil => simp [decAll]
  | cons a t ih =>
    change (decAll (a :: t)).count 1 = (a :: t).count 2
    show ((a - 1) :: decAll t).count 1 = (a :: t).count 2
    rw [List.count_cons, List.count_cons, ih]
    by_cases h2 : a = 2
    · subst h2; simp
    · have h1 : a - 1 ≠ 1 := by omega
      simp [beq_false_of_ne h1, beq_false_of_ne h2]

lemma count_one_incAll {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : (incAll l).count 1 = 0 := by
  induction l with
  | nil => simp [incAll]
  | cons a t ih =>
    have ha : 0 < a := h a (by simp)
    have ht : (incAll t).count 1 = 0 := ih (fun x hx => h x (by simp [hx]))
    show ((a + 1) :: incAll t).count 1 = 0
    rw [List.count_cons, ht]
    simp [beq_false_of_ne (show a + 1 ≠ 1 by omega)]

lemma incAll_decAll {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) : incAll (decAll l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    simp [incAll, decAll, show a - 1 + 1 = a by omega,
      show t.map ((· + 1) ∘ (· - 1)) = t from by simpa [incAll, decAll, List.map_map] using ih (fun x hx => h x (by simp [hx]))]

lemma decAll_incAll (l : List ℕ) : decAll (incAll l) = l := by
  simp [decAll, incAll, List.map_map, Function.comp_def]

lemma isGordonB_incAll {r : ℕ} {l : List ℕ} (h : isGordonB r r l) (hpos : ∀ x ∈ l, 0 < x) :
    isGordonB r 1 (incAll l) := by
  refine ⟨by rw [count_one_incAll hpos], fun j hj => ?_⟩
  simp only [incAll, List.length_map, List.getElem_map] at hj ⊢
  have hjl : j.val < l.length := by simpa [incAll] using j.isLt
  have h1 := h.2 ⟨j.val, hjl⟩ hj; dsimp only at h1; omega

/-- For a descending list of positive integers, all `1`s lie at the end. -/
lemma take_drop_count_one {l : List ℕ} (hd : IsDescPos l) :
    l = l.take (l.length - l.count 1) ++ List.replicate (l.count 1) 1 := by
  set c := l.count 1
  have hcl : c ≤ l.length := List.count_le_length
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  by_cases hlt : j < l.length - c
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_replicate]
    -- The last `c` elements must all equal `1` because `l` is descending and positive.
    have hidx : ∀ k : ℕ, (hk : k < l.length) → l[k]'hk = 1 → l.length - c ≤ k := by
      intro k hk h1k
      have hge : ∀ t : ℕ, (ht : t < l.length) → k ≤ t → l[t]'ht = 1 := fun t ht hkt => by
        have hle := getElem_ge_of_le hd.1 hk ht hkt
        have hpos := hd.2 l[t] (List.getElem_mem ht)
        omega
      have hc_ge : l.length - k ≤ c := by
        have hsub : (l.drop k).count 1 = l.length - k := by
          have hall : ∀ x ∈ l.drop k, x = 1 := fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨u, hu, rfl⟩
            rw [List.getElem_drop]
            exact hge (k + u) (by simp at hu; omega) (by omega)
          rw [count_eq_length_of_forall hall, List.length_drop]
        rw [← hsub]
        have : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
        calc (l.drop k).count 1 ≤ (l.take k).count 1 + (l.drop k).count 1 := Nat.le_add_left _ _
          _ = (l.take k ++ l.drop k).count 1 := (List.count_append ..).symm
          _ = l.count 1 := by rw [← this]
      omega
    have hcount_eq : (l.drop (l.length - c)).count 1 = c := by
      have hno1 : ∀ k : ℕ, (hk : k < l.length - c) → l[k]'(by omega) ≠ 1 := fun k hk h1k => by
        have := hidx k (by omega) h1k; omega
      have htc : (l.take (l.length - c)).count 1 = 0 := by
        rw [List.count_eq_zero]
        intro hmem; rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, h1k⟩
        rw [List.getElem_take] at h1k
        exact hno1 k (by simp at hk; omega) h1k
      have := congrArg (List.count 1) (List.take_append_drop (l.length - c) l)
      rw [List.count_append, htc, zero_add] at this
      exact this
    have hall1 : ∀ x ∈ l.drop (l.length - c), x = 1 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨x, hx, hne⟩
      have hlt_c := count_lt_length_of_exists_ne hx hne
      rw [hcount_eq, List.length_drop] at hlt_c
      omega
    have hmem : l[j]'hj1 ∈ l.drop (l.length - c) := by
      rw [List.mem_iff_getElem]
      exact ⟨j - (l.length - c), by simp; omega, by rw [List.getElem_drop]; congr 1; omega⟩
    exact hall1 _ hmem

lemma count_one_take_ge_two {l : List ℕ} (hd : IsDescPos l) :
    ∀ x ∈ l.take (l.length - l.count 1), 2 ≤ x := by
  intro x hx
  have h1 := take_drop_count_one hd
  have htc : (l.take (l.length - l.count 1)).count 1 = 0 := by
    have := congrArg (List.count 1) h1
    rw [List.count_append, List.count_replicate_self] at this
    omega
  have hne : x ≠ 1 := fun h => by
    subst h; have := List.count_pos_iff.mpr hx; omega
  have hpos : 0 < x := hd.2 x (List.mem_of_mem_take hx)
  omega

/-- Andrews equation `i = 1`: `bGen r 1 m n = bGen r r m (n - m)` for `m ≤ n`. -/
lemma bGen_one_eq (r m n : ℕ) (hr : 2 ≤ r) (hmn : m ≤ n) :
    bGen r 1 m n = bGen r r m (n - m) := by
  rw [bGen_eq_card_setB, bGen_eq_card_setB]
  refine Finset.card_bij (fun l _ => decAll l) ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨ha, hlen, hc, hg⟩
    rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
    have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
      have hne : x ≠ 1 := fun h => by subst h; have := List.count_pos_iff.mpr hx; omega
      have := hd.2 x hx; omega
    have hd_pair : (decAll l).Pairwise (· ≥ ·) := by
      refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
      simp only [decAll, List.length_map, List.getElem_map] at ha hb ⊢
      have := getElem_ge_of_le hd.1 ha hb hab.le; omega
    have hd_pos : ∀ x ∈ decAll l, 0 < x := fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have := hge2 y hy; omega
    have hd_sum : (decAll l).sum = n - m := by
      have := sum_decAll (l := l) (fun x hx => by have := hge2 x hx; omega)
      omega
    have hd_c : (decAll l).count 1 ≤ r - 1 := by
      rw [count_one_decAll]
      by_contra hgt; push Not at hgt
      have hl_pos : 0 < l.count 2 := by omega
      rcases List.mem_iff_getElem.mp (List.count_pos_iff.mp hl_pos) with ⟨a, ha, ha2⟩
      -- Find `r` elements equal to `2`, impossible by `isGordonB`.
      have hsub : ∀ j : ℕ, (hj : j + (r - 1) < l.length) →
          ¬ (l[j]'(by omega) = 2 ∧ l[j + (r - 1)]'hj = 2) := fun j hj ⟨h1, h2⟩ => by
        have h3 := hg ⟨j, by omega⟩ hj; dsimp only at h3; omega
      -- All occurrences of `2` form a contiguous block of length `l.count 2 ≥ r`.
      have hblock : ∀ k : ℕ, (hk : k < l.length) → l[k]'hk = 2 →
          ∀ t : ℕ, (ht : t < l.length) → k ≤ t → l[t]'ht = 2 := fun k hk h2k t ht hkt => by
        have hle := getElem_ge_of_le hd.1 hk ht hkt
        have := hge2 l[t] (List.getElem_mem ht); omega
      have hdrop : (l.drop (l.length - l.count 2)).count 2 = l.count 2 := by
        have htk : (l.take (l.length - l.count 2)).count 2 = 0 := by
          rw [List.count_eq_zero]; intro hm
          rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hk2⟩
          rw [List.getElem_take] at hk2
          have hall2 : ∀ u : ℕ, (hu : u < l.length) → k ≤ u → l[u]'hu = 2 :=
            hblock k (by simp at hk; omega) hk2
          have hge_len : l.length - k ≤ l.count 2 := by
            have h2d : (l.drop k).count 2 = l.length - k := by
              rw [count_eq_length_of_forall (fun x hx => by
                rcases List.mem_iff_getElem.mp hx with ⟨u, hu, rfl⟩
                rw [List.getElem_drop]; exact hall2 (k + u) (by simp at hu; omega) (by omega)),
                List.length_drop]
            rw [← h2d]
            calc (l.drop k).count 2 ≤ (l.take k).count 2 + (l.drop k).count 2 := Nat.le_add_left _ _
              _ = l.count 2 := by rw [← List.count_append, List.take_append_drop]
          simp at hk; omega
        have := congrArg (List.count 2) (List.take_append_drop (l.length - l.count 2) l)
        rw [List.count_append, htk, zero_add] at this; exact this
      have hlast2 : l[l.length - 1]'(by omega) = 2 := hblock a ha ha2 (l.length - 1) (by omega) (by omega)
      have hfirst2 : l[l.length - r]'(by omega) = 2 := by
        by_contra hne
        have hlt_count : (l.drop (l.length - r + 1)).count 2 = l.count 2 := by
          have hle2 : ∀ k : ℕ, (hk : k < l.length - r + 1) → l[k]'(by omega) ≠ 2 := fun k hk hk2 => by
            have hle := getElem_ge_of_le hd.1 (by omega : k < l.length) (by omega : l.length - r < l.length) (by omega)
            have := hge2 l[l.length - r] (List.getElem_mem _); omega
          have htk : (l.take (l.length - r + 1)).count 2 = 0 := by
            rw [List.count_eq_zero]; intro hm
            rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hk2⟩
            rw [List.getElem_take] at hk2; exact hle2 k (by simp at hk; omega) hk2
          have := congrArg (List.count 2) (List.take_append_drop (l.length - r + 1) l)
          rw [List.count_append, htk, zero_add] at this; exact this
        have := List.count_le_length (a := 2) (l := l.drop (l.length - r + 1))
        rw [hlt_count, List.length_drop] at this; omega
      have hl_ge_r : r ≤ l.length := le_trans (by omega : r ≤ l.count 2) List.count_le_length
      have hlr_lt : l.length - r + (r - 1) < l.length := by omega
      have heq_last : l[l.length - r + (r - 1)]'hlr_lt = l[l.length - 1]'(by omega) := by congr 1; omega
      exact hsub (l.length - r) hlr_lt ⟨hfirst2, heq_last.trans hlast2⟩
    have hd_g : isGordonB r r (decAll l) := by
      refine ⟨hd_c, fun j hj => ?_⟩
      simp only [decAll, List.length_map, List.getElem_map] at hj ⊢
      have hjl : j.val < l.length := by simpa [decAll] using j.isLt
      have h1 := hg ⟨j.val, hjl⟩ hj; dsimp only at h1
      have h2 := hge2 (l[j.val + (r - 1)]'hj) (List.getElem_mem hj)
      omega
    exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hd_pair, hd_pos⟩, hd_sum⟩,
      by simp [decAll, hlen], hd_g⟩
  · intro l1 hl1 l2 hl2 heq
    have h1 : ∀ x ∈ l1, 1 ≤ x := fun x hx => (mem_allDescPos.mp (Finset.mem_filter.mp hl1).1).1.2 x hx
    have h2 : ∀ x ∈ l2, 1 ≤ x := fun x hx => (mem_allDescPos.mp (Finset.mem_filter.mp hl2).1).1.2 x hx
    rw [← incAll_decAll h1, ← incAll_decAll h2, heq]
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨ha, hlen, hg⟩
    rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
    refine ⟨incAll y, ?_, decAll_incAll y⟩
    have hp : (incAll y).Pairwise (· ≥ ·) := by
      refine List.pairwise_iff_getElem.mpr fun a b ha' hb' hab => ?_
      simp only [incAll, List.length_map, List.getElem_map] at ha' hb' ⊢
      have := getElem_ge_of_le hd.1 ha' hb' hab.le; omega
    have hpos : ∀ x ∈ incAll y, 0 < x := fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; omega
    have hsum : (incAll y).sum = n := by rw [sum_incAll, hs, hlen]; omega
    exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hp, hpos⟩, hsum⟩,
      by simp [incAll, hlen], isGordonB_incAll hg hd.2⟩

/-- Andrews recurrence for `2 ≤ i ≤ r`:
`bGen r i m n = bGen r (i - 1) m n + bGen r (r - i + 1) (m - (i - 1)) (n - m)` for `i - 1 ≤ m ≤ n`. -/
lemma bGen_step_eq (r i m n : ℕ) (hr : 2 ≤ r) (hi2 : 2 ≤ i) (hir : i ≤ r) :
    bGen r i m n = bGen r (i - 1) m n +
      if i - 1 ≤ m ∧ m ≤ n then bGen r (r - i + 1) (m - (i - 1)) (n - m) else 0 := by
  rw [bGen_eq_card_setB, bGen_eq_card_setB, bGen_eq_card_setB]
  have hsub : setB r (i - 1) m n ⊆ setB r i m n := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨ha, hlen, hc, hg⟩
    exact Finset.mem_filter.mpr ⟨ha, hlen, by omega, hg⟩
  have hsplit : (setB r i m n).card = (setB r (i - 1) m n).card +
      (setB r i m n \ setB r (i - 1) m n).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  rw [hsplit]; congr 1
  by_cases hcond : i - 1 ≤ m ∧ m ≤ n
  · rw [if_pos hcond]
    -- Bijection: strip `i - 1` trailing `1`s and decrement the remaining `m - (i - 1)` parts by `1`.
    refine Finset.card_bij (fun l _ => decAll (l.take (m - (i - 1)))) ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_sdiff.mp hl with ⟨hl1, hl2⟩
      rcases Finset.mem_filter.mp hl1 with ⟨ha, hlen, hc, hg⟩
      rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
      have hc_eq : l.count 1 = i - 1 := by
        by_contra hne
        exact hl2 (Finset.mem_filter.mpr ⟨ha, hlen, by omega, hg⟩)
      have hdecomp : l = l.take (m - (i - 1)) ++ List.replicate (i - 1) 1 := by
        have := take_drop_count_one hd; rwa [hlen, hc_eq] at this
      have hge2 : ∀ x ∈ l.take (m - (i - 1)), 2 ≤ x := by
        have := count_one_take_ge_two hd; rwa [hlen, hc_eq] at this
      set t := l.take (m - (i - 1))
      have ht_len : t.length = m - (i - 1) := by simp [t, hlen]
      have hd_pair : (decAll t).Pairwise (· ≥ ·) := by
        refine List.pairwise_iff_getElem.mpr fun a b ha' hb' hab => ?_
        simp only [decAll, List.length_map, List.getElem_map] at ha' hb' ⊢
        have hta : l[a]'(by omega) = t[a]'ha' := by simp [t]
        have htb : l[b]'(by omega) = t[b]'hb' := by simp [t]
        have := getElem_ge_of_le hd.1 (by omega : a < l.length) (by omega : b < l.length) hab.le
        omega
      have hd_pos : ∀ x ∈ decAll t, 0 < x := fun x hx => by
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have := hge2 y hy; omega
      have hd_sum : (decAll t).sum = n - m := by
        have hts : t.sum + (i - 1) = n := by
          have := congrArg List.sum hdecomp
          simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at this
          omega
        have hsd := sum_decAll (l := t) (fun x hx => by have := hge2 x hx; omega)
        omega
      have hd_c : (decAll t).count 1 ≤ (r - i + 1) - 1 := by
        rw [count_one_decAll]
        show t.count 2 ≤ r - i
        by_contra hgt; push Not at hgt
        have ht_pair : t.Pairwise (· ≥ ·) := List.Pairwise.sublist (List.take_sublist _ _) hd.1
        have hle_m : r - i + 1 ≤ t.length := le_trans (by omega : r - i + 1 ≤ t.count 2) List.count_le_length
        have hidx_pos : r ≤ m := by omega
        have ht_2 : t[t.length - (r - i + 1)]'(by omega) = 2 := by
          by_contra hne
          have hlt2 : t.count 2 ≤ r - i := by
            have htk : (t.take (t.length - (r - i + 1) + 1)).count 2 = 0 := by
              rw [List.count_eq_zero]; intro hm
              rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hk2⟩
              rw [List.getElem_take] at hk2
              have := getElem_ge_of_le ht_pair (by simp at hk; omega : k < t.length) (by omega : t.length - (r - i + 1) < t.length) (by simp at hk; omega)
              have := hge2 t[t.length - (r - i + 1)] (List.getElem_mem _); omega
            have hsp := congrArg (List.count 2) (List.take_append_drop (t.length - (r - i + 1) + 1) t)
            rw [List.count_append, htk, zero_add] at hsp
            have := List.count_le_length (a := 2) (l := t.drop (t.length - (r - i + 1) + 1))
            rw [hsp, List.length_drop] at this; omega
          omega
        have hl_2 : l[m - r]'(by omega) = 2 := by
          have : m - r = t.length - (r - i + 1) := by omega
          simpa [t, this] using ht_2
        have hl_1 : l[m - 1]'(by omega) = 1 := by
          have := congrArg (fun u => u[m - 1]?) hdecomp
          rw [List.getElem?_eq_getElem (by omega : m - 1 < l.length)] at this
          rw [List.getElem?_append_right (by simp [t, hlen]; omega)] at this
          simpa [t, hlen, show m - 1 - (m - (i - 1)) < i - 1 by omega] using this
        have hgap := hg ⟨m - r, by omega⟩ (show m - r + (r - 1) < l.length by omega)
        have hidx_eq : m - r + (r - 1) = m - 1 := by omega
        simp only [hidx_eq, hl_2, hl_1] at hgap
        omega
      have hd_g : isGordonB r (r - i + 1) (decAll t) := by
        refine ⟨hd_c, fun j hj => ?_⟩
        simp only [decAll, List.length_map, List.getElem_map] at hj ⊢
        have hj1 : j.val < t.length := by simpa [decAll] using j.isLt
        have hta : l[j.val]'(by omega) = t[j.val]'hj1 := by simp [t]
        have htb : l[j.val + (r - 1)]'(by omega) = t[j.val + (r - 1)]'hj := by simp [t]
        have h1 := hg ⟨j.val, by omega⟩ (show j.val + (r - 1) < l.length by omega); dsimp only at h1
        have h2 := hge2 (t[j.val + (r - 1)]'hj) (List.getElem_mem hj)
        omega
      exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hd_pair, hd_pos⟩, hd_sum⟩,
        by simp [decAll, ht_len], hd_g⟩
    · intro l1 hl1 l2 hl2 heq
      rcases Finset.mem_sdiff.mp hl1 with ⟨hl1a, hl1b⟩
      rcases Finset.mem_sdiff.mp hl2 with ⟨hl2a, hl2b⟩
      rcases Finset.mem_filter.mp hl1a with ⟨ha1, hlen1, hc1, hg1⟩
      rcases Finset.mem_filter.mp hl2a with ⟨ha2, hlen2, hc2, hg2⟩
      have hd1 := (mem_allDescPos.mp ha1).1
      have hd2 := (mem_allDescPos.mp ha2).1
      have hce1 : l1.count 1 = i - 1 := by
        by_contra hne; exact hl1b (Finset.mem_filter.mpr ⟨ha1, hlen1, by omega, hg1⟩)
      have hce2 : l2.count 1 = i - 1 := by
        by_contra hne; exact hl2b (Finset.mem_filter.mpr ⟨ha2, hlen2, by omega, hg2⟩)
      have hdec1 : l1 = l1.take (m - (i - 1)) ++ List.replicate (i - 1) 1 := by
        have := take_drop_count_one hd1; rwa [hlen1, hce1] at this
      have hdec2 : l2 = l2.take (m - (i - 1)) ++ List.replicate (i - 1) 1 := by
        have := take_drop_count_one hd2; rwa [hlen2, hce2] at this
      have h1_pos : ∀ x ∈ l1.take (m - (i - 1)), 1 ≤ x := fun x hx =>
        hd1.2 x (List.mem_of_mem_take hx)
      have h2_pos : ∀ x ∈ l2.take (m - (i - 1)), 1 ≤ x := fun x hx =>
        hd2.2 x (List.mem_of_mem_take hx)
      have ht_eq : l1.take (m - (i - 1)) = l2.take (m - (i - 1)) := by
        rw [← incAll_decAll h1_pos, ← incAll_decAll h2_pos, heq]
      rw [hdec1, hdec2, ht_eq]
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨ha, hlen, hc, hg⟩
      rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
      let l := incAll y ++ List.replicate (i - 1) 1
      have hl_len : l.length = m := by simp [l, incAll, hlen]; omega
      have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨z, _, rfl⟩; omega
        · rw [List.mem_replicate] at h2; omega
      have hl_pair : l.Pairwise (· ≥ ·) := by
        refine pairwise_ge_of_getElem fun a b ha' hb' hab => ?_
        by_cases hb1 : b < y.length
        · rw [List.getElem_append_left (by simp [incAll]; omega),
              List.getElem_append_left (by simp [incAll]; omega)]
          simp only [incAll, List.getElem_map]
          have := getElem_ge_of_le hd.1 (by omega : a < y.length) hb1 hab.le; omega
        · rw [List.getElem_append_right (by simp [incAll]; omega)]
          simp only [List.getElem_replicate]
          have := hl_pos l[a] (List.getElem_mem ha'); omega
      have hl_sum : l.sum = n := by
        simp only [l, List.sum_append, sum_incAll, List.sum_replicate, smul_eq_mul, mul_one, hlen, hs]; omega
      have hl_c : l.count 1 = i - 1 := by
        simp [l, List.count_append, count_one_incAll hd.2, List.count_replicate_self]
      have hl_g : isGordonB r i l := by
        refine ⟨by rw [hl_c], fun j hj => ?_⟩
        by_cases h1 : j.val + (r - 1) < y.length
        · rw [List.getElem_append_left (by simp [incAll]; omega),
              List.getElem_append_left (by simp [incAll]; omega)]
          simp only [incAll, List.getElem_map]
          have h2 := hg ⟨j.val, by omega⟩ h1; dsimp only at h2; omega
        · rw [List.getElem_append_right (by simp [incAll]; omega)]
          simp only [List.getElem_replicate]
          have hjy : j.val < y.length := by omega
          rw [List.getElem_append_left (by simp [incAll]; omega)]
          simp only [incAll, List.getElem_map]
          by_contra hlt2; push Not at hlt2
          have hyj : y[j.val]'hjy = 1 := by
            have := hd.2 y[j.val] (List.getElem_mem hjy); omega
          have hge_c : y.length - j.val ≤ y.count 1 := by
            have hall : ∀ x ∈ y.drop j.val, x = 1 := fun x hx => by
              rcases List.mem_iff_getElem.mp hx with ⟨u, hu, rfl⟩
              rw [List.getElem_drop]
              have hju : j.val + u < y.length := by simp at hu; omega
              have := getElem_ge_of_le hd.1 hjy hju (by omega)
              have := hd.2 y[j.val + u] (List.getElem_mem hju); omega
            have hcd : (y.drop j.val).count 1 = y.length - j.val := by
              rw [count_eq_length_of_forall hall, List.length_drop]
            rw [← hcd]
            calc (y.drop j.val).count 1 ≤ (y.take j.val).count 1 + (y.drop j.val).count 1 := Nat.le_add_left _ _
              _ = y.count 1 := by rw [← List.count_append, List.take_append_drop]
          omega
      refine ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hl_pair, hl_pos⟩, hl_sum⟩, hl_len, hl_g⟩, ?_⟩, ?_⟩
      · intro hbad; rcases Finset.mem_filter.mp hbad with ⟨_, _, hcb, _⟩; omega
      · have htk : l.take (m - (i - 1)) = incAll y := by
          simp [l, show m - (i - 1) = (incAll y).length by simp [incAll, hlen]]
        rw [htk, decAll_incAll]
  · rw [if_neg hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨hl1, hl2⟩
    rcases Finset.mem_filter.mp hl1 with ⟨ha, hlen, hc, hg⟩
    rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
    have hc_eq : l.count 1 = i - 1 := by
      by_contra hne
      exact hl2 (Finset.mem_filter.mpr ⟨ha, hlen, by omega, hg⟩)
    have h1 : i - 1 ≤ m := by rw [← hlen, ← hc_eq]; exact List.count_le_length
    have h2 : m ≤ n := by rw [← hlen, ← hs]; exact length_le_sum_of_pos hd.2
    exact hcond ⟨h1, h2⟩

/-! ## Section 3: Afsharijoo's new-part identities for `r = 2` and `r = 3` -/

/-- Set of descending lists counted by `cNew r i m n`. -/
def setC (r i m n : ℕ) : Finset (List ℕ) :=
  (allDescPos n).filter (fun l => l.length = m ∧ l.count 1 ≤ i - 1 ∧ newPart i l r = 0)

lemma cNew_eq_card_setC (r i m n : ℕ) : cNew r i m n = (setC r i m n).card :=
  card_filter_partition_eq
    (fun p => Multiset.card p.parts = m ∧ p.parts.count 1 ≤ i - 1 ∧ newPart i (partsDesc p) r = 0)
    (fun l => l.length = m ∧ l.count 1 ≤ i - 1 ∧ newPart i l r = 0)
    (fun p => by simp only [length_partsDesc, count_partsDesc])
    (setC r i m n) (fun l => by simp only [setC, Finset.mem_filter, mem_allDescPos]; tauto)

lemma cNew_zero_zero (r i : ℕ) (hr : 1 ≤ r) : cNew r i 0 0 = 1 := by
  rw [cNew_eq_card_setC]
  have h : setC r i 0 0 = {[]} := by
    ext l; simp only [setC, Finset.mem_filter, mem_allDescPos, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
    · rintro rfl
      refine ⟨⟨⟨by simp, by simp⟩, by simp⟩, rfl, by simp, ?_⟩
      have h0 : ∀ k : ℕ, 1 ≤ k → newPartAux i [] k = (0, 0) := by
        intro k hk; induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp [newPartAux, getPart]
          | succ k => simp [newPartAux, ih (by omega)]
      simp [newPart, h0 r hr]
  rw [h, Finset.card_singleton]

lemma cNew_zero_pos (r i n : ℕ) (hn : 0 < n) : cNew r i 0 n = 0 := by
  rw [cNew_eq_card_setC, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨ha, hlen, _⟩
  have := (mem_allDescPos.mp ha).2
  rw [List.eq_nil_of_length_eq_zero hlen, List.sum_nil] at this; omega

lemma cNew_gt (r i m n : ℕ) (hmn : n < m) : cNew r i m n = 0 := by
  rw [cNew_eq_card_setC, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨ha, hlen, _⟩
  have := length_le_sum_of_pos (mem_allDescPos.mp ha).1.2
  have := (mem_allDescPos.mp ha).2
  omega

/-- Exact characterization of `newPart i l 2 = 0` for `l ≠ []` descending positive, `i ∈ {1, 2}`. -/
lemma newPart2_eq_zero_iff {i : ℕ} {l : List ℕ} (hd : IsDescPos l) (hl : 0 < l.length)
    (hi : i = 1 ∨ i = 2) :
    newPart i l 2 = 0 ↔ l.length + 1 - i < l[l.length - 1]'(by omega) := by
  have hpos : 0 < l[l.length - 1]'(by omega) := hd.2 _ (List.getElem_mem _)
  have hgp : getPart l l.length = l[l.length - 1]'(by omega) := by
    unfold getPart; rw [dif_pos ⟨by omega, le_rfl⟩]
  have h1 : newPartAux i l 1 = (l[l.length - 1]'(by omega), l[l.length - 1]'(by omega)) := by
    simp only [newPartAux, hgp]
  unfold newPart
  simp only [newPartAux, hgp, hpos.ne', ↓reduceIte]
  rcases hi with rfl | rfl
  · simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, show l.length + 2 - 1 = l.length + 1 by omega]
    by_cases hle : l[l.length - 1]'(by omega) ≤ l.length + 1
    · rw [if_pos hle]
      unfold getPart
      by_cases hbd : 1 ≤ l.length + 1 - l[l.length - 1]'(by omega) ∧
          l.length + 1 - l[l.length - 1]'(by omega) ≤ l.length
      · rw [dif_pos hbd]
        have := hd.2 (l[l.length + 1 - l[l.length - 1]'(by omega) - 1]'(by omega)) (List.getElem_mem (by omega))
        omega
      · rw [dif_neg hbd]; omega
    · rw [if_neg hle]; omega
  · simp only [le_refl, ↓reduceIte, show l.length + 1 - 2 = l.length - 1 by omega]
    by_cases hle : l[l.length - 1]'(by omega) ≤ l.length
    · rw [if_pos hle]
      unfold getPart
      by_cases hbd : 1 ≤ l.length - l[l.length - 1]'(by omega) ∧
          l.length - l[l.length - 1]'(by omega) ≤ l.length
      · rw [dif_pos hbd]
        have := hd.2 (l[l.length - l[l.length - 1]'(by omega) - 1]'(by omega)) (List.getElem_mem (by omega))
        omega
      · rw [dif_neg hbd]; omega
    · rw [if_neg hle]; omega

/-- Part 3 (`r = 2`): `cNew 2 i m n = bGen 2 i m n` follows directly from parent Theorem 4.1 (`k = 1`). -/
theorem cNew_two_eq_bGen (i m n : ℕ) (hi : i = 1 ∨ i = 2) :
    cNew 2 i m n = bGen 2 i m n := by
  have hc : cNew 2 i m n = c 1 i m n := by
    rw [cNew_eq_card_setC]
    refine (card_filter_partition_eq
      (fun p => Multiset.card p.parts = m ∧ ∀ x ∈ p.parts, m + 1 - i < x)
      (fun l => l.length = m ∧ ∀ x ∈ l, m + 1 - i < x)
      (fun p => by simp only [length_partsDesc, mem_partsDesc])
      (setC 2 i m n) (fun l => ?_)).symm
    simp only [setC, Finset.mem_filter, mem_allDescPos]
    constructor
    · rintro ⟨⟨hd, hs⟩, hlen, hc1, hnp⟩
      refine ⟨hd, hs, hlen, ?_⟩
      cases m with
      | zero => simp [List.eq_nil_of_length_eq_zero hlen]
      | succ m' =>
        have hlast := (newPart2_eq_zero_iff hd (by omega) hi).mp hnp
        intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        have hle := getElem_ge_of_le hd.1 hj (by omega : l.length - 1 < l.length) (by omega)
        omega
    · rintro ⟨hd, hs, hlen, hmin⟩
      refine ⟨⟨hd, hs⟩, hlen, ?_, ?_⟩
      · cases m with
        | zero => simp [List.eq_nil_of_length_eq_zero hlen]
        | succ m' =>
          rcases hi with rfl | rfl
          · have h1n : 1 ∉ l := fun h1 => by have := hmin 1 h1; omega
            simp [List.count_eq_zero.mpr h1n]
          · by_cases hm0 : m' = 0
            · subst hm0; have := List.count_le_length (a := 1) (l := l); omega
            · have h1n : 1 ∉ l := fun h1 => by have := hmin 1 h1; omega
              simp [List.count_eq_zero.mpr h1n]
      · cases m with
        | zero =>
          rw [List.eq_nil_of_length_eq_zero hlen]; simp [newPart, newPartAux, getPart]
        | succ m' =>
          exact (newPart2_eq_zero_iff hd (by omega) hi).mpr (by
            have := hmin l[l.length - 1] (List.getElem_mem _); omega)
  have hb : bGen 2 i m n = b 1 i m n := by
    rw [bGen_eq_card_setB]
    refine (card_filter_partition_eq
      (fun p => Multiset.card p.parts = m ∧ (∀ x ∈ p.parts, 1 ≤ x) ∧
        p.parts.count 1 ≤ i - 1 ∧ p.parts.Nodup ∧ ∀ x ∈ p.parts, x + 1 ∉ p.parts)
      (fun l => l.length = m ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.count 1 ≤ i - 1 ∧ l.Nodup ∧ ∀ x ∈ l, x + 1 ∉ l)
      (fun p => by simp only [length_partsDesc, mem_partsDesc, count_partsDesc, nodup_partsDesc])
      (setB 2 i m n) (fun l => ?_)).symm
    · simp only [setB, Finset.mem_filter, mem_allDescPos]
      constructor
      · rintro ⟨⟨hd, hs⟩, hlen, hg⟩
        rcases (isGordonB_two_iff hd.1).mp hg with ⟨hc1, hnd, hnc⟩
        exact ⟨hd, hs, hlen, fun x hx => hd.2 x hx, hc1, hnd, hnc⟩
      · rintro ⟨hd, hs, hlen, _, hc1, hnd, hnc⟩
        exact ⟨⟨hd, hs⟩, hlen, (isGordonB_two_iff hd.1).mpr ⟨hc1, hnd, hnc⟩⟩
  rw [hc, hb, parent_thm41 n m 1 i le_rfl hi]

/-- Explicit characterization of `newPart i l 3 = 0` for `l ≠ []` descending positive, `i ∈ {1, 2, 3}`. -/
lemma newPart3_eq_zero_iff {i : ℕ} {l : List ℕ} (hd : IsDescPos l) (hl : 0 < l.length)
    (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    newPart i l 3 = 0 ↔
      let m := l.length
      let p1 := l[m - 1]'(by omega)
      (m + (if i = 1 then 1 else 0) ≤ p1) ∨
      (p1 < m + (if i = 1 then 1 else 0) ∧
        m + (3 - i) ≤ p1 + l[m + (if i = 1 then 1 else 0) - p1 - 1]'(by
          have hp1 : 0 < l[m - 1]'(by omega) := hd.2 _ (List.getElem_mem _)
          split_ifs <;> omega)) := by
  have hgp : getPart l l.length = l[l.length - 1]'(by omega) := by
    unfold getPart; rw [dif_pos ⟨by omega, le_rfl⟩]
  have hp1_pos : 0 < l[l.length - 1]'(by omega) := hd.2 _ (List.getElem_mem _)
  have haux : ∀ (s1 s2 : ℕ) (hs1 : s1 ≤ 1) (hs2 : s2 ≤ 2),
      (if (2 : ℕ) ≤ i then l.length else l.length + 2 - i) = l.length + s1 →
      (if (3 : ℕ) ≤ i then l.length else l.length + 3 - i) = l.length + s2 →
      (newPart i l 3 = 0 ↔
        (l.length + s1 ≤ l[l.length - 1]'(by omega)) ∨
        (l[l.length - 1]'(by omega) < l.length + s1 ∧
          l.length + s2 ≤ l[l.length - 1]'(by omega) + l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by have := hp1_pos; omega))) := by
    intro s1 s2 hs1 hs2 hc2 hc3
    have hidx2 : (if (2 : ℕ) ≤ i then l.length - l[l.length - 1]'(by omega)
                  else l.length + 2 - i - l[l.length - 1]'(by omega)) =
                 l.length + s1 - l[l.length - 1]'(by omega) := by
      split_ifs at hc2 ⊢ <;> omega
    have h2 : newPartAux i l 2 =
        (if l[l.length - 1]'(by omega) ≤ l.length + s1
         then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0,
         l[l.length - 1]'(by omega) +
         if l[l.length - 1]'(by omega) ≤ l.length + s1
         then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0) := by
      rw [newPartAux.eq_3, newPartAux.eq_2]
      simp only [hgp, hp1_pos.ne', ↓reduceIte, Nat.zero_add, hc2, hidx2]
    have h3 : newPart i l 3 =
        let p2 := if l[l.length - 1]'(by omega) ≤ l.length + s1
                  then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0
        if p2 = 0 then 0
        else if l[l.length - 1]'(by omega) + p2 ≤ l.length + s2
        then getPart l (l.length + s2 - (l[l.length - 1]'(by omega) + p2)) else 0 := by
      change (newPartAux i l 3).1 = _
      rw [newPartAux.eq_3, h2]
      dsimp only
      by_cases h0 : (if l[l.length - 1]'(by omega) ≤ l.length + s1
          then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0) = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        have hidx3 : (if (3 : ℕ) ≤ i then l.length - (l[l.length - 1]'(by omega) +
              if l[l.length - 1]'(by omega) ≤ l.length + s1
              then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0)
            else l.length + 3 - i - (l[l.length - 1]'(by omega) +
              if l[l.length - 1]'(by omega) ≤ l.length + s1
              then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0)) =
            l.length + s2 - (l[l.length - 1]'(by omega) +
              if l[l.length - 1]'(by omega) ≤ l.length + s1
              then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0) := by
          split_ifs at hc3 ⊢ <;> omega
        rw [hc3, hidx3]
    rw [h3]; dsimp only
    by_cases hlt : l[l.length - 1]'(by omega) < l.length + s1
    · have hbd : 1 ≤ l.length + s1 - l[l.length - 1]'(by omega) ∧
          l.length + s1 - l[l.length - 1]'(by omega) ≤ l.length := by omega
      have hgp2 : getPart l (l.length + s1 - l[l.length - 1]'(by omega)) =
          l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by omega) := by
        unfold getPart; rw [dif_pos hbd]
      have hp2_pos : 0 < l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by omega) :=
        hd.2 _ (List.getElem_mem _)
      simp only [hlt.le, ↓reduceIte, hgp2, hp2_pos.ne',
        show ¬(l.length + s1 ≤ l[l.length - 1]'(by omega)) by omega, false_or, hlt, true_and]
      by_cases hle2 : l[l.length - 1]'(by omega) + l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by omega) ≤ l.length + s2
      · rw [if_pos hle2]; unfold getPart
        by_cases hbd2 : 1 ≤ l.length + s2 - (l[l.length - 1]'(by omega) + l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by omega)) ∧
            l.length + s2 - (l[l.length - 1]'(by omega) + l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by omega)) ≤ l.length
        · rw [dif_pos hbd2]
          have hpos2 := hd.2 _ (List.getElem_mem (by omega : l.length + s2 - (l[l.length - 1]'(by omega) + l[l.length + s1 - l[l.length - 1]'(by omega) - 1]'(by omega)) - 1 < l.length))
          omega
        · rw [dif_neg hbd2]; omega
      · rw [if_neg hle2]; omega
    · push Not at hlt
      have h0 : (if l[l.length - 1]'(by omega) ≤ l.length + s1
          then getPart l (l.length + s1 - l[l.length - 1]'(by omega)) else 0) = 0 := by
        by_cases heq : l[l.length - 1]'(by omega) = l.length + s1
        · rw [if_pos heq.le, heq, Nat.sub_self]; simp [getPart]
        · rw [if_neg (by omega)]
      rw [h0]; simp only [↓reduceIte, hlt, true_or, iff_true, show ¬(l[l.length - 1]'(by omega) < l.length + s1) by omega, false_and, or_false]
  rcases hi with rfl | rfl | rfl
  · simpa using haux 1 2 (by omega) (by omega) (by simp) (by simp)
  · simpa using haux 0 1 (by omega) (by omega) (by simp) (by simp)
  · simpa using haux 0 0 (by omega) (by omega) (by simp) (by simp)

/-- Delete / insert helpers at index `k`. -/
def delAt (l : List ℕ) (k : ℕ) : List ℕ := l.eraseIdx k
def insAt (l : List ℕ) (k v : ℕ) : List ℕ := l.insertIdx k v

lemma length_delAt {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    (delAt l k).length = l.length - 1 := by
  simp only [delAt, List.length_eraseIdx, hk, ↓reduceIte]

lemma length_insAt {l : List ℕ} {k v : ℕ} (hk : k ≤ l.length) :
    (insAt l k v).length = l.length + 1 := by
  simp only [insAt, List.length_insertIdx, hk, ↓reduceIte]

lemma getElem_delAt_lt {l : List ℕ} {k j : ℕ} (hj : j < k) (hjl : j < (delAt l k).length) :
    (delAt l k)[j]'hjl = l[j]'(by
      have := List.length_eraseIdx (l := l) (i := k); simp only [delAt] at hjl; split_ifs at this <;> omega) :=
  List.getElem_eraseIdx_of_lt (by
    have := List.length_eraseIdx (l := l) (i := k); simp only [delAt] at hjl; split_ifs at this <;> omega) hj

lemma getElem_delAt_ge {l : List ℕ} {k j : ℕ} (hj : k ≤ j) (hjl : j < (delAt l k).length) :
    (delAt l k)[j]'hjl = l[j + 1]'(by
      have := List.length_eraseIdx (l := l) (i := k); simp only [delAt] at hjl; split_ifs at this <;> omega) :=
  List.getElem_eraseIdx_of_ge (by
    have := List.length_eraseIdx (l := l) (i := k); simp only [delAt] at hjl; split_ifs at this <;> omega) hj

lemma getElem_insAt_lt {l : List ℕ} {k v j : ℕ} (hj : j < k) (hjl : j < (insAt l k v).length) :
    (insAt l k v)[j]'hjl = l[j]'(by
      have := List.length_insertIdx (as := l) (i := k) (a := v); simp only [insAt] at hjl; split_ifs at this <;> omega) := by
  simp only [insAt, List.getElem_insertIdx_of_lt hj]

lemma getElem_insAt_eq {l : List ℕ} {k v : ℕ} (hk : k ≤ l.length) :
    (insAt l k v)[k]'(by rw [length_insAt hk]; omega) = v := by
  simp only [insAt, List.getElem_insertIdx_self]

lemma getElem_insAt_gt {l : List ℕ} {k v j : ℕ} (hj : k < j) (hjl : j < (insAt l k v).length) :
    (insAt l k v)[j]'hjl = l[j - 1]'(by
      have := List.length_insertIdx (as := l) (i := k) (a := v); simp only [insAt] at hjl; split_ifs at this <;> omega) := by
  simp only [insAt, List.getElem_insertIdx_of_gt hj]

lemma sum_delAt {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    (delAt l k).sum + l[k]'hk = l.sum := by
  have h1 : delAt l k = l.take k ++ l.drop (k + 1) := by
    refine List.ext_getElem (by rw [length_delAt hk]; simp; omega) fun j hj1 hj2 => ?_
    by_cases hlt : j < k
    · rw [getElem_delAt_lt hlt hj1, List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [getElem_delAt_ge (by omega) hj1, List.getElem_append_right (by simp; omega), List.getElem_drop]
      congr 1; simp [show min k l.length = k by omega]; omega
  have hsp : l = l.take k ++ (l[k]'hk :: l.drop (k + 1)) := by
    rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
  have hs1 := congrArg List.sum h1
  have hs2 := congrArg List.sum hsp
  simp only [List.sum_append, List.sum_cons] at hs1 hs2; omega

lemma sum_insAt {l : List ℕ} {k v : ℕ} (hk : k ≤ l.length) :
    (insAt l k v).sum = l.sum + v := by
  have h1 : insAt l k v = l.take k ++ (v :: l.drop k) := by
    refine List.ext_getElem (by rw [length_insAt hk]; simp; omega) fun j hj1 hj2 => ?_
    by_cases hlt : j < k
    · rw [getElem_insAt_lt hlt hj1, List.getElem_append_left (by simp; omega), List.getElem_take]
    · by_cases heq : j = k
      · subst heq; rw [getElem_insAt_eq hk, List.getElem_append_right (by simp)]
        simp [show min j l.length = j by omega]
      · rw [getElem_insAt_gt (by omega) hj1, List.getElem_append_right (by simp; omega)]
        simp [show j - min k l.length = (j - k - 1) + 1 by omega, List.getElem_drop]
        congr 1; omega
  have hs := congrArg List.sum h1
  have hsp := congrArg List.sum (List.take_append_drop k l)
  simp only [List.sum_append, List.sum_cons] at hs hsp; omega

lemma delAt_insAt {l : List ℕ} {k v : ℕ} (hk : k ≤ l.length) :
    delAt (insAt l k v) k = l := by
  refine List.ext_getElem (by rw [length_delAt (by rw [length_insAt hk]; omega), length_insAt hk]; omega) fun j hj1 hj2 => ?_
  by_cases hlt : j < k
  · rw [getElem_delAt_lt hlt hj1, getElem_insAt_lt hlt]
  · rw [getElem_delAt_ge (by omega) hj1, getElem_insAt_gt (by omega)]; simp

lemma insAt_delAt {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    insAt (delAt l k) k (l[k]'hk) = l := by
  refine List.ext_getElem (by rw [length_insAt (by rw [length_delAt hk]; omega), length_delAt hk]; omega) fun j hj1 hj2 => ?_
  by_cases hlt : j < k
  · rw [getElem_insAt_lt hlt hj1, getElem_delAt_lt hlt]
  · by_cases heq : j = k
    · subst heq; rw [getElem_insAt_eq (by rw [length_delAt hk]; omega)]
    · rw [getElem_insAt_gt (by omega) hj1, getElem_delAt_ge (by omega)]; congr 1; omega

/-- Afsharijoo equation 1 for `r = 3`: `cNew 3 1 m n = cNew 3 3 m (n - m)` for `m ≤ n`. -/
lemma cNew3_one_eq (m n : ℕ) (hmn : m ≤ n) :
    cNew 3 1 m n = cNew 3 3 m (n - m) := by
  cases m with
  | zero =>
    cases n with
    | zero => simp [cNew_zero_zero]
    | succ n' => rw [cNew_zero_pos _ _ _ (by omega), Nat.sub_zero, cNew_zero_pos _ _ _ (by omega)]
  | succ m' =>
    rw [cNew_eq_card_setC, cNew_eq_card_setC]
    refine Finset.card_bij (fun l _ => decAll l) ?_ ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨ha, hlen, hc1, hnp⟩
      rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
      have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
        have hne : x ≠ 1 := fun h => by subst h; have := List.count_pos_iff.mpr hx; omega
        have := hd.2 x hx; omega
      have hch := (newPart3_eq_zero_iff hd (by omega) (Or.inl rfl)).mp hnp
      simp only [↓reduceIte, hlen, show 3 - 1 = 2 by rfl] at hch
      have hdl_len : (decAll l).length = m' + 1 := by simp [decAll, hlen]
      have hd_pair : (decAll l).Pairwise (· ≥ ·) := by
        refine List.pairwise_iff_getElem.mpr fun a b ha' hb' hab => ?_
        simp only [decAll, List.length_map, List.getElem_map] at ha' hb' ⊢
        have := getElem_ge_of_le hd.1 ha' hb' hab.le; omega
      have hd_pos : ∀ x ∈ decAll l, 0 < x := fun x hx => by
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := hge2 y hy; omega
      have hd_sum : (decAll l).sum = n - (m' + 1) := by
        have := sum_decAll (l := l) (fun x hx => by have := hge2 x hx; omega); omega
      have hd_c : (decAll l).count 1 ≤ 2 := by
        rw [count_one_decAll]
        by_contra hgt; push Not at hgt
        have hl_ge3 : 3 ≤ l.length := le_trans (by omega : 3 ≤ l.count 2) List.count_le_length
        have hlast3 : l[m']'(by omega) = 2 ∧ l[m' - 1]'(by omega) = 2 := by
          have hblock : ∀ k : ℕ, (hk : k < l.length) → l[k]'hk = 2 →
              ∀ t : ℕ, (ht : t < l.length) → k ≤ t → l[t]'ht = 2 := fun k hk h2k t ht hkt => by
            have := getElem_ge_of_le hd.1 hk ht hkt; have := hge2 l[t] (List.getElem_mem ht); omega
          rcases List.mem_iff_getElem.mp (List.count_pos_iff.mp (by omega : 0 < l.count 2)) with ⟨a, ha, ha2⟩
          refine ⟨hblock a ha ha2 m' (by omega) (by omega), ?_⟩
          by_contra hne
          have htk : (l.take m').count 2 = 0 := by
            rw [List.count_eq_zero]; intro hm
            rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hk2⟩
            rw [List.getElem_take] at hk2
            have := getElem_ge_of_le hd.1 (by simp at hk; omega : k < l.length) (by omega : m' - 1 < l.length) (by simp at hk; omega)
            have := hge2 l[m' - 1] (List.getElem_mem _); omega
          have hsp := congrArg (List.count 2) (List.take_append_drop m' l)
          rw [List.count_append, htk, zero_add] at hsp
          have := List.count_le_length (a := 2) (l := l.drop m')
          rw [hsp, List.length_drop] at this; omega
        rcases hch with h | ⟨_, hsum⟩
        · have : l[m' + 1 - 1]'(by omega) = l[m']'(by omega) := rfl; omega
        · have hp1 : l[m' + 1 - 1]'(by omega) = 2 := hlast3.1
          change m' + 1 + 2 ≤ l[m' + 1 - 1]'(by omega) + l[m' + 1 + 1 - l[m' + 1 - 1]'(by omega) - 1]'(by omega) at hsum
          simp only [hp1] at hsum
          have heq : l[m' + 1 + 1 - 2 - 1]'(by omega) = 2 := by
            convert hlast3.2 using 2; omega
          rw [heq] at hsum; omega
      have hd_np : newPart 3 (decAll l) 3 = 0 := by
        rw [newPart3_eq_zero_iff ⟨hd_pair, hd_pos⟩ (by omega) (Or.inr (Or.inr rfl))]
        simp only [show ¬(3 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 3 = 0 by rfl, hdl_len]
        have hlast : (decAll l)[m']'(by omega) = l[m']'(by omega) - 1 := by simp [decAll]
        rcases hch with h | ⟨hlt, hsum⟩
        · left; change m' + 1 ≤ (decAll l)[m']'_; rw [hlast]
          change m' + 1 + 1 ≤ l[m']'(by omega) at h; omega
        · right
          have hlt' : (decAll l)[m']'(by omega) < m' + 1 := by
            rw [hlast]; change l[m']'(by omega) < m' + 2 at hlt; omega
          refine ⟨hlt', ?_⟩
          have hidx : m' + 1 - (decAll l)[m']'(by omega) - 1 = m' + 1 + 1 - l[m']'(by omega) - 1 := by
            rw [hlast]; have := hge2 l[m'] (List.getElem_mem _); omega
          change m' + 1 ≤ (decAll l)[m']'_ + (decAll l)[m' + 1 - (decAll l)[m']'_ - 1]'_
          have hdec_get : (decAll l)[m' + 1 - (decAll l)[m']'(by omega) - 1]'(by omega) =
              l[m' + 1 + 1 - l[m']'(by omega) - 1]'(by omega) - 1 := by
            simp only [decAll, List.getElem_map]
            have h1 : l.getD (m' + 1 - (l[m']'(by omega) - 1) - 1) 0 =
                l[m' + 1 - (l[m']'(by omega) - 1) - 1]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            have h2 : l.getD (m' + 1 + 1 - l[m']'(by omega) - 1) 0 =
                l[m' + 1 + 1 - l[m']'(by omega) - 1]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
            have hidx' : m' + 1 - (l[m']'(by omega) - 1) - 1 = m' + 1 + 1 - l[m']'(by omega) - 1 := by
              have := hge2 l[m'] (List.getElem_mem _); omega
            congr 1; rw [← h1, ← h2, hidx']
          rw [hdec_get, hlast]
          have := hge2 l[m'] (List.getElem_mem _)
          have := hge2 l[m' + 1 + 1 - l[m']'(by omega) - 1] (List.getElem_mem _)
          change m' + 1 + 2 ≤ l[m']'(by omega) + l[m' + 1 + 1 - l[m']'(by omega) - 1]'(by omega) at hsum
          omega
      exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hd_pair, hd_pos⟩, hd_sum⟩, hdl_len, hd_c, hd_np⟩
    · intro l1 hl1 l2 hl2 heq
      have h1 : ∀ x ∈ l1, 1 ≤ x := fun x hx => (mem_allDescPos.mp (Finset.mem_filter.mp hl1).1).1.2 x hx
      have h2 : ∀ x ∈ l2, 1 ≤ x := fun x hx => (mem_allDescPos.mp (Finset.mem_filter.mp hl2).1).1.2 x hx
      rw [← incAll_decAll h1, ← incAll_decAll h2, heq]
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨ha, hlen, _, hnp⟩
      rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
      refine ⟨incAll y, ?_, decAll_incAll y⟩
      have hl_len : (incAll y).length = m' + 1 := by simp [incAll, hlen]
      have hp : (incAll y).Pairwise (· ≥ ·) := by
        refine List.pairwise_iff_getElem.mpr fun a b ha' hb' hab => ?_
        simp only [incAll, List.length_map, List.getElem_map] at ha' hb' ⊢
        have := getElem_ge_of_le hd.1 ha' hb' hab.le; omega
      have hpos : ∀ x ∈ incAll y, 0 < x := fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; omega
      have hsum : (incAll y).sum = n := by rw [sum_incAll, hs, hlen]; omega
      have hch := (newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inr rfl))).mp hnp
      simp only [show ¬(3 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 3 = 0 by rfl, hlen] at hch
      have hnp' : newPart 1 (incAll y) 3 = 0 := by
        rw [newPart3_eq_zero_iff ⟨hp, hpos⟩ (by omega) (Or.inl rfl)]
        simp only [↓reduceIte, show 3 - 1 = 2 by rfl, hl_len]
        have hlast : (incAll y)[m']'(by omega) = y[m']'(by omega) + 1 := by simp [incAll]
        rcases hch with h | ⟨hlt, hsum'⟩
        · left; change m' + 1 + 1 ≤ (incAll y)[m']'_; rw [hlast]
          change m' + 1 ≤ y[m']'(by omega) at h; omega
        · right
          have hlt' : (incAll y)[m']'(by omega) < m' + 1 + 1 := by
            rw [hlast]; change y[m']'(by omega) < m' + 1 at hlt; omega
          refine ⟨hlt', ?_⟩
          have hidx : m' + 1 + 1 - (incAll y)[m']'(by omega) - 1 =
              m' + 1 - y[m']'(by omega) - 1 := by rw [hlast]; omega
          change m' + 1 + 2 ≤ (incAll y)[m']'_ + (incAll y)[m' + 1 + 1 - (incAll y)[m']'_ - 1]'_
          rw [show (incAll y)[m' + 1 + 1 - (incAll y)[m']'(by omega) - 1]'(by omega) =
              y[m' + 1 - y[m']'(by omega) - 1]'(by omega) + 1 by simp [incAll, hidx], hlast]
          change m' + 1 ≤ y[m']'(by omega) + y[m' + 1 - y[m']'(by omega) - 1]'(by omega) at hsum'
          omega
      exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hp, hpos⟩, hsum⟩, hl_len,
        by rw [count_one_incAll hd.2], hnp'⟩

lemma length_delAt2 {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length - 1) :
    (delAt (delAt l i) j).length = l.length - 2 := by
  have h1 : (delAt l i).length = l.length - 1 := length_delAt hi
  rw [length_delAt (by rw [h1]; exact hj), h1]; omega

lemma getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Afsharijoo equation 2 for `r = 3`:
`cNew 3 3 m n = cNew 3 2 m n + cNew 3 1 (m - 2) (n - m)` for `2 ≤ m ≤ n`. -/
def diffC3 (m n : ℕ) : Finset (List ℕ) := setC 3 3 m n \ setC 3 2 m n
def fwdC3 (m : ℕ) (l : List ℕ) : List ℕ := delAt (delAt l (m - 1)) (m - l.getLastD 0 - 1)
def diffC3_pred (m n : ℕ) (l : List ℕ) : Prop :=
  IsDescPos l ∧ l.sum = n ∧ l.length = m ∧ l.count 1 ≤ 2 ∧
  0 < m ∧ l.getD (m - 1) 0 < m ∧
    l.getD (m - 1) 0 + l.getD (m - l.getD (m - 1) 0 - 1) 0 = m

lemma diffC3_iff (m n : ℕ) (l : List ℕ) :
    l ∈ diffC3 m n ↔ diffC3_pred m n l := by
  rw [diffC3, diffC3_pred]
  simp only [Finset.mem_sdiff, setC, Finset.mem_filter, mem_allDescPos]
  constructor
  · rintro ⟨⟨⟨hd, hs⟩, hlen, hc1, hnp3⟩, hnot2⟩
    have hm : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; exact hnot2 ⟨⟨hd, hs⟩, hlen, by
        rw [List.eq_nil_of_length_eq_zero hlen]; simp, by
        rw [List.eq_nil_of_length_eq_zero hlen]; simp [newPart, newPartAux, getPart]⟩
    have hp1_gd : l.getD (m - 1) 0 = l[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    have hp1_pos : 0 < l[m - 1]'(by omega) := hd.2 _ (List.getElem_mem _)
    have hch3 := (newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inr rfl))).mp hnp3
    simp only [show ¬(3 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 3 = 0 by rfl, hlen] at hch3
    refine ⟨hd, hs, hlen, hc1, hm, ?_⟩
    rcases hch3 with h | ⟨hlt, hsum⟩
    · exfalso; apply hnot2; refine ⟨⟨hd, hs⟩, hlen, ?_, ?_⟩
      · by_cases hm1 : m = 1
        · subst hm1; have := List.count_le_length (a := 1) (l := l); omega
        · have h1n : 1 ∉ l := fun h1 => by
            rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
            have := getElem_ge_of_le hd.1 hj (by omega : l.length - 1 < l.length) (by omega)
            simp only [hlen] at this; omega
          simp [List.count_eq_zero.mpr h1n]
      · rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))]
        simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, hlen]; exact Or.inl h
    · have hp2_gd : l.getD (m - l[m - 1]'(by omega) - 1) 0 = l[m - l[m - 1]'(by omega) - 1]'(by omega) :=
        getD_eq_getElem' (by omega)
      rw [hp1_gd, hp2_gd]
      refine ⟨hlt, ?_⟩
      by_contra hne
      have hge1 : m + 1 ≤ l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega) - 1]'(by omega) := by omega
      apply hnot2; refine ⟨⟨hd, hs⟩, hlen, ?_, ?_⟩
      · by_contra hc2; have hce : l.count 1 = 2 := by omega
        have hdec := take_drop_count_one hd; rw [hlen, hce] at hdec
        have hm2 : 2 ≤ m := by rw [← hlen, ← hce]; exact List.count_le_length
        have hlast1 : l[m - 1]'(by omega) = 1 := by
          have := congrArg (fun u => u[m - 1]?) hdec
          rw [List.getElem?_eq_getElem (by omega : m - 1 < l.length),
              List.getElem?_append_right (by simp [hlen]; omega)] at this
          simpa [hlen, show min (m - 2) m = m - 2 by omega, show m - 1 - (m - 2) = 1 by omega] using this
        have hprev1 : l[m - 2]'(by omega) = 1 := by
          have := congrArg (fun u => u[m - 2]?) hdec
          rw [List.getElem?_eq_getElem (by omega : m - 2 < l.length),
              List.getElem?_append_right (by simp [hlen])] at this
          simpa [hlen] using this
        have : l[m - l[m - 1]'(by omega) - 1]'(by omega) = 1 := by
          have h1 := getD_eq_getElem' (l := l) (i := m - l[m - 1]'(by omega) - 1) (by omega)
          have h2 := getD_eq_getElem' (l := l) (i := m - 2) (by omega)
          rw [← h1, show m - l[m - 1]'(by omega) - 1 = m - 2 by rw [hlast1]; omega, h2, hprev1]
        rw [this, hlast1] at hge1; omega
      · rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))]
        simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hlen]
        exact Or.inr ⟨hlt, hge1⟩
  · rintro ⟨hd, hs, hlen, hc1, hm, hlt, heq⟩
    have hp1_gd : l.getD (m - 1) 0 = l[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    rw [hp1_gd] at hlt heq
    have hp1_pos : 0 < l[m - 1]'(by omega) := hd.2 _ (List.getElem_mem _)
    have hp2_gd : l.getD (m - l[m - 1]'(by omega) - 1) 0 = l[m - l[m - 1]'(by omega) - 1]'(by omega) :=
      getD_eq_getElem' (by omega)
    rw [hp2_gd] at heq
    refine ⟨⟨⟨hd, hs⟩, hlen, hc1, ?_⟩, ?_⟩
    · rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inr rfl))]
      simp only [show ¬(3 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 3 = 0 by rfl, hlen]
      exact Or.inr ⟨hlt, heq.symm.le⟩
    · rintro ⟨_, _, _, hnp2⟩
      have hch2 := (newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))).mp hnp2
      simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hlen] at hch2
      omega

lemma cNew3_three_fwd_mem (m n : ℕ) (hcond : 2 ≤ m ∧ m ≤ n) (l : List ℕ)
    (hl : l ∈ diffC3 m n) : fwdC3 m l ∈ setC 3 1 (m - 2) (n - m) := by
  have hdiff_iff := diffC3_iff m n
  let fwd := fwdC3 m
  rcases (hdiff_iff l).mp hl with ⟨hd, hs, hlen, _, hm, hlt, hsum_eq⟩
  set p1 := l[m - 1]'(by omega)
  have hp1_pos : 0 < p1 := hd.2 _ (List.getElem_mem _)
  have hp1_gd : l.getD (m - 1) 0 = p1 := getD_eq_getElem' (by omega)
  rw [hp1_gd] at hlt hsum_eq
  have hp2_gd : l.getD (m - p1 - 1) 0 = l[m - p1 - 1]'(by omega) := getD_eq_getElem' (by omega)
  rw [hp2_gd] at hsum_eq
  have hp1_last : l.getLastD 0 = p1 := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen, p1]
  have hidx_lt : m - p1 - 1 < m - 1 := by omega
  have hfwd_eq : fwdC3 m l = delAt (delAt l (m - 1)) (m - p1 - 1) := by
    rw [fwdC3, hp1_last]
  rw [hfwd_eq]
  generalize ht1_def : delAt l (m - 1) = t1
  have ht1_len : t1.length = m - 1 := by rw [← ht1_def, length_delAt (by omega), hlen]
  generalize hmu_def : delAt t1 (m - p1 - 1) = mu
  have hmu_len : mu.length = m - 2 := by rw [← hmu_def, length_delAt (by omega), ht1_len]; omega
  have ht1_lt : ∀ j : ℕ, (hj : j < t1.length) → j < m - 1 → t1[j]'hj = l[j]'(by omega) := fun j hj hlt' => by
    subst ht1_def; exact getElem_delAt_lt hlt' hj
  have hmu_lt : ∀ j : ℕ, (hj : j < mu.length) → j < m - p1 - 1 → mu[j]'hj = l[j]'(by omega) := fun j hj hlt' => by
    have h1 : mu[j]'hj = t1[j]'(by omega) := by subst hmu_def; exact getElem_delAt_lt hlt' hj
    rw [h1, ht1_lt j (by omega) (by omega)]
  have hmu_ge : ∀ j : ℕ, (hj : j < mu.length) → m - p1 - 1 ≤ j → mu[j]'hj = l[j + 1]'(by omega) := fun j hj hge' => by
    have h1 : mu[j]'hj = t1[j + 1]'(by omega) := by subst hmu_def; exact getElem_delAt_ge hge' hj
    rw [h1, ht1_lt (j + 1) (by omega) (by omega)]
  have hmu_sum : mu.sum = n - m := by
    have h1 : (delAt l (m - 1)).sum + l[m - 1]'(by omega) = l.sum := sum_delAt (by omega)
    rw [ht1_def] at h1
    have h2 : (delAt t1 (m - p1 - 1)).sum + t1[m - p1 - 1]'(by omega) = t1.sum := sum_delAt (by omega)
    rw [hmu_def, ht1_lt (m - p1 - 1) (by omega) hidx_lt] at h2
    omega
  have hmu_pair : mu.Pairwise (· ≥ ·) := by
    refine pairwise_ge_of_getElem fun a b ha hb hab => ?_
    by_cases ha' : a < m - p1 - 1
    · rw [hmu_lt a ha ha']
      by_cases hb' : b < m - p1 - 1
      · rw [hmu_lt b hb hb']; exact getElem_ge_of_le hd.1 (by omega) (by omega) hab.le
      · rw [hmu_ge b hb (by omega)]; exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
    · rw [hmu_ge a ha (by omega), hmu_ge b hb (by omega)]
      exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
  have hmu_pos : ∀ x ∈ mu, 0 < x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases hj' : j < m - p1 - 1
    · rw [hmu_lt j hj hj']; exact hd.2 _ (List.getElem_mem _)
    · rw [hmu_ge j hj (by omega)]; exact hd.2 _ (List.getElem_mem _)
  have hmu_c1 : mu.count 1 = 0 := by
    by_cases hp1_1 : p1 = 1
    · by_cases hm2 : m = 2
      · rw [List.eq_nil_of_length_eq_zero (by omega : mu.length = 0)]; simp
      · have hprev : l[m - 2]'(by omega) = m - 1 := by
          have : l[m - p1 - 1]'(by omega) = l[m - 2]'(by omega) := by
            rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega), show m - p1 - 1 = m - 2 by omega]
          rw [this, hp1_1] at hsum_eq; omega
        rw [List.count_eq_zero]; intro hm1
        rcases List.mem_iff_getElem.mp hm1 with ⟨j, hj, hj1⟩
        rw [hmu_lt j hj (by omega)] at hj1
        have := getElem_ge_of_le hd.1 (by omega : j < l.length) (by omega : m - 2 < l.length) (by omega); omega
    · rw [List.count_eq_zero]; intro hm1
      rcases List.mem_iff_getElem.mp hm1 with ⟨j, hj, hj1⟩
      by_cases hlt' : j < m - p1 - 1
      · rw [hmu_lt j hj hlt'] at hj1
        have := getElem_ge_of_le hd.1 (by omega : j < l.length) (by omega : m - 1 < l.length) (by omega); omega
      · rw [hmu_ge j hj (by omega)] at hj1
        have := getElem_ge_of_le hd.1 (by omega : j + 1 < l.length) (by omega : m - 1 < l.length) (by omega); omega
  have hmu_np : newPart 1 mu 3 = 0 := by
    by_cases hm2 : m = 2
    · rw [List.eq_nil_of_length_eq_zero (by omega : mu.length = 0)]; simp [newPart, newPartAux, getPart]
    · rw [newPart3_eq_zero_iff ⟨hmu_pair, hmu_pos⟩ (by omega) (Or.inl rfl)]
      simp only [↓reduceIte, show 3 - 1 = 2 by rfl, hmu_len]
      by_cases hp1_1 : p1 = 1
      · left
        have hlast : mu[m - 2 - 1]'(by omega) = l[m - 3]'(by omega) := by
          rw [hmu_lt (m - 2 - 1) (by omega) (by omega),
              ← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]
          congr 1
        have hge := getElem_ge_of_le hd.1 (by omega : m - 3 < l.length) (by omega : m - 2 < l.length) (by omega)
        have hprev : l[m - 2]'(by omega) = m - 1 := by
          have : l[m - p1 - 1]'(by omega) = l[m - 2]'(by omega) := by
            rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega), show m - p1 - 1 = m - 2 by omega]
          rw [this, hp1_1] at hsum_eq; omega
        rw [hlast]; omega
      · right
        have hlast : mu[m - 2 - 1]'(by omega) = l[m - 2]'(by omega) := by
          rw [hmu_ge (m - 2 - 1) (by omega) (by omega), ← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]
          congr 1; omega
        have hle_m1 : l[m - 2]'(by omega) ≤ m - p1 := by
          have := getElem_ge_of_le hd.1 (by omega : m - p1 - 1 < l.length) (by omega : m - 2 < l.length) (by omega); omega
        refine ⟨by rw [hlast]; omega, ?_⟩
        have hge_p1 := getElem_ge_of_le hd.1 (by omega : m - 2 < l.length) (by omega : m - 1 < l.length) (by omega)
        have hlt_mu : m - 2 + 1 - l[m - 2]'(by omega) - 1 < m - p1 - 1 := by omega
        have hval : mu[m - 2 + 1 - mu[m - 2 - 1]'(by omega) - 1]'(by omega) =
            l[m - 2 + 1 - l[m - 2]'(by omega) - 1]'(by omega) := by
          have hl1 := getD_eq_getElem' (l := l) (i := m - 2 + 1 - mu[m - 2 - 1]'(by omega) - 1) (by rw [hlast]; omega)
          have hl2 := getD_eq_getElem' (l := l) (i := m - 2 + 1 - l[m - 2]'(by omega) - 1) (by omega)
          rw [hmu_lt _ (by omega) (by rw [hlast]; exact hlt_mu), ← hl1, ← hl2, hlast]
        rw [hval, hlast]
        have hge2 := getElem_ge_of_le hd.1
          (by omega : m - 2 + 1 - l[m - 2]'(by omega) - 1 < l.length)
          (by omega : m - p1 - 1 < l.length) (by omega)
        omega
  exact Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hmu_pair, hmu_pos⟩, hmu_sum⟩,
    hmu_len, by rw [hmu_c1], hmu_np⟩

lemma getD_delAt_lt {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < i) :
    (delAt l i).getD j 0 = l.getD j 0 := by
  have h1 : j < (delAt l i).length := by rw [length_delAt hi]; omega
  rw [getD_eq_getElem' h1, getD_eq_getElem' (by omega), getElem_delAt_lt hj h1]

lemma getD_delAt_ge {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : i ≤ j) (hjl : j + 1 < l.length) :
    (delAt l i).getD j 0 = l.getD (j + 1) 0 := by
  have h1 : j < (delAt l i).length := by rw [length_delAt hi]; omega
  rw [getD_eq_getElem' h1, getD_eq_getElem' hjl, getElem_delAt_ge hj h1]

private lemma cNew3_three_hp_lt_imp (m : ℕ) (hm : 2 ≤ m) (a b : List ℕ)
    (ha : IsDescPos a) (hb : IsDescPos b) (hlena : a.length = m) (hlenb : b.length = m)
    (hlta : a.getD (m - 1) 0 < m) (hltb : b.getD (m - 1) 0 < m)
    (hsa : a.getD (m - 1) 0 + a.getD (m - a.getD (m - 1) 0 - 1) 0 = m)
    (hsb : b.getD (m - 1) 0 + b.getD (m - b.getD (m - 1) 0 - 1) 0 = m)
    (hdeq : delAt (delAt a (m - 1)) (m - a.getD (m - 1) 0 - 1) =
      delAt (delAt b (m - 1)) (m - b.getD (m - 1) 0 - 1))
    (hplt : a.getD (m - 1) 0 < b.getD (m - 1) 0) : False := by
  generalize hpa_def : a.getD (m - 1) 0 = pa at hlta hsa hdeq hplt
  generalize hpb_def : b.getD (m - 1) 0 = pb at hltb hsb hdeq hplt
  have hk1_pos : 0 < pa := by
    rw [← hpa_def, getD_eq_getElem' (by omega)]
    exact ha.2 _ (List.getElem_mem _)
  have hidx_a : m - pb - 1 < m - pa - 1 := by omega
  have hlen_da : (delAt a (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hlena]
  have hlen_db : (delAt b (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hlenb]
  have hda : (delAt (delAt a (m - 1)) (m - pa - 1)).getD (m - pb - 1) 0 = a.getD (m - pb - 1) 0 := by
    rw [getD_delAt_lt (by omega) hidx_a, getD_delAt_lt (by omega) (by omega)]
  have hdb : (delAt (delAt b (m - 1)) (m - pb - 1)).getD (m - pb - 1) 0 = b.getD (m - pb) 0 := by
    rw [getD_delAt_ge (by omega) le_rfl (by omega), getD_delAt_lt (by omega) (by omega),
        show m - pb - 1 + 1 = m - pb by omega]
  have ha_ge : a.getD (m - pa - 1) 0 ≤ a.getD (m - pb - 1) 0 := by
    have h1_lt : m - pa - 1 < a.length := by omega
    have h2_lt : m - pb - 1 < a.length := by omega
    rw [getD_eq_getElem' h1_lt, getD_eq_getElem' h2_lt]
    exact getElem_ge_of_le ha.1 h2_lt h1_lt hidx_a.le
  have hb_le : b.getD (m - pb) 0 ≤ b.getD (m - pb - 1) 0 := by
    have h1_lt : m - pb < b.length := by omega
    have h2_lt : m - pb - 1 < b.length := by omega
    rw [getD_eq_getElem' h1_lt, getD_eq_getElem' h2_lt]
    exact getElem_ge_of_le hb.1 h2_lt h1_lt (by omega)
  have hval := congrArg (fun u : List ℕ => u.getD (m - pb - 1) 0) hdeq
  rw [hda, hdb] at hval; omega

lemma cNew3_three_fwd_inj (m n : ℕ) (hcond : 2 ≤ m ∧ m ≤ n) (l1 : List ℕ)
    (hl1 : l1 ∈ diffC3 m n) (l2 : List ℕ) (hl2 : l2 ∈ diffC3 m n)
    (heq : fwdC3 m l1 = fwdC3 m l2) : l1 = l2 := by
  rcases (diffC3_iff m n l1).mp hl1 with ⟨hd1, _, hlen1, _, hm, hlt1, hsum1⟩
  rcases (diffC3_iff m n l2).mp hl2 with ⟨hd2, _, hlen2, _, _, hlt2, hsum2⟩
  have h1g : l1.getD (m - 1) 0 = l1[m - 1]'(by omega) := getD_eq_getElem' (by omega)
  have h2g : l2.getD (m - 1) 0 = l2[m - 1]'(by omega) := getD_eq_getElem' (by omega)
  have hp1_l : l1.getLastD 0 = l1.getD (m - 1) 0 := by rw [getLastD_eq_getElem (by omega) 0, h1g]; simp [hlen1]
  have hp2_l : l2.getLastD 0 = l2.getD (m - 1) 0 := by rw [getLastD_eq_getElem (by omega) 0, h2g]; simp [hlen2]
  have hmeq : delAt (delAt l1 (m - 1)) (m - l1.getD (m - 1) 0 - 1) =
      delAt (delAt l2 (m - 1)) (m - l2.getD (m - 1) 0 - 1) := by
    rw [fwdC3, fwdC3, hp1_l, hp2_l] at heq; exact heq
  have hp_eq : l1.getD (m - 1) 0 = l2.getD (m - 1) 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact cNew3_three_hp_lt_imp m hcond.1 l1 l2 hd1 hd2 hlen1 hlen2 hlt1 hlt2 hsum1 hsum2 hmeq h
    · exact cNew3_three_hp_lt_imp m hcond.1 l2 l1 hd2 hd1 hlen2 hlen1 hlt2 hlt1 hsum2 hsum1 hmeq.symm h
  rw [hp_eq] at hmeq
  have hre : ∀ (l : List ℕ), IsDescPos l → l.length = m → l.getD (m - 1) 0 = l2.getD (m - 1) 0 →
      l.getD (m - 1) 0 + l.getD (m - l.getD (m - 1) 0 - 1) 0 = m →
      l = insAt (insAt (delAt (delAt l (m - 1)) (m - l2.getD (m - 1) 0 - 1))
          (m - l2.getD (m - 1) 0 - 1) (m - l2.getD (m - 1) 0)) (m - 1) (l2.getD (m - 1) 0) := by
    intro l hd hl hp hs'
    have hkp : 0 < l2.getD (m - 1) 0 := by rw [← hp, getD_eq_getElem' (by omega)]; exact hd.2 _ (List.getElem_mem _)
    have hltp : l2.getD (m - 1) 0 < m := hlt2
    set p0 := l2.getD (m - 1) 0
    have h1 : insAt (delAt (delAt l (m - 1)) (m - p0 - 1)) (m - p0 - 1) (m - p0) = delAt l (m - 1) := by
      have htlen : (delAt l (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hl]
      have hv : (delAt l (m - 1))[m - p0 - 1]'(by omega) = m - p0 := by
        rw [getElem_delAt_lt (by omega), ← getD_eq_getElem' (by omega)]; rw [hp] at hs'; omega
      have hia := insAt_delAt (l := delAt l (m - 1)) (k := m - p0 - 1) (by omega)
      rwa [hv] at hia
    rw [h1]
    have hv2 : l[m - 1]'(by omega) = p0 := by rw [← getD_eq_getElem' (by omega), hp]
    have hia2 := insAt_delAt (l := l) (k := m - 1) (by omega)
    rw [hv2] at hia2; exact hia2.symm
  have hre1 := hre l1 hd1 hlen1 hp_eq hsum1
  have hre2 := hre l2 hd2 hlen2 rfl hsum2
  exact hre1.trans (by rw [hmeq]; exact hre2.symm)

lemma cNew3_three_fwd_surj (m n : ℕ) (hcond : 2 ≤ m ∧ m ≤ n) (mu : List ℕ)
    (hmu : mu ∈ setC 3 1 (m - 2) (n - m)) :
    ∃ l ∈ diffC3 m n, fwdC3 m l = mu := by
  have hdiff_iff := diffC3_iff m n
  let fwd := fwdC3 m
  rcases Finset.mem_filter.mp hmu with ⟨ha, hlen, hc1, hnp⟩
  rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
  by_cases hm2 : m = 2
  · subst hm2
    have hmu_nil : mu = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hmu_nil; simp at hs
    refine ⟨[1, 1], (hdiff_iff [1, 1]).mpr ⟨⟨by decide, by decide⟩, by simp; omega, rfl, by decide, by omega, by decide, by decide⟩, by decide⟩
  · have hm3 : 3 ≤ m := by omega
    have hch := (newPart3_eq_zero_iff hd (by omega) (Or.inl rfl)).mp hnp
    simp only [↓reduceIte, show 3 - 1 = 2 by rfl, hlen] at hch
    have hge2 : ∀ x ∈ mu, 2 ≤ x := fun x hx => by
      have hne : x ≠ 1 := fun h => by subst h; have := List.count_pos_iff.mpr hx; omega
      have := hd.2 x hx; omega
    by_cases hbig : m - 1 ≤ mu[m - 2 - 1]'(by omega)
    · let l := mu ++ [m - 1, 1]
      have hl_len : l.length = m := by simp [l, hlen]; omega
      have hl_sum : l.sum = n := by simp [l, hs]; omega
      have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hd.2 x h1
        · simp at h2; rcases h2 with rfl | rfl <;> omega
      have hl_pair : l.Pairwise (· ≥ ·) := by
        refine pairwise_ge_of_getElem fun a b ha' hb' hab => ?_
        by_cases hb1 : b < mu.length
        · rw [List.getElem_append_left (show a < mu.length by omega), List.getElem_append_left hb1]
          exact getElem_ge_of_le hd.1 (by omega) hb1 hab.le
        · by_cases ha1 : a < mu.length
          · rw [List.getElem_append_left ha1, List.getElem_append_right (by omega)]
            have hm_le := getElem_ge_of_le hd.1 ha1 (by omega : m - 2 - 1 < mu.length) (by omega)
            by_cases hb0 : b - mu.length = 0
            · simp [hb0]; have : m - 1 ≤ mu[a]'ha1 := le_trans hbig hm_le; omega
            · have : b - mu.length = 1 := by omega
              simp [this]; have : m - 1 ≤ mu[a]'ha1 := le_trans hbig hm_le; omega
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp [show a - mu.length = 0 by omega, show b - mu.length = 1 by omega]; omega
      have hl_c1 : l.count 1 ≤ 2 := by
        have h1n : 1 ∉ mu := fun h1 => by have := hge2 1 h1; omega
        simp [l, List.count_append, List.count_eq_zero.mpr h1n, show ¬(m - 1 = 1) by omega]
      refine ⟨l, (hdiff_iff l).mpr ⟨⟨hl_pair, hl_pos⟩, hl_sum, hl_len, hl_c1, by omega, ?_, ?_⟩, ?_⟩
      · rw [getD_eq_getElem' (by omega)]
        have : l[m - 1]'(by omega) = 1 := by
          rw [List.getElem_append_right (by omega)]; simp [show m - 1 - mu.length = 1 by omega]
        omega
      · have h1 : l[m - 1]'(by omega) = 1 := by
          rw [List.getElem_append_right (by omega)]; simp [show m - 1 - mu.length = 1 by omega]
        have h2 : l[m - 2]'(by omega) = m - 1 := by
          rw [List.getElem_append_right (by omega)]; simp [show m - 2 - mu.length = 0 by omega]
        have hg1 := getD_eq_getElem' (l := l) (i := m - 1) (by omega)
        have hg2 := getD_eq_getElem' (l := l) (i := m - 2) (by omega)
        rw [hg1, h1, show m - 1 - 1 = m - 2 by omega, hg2, h2]; omega
      · have hp1_l : l.getLastD 0 = 1 := by
          rw [getLastD_eq_getElem (by omega) 0]; simp [hl_len]
          rw [List.getElem_append_right (by omega)]; simp [show m - 1 - mu.length = 1 by omega]
        rw [show fwdC3 m l = delAt (delAt l (m - 1)) (m - 2) by rw [fwdC3, hp1_l, show m - 1 - 1 = m - 2 by omega]]
        have hf_len : (delAt (delAt l (m - 1)) (m - 2)).length = m - 2 := by
          rw [length_delAt2 (by omega) (by omega), hl_len]
        refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
        rw [getElem_delAt_lt (by omega), getElem_delAt_lt (by omega), List.getElem_append_left hj2]
    · push Not at hbig
      rcases hch with h | ⟨_, hsum_mu⟩
      · omega
      set u := mu[m - 2 - 1]'(by omega)
      have hu_ge2 : 2 ≤ u := hge2 u (List.getElem_mem _)
      have hu_le : u ≤ m - 2 := by omega
      let P : ℕ → Prop := fun b => 2 ≤ b ∧ b ≤ u ∧ m ≤ b + mu.getD (m - 1 - b - 1) 0
      have hP_u : P u := ⟨hu_ge2, le_refl u, by
        rw [getD_eq_getElem' (by omega)]
        have hidx : m - 1 - u - 1 = m - 2 + 1 - mu[m - 2 - 1]'(by omega) - 1 := by omega
        have heq_u : mu[m - 1 - u - 1]'(by omega) = mu[m - 2 + 1 - mu[m - 2 - 1]'(by omega) - 1]'(by omega) := by
          rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega), hidx]
        rw [heq_u]; omega⟩
      classical
      let k := Nat.find ⟨u, hP_u⟩
      have hkP : P k := Nat.find_spec ⟨u, hP_u⟩
      have hk_min : ∀ b < k, ¬ P b := fun b hb => Nat.find_min ⟨u, hP_u⟩ hb
      have hk_ge2 : 2 ≤ k := hkP.1
      have hk_le_u : k ≤ u := hkP.2.1
      have hk_hi : m - k ≤ mu[m - k - 2]'(by omega) := by
        have hp2 := hkP.2.2; rw [getD_eq_getElem' (by omega)] at hp2
        have heq_k : mu[m - 1 - k - 1]'(by omega) = mu[m - k - 2]'(by omega) := by
          rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
        omega
      have hk_lo : mu[m - k - 1]'(by omega) ≤ m - k := by
        by_cases hk2 : k = 2
        · have h1 : mu[m - k - 1]'(by omega) = mu[m - 2 - 1]'(by omega) := by
            rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
          omega
        · have hnot := hk_min (k - 1) (by omega)
          by_contra hgt; apply hnot; refine ⟨by omega, by omega, ?_⟩
          rw [getD_eq_getElem' (by omega)]
          have heq_k : mu[m - 1 - (k - 1) - 1]'(by omega) = mu[m - k - 1]'(by omega) := by
            rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
          rw [heq_k]; omega
      have hk_le_m2 : k ≤ m - 2 := le_trans hk_le_u hu_le
      have hins1_len : (insAt mu (m - k - 1) (m - k)).length = m - 1 := by
        rw [insAt, List.length_insertIdx_of_le_length (by omega), hlen]; omega
      let l := insAt (insAt mu (m - k - 1) (m - k)) (m - 1) k
      have hl_len : l.length = m := by
        rw [show l = insAt (insAt mu (m - k - 1) (m - k)) (m - 1) k from rfl,
            length_insAt (by omega), hins1_len]; omega
      have hl_sum : l.sum = n := by
        rw [show l = insAt (insAt mu (m - k - 1) (m - k)) (m - 1) k from rfl,
            sum_insAt (by omega), sum_insAt (by omega), hs]; omega
      have hget : ∀ t : ℕ, (ht : t < m) →
          l[t]'(by omega) =
            if t = m - 1 then k else if t < m - k - 1 then mu.getD t 0
            else if t = m - k - 1 then m - k else mu.getD (t - 1) 0 := fun t ht => by
        by_cases h1 : t = m - 1
        · subst h1; simp only [↓reduceIte]; exact getElem_insAt_eq (by omega)
        · simp only [h1, ↓reduceIte]; rw [getElem_insAt_lt (by omega)]
          by_cases h2 : t < m - k - 1
          · simp only [h2, ↓reduceIte]; rw [getD_eq_getElem' (by omega)]; exact getElem_insAt_lt h2 _
          · simp only [h2, ↓reduceIte]
            by_cases h3 : t = m - k - 1
            · subst h3; simp only [↓reduceIte]; exact getElem_insAt_eq (by omega)
            · simp only [h3, ↓reduceIte]; rw [getD_eq_getElem' (by omega)]; exact getElem_insAt_gt (by omega) _
      have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        rw [hget j (by omega)]
        split_ifs with h1 h2 h3
        · omega
        · rw [getD_eq_getElem' (by omega)]; exact hd.2 _ (List.getElem_mem _)
        · omega
        · rw [getD_eq_getElem' (by omega)]; exact hd.2 _ (List.getElem_mem _)
      have hl_pair : l.Pairwise (· ≥ ·) := by
        refine pairwise_ge_of_adj fun j hj => ?_
        rw [hget (j + 1) (by omega), hget j (by omega)]
        by_cases h1 : j + 1 = m - 1
        · simp only [h1, ↓reduceIte, show ¬(j = m - 1) by omega]
          by_cases h2 : j < m - k - 1
          · omega
          · by_cases h3 : j = m - k - 1
            · simp only [h3, ↓reduceIte]; omega
            · simp only [h2, h3, ↓reduceIte, getD_eq_getElem' (by omega : j - 1 < mu.length)]
              have : mu[j - 1]'(by omega) = mu[m - 2 - 1]'(by omega) := by
                rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
              rw [this]; exact hk_le_u
        · simp only [h1, ↓reduceIte, show ¬(j = m - 1) by omega]
          by_cases h2 : j + 1 < m - k - 1
          · simp only [h2, show j < m - k - 1 by omega, ↓reduceIte,
              getD_eq_getElem' (by omega : j + 1 < mu.length),
              getD_eq_getElem' (by omega : j < mu.length)]
            exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
          · by_cases h3 : j + 1 = m - k - 1
            · simp only [h2, h3, ↓reduceIte, show j < m - k - 1 by omega,
                show ¬(m - k - 1 < m - k - 1) by omega,
                getD_eq_getElem' (by omega : j < mu.length)]
              have : mu[j]'(by omega) = mu[m - k - 2]'(by omega) := by congr 1; omega
              rw [this]; exact hk_hi
            · by_cases h4 : j = m - k - 1
              · have h1' : ¬(j + 1 < m - k - 1) := by omega
                have h2' : ¬(j + 1 = m - k - 1) := by omega
                have h3' : ¬(j < m - k - 1) := by omega
                rw [if_neg h1', if_neg h2', if_neg h3', if_pos h4,
                    getD_eq_getElem' (by omega : j + 1 - 1 < mu.length)]
                have : mu[j + 1 - 1]'(by omega) = mu[m - k - 1]'(by omega) := by congr 1
                rw [this]; exact hk_lo
              · simp only [h2, h3, h4, ↓reduceIte, show ¬(j < m - k - 1) by omega,
                  getD_eq_getElem' (by omega : j + 1 - 1 < mu.length),
                  getD_eq_getElem' (by omega : j - 1 < mu.length)]
                exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
      have hl_c1 : l.count 1 ≤ 2 := by
        have h1n : 1 ∉ l := fun h1 => by
          rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
          rw [hget j (by omega)] at hj1
          split_ifs at hj1 with h1' h2' h3'
          · omega
          · rw [getD_eq_getElem' (by omega)] at hj1; have := hge2 _ (List.getElem_mem (by omega : j < mu.length)); omega
          · omega
          · rw [getD_eq_getElem' (by omega)] at hj1; have := hge2 _ (List.getElem_mem (by omega : j - 1 < mu.length)); omega
        simp [List.count_eq_zero.mpr h1n]
      have hp1_val : l[m - 1]'(by omega) = k := getElem_insAt_eq (by omega)
      have hmid_val : l[m - k - 1]'(by omega) = m - k := by
        rw [hget (m - k - 1) (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hp1_last : l.getLastD 0 = k := by
        rw [getLastD_eq_getElem (by omega) 0]; simp [hl_len, hp1_val]
      refine ⟨l, (hdiff_iff l).mpr ⟨⟨hl_pair, hl_pos⟩, hl_sum, hl_len, hl_c1, by omega,
        by rw [getD_eq_getElem' (by omega), hp1_val]; omega,
        by rw [getD_eq_getElem' (by omega), hp1_val, getD_eq_getElem' (by omega), hmid_val]; omega⟩, ?_⟩
      change delAt (delAt l (m - 1)) (m - l.getLastD 0 - 1) = mu
      rw [hp1_last]
      change delAt (delAt (insAt (insAt mu (m - k - 1) (m - k)) (m - 1) k) (m - 1)) (m - k - 1) = mu
      rw [delAt_insAt (by rw [hins1_len]), delAt_insAt (by rw [hlen]; omega)]

lemma cNew3_three_eq (m n : ℕ) :
    cNew 3 3 m n = cNew 3 2 m n + if 2 ≤ m ∧ m ≤ n then cNew 3 1 (m - 2) (n - m) else 0 := by
  rw [cNew_eq_card_setC, cNew_eq_card_setC, cNew_eq_card_setC]
  have hsub : setC 3 2 m n ⊆ setC 3 3 m n := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨ha, hlen, hc1, hnp⟩
    have hd := (mem_allDescPos.mp ha).1
    refine Finset.mem_filter.mpr ⟨ha, hlen, by omega, ?_⟩
    cases m with
    | zero => rw [List.eq_nil_of_length_eq_zero hlen] at hnp ⊢; exact hnp
    | succ m' =>
      have hch := (newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))).mp hnp
      rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inr rfl))]
      simp only [show ¬(2 = 1) by omega, show ¬(3 = 1) by omega, ↓reduceIte, Nat.add_zero,
        show 3 - 2 = 1 by rfl, show 3 - 3 = 0 by rfl, hlen] at hch ⊢
      rcases hch with h | ⟨hlt, hsum⟩
      · exact Or.inl h
      · exact Or.inr ⟨hlt, by omega⟩
  have hsp : (setC 3 3 m n).card = (setC 3 2 m n).card + (diffC3 m n).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub; rw [diffC3]; omega
  rw [hsp]; congr 1
  by_cases hcond : 2 ≤ m ∧ m ≤ n
  · rw [if_pos hcond]
    exact Finset.card_bij (fun l _ => fwdC3 m l)
      (fun l hl => cNew3_three_fwd_mem m n hcond l hl)
      (fun l1 hl1 l2 hl2 heq => cNew3_three_fwd_inj m n hcond l1 hl1 l2 hl2 heq)
      (fun mu hmu => let ⟨l, hl, he⟩ := cNew3_three_fwd_surj m n hcond mu hmu; ⟨l, hl, he⟩)
  · rw [if_neg hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rcases (diffC3_iff m n l).mp hl with ⟨hd, hs, hlen, _, hm, hlt, _⟩
    rw [getD_eq_getElem' (by omega)] at hlt
    have := hd.2 l[m - 1] (List.getElem_mem _)
    have := length_le_sum_of_pos hd.2
    omega

/-- Helper: subtract `1` from entries at index `< cut` (leaving index `≥ cut` unchanged). -/
def decPrefix (l : List ℕ) (cut : ℕ) : List ℕ :=
  l.mapIdx (fun j x => if j < cut then x - 1 else x)

/-- Helper: add `1` to entries at index `< cut`. -/
def incPrefix (l : List ℕ) (cut : ℕ) : List ℕ :=
  l.mapIdx (fun j x => if j < cut then x + 1 else x)

/-- Helper: subtract `1` from entries at index `≥ cut`. -/
def decSuffix (l : List ℕ) (cut : ℕ) : List ℕ :=
  l.mapIdx (fun j x => if cut ≤ j then x - 1 else x)

/-- Helper: add `1` to entries at index `≥ cut`. -/
def incSuffix (l : List ℕ) (cut : ℕ) : List ℕ :=
  l.mapIdx (fun j x => if cut ≤ j then x + 1 else x)

lemma sum_decPrefix {l : List ℕ} {cut : ℕ} (hc : cut ≤ l.length)
    (h : ∀ (j : ℕ) (hj : j < cut), 1 ≤ l[j]'(by omega)) :
    (decPrefix l cut).sum + cut = l.sum := by
  have h1 : (decPrefix l cut).sum = ∑ j ∈ Finset.range l.length,
      (if j < cut then l.getD j 0 - 1 else l.getD j 0) := by
    rw [list_sum_eq_sum_range]; simp only [decPrefix, List.length_mapIdx]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj'), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; simp [List.getElem_mapIdx]
  have h2 : l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := list_sum_eq_sum_range l
  have h3 : cut = ∑ j ∈ Finset.range l.length, if j < cut then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.range l.length).filter (fun j => j < cut) = Finset.range cut := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  calc (decPrefix l cut).sum + cut
      = (∑ j ∈ Finset.range l.length, if j < cut then l.getD j 0 - 1 else l.getD j 0) +
        (∑ j ∈ Finset.range l.length, if j < cut then 1 else 0) := by rw [h1]; exact congrArg (_ + ·) h3
    _ = ∑ j ∈ Finset.range l.length,
          ((if j < cut then l.getD j 0 - 1 else l.getD j 0) + (if j < cut then 1 else 0)) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
        by_cases hlt : j < cut
        · simp only [hlt, ↓reduceIte]; have := h j hlt; omega
        · simp only [hlt, ↓reduceIte, Nat.add_zero]
    _ = l.sum := h2.symm

lemma getD_decSuffix {l : List ℕ} {cut j : ℕ} (hj : j < l.length) :
    (decSuffix l cut).getD j 0 = if cut ≤ j then l.getD j 0 - 1 else l.getD j 0 := by
  have hj' : j < (decSuffix l cut).length := by rw [decSuffix, List.length_mapIdx]; exact hj
  rw [getD_eq_getElem' hj', getD_eq_getElem' hj]
  simp only [decSuffix, List.getElem_mapIdx]

lemma getD_decPrefix {l : List ℕ} {cut j : ℕ} (hj : j < l.length) :
    (decPrefix l cut).getD j 0 = if j < cut then l.getD j 0 - 1 else l.getD j 0 := by
  have hj' : j < (decPrefix l cut).length := by rw [decPrefix, List.length_mapIdx]; exact hj
  rw [getD_eq_getElem' hj', getD_eq_getElem' hj]
  simp only [decPrefix, List.getElem_mapIdx]

lemma sum_incPrefix {l : List ℕ} {cut : ℕ} (hc : cut ≤ l.length) :
    (incPrefix l cut).sum = l.sum + cut := by
  have h1 : (incPrefix l cut).sum = ∑ j ∈ Finset.range l.length,
      (if j < cut then l.getD j 0 + 1 else l.getD j 0) := by
    rw [list_sum_eq_sum_range]; simp only [incPrefix, List.length_mapIdx]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj'), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; simp [List.getElem_mapIdx]
  have h2 : l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := list_sum_eq_sum_range l
  have h3 : cut = ∑ j ∈ Finset.range l.length, if j < cut then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.range l.length).filter (fun j => j < cut) = Finset.range cut := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  rw [h1, h2]; conv_rhs => rw [h3]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> omega

lemma sum_decSuffix {l : List ℕ} {cut : ℕ} (hc : cut ≤ l.length)
    (h : ∀ (j : ℕ) (hj : j < l.length), cut ≤ j → 1 ≤ l[j]'hj) :
    (decSuffix l cut).sum + (l.length - cut) = l.sum := by
  have h1 : (decSuffix l cut).sum = ∑ j ∈ Finset.range l.length,
      (if cut ≤ j then l.getD j 0 - 1 else l.getD j 0) := by
    rw [list_sum_eq_sum_range]; simp only [decSuffix, List.length_mapIdx]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj'), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; simp [List.getElem_mapIdx]
  have h2 : l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := list_sum_eq_sum_range l
  have h3 : l.length - cut = ∑ j ∈ Finset.range l.length, if cut ≤ j then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.range l.length).filter (fun j => cut ≤ j) = Finset.Ico cut l.length := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]
  rw [h1, h2]; conv_lhs => rw [h3]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; dsimp
  by_cases hle : cut ≤ j
  · simp only [hle, ↓reduceIte]; have := h j hj' hle; omega
  · simp only [hle, ↓reduceIte, Nat.add_zero]

lemma sum_incSuffix {l : List ℕ} {cut : ℕ} (hc : cut ≤ l.length) :
    (incSuffix l cut).sum = l.sum + (l.length - cut) := by
  have h1 : (incSuffix l cut).sum = ∑ j ∈ Finset.range l.length,
      (if cut ≤ j then l.getD j 0 + 1 else l.getD j 0) := by
    rw [list_sum_eq_sum_range]; simp only [incSuffix, List.length_mapIdx]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj'), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; simp [List.getElem_mapIdx]
  have h2 : l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := list_sum_eq_sum_range l
  have h3 : l.length - cut = ∑ j ∈ Finset.range l.length, if cut ≤ j then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.range l.length).filter (fun j => cut ≤ j) = Finset.Ico cut l.length := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]
  rw [h1, h2]; conv_rhs => rw [h3]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> omega

lemma incPrefix_decPrefix {l : List ℕ} {cut : ℕ}
    (h : ∀ (j : ℕ) (hj : j < l.length), j < cut → 1 ≤ l[j]'hj) :
    incPrefix (decPrefix l cut) cut = l := by
  refine List.ext_getElem (by simp [incPrefix, decPrefix]) fun j hj1 hj2 => ?_
  simp only [incPrefix, decPrefix, List.getElem_mapIdx]
  by_cases hlt : j < cut
  · simp only [hlt, ↓reduceIte]; have := h j hj2 hlt; omega
  · simp only [hlt, ↓reduceIte]

lemma decPrefix_incPrefix (l : List ℕ) (cut : ℕ) :
    decPrefix (incPrefix l cut) cut = l := by
  refine List.ext_getElem (by simp [incPrefix, decPrefix]) fun j hj1 hj2 => ?_
  simp only [incPrefix, decPrefix, List.getElem_mapIdx]; split_ifs <;> omega

lemma incSuffix_decSuffix {l : List ℕ} {cut : ℕ}
    (h : ∀ (j : ℕ) (hj : j < l.length), cut ≤ j → 1 ≤ l[j]'hj) :
    incSuffix (decSuffix l cut) cut = l := by
  refine List.ext_getElem (by simp [incSuffix, decSuffix]) fun j hj1 hj2 => ?_
  simp only [incSuffix, decSuffix, List.getElem_mapIdx]
  by_cases hle : cut ≤ j
  · simp only [hle, ↓reduceIte]; have := h j hj2 hle; omega
  · simp only [hle, ↓reduceIte]

lemma decSuffix_incSuffix (l : List ℕ) (cut : ℕ) :
    decSuffix (incSuffix l cut) cut = l := by
  refine List.ext_getElem (by simp [incSuffix, decSuffix]) fun j hj1 hj2 => ?_
  simp only [incSuffix, decSuffix, List.getElem_mapIdx]; split_ifs <;> omega

/-- Afsharijoo equation 3 for `r = 3`:
`cNew 3 2 m n = cNew 3 1 m n + cNew 3 2 (m - 1) (n - m)` for `1 ≤ m ≤ n`. -/
def diffD2 (m n : ℕ) : Finset (List ℕ) := setC 3 2 m n \ setC 3 1 m n
def diffD2_pred (m n : ℕ) (l : List ℕ) : Prop :=
  IsDescPos l ∧ l.sum = n ∧ l.length = m ∧ l.count 1 ≤ 1 ∧
  0 < m ∧
    ((l.getD (m - 1) 0 = 1 ∧ (m = 1 ∨ m ≤ l.getD (m - 2) 0)) ∨
    (2 ≤ l.getD (m - 1) 0 ∧ l.getD (m - 1) 0 < m ∧
      l.getD (m - 1) 0 + l.getD (m - l.getD (m - 1) 0) 0 ≤ m + 1 ∧
      m + 1 ≤ l.getD (m - 1) 0 + l.getD (m - l.getD (m - 1) 0 - 1) 0))
def D1set (m n : ℕ) := (diffD2 m n).filter (fun l => l.getLastD 0 = 1)
def D2set (m n : ℕ) := (diffD2 m n).filter (fun l =>
  let p := l.getLastD 0; 2 ≤ p ∧ p < m ∧ p + l.getD (m - p) 0 = m + 1)
def D3set (m n : ℕ) := (diffD2 m n).filter (fun l =>
  let p := l.getLastD 0; 2 ≤ p ∧ p < m ∧ p + l.getD (m - p) 0 ≤ m)
def T1set (m n : ℕ) := (setC 3 2 (m - 1) (n - m)).filter (fun mu => m - 1 ≤ mu.getLastD 0)
def T2set (m n : ℕ) := (setC 3 2 (m - 1) (n - m)).filter (fun mu =>
  let u := mu.getLastD 0; 1 ≤ u ∧ u < m - 1 ∧ u + mu.getD (m - 1 - u) 0 ≤ m - 1)
def T3set (m n : ℕ) := (setC 3 2 (m - 1) (n - m)).filter (fun mu =>
  let u := mu.getLastD 0; 2 ≤ u ∧ u < m - 1 ∧ m ≤ u + mu.getD (m - 1 - u) 0)

lemma diffD2_iff (m n : ℕ) (l : List ℕ) :
    l ∈ diffD2 m n ↔ diffD2_pred m n l := by
  rw [diffD2, diffD2_pred]
  simp only [Finset.mem_sdiff, setC, Finset.mem_filter, mem_allDescPos]
  constructor
  · rintro ⟨⟨⟨hd, hs⟩, hlen, hc1, hnp2⟩, hnot1⟩
    have hm : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; exact hnot1 ⟨⟨hd, hs⟩, hlen, by
        rw [List.eq_nil_of_length_eq_zero hlen]; simp, by
        rw [List.eq_nil_of_length_eq_zero hlen]; simp [newPart, newPartAux, getPart]⟩
    have hp1_gd : l.getD (m - 1) 0 = l[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    have hch2 := (newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))).mp hnp2
    simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hlen] at hch2
    refine ⟨hd, hs, hlen, hc1, hm, ?_⟩
    rw [hp1_gd]
    by_cases hp1_1 : l[m - 1]'(by omega) = 1
    · left; refine ⟨hp1_1, ?_⟩
      by_cases hm1 : m = 1
      · exact Or.inl hm1
      · right
        rw [getD_eq_getElem' (by omega)]
        rcases hch2 with h | ⟨_, hsum⟩
        · have := hd.2 l[m - 1] (List.getElem_mem _); omega
        · have hidx : m - l[m - 1]'(by omega) - 1 = m - 2 := by rw [hp1_1]; omega
          have hge' : l[m - l[m - 1]'(by omega) - 1]'(by omega) = l[m - 2]'(by omega) := by
            have h1 := getD_eq_getElem' (l := l) (i := m - l[m - 1]'(by omega) - 1) (by omega)
            have h2 := getD_eq_getElem' (l := l) (i := m - 2) (by omega)
            rw [← h1, hidx, h2]
          rw [hge', hp1_1] at hsum; omega
    · right
      have hp1_2 : 2 ≤ l[m - 1]'(by omega) := by have := hd.2 l[m - 1] (List.getElem_mem _); omega
      have hc0 : l.count 1 = 0 := by
        rw [List.count_eq_zero]; intro h1
        rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
        have := getElem_ge_of_le hd.1 hj (by omega : l.length - 1 < l.length) (by omega)
        simp only [hlen] at this; omega
      have hlt_m : l[m - 1]'(by omega) < m := by
        by_contra hge; push Not at hge
        apply hnot1; refine ⟨⟨hd, hs⟩, hlen, by omega, ?_⟩
        rw [newPart3_eq_zero_iff hd (by omega) (Or.inl rfl)]
        simp only [↓reduceIte, show 3 - 1 = 2 by rfl, hlen]
        by_cases heq : l[m - 1]'(by omega) = m
        · right; refine ⟨by omega, ?_⟩
          have hidx : m + 1 - l[m - 1]'(by omega) - 1 = 0 := by rw [heq]; omega
          have h0_eq : l[m + 1 - l[m - 1]'(by omega) - 1]'(by omega) = l[0]'(by omega) := by
            have h1 := getD_eq_getElem' (l := l) (i := m + 1 - l[m - 1]'(by omega) - 1) (by omega)
            have h2 := getD_eq_getElem' (l := l) (i := 0) (by omega)
            rw [← h1, hidx, h2]
          have hge1 := getElem_ge_of_le hd.1 (by omega : 0 < l.length) (by omega : m - 1 < l.length) (by omega)
          rw [h0_eq]; omega
        · exact Or.inl (by omega)
      have hle_m1 : l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega)]'(by omega) ≤ m + 1 := by
        by_contra hgt; push Not at hgt
        apply hnot1; refine ⟨⟨hd, hs⟩, hlen, by omega, ?_⟩
        rw [newPart3_eq_zero_iff hd (by omega) (Or.inl rfl)]
        simp only [↓reduceIte, show 3 - 1 = 2 by rfl, hlen]
        refine Or.inr ⟨by omega, ?_⟩
        have hidx : m + 1 - l[m - 1]'(by omega) - 1 = m - l[m - 1]'(by omega) := by omega
        have heq' : l[m + 1 - l[m - 1]'(by omega) - 1]'(by omega) = l[m - l[m - 1]'(by omega)]'(by omega) := by
          have h1 := getD_eq_getElem' (l := l) (i := m + 1 - l[m - 1]'(by omega) - 1) (by omega)
          have h2 := getD_eq_getElem' (l := l) (i := m - l[m - 1]'(by omega)) (by omega)
          rw [← h1, hidx, h2]
        rw [heq']; omega
      rw [getD_eq_getElem' (by omega), getD_eq_getElem' (by omega)]
      rcases hch2 with h | ⟨_, hsum⟩
      · omega
      · exact ⟨hp1_2, hlt_m, hle_m1, hsum⟩
  · rintro ⟨hd, hs, hlen, hc1, hm, hcase⟩
    have hp1_gd : l.getD (m - 1) 0 = l[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    rw [hp1_gd] at hcase
    refine ⟨⟨⟨hd, hs⟩, hlen, hc1, ?_⟩, ?_⟩
    · rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))]
      simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hlen]
      rcases hcase with ⟨hp1, hm1 | hprev⟩ | ⟨_, hlt, _, hsum⟩
      · subst hm1; exact Or.inl (by omega)
      · by_cases hm1 : m = 1
        · subst hm1; exact Or.inl (by omega)
        · have hm2 : 2 ≤ m := by omega
          have hp1_pos : 0 < l[m - 1]'(by omega) := by omega
          rw [getD_eq_getElem' (by omega)] at hprev
          refine Or.inr ⟨by omega, ?_⟩
          have heq' : l[m - l[m - 1]'(by omega) - 1]'(by omega) = l[m - 2]'(by omega) := by
            have h1 := getD_eq_getElem' (l := l) (i := m - l[m - 1]'(by omega) - 1) (by omega)
            have h2 := getD_eq_getElem' (l := l) (i := m - 2) (by omega)
            rw [← h1, show m - l[m - 1]'(by omega) - 1 = m - 2 by rw [hp1]; omega, h2]
          rw [heq', hp1]; omega
      · have hp1_pos : 0 < l[m - 1]'(by omega) := hd.2 _ (List.getElem_mem _)
        rw [getD_eq_getElem' (by omega)] at hsum
        exact Or.inr ⟨hlt, hsum⟩
    · rintro ⟨_, _, hc0, hnp1⟩
      rcases hcase with ⟨hp1, _⟩ | ⟨hp1_2, hlt, hle_m1, _⟩
      · have : 1 ∈ l := hp1 ▸ List.getElem_mem (by omega : m - 1 < l.length)
        have := List.count_pos_iff.mpr this; omega
      · rw [getD_eq_getElem' (by omega)] at hle_m1
        have hch1 := (newPart3_eq_zero_iff hd (by omega) (Or.inl rfl)).mp hnp1
        simp only [↓reduceIte, show 3 - 1 = 2 by rfl, hlen] at hch1
        rcases hch1 with h | ⟨_, hsum1⟩
        · omega
        · have heq' : l[m + 1 - l[m - 1]'(by omega) - 1]'(by omega) = l[m - l[m - 1]'(by omega)]'(by omega) := by
            have h1 := getD_eq_getElem' (l := l) (i := m + 1 - l[m - 1]'(by omega) - 1) (by omega)
            have h2 := getD_eq_getElem' (l := l) (i := m - l[m - 1]'(by omega)) (by omega)
            rw [← h1, show m + 1 - l[m - 1]'(by omega) - 1 = m - l[m - 1]'(by omega) by omega, h2]
          rw [heq'] at hsum1; omega

lemma cNew3_two_B1 (m n : ℕ) (hcond : 1 ≤ m ∧ m ≤ n) : (D1set m n).card = (T1set m n).card := by
  have hD_iff := diffD2_iff m n
  let D1 := D1set m n; let T1 := T1set m n
  refine Finset.card_bij (fun l _ => decAll (delAt l (m - 1))) ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hD, hlast1⟩
    rcases (hD_iff l).mp hD with ⟨hd, hs, hlen, _, hm, hcase⟩
    have hp1 : l[m - 1]'(by omega) = 1 := by
      have : l.getLastD 0 = l[m - 1]'(by omega) := by
        rw [getLastD_eq_getElem (by omega) 0]; simp [hlen]
      omega
    by_cases hm1 : m = 1
    · subst hm1
      have hl1 : l = [1] := by
        refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 => ?_
        have hj0 : j = 0 := by omega
        subst hj0; exact hp1
      subst hl1; simp at hs
      subst hs
      change [] ∈ (setC 3 2 0 0).filter (fun mu => 0 ≤ mu.getLastD 0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨List.Pairwise.nil, by simp⟩, rfl⟩, rfl, by simp, by simp [newPart, newPartAux, getPart]⟩, Nat.zero_le _⟩
    · have hprev : m ≤ l[m - 2]'(by omega) := by
        rw [getD_eq_getElem' (by omega)] at hcase
        rcases hcase with ⟨_, h1 | h2⟩ | ⟨h2, _⟩
        · omega
        · rw [getD_eq_getElem' (by omega)] at h2; exact h2
        · omega
      set t := delAt l (m - 1)
      have ht_len : t.length = m - 1 := by rw [length_delAt (by omega), hlen]
      have ht_ge2 : ∀ x ∈ t, 2 ≤ x := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        rw [getElem_delAt_lt (by omega)]
        have := getElem_ge_of_le hd.1 (by omega : j < l.length) (by omega : m - 2 < l.length) (by omega); omega
      set mu := decAll t
      have hmu_len : mu.length = m - 1 := by simp [mu, decAll, ht_len]
      have hmu_sum : mu.sum = n - m := by
        have h1 : t.sum + l[m - 1]'(by omega) = l.sum := sum_delAt (by omega)
        have h2 : mu.sum + t.length = t.sum := sum_decAll (fun x hx => by have := ht_ge2 x hx; omega)
        omega
      have hmu_pair : mu.Pairwise (· ≥ ·) := by
        refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
        simp only [mu, decAll, List.length_map, List.getElem_map] at ha hb ⊢
        rw [getElem_delAt_lt (by omega), getElem_delAt_lt (by omega)]
        have := getElem_ge_of_le hd.1 (by omega : a < l.length) (by omega : b < l.length) hab.le; omega
      have hmu_pos : ∀ x ∈ mu, 0 < x := fun x hx => by
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; have := ht_ge2 y hy; omega
      have hmu_last : mu[m - 2]'(by omega) = l[m - 2]'(by omega) - 1 := by
        simp only [mu, decAll, List.getElem_map]; rw [getElem_delAt_lt (by omega)]
      have hmu_c1 : mu.count 1 ≤ 1 := by
        by_cases hm2 : m = 2
        · subst hm2; have := List.count_le_length (a := 1) (l := mu); omega
        · have h1n : 1 ∉ mu := fun h1 => by
            rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
            have := getElem_ge_of_le hmu_pair hj (by omega : m - 2 < mu.length) (by omega); omega
          simp [List.count_eq_zero.mpr h1n]
      have hmu_np : newPart 2 mu 3 = 0 := by
        rw [newPart3_eq_zero_iff ⟨hmu_pair, hmu_pos⟩ (by omega) (Or.inr (Or.inl rfl))]
        simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, hmu_len, show m - 1 - 1 = m - 2 by omega]
        exact Or.inl (by rw [hmu_last]; omega)
      have hmu_lastD : m - 1 ≤ mu.getLastD 0 := by
        rw [getLastD_eq_getElem (by omega) 0]; simp [hmu_len, show m - 1 - 1 = m - 2 by omega, hmu_last]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hmu_pair, hmu_pos⟩, hmu_sum⟩, hmu_len, hmu_c1, hmu_np⟩, hmu_lastD⟩
  · intro l1 hl1 l2 hl2 heq
    rcases Finset.mem_filter.mp hl1 with ⟨hD1, hl1_1⟩
    rcases Finset.mem_filter.mp hl2 with ⟨hD2, hl2_1⟩
    rcases (hD_iff l1).mp hD1 with ⟨hd1, _, hlen1, _, hm, _⟩
    rcases (hD_iff l2).mp hD2 with ⟨hd2, _, hlen2, _, _, _⟩
    have ht1_len : (delAt l1 (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hlen1]
    have ht2_len : (delAt l2 (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hlen2]
    have h1_pos : ∀ x ∈ delAt l1 (m - 1), 1 ≤ x := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [getElem_delAt_lt (by omega)]; exact hd1.2 _ (List.getElem_mem _)
    have h2_pos : ∀ x ∈ delAt l2 (m - 1), 1 ≤ x := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [getElem_delAt_lt (by omega)]; exact hd2.2 _ (List.getElem_mem _)
    have hdt : delAt l1 (m - 1) = delAt l2 (m - 1) := by
      rw [← incAll_decAll h1_pos, ← incAll_decAll h2_pos, heq]
    have hp1 : l1[m - 1]'(by omega) = 1 := by
      have : l1.getLastD 0 = l1[m - 1]'(by omega) := by
        rw [getLastD_eq_getElem (by omega) 0]; simp [hlen1]
      omega
    have hp2 : l2[m - 1]'(by omega) = 1 := by
      have : l2.getLastD 0 = l2[m - 1]'(by omega) := by
        rw [getLastD_eq_getElem (by omega) 0]; simp [hlen2]
      omega
    have hr1 : insAt (delAt l1 (m - 1)) (m - 1) 1 = l1 := by
      have := insAt_delAt (l := l1) (k := m - 1) (by omega); rwa [hp1] at this
    have hr2 : insAt (delAt l2 (m - 1)) (m - 1) 1 = l2 := by
      have := insAt_delAt (l := l2) (k := m - 1) (by omega); rwa [hp2] at this
    rw [← hr1, ← hr2, hdt]
  · intro mu hmu
    rcases Finset.mem_filter.mp hmu with ⟨hT, hbig⟩
    rcases Finset.mem_filter.mp hT with ⟨ha, hlen, hc1, hnp⟩
    rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
    let l := incAll mu ++ [1]
    have hl_len : l.length = m := by simp [l, incAll, hlen]; omega
    have hl_sum : l.sum = n := by simp [l, sum_incAll, hs, hlen]; omega
    have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨z, _, rfl⟩; omega
      · simp at h2; omega
    have hl_pair : l.Pairwise (· ≥ ·) := by
      refine pairwise_ge_of_getElem fun a b ha' hb' hab => ?_
      by_cases hb1 : b < mu.length
      · rw [List.getElem_append_left (by simp [incAll]; omega), List.getElem_append_left (by simp [incAll]; omega)]
        simp only [incAll, List.getElem_map]
        have := getElem_ge_of_le hd.1 (by omega) hb1 hab.le; omega
      · rw [List.getElem_append_right (by simp [incAll]; omega)]
        simp only [List.getElem_singleton]
        have := hl_pos l[a] (List.getElem_mem ha'); omega
    have hl_c1 : l.count 1 ≤ 1 := by simp [l, List.count_append, count_one_incAll hd.2]
    have hl_last : l[m - 1]'(by omega) = 1 := by
      rw [List.getElem_append_right (by simp [incAll, hlen])]; simp
    have hl_lastD : l.getLastD 0 = 1 := by
      rw [getLastD_eq_getElem (by omega) 0]; simp [hl_len, hl_last]
    have hcase : m = 1 ∨ m ≤ l[m - 2]'(by omega) := by
      by_cases hm1 : m = 1
      · exact Or.inl hm1
      · right
        have hmu_last : mu.getLastD 0 = mu[m - 2]'(by omega) := by
          rw [getLastD_eq_getElem (by omega) 0]; simp [hlen, show m - 1 - 1 = m - 2 by omega]
        rw [List.getElem_append_left (by simp [incAll, hlen]; omega)]
        simp only [incAll, List.getElem_map]; omega
    have hdel : delAt l (m - 1) = incAll mu := by
      have hdlen : (delAt l (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hl_len]
      have hilen : (incAll mu).length = m - 1 := by simp [incAll, hlen]
      refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
      rw [getElem_delAt_lt (by omega), List.getElem_append_left (by omega)]
    refine ⟨l, Finset.mem_filter.mpr ⟨(hD_iff l).mpr ⟨⟨hl_pair, hl_pos⟩, hl_sum, hl_len, hl_c1, by omega,
      Or.inl ⟨by rw [getD_eq_getElem' (by omega), hl_last],
        by rcases hcase with hm1 | hp
           · exact Or.inl hm1
           · exact Or.inr (by rw [getD_eq_getElem' (by omega)]; exact hp)⟩⟩, hl_lastD⟩,
      by rw [hdel, decAll_incAll]⟩
-- Bijection 2: `D2.card = T2.card`

private lemma newPart3_two_of_last {mu : List ℕ} {m p : ℕ}
    (hd : IsDescPos mu) (hlen : mu.length = m - 1) (hm : 3 ≤ m) (hp2 : 2 ≤ p) (hpm : p < m)
    (hlast : mu[m - 2]'(by omega) = p - 1)
    (hhi : m ≤ (p - 1) + mu.getD (m - p - 1) 0) : newPart 2 mu 3 = 0 := by
  rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))]
  simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hlen]
  right
  have hl_eq : mu[m - 1 - 1]'(by omega) = p - 1 := by
    have h1 : mu[m - 1 - 1]'(by omega) = mu[m - 2]'(by omega) := by congr 1
    rw [h1, hlast]
  refine ⟨by omega, ?_⟩
  have hlt_i : m - p - 1 < mu.length := by omega
  rw [getD_eq_getElem' hlt_i] at hhi
  have heq_i : mu[m - 1 - mu[m - 1 - 1]'(by omega) - 1]'(by omega) = mu[m - p - 1]'hlt_i := by
    congr 1; rw [hl_eq]; omega
  rw [heq_i, hl_eq]; omega

private lemma cNew3_two_B2_c1 {l mu : List ℕ} {m p : ℕ}
    (hd : IsDescPos l) (hlen : l.length = m) (hp2 : 2 ≤ p) (hplt : p < m)
    (hp_eq : l[m - 1]'(by omega) = p)
    (hmu_len : mu.length = m - 1) (hmu_pair : mu.Pairwise (· ≥ ·))
    (hmu_last : mu[m - 2]'(by omega) = p - 1)
    (hget_mu_lt : ∀ j : ℕ, (hj : j < m - 1) → j < m - p → mu[j]'(by omega) = l[j]'(by omega)) :
    mu.count 1 ≤ 1 := by
  have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have heql : l[l.length - 1]'(by omega) = l[m - 1]'(by omega) := by congr 1; omega
    have := getElem_ge_of_le hd.1 hj (by omega : l.length - 1 < l.length) (by omega)
    rw [heql, hp_eq] at this; omega
  by_cases hp_eq2 : p = 2
  · have hprev2 : mu[m - 3]'(by omega) = l[m - 3]'(by omega) := hget_mu_lt (m - 3) (by omega) (by omega)
    have h1n : ∀ j : ℕ, (hj : j < m - 1) → j < m - 2 → 2 ≤ mu[j]'(by omega) := fun j hj hlt => by
      have := getElem_ge_of_le hmu_pair (by omega : j < mu.length) (by omega : m - 3 < mu.length) (by omega)
      rw [hprev2] at this
      have := getElem_ge_of_le hd.1 (by omega : m - 3 < l.length) (by omega : m - 2 < l.length) (by omega)
      have := hge2 l[m - 2] (List.getElem_mem (by omega))
      omega
    have htc : (mu.take (m - 2)).count 1 = 0 := by
      rw [List.count_eq_zero]; intro h1; rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
      rw [List.getElem_take] at hj1; have := h1n j (by simp at hj; omega) (by simp at hj; omega); omega
    have hsp := congrArg (List.count 1) (List.take_append_drop (m - 2) mu)
    rw [List.count_append, htc, zero_add] at hsp
    have := List.count_le_length (a := 1) (l := mu.drop (m - 2))
    rw [hsp, List.length_drop, hmu_len] at this; omega
  · have h1n : 1 ∉ mu := fun h1 => by
      rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
      have := getElem_ge_of_le hmu_pair hj (by omega : m - 2 < mu.length) (by omega); omega
    simp [List.count_eq_zero.mpr h1n]

private lemma cNew3_two_B2_mem (m n : ℕ) (hcond : 1 ≤ m ∧ m ≤ n) (l : List ℕ) (hl : l ∈ D2set m n) :
    (let p := l.getLastD 0; decSuffix (delAt l (m - p)) (m - p)) ∈ T2set m n := by
  have hD_iff := diffD2_iff m n
  let fwd2 : List ℕ → List ℕ := fun l =>
    let p := l.getLastD 0
    decSuffix (delAt l (m - p)) (m - p)
  change fwd2 l ∈ T2set m n

  rcases Finset.mem_filter.mp hl with ⟨hD, hp2, hplt, heq_sum⟩
  rcases (hD_iff l).mp hD with ⟨hd, hs, hlen, _, hm, hcase⟩
  have hlast : l.getLastD 0 = l[m - 1]'(by omega) := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen]
  have hlg : l.getD (m - 1) 0 = l[m - 1]'(by omega) := getD_eq_getElem' (by omega)
  rw [hlast] at hp2 hplt heq_sum
  have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have heql : l[l.length - 1]'(by omega) = l[m - 1]'(by omega) := by
      rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega), hlen]
    have := getElem_ge_of_le hd.1 hj (by omega : l.length - 1 < l.length) (by omega)
    rw [heql] at this; omega
  have hsum_eq : l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega)]'(by omega) = m + 1 := by
    rwa [getD_eq_getElem' (by omega)] at heq_sum
  have hprev_ge : m + 1 ≤ l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega) - 1]'(by omega) := by
    rw [hlg] at hcase
    rcases hcase with ⟨h1, _⟩ | ⟨_, _, _, h4⟩
    · omega
    · rwa [getD_eq_getElem' (by omega)] at h4
  set p := l[m - 1]'(by omega)
  have hfwd2_eq : fwd2 l = decSuffix (delAt l (m - p)) (m - p) := by
    change decSuffix (delAt l (m - l.getLastD 0)) (m - l.getLastD 0) = _; rw [hlast]
  rw [hfwd2_eq]
  generalize hd_def : delAt l (m - p) = d
  have hd_len : d.length = m - 1 := by rw [← hd_def, length_delAt (by omega), hlen]
  generalize hmu_def : decSuffix d (m - p) = mu
  have hmu_len : mu.length = m - 1 := by rw [← hmu_def, decSuffix, List.length_mapIdx, hd_len]
  have hd_lt : ∀ j : ℕ, (hj : j < d.length) → j < m - p → d[j]'hj = l[j]'(by omega) := fun j hj hlt' => by
    subst hd_def; exact getElem_delAt_lt hlt' hj
  have hd_ge : ∀ j : ℕ, (hj : j < d.length) → m - p ≤ j → d[j]'hj = l[j + 1]'(by omega) := fun j hj hge' => by
    subst hd_def; exact getElem_delAt_ge hge' hj
  have hmu_sum : mu.sum = n - m := by
    have h1 : (delAt l (m - p)).sum + l[m - p]'(by omega) = l.sum := sum_delAt (by omega)
    rw [hd_def] at h1
    have h2 : (decSuffix d (m - p)).sum + (d.length - (m - p)) = d.sum :=
      sum_decSuffix (by omega) fun j hj hle => by
        rw [hd_ge j hj hle]; have := hge2 l[j + 1] (List.getElem_mem (by omega)); omega
    rw [hmu_def, hd_len] at h2
    have hse : p + l[m - p]'(by omega) = m + 1 := hsum_eq
    have hsub : m - 1 - (m - p) = p - 1 := by omega
    rw [hsub] at h2
    omega
  have hget_mu_lt : ∀ j : ℕ, (hj : j < m - 1) → j < m - p → mu[j]'(by omega) = l[j]'(by omega) := fun j hj hlt' => by
    have hstep : mu[j]'(by omega) = if m - p ≤ j then d[j]'(by omega) - 1 else d[j]'(by omega) := by
      subst hmu_def; simp only [decSuffix, List.getElem_mapIdx]
    rw [hstep, if_neg (by omega), hd_lt j (by omega) hlt']
  have hget_mu_ge : ∀ j : ℕ, (hj : j < m - 1) → m - p ≤ j → mu[j]'(by omega) = l[j + 1]'(by omega) - 1 := fun j hj hge' => by
    have hstep : mu[j]'(by omega) = if m - p ≤ j then d[j]'(by omega) - 1 else d[j]'(by omega) := by
      subst hmu_def; simp only [decSuffix, List.getElem_mapIdx]
    rw [hstep, if_pos hge', hd_ge j (by omega) hge']
  have hmu_pair : mu.Pairwise (· ≥ ·) := by
    refine pairwise_ge_of_adj fun j hj => ?_
    by_cases h1 : j + 1 < m - p
    · rw [hget_mu_lt (j + 1) (by omega) h1, hget_mu_lt j (by omega) (by omega)]
      exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
    · by_cases h2 : j < m - p
      · rw [hget_mu_ge (j + 1) (by omega) (by omega), hget_mu_lt j (by omega) h2]
        have := getElem_ge_of_le hd.1 (by omega : j < l.length) (by omega : j + 1 + 1 < l.length) (by omega); omega
      · rw [hget_mu_ge (j + 1) (by omega) (by omega), hget_mu_ge j (by omega) (by omega)]
        have := getElem_ge_of_le hd.1 (by omega : j + 1 < l.length) (by omega : j + 1 + 1 < l.length) (by omega); omega
  have hmu_pos : ∀ x ∈ mu, 0 < x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases hlt' : j < m - p
    · rw [hget_mu_lt j (by omega) hlt']; have := hge2 l[j] (List.getElem_mem (by omega)); omega
    · rw [hget_mu_ge j (by omega) (by omega)]; have := hge2 l[j + 1] (List.getElem_mem (by omega)); omega
  have hmu_last : mu[m - 2]'(by omega) = p - 1 := by
    rw [hget_mu_ge (m - 2) (by omega) (by omega)]
    have hg1 := getD_eq_getElem' (l := l) (i := m - 2 + 1) (by omega)
    have hg2 := getD_eq_getElem' (l := l) (i := m - 1) (by omega)
    rw [← hg1, show m - 2 + 1 = m - 1 by omega, hg2]
  have hmu_c1 : mu.count 1 ≤ 1 :=
    cNew3_two_B2_c1 hd hlen hp2 hplt rfl hmu_len hmu_pair hmu_last hget_mu_lt
  have hmu_lo : (p - 1) + mu.getD (m - p) 0 ≤ m - 1 := by
    rw [getD_eq_getElem' (by omega), hget_mu_ge (m - p) (by omega) le_rfl]
    have := getElem_ge_of_le hd.1 (by omega : m - p < l.length) (by omega : m - p + 1 < l.length) (by omega)
    have := hge2 l[m - p + 1] (List.getElem_mem (by omega))
    have : p + l[m - p]'(by omega) = m + 1 := hsum_eq
    omega
  have hmu_hi : m ≤ (p - 1) + mu.getD (m - p - 1) 0 := by
    rw [getD_eq_getElem' (by omega), hget_mu_lt (m - p - 1) (by omega) (by omega)]
    have : m + 1 ≤ p + l[m - p - 1]'(by omega) := hprev_ge
    omega
  have hmu_np : newPart 2 mu 3 = 0 :=
    newPart3_two_of_last ⟨hmu_pair, hmu_pos⟩ hmu_len (by omega) hp2 hplt hmu_last hmu_hi
  have hmu_lastD : mu.getLastD 0 = p - 1 := by
    rw [getLastD_eq_getElem (by omega) 0]
    have h1 : mu[mu.length - 1]'(by omega) = mu[m - 2]'(by omega) := by congr 1; omega
    rw [h1, hmu_last]
  have hmemT : mu ∈ setC 3 2 (m - 1) (n - m) :=
    Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hmu_pair, hmu_pos⟩, hmu_sum⟩, hmu_len, hmu_c1, hmu_np⟩
  have hmemT2 : 1 ≤ mu.getLastD 0 ∧ mu.getLastD 0 < m - 1 ∧
      mu.getLastD 0 + mu.getD (m - 1 - mu.getLastD 0) 0 ≤ m - 1 := by
    rw [hmu_lastD]
    refine ⟨by omega, by omega, ?_⟩
    rw [show m - 1 - (p - 1) = m - p by omega]
    exact hmu_lo
  exact Finset.mem_filter.mpr ⟨hmemT, hmemT2⟩

private lemma cNew3_two_B2_inj (m n : ℕ) (hcond : 1 ≤ m ∧ m ≤ n)
    (l1 : List ℕ) (hl1 : l1 ∈ D2set m n) (l2 : List ℕ) (hl2 : l2 ∈ D2set m n)
    (heq : (let p := l1.getLastD 0; decSuffix (delAt l1 (m - p)) (m - p)) =
           (let p := l2.getLastD 0; decSuffix (delAt l2 (m - p)) (m - p))) : l1 = l2 := by
  have hD_iff := diffD2_iff m n
  let fwd2 : List ℕ → List ℕ := fun l =>
    let p := l.getLastD 0
    decSuffix (delAt l (m - p)) (m - p)

  rcases Finset.mem_filter.mp hl1 with ⟨hD1, hp1_2, hp1_lt, hsum1⟩
  rcases Finset.mem_filter.mp hl2 with ⟨hD2, hp2_2, hp2_lt, hsum2⟩
  rcases (hD_iff l1).mp hD1 with ⟨hd1, _, hlen1, _, _, _⟩
  rcases (hD_iff l2).mp hD2 with ⟨hd2, _, hlen2, _, _, _⟩
  have hl1_last : l1.getLastD 0 = l1[m - 1]'(by omega) := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen1]
  have hl2_last : l2.getLastD 0 = l2[m - 1]'(by omega) := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen2]
  rw [hl1_last] at hp1_2 hp1_lt hsum1; rw [hl2_last] at hp2_2 hp2_lt hsum2
  have h1_last_val : (fwd2 l1).getD (m - 2) 0 = l1[m - 1]'(by omega) - 1 := by
    change (decSuffix (delAt l1 (m - l1.getLastD 0)) (m - l1.getLastD 0)).getD (m - 2) 0 = _
    rw [hl1_last, getD_decSuffix (by rw [length_delAt (by omega), hlen1]; omega), if_pos (by omega),
        getD_delAt_ge (by omega) (by omega) (by omega), show m - 2 + 1 = m - 1 by omega, getD_eq_getElem' (by omega)]
  have h2_last_val : (fwd2 l2).getD (m - 2) 0 = l2[m - 1]'(by omega) - 1 := by
    change (decSuffix (delAt l2 (m - l2.getLastD 0)) (m - l2.getLastD 0)).getD (m - 2) 0 = _
    rw [hl2_last, getD_decSuffix (by rw [length_delAt (by omega), hlen2]; omega), if_pos (by omega),
        getD_delAt_ge (by omega) (by omega) (by omega), show m - 2 + 1 = m - 1 by omega, getD_eq_getElem' (by omega)]
  have hp_eq : l1[m - 1]'(by omega) = l2[m - 1]'(by omega) := by
    have hv := congrArg (fun u : List ℕ => u.getD (m - 2) 0) heq
    rw [h1_last_val, h2_last_val] at hv; omega
  have hmeq : decSuffix (delAt l1 (m - l2[m - 1]'(by omega))) (m - l2[m - 1]'(by omega)) =
      decSuffix (delAt l2 (m - l2[m - 1]'(by omega))) (m - l2[m - 1]'(by omega)) := by
    change decSuffix (delAt l1 (m - l1.getLastD 0)) (m - l1.getLastD 0) =
           decSuffix (delAt l2 (m - l2.getLastD 0)) (m - l2.getLastD 0) at heq
    rw [hl1_last, hl2_last, hp_eq] at heq; exact heq
  have hdeq : delAt l1 (m - l2[m - 1]'(by omega)) = delAt l2 (m - l2[m - 1]'(by omega)) := by
    have h1 := congrArg (fun u => incSuffix u (m - l2[m - 1]'(by omega))) hmeq
    have hpos1 : ∀ (j : ℕ) (hj : j < (delAt l1 (m - l2[m - 1]'(by omega))).length),
        m - l2[m - 1]'(by omega) ≤ j → 1 ≤ (delAt l1 (m - l2[m - 1]'(by omega)))[j]'hj := fun j hj hle => by
      rw [getElem_delAt_ge hle hj]; exact hd1.2 _ (List.getElem_mem _)
    have hpos2 : ∀ (j : ℕ) (hj : j < (delAt l2 (m - l2[m - 1]'(by omega))).length),
        m - l2[m - 1]'(by omega) ≤ j → 1 ≤ (delAt l2 (m - l2[m - 1]'(by omega)))[j]'hj := fun j hj hle => by
      rw [getElem_delAt_ge hle hj]; exact hd2.2 _ (List.getElem_mem _)
    rwa [incSuffix_decSuffix hpos1, incSuffix_decSuffix hpos2] at h1
  set p := l2[m - 1]'(by omega)
  have hk_lt1 : m - p < l1.length := by omega
  have hk_lt2 : m - p < l2.length := by omega
  have hv1 : l1[m - p]'hk_lt1 = m + 1 - p := by
    rw [getD_eq_getElem' (by omega)] at hsum1
    have hidx : l1[m - l1[m - 1]'(by omega)]'(by omega) = l1[m - p]'hk_lt1 := by
      congr 1; rw [hp_eq]
    rw [hidx, hp_eq] at hsum1; omega
  have hv2 : l2[m - p]'hk_lt2 = m + 1 - p := by
    rw [getD_eq_getElem' (by omega)] at hsum2; omega
  have hr1 : insAt (delAt l1 (m - p)) (m - p) (m + 1 - p) = l1 := by
    have hia := insAt_delAt (l := l1) (k := m - p) hk_lt1
    rwa [hv1] at hia
  have hr2 : insAt (delAt l2 (m - p)) (m - p) (m + 1 - p) = l2 := by
    have hia := insAt_delAt (l := l2) (k := m - p) hk_lt2
    rwa [hv2] at hia
  exact hr1.symm.trans (by rw [hdeq]; exact hr2)

private lemma cNew3_two_B2_surj (m n : ℕ) (hcond : 1 ≤ m ∧ m ≤ n)
    (mu : List ℕ) (hmu : mu ∈ T2set m n) :
    ∃ l ∈ D2set m n, decSuffix (delAt l (m - l.getLastD 0)) (m - l.getLastD 0) = mu := by
  have hD_iff := diffD2_iff m n

  rcases Finset.mem_filter.mp hmu with ⟨hT, hu1, hult, hlo_mu⟩
  rcases Finset.mem_filter.mp hT with ⟨ha, hlen, hc1, hnp⟩
  rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
  have hm3 : 3 ≤ m := by omega
  have hmu_last : mu.getLastD 0 = mu[m - 2]'(by omega) := by
    rw [getLastD_eq_getElem (by omega) 0]; simp [hlen, show m - 1 - 1 = m - 2 by omega]
  rw [hmu_last] at hu1 hult hlo_mu
  set u := mu[m - 2]'(by omega)
  have hch := (newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))).mp hnp
  simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hlen] at hch
  have hhi_mu : m ≤ u + mu[m - 2 - u]'(by omega) := by
    rcases hch with h | ⟨_, hsum⟩
    · have : mu[m - 1 - 1]'(by omega) = u := by congr 1
      omega
    · have h1 : mu[m - 1 - 1]'(by omega) = u := by congr 1
      have h2 : mu[m - 1 - mu[m - 1 - 1]'(by omega) - 1]'(by omega) = mu[m - 2 - u]'(by omega) := by
        congr 1; rw [h1]; omega
      rw [h2, h1] at hsum; omega
  have hlo_mu' : u + mu[m - 1 - u]'(by omega) ≤ m - 1 := by rwa [getD_eq_getElem' (by omega)] at hlo_mu
  have hilen : (incSuffix mu (m - 1 - u)).length = m - 1 := by
    simp only [incSuffix, List.length_mapIdx, hlen]
  let l := insAt (incSuffix mu (m - 1 - u)) (m - 1 - u) (m - u)
  have hl_len : l.length = m := by
    rw [show l = insAt (incSuffix mu (m - 1 - u)) (m - 1 - u) (m - u) from rfl,
        length_insAt (by omega), hilen]; omega
  have hl_sum : l.sum = n := by
    rw [show l = insAt (incSuffix mu (m - 1 - u)) (m - 1 - u) (m - u) from rfl,
        sum_insAt (by omega), sum_incSuffix (by omega), hs, hlen]; omega
  have hget : ∀ j : ℕ, (hj : j < m) →
      l[j]'(by omega) = if j < m - 1 - u then mu.getD j 0
        else if j = m - 1 - u then m - u
        else mu.getD (j - 1) 0 + 1 := fun j hj => by
    by_cases h1 : j < m - 1 - u
    · rw [if_pos h1, getElem_insAt_lt h1]
      simp only [incSuffix, List.getElem_mapIdx, show ¬(m - 1 - u ≤ j) by omega, ↓reduceIte]
      exact (getD_eq_getElem' (by omega)).symm
    · by_cases h2 : j = m - 1 - u
      · rw [if_neg h1, if_pos h2]
        subst h2; exact getElem_insAt_eq (by omega)
      · rw [if_neg h1, if_neg h2, getElem_insAt_gt (by omega)]
        simp only [incSuffix, List.getElem_mapIdx, show m - 1 - u ≤ j - 1 by omega, ↓reduceIte]
        rw [getD_eq_getElem' (by omega)]
  have hl_pair : l.Pairwise (· ≥ ·) := by
    refine pairwise_ge_of_adj fun j hj => ?_
    rw [hget (j + 1) (by omega), hget j (by omega)]
    by_cases h1 : j + 1 < m - 1 - u
    · rw [if_pos h1, if_pos (by omega : j < m - 1 - u),
          getD_eq_getElem' (by omega : j + 1 < mu.length),
          getD_eq_getElem' (by omega : j < mu.length)]
      exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
    · by_cases h2 : j + 1 = m - 1 - u
      · rw [if_neg h1, if_pos h2, if_pos (by omega : j < m - 1 - u),
            getD_eq_getElem' (by omega : j < mu.length)]
        have : mu[j]'(by omega) = mu[m - 2 - u]'(by omega) := by congr 1; omega
        rw [this]; omega
      · by_cases h3 : j = m - 1 - u
        · rw [if_neg h1, if_neg h2, if_neg (by omega : ¬(j < m - 1 - u)), if_pos h3,
              getD_eq_getElem' (by omega : j + 1 - 1 < mu.length)]
          have : mu[j + 1 - 1]'(by omega) = mu[m - 1 - u]'(by omega) := by congr 1
          rw [this]; omega
        · rw [if_neg h1, if_neg h2, if_neg (by omega : ¬(j < m - 1 - u)), if_neg h3,
              getD_eq_getElem' (by omega : j + 1 - 1 < mu.length),
              getD_eq_getElem' (by omega : j - 1 < mu.length)]
          have := getElem_ge_of_le hd.1 (by omega : j - 1 < mu.length) (by omega : j + 1 - 1 < mu.length) (by omega); omega
  have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    rw [hget j (by omega)]
    split_ifs
    · rw [getD_eq_getElem' (by omega)]; exact hd.2 _ (List.getElem_mem _)
    · omega
    · exact Nat.succ_pos _
  have hl_last_val : l[m - 1]'(by omega) = u + 1 := by
    rw [hget (m - 1) (by omega), if_neg (by omega), if_neg (by omega),
        getD_eq_getElem' (by omega : m - 1 - 1 < mu.length)]
    have : mu[m - 1 - 1]'(by omega) = u := by congr 1
    rw [this]
  have hl_c1 : l.count 1 = 0 := by
    have h1n : 1 ∉ l := fun h1 => by
      rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
      have := getElem_ge_of_le hl_pair hj (by omega : m - 1 < l.length) (by omega); omega
    simp [List.count_eq_zero.mpr h1n]
  have hl_mid : l[m - (u + 1)]'(by omega) = m - u := by
    rw [hget (m - (u + 1)) (by omega), if_neg (by omega), if_pos (by omega)]
  have hl_prev : l[m - (u + 1) - 1]'(by omega) = mu[m - 2 - u]'(by omega) := by
    rw [hget (m - (u + 1) - 1) (by omega), if_pos (by omega), getD_eq_getElem' (by omega)]
    congr 1; omega
  have hl_lastD : l.getLastD 0 = u + 1 := by
    rw [getLastD_eq_getElem (by omega) 0]
    have : l[l.length - 1]'(by omega) = l[m - 1]'(by omega) := by congr 1; omega
    rw [this, hl_last_val]
  have hl_getD : l.getD (m - (u + 1)) 0 = m - u := by rw [getD_eq_getElem' (by omega), hl_mid]
  refine ⟨l, Finset.mem_filter.mpr ⟨(hD_iff l).mpr ⟨⟨hl_pair, hl_pos⟩, hl_sum, hl_len, by rw [hl_c1]; omega, by omega,
      Or.inr ⟨by rw [getD_eq_getElem' (by omega), hl_last_val]; omega,
              by rw [getD_eq_getElem' (by omega), hl_last_val]; omega,
              by rw [getD_eq_getElem' (by omega), hl_last_val, getD_eq_getElem' (by omega), hl_mid]; omega,
              by rw [getD_eq_getElem' (by omega), hl_last_val, getD_eq_getElem' (by omega), hl_prev]; omega⟩⟩,
    by rw [hl_lastD]; refine ⟨by omega, by omega, by rw [hl_getD]; omega⟩⟩, ?_⟩
  change decSuffix (delAt l (m - l.getLastD 0)) (m - l.getLastD 0) = mu
  rw [hl_lastD, show m - (u + 1) = m - 1 - u by omega]
  dsimp only [l]
  rw [delAt_insAt (by omega), decSuffix_incSuffix]

lemma cNew3_two_B2 (m n : ℕ) (hcond : 1 ≤ m ∧ m ≤ n) : (D2set m n).card = (T2set m n).card :=
  Finset.card_bij (fun l _ => decSuffix (delAt l (m - l.getLastD 0)) (m - l.getLastD 0))
    (fun l hl => cNew3_two_B2_mem m n hcond l hl)
    (fun l1 hl1 l2 hl2 heq => cNew3_two_B2_inj m n hcond l1 hl1 l2 hl2 heq)
    (fun mu hmu => by rcases cNew3_two_B2_surj m n hcond mu hmu with ⟨l, hl, h⟩; exact ⟨l, hl, h⟩)

lemma cNew3_two_B3 (m n : ℕ) (hcond : 1 ≤ m ∧ m ≤ n) : (D3set m n).card = (T3set m n).card := by
  have hD_iff := diffD2_iff m n
  let fwd3 : List ℕ → List ℕ := fun l =>
    let p := l.getLastD 0
    decPrefix (delAt l (m - 1)) (m - p)
  refine Finset.card_bij (fun l _ => fwd3 l) ?_ ?_ ?_
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hD, hp2, hplt, hle_sum⟩
    rcases (hD_iff l).mp hD with ⟨hd, hs, hlen, _, hm, hcase⟩
    have hlast : l.getLastD 0 = l[m - 1]'(by omega) := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen]
    have hlg : l.getD (m - 1) 0 = l[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    rw [hlast] at hp2 hplt hle_sum
    have hge2 : ∀ x ∈ l, 2 ≤ x := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      have heql : l[l.length - 1]'(by omega) = l[m - 1]'(by omega) := by
        rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega), hlen]
      have := getElem_ge_of_le hd.1 hj (by omega : l.length - 1 < l.length) (by omega)
      rw [heql] at this; omega
    have hle_s : l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega)]'(by omega) ≤ m := by
      rwa [getD_eq_getElem' (by omega)] at hle_sum
    have hge_s : m + 1 ≤ l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega) - 1]'(by omega) := by
      rw [hlg] at hcase
      rcases hcase with ⟨h1, _⟩ | ⟨_, _, _, h4⟩
      · omega
      · rwa [getD_eq_getElem' (by omega)] at h4
    set p := l[m - 1]'(by omega)
    have hfwd3_eq : fwd3 l = decPrefix (delAt l (m - 1)) (m - p) := by
      change decPrefix (delAt l (m - 1)) (m - l.getLastD 0) = _; rw [hlast]
    rw [hfwd3_eq]
    generalize hd_def : delAt l (m - 1) = d
    have hd_len : d.length = m - 1 := by rw [← hd_def, length_delAt (by omega), hlen]
    generalize hmu_def : decPrefix d (m - p) = mu
    have hmu_len : mu.length = m - 1 := by rw [← hmu_def, decPrefix, List.length_mapIdx, hd_len]
    have hd_lt : ∀ j : ℕ, (hj : j < d.length) → d[j]'hj = l[j]'(by omega) := fun j hj => by
      subst hd_def; exact getElem_delAt_lt (by omega) hj
    have hmu_sum : mu.sum = n - m := by
      have h1 : (delAt l (m - 1)).sum + l[m - 1]'(by omega) = l.sum := sum_delAt (by omega)
      rw [hd_def] at h1
      have h2 : (decPrefix d (m - p)).sum + (m - p) = d.sum :=
        sum_decPrefix (by omega) fun j hj => by
          rw [hd_lt j (by omega)]; have := hge2 l[j] (List.getElem_mem (by omega)); omega
      rw [hmu_def] at h2; omega
    have hget_mu_lt : ∀ j : ℕ, (hj : j < m - 1) → j < m - p → mu[j]'(by omega) = l[j]'(by omega) - 1 := fun j hj hlt' => by
      have hstep : mu[j]'(by omega) = if j < m - p then d[j]'(by omega) - 1 else d[j]'(by omega) := by
        subst hmu_def; simp only [decPrefix, List.getElem_mapIdx]
      rw [hstep, if_pos hlt', hd_lt j (by omega)]
    have hget_mu_ge : ∀ j : ℕ, (hj : j < m - 1) → m - p ≤ j → mu[j]'(by omega) = l[j]'(by omega) := fun j hj hge' => by
      have hstep : mu[j]'(by omega) = if j < m - p then d[j]'(by omega) - 1 else d[j]'(by omega) := by
        subst hmu_def; simp only [decPrefix, List.getElem_mapIdx]
      rw [hstep, if_neg (by omega), hd_lt j (by omega)]
    have hmu_pair : mu.Pairwise (· ≥ ·) := by
      refine pairwise_ge_of_adj fun j hj => ?_
      have hle := getElem_ge_of_le hd.1 (by omega : j < l.length) (by omega : j + 1 < l.length) (by omega)
      by_cases h1 : j + 1 < m - p
      · rw [hget_mu_lt (j + 1) (by omega) h1, hget_mu_lt j (by omega) (by omega)]; omega
      · by_cases h2 : j < m - p
        · rw [hget_mu_ge (j + 1) (by omega) (by omega), hget_mu_lt j (by omega) h2]
          have hja : l[j]'(by omega) = l[m - p - 1]'(by omega) := by rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
          have hjb : l[j + 1]'(by omega) = l[m - p]'(by omega) := by rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
          have hle' : p + l[m - p]'(by omega) ≤ m := hle_s
          have hge' : m + 1 ≤ p + l[m - p - 1]'(by omega) := hge_s
          rw [hja, hjb]; omega
        · rw [hget_mu_ge (j + 1) (by omega) (by omega), hget_mu_ge j (by omega) (by omega)]; omega
    have hmu_pos : ∀ x ∈ mu, 0 < x := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      by_cases hlt' : j < m - p
      · rw [hget_mu_lt j (by omega) hlt']; have := hge2 l[j] (List.getElem_mem (by omega)); omega
      · rw [hget_mu_ge j (by omega) (by omega)]; have := hge2 l[j] (List.getElem_mem (by omega)); omega
    have hmu_last : mu[m - 2]'(by omega) = l[m - 2]'(by omega) := hget_mu_ge (m - 2) (by omega) (by omega)
    have hmu_c1 : mu.count 1 ≤ 1 := by
      have h1n : 1 ∉ mu := fun h1 => by
        rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
        have := getElem_ge_of_le hmu_pair hj (by omega : m - 2 < mu.length) (by omega)
        have := hge2 l[m - 2] (List.getElem_mem (by omega)); omega
      simp [List.count_eq_zero.mpr h1n]
    have hp_le_u : p ≤ mu[m - 2]'(by omega) := by
      rw [hmu_last]; exact getElem_ge_of_le hd.1 (by omega) (by omega) (by omega)
    have hu_lt : mu[m - 2]'(by omega) < m - 1 := by
      have h1 := getElem_ge_of_le hd.1 (by omega : m - p < l.length) (by omega : m - 2 < l.length) (by omega)
      have hle' : p + l[m - p]'(by omega) ≤ m := hle_s
      rw [hmu_last]; omega
    have hmu_hi : m ≤ mu[m - 2]'(by omega) + mu.getD (m - 1 - mu[m - 2]'(by omega)) 0 := by
      have h1 : mu[m - 1 - mu[m - 2]'(by omega)]'(by omega) = l[m - 1 - mu[m - 2]'(by omega)]'(by omega) - 1 :=
        hget_mu_lt (m - 1 - mu[m - 2]'(by omega)) (by omega) (by omega)
      rw [getD_eq_getElem' (by omega), h1]
      have h2 := getElem_ge_of_le hd.1 (by omega : m - 1 - mu[m - 2]'(by omega) < l.length) (by omega : m - p - 1 < l.length) (by omega)
      have hge' : m + 1 ≤ p + l[m - p - 1]'(by omega) := hge_s
      have := hge2 l[m - 1 - mu[m - 2]'(by omega)] (List.getElem_mem (by omega))
      omega
    have hmu_np : newPart 2 mu 3 = 0 := by
      rw [newPart3_eq_zero_iff ⟨hmu_pair, hmu_pos⟩ (by omega) (Or.inr (Or.inl rfl))]
      simp only [show ¬(2 = 1) by omega, ↓reduceIte, Nat.add_zero, show 3 - 2 = 1 by rfl, hmu_len]
      have hl_eq : mu[m - 1 - 1]'(by omega) = mu[m - 2]'(by omega) := by congr 1
      right; refine ⟨by omega, ?_⟩
      have heq_i : mu[m - 1 - mu[m - 1 - 1]'(by omega) - 1]'(by omega) = mu[m - 1 - mu[m - 2]'(by omega) - 1]'(by omega) := by
        congr 1
      rw [heq_i, hl_eq]
      have hge_m := getElem_ge_of_le hmu_pair (by omega : m - 1 - mu[m - 2]'(by omega) - 1 < mu.length) (by omega : m - 1 - mu[m - 2]'(by omega) < mu.length) (by omega)
      rw [getD_eq_getElem' (by omega)] at hmu_hi; omega
    have hmu_lastD : mu.getLastD 0 = mu[m - 2]'(by omega) := by
      rw [getLastD_eq_getElem (by omega) 0]; congr 1; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_allDescPos.mpr ⟨⟨hmu_pair, hmu_pos⟩, hmu_sum⟩, hmu_len, hmu_c1, hmu_np⟩,
      by rw [hmu_lastD]; exact ⟨by omega, hu_lt, hmu_hi⟩⟩
  · intro l1 hl1 l2 hl2 heq
    rcases Finset.mem_filter.mp hl1 with ⟨hD1, hp1_2, hp1_lt, hle1⟩
    rcases Finset.mem_filter.mp hl2 with ⟨hD2, hp2_2, hp2_lt, hle2⟩
    rcases (hD_iff l1).mp hD1 with ⟨hd1, _, hlen1, _, _, hcase1⟩
    rcases (hD_iff l2).mp hD2 with ⟨hd2, _, hlen2, _, _, hcase2⟩
    have hl1_last : l1.getLastD 0 = l1[m - 1]'(by omega) := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen1]
    have hl2_last : l2.getLastD 0 = l2[m - 1]'(by omega) := by rw [getLastD_eq_getElem (by omega) 0]; simp [hlen2]
    have h1g : l1.getD (m - 1) 0 = l1[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    have h2g : l2.getD (m - 1) 0 = l2[m - 1]'(by omega) := getD_eq_getElem' (by omega)
    rw [hl1_last] at hp1_2 hp1_lt hle1; rw [hl2_last] at hp2_2 hp2_lt hle2
    have h1_lo : l1[m - 1]'(by omega) + l1[m - l1[m - 1]'(by omega)]'(by omega) ≤ m := by
      rwa [getD_eq_getElem' (by omega)] at hle1
    have h2_lo : l2[m - 1]'(by omega) + l2[m - l2[m - 1]'(by omega)]'(by omega) ≤ m := by
      rwa [getD_eq_getElem' (by omega)] at hle2
    have h1_hi : m + 1 ≤ l1[m - 1]'(by omega) + l1[m - l1[m - 1]'(by omega) - 1]'(by omega) := by
      rw [h1g] at hcase1; rcases hcase1 with ⟨h1, _⟩ | ⟨_, _, _, h4⟩
      · omega
      · rwa [getD_eq_getElem' (by omega)] at h4
    have h2_hi : m + 1 ≤ l2[m - 1]'(by omega) + l2[m - l2[m - 1]'(by omega) - 1]'(by omega) := by
      rw [h2g] at hcase2; rcases hcase2 with ⟨h1, _⟩ | ⟨_, _, _, h4⟩
      · omega
      · rwa [getD_eq_getElem' (by omega)] at h4
    have hmeq : decPrefix (delAt l1 (m - 1)) (m - l1.getD (m - 1) 0) =
        decPrefix (delAt l2 (m - 1)) (m - l2.getD (m - 1) 0) := by
      change decPrefix (delAt l1 (m - 1)) (m - l1.getLastD 0) =
             decPrefix (delAt l2 (m - 1)) (m - l2.getLastD 0) at heq
      rw [hl1_last, hl2_last, ← h1g, ← h2g] at heq; exact heq
    have hp_lt_imp : ∀ (a b : List ℕ), IsDescPos a → IsDescPos b → a.length = m → b.length = m →
        2 ≤ a.getD (m - 1) 0 → a.getD (m - 1) 0 < m →
        2 ≤ b.getD (m - 1) 0 → b.getD (m - 1) 0 < m →
        b.getD (m - 1) 0 + b.getD (m - b.getD (m - 1) 0) 0 ≤ m →
        m + 1 ≤ a.getD (m - 1) 0 + a.getD (m - a.getD (m - 1) 0 - 1) 0 →
        decPrefix (delAt a (m - 1)) (m - a.getD (m - 1) 0) =
          decPrefix (delAt b (m - 1)) (m - b.getD (m - 1) 0) →
        a.getD (m - 1) 0 < b.getD (m - 1) 0 → False := by
      intro a b ha hb hlena hlenb hpa2 hpalt hpb2 hpblt hlo_b hhi_a hdeq hplt
      have hda : (decPrefix (delAt a (m - 1)) (m - a.getD (m - 1) 0)).getD (m - b.getD (m - 1) 0) 0 =
          a.getD (m - b.getD (m - 1) 0) 0 - 1 := by
        rw [getD_decPrefix (by rw [length_delAt (by omega), hlena]; omega), if_pos (by omega),
            getD_delAt_lt (by omega) (by omega)]
      have hdb : (decPrefix (delAt b (m - 1)) (m - b.getD (m - 1) 0)).getD (m - b.getD (m - 1) 0) 0 =
          b.getD (m - b.getD (m - 1) 0) 0 := by
        rw [getD_decPrefix (by rw [length_delAt (by omega), hlenb]; omega), if_neg (by omega),
            getD_delAt_lt (by omega) (by omega)]
      have ha_ge : a.getD (m - a.getD (m - 1) 0 - 1) 0 ≤ a.getD (m - b.getD (m - 1) 0) 0 := by
        have h1 := getD_eq_getElem' (l := a) (i := m - a.getD (m - 1) 0 - 1) (by omega)
        have h2 := getD_eq_getElem' (l := a) (i := m - b.getD (m - 1) 0) (by omega)
        rw [h1, h2]; exact getElem_ge_of_le ha.1 (by omega) (by omega) (by omega)
      have hv := congrArg (fun u : List ℕ => u.getD (m - b.getD (m - 1) 0) 0) hdeq
      rw [hda, hdb] at hv; omega
    have hp_eq : l1.getD (m - 1) 0 = l2.getD (m - 1) 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hp_lt_imp l1 l2 hd1 hd2 hlen1 hlen2 (by rw [h1g]; exact hp1_2) (by rw [h1g]; exact hp1_lt)
          (by rw [h2g]; exact hp2_2) (by rw [h2g]; exact hp2_lt)
          (by rw [h2g, getD_eq_getElem' (by omega)]; exact h2_lo)
          (by rw [h1g, getD_eq_getElem' (by omega)]; exact h1_hi) hmeq h
      · exact hp_lt_imp l2 l1 hd2 hd1 hlen2 hlen1 (by rw [h2g]; exact hp2_2) (by rw [h2g]; exact hp2_lt)
          (by rw [h1g]; exact hp1_2) (by rw [h1g]; exact hp1_lt)
          (by rw [h1g, getD_eq_getElem' (by omega)]; exact h1_lo)
          (by rw [h2g, getD_eq_getElem' (by omega)]; exact h2_hi) hmeq.symm h
    rw [hp_eq] at hmeq
    have hdeq : delAt l1 (m - 1) = delAt l2 (m - 1) := by
      have h1 := congrArg (fun u => incPrefix u (m - l2.getD (m - 1) 0)) hmeq
      have hpos1 : ∀ (j : ℕ) (hj : j < (delAt l1 (m - 1)).length), j < m - l2.getD (m - 1) 0 →
          1 ≤ (delAt l1 (m - 1))[j]'hj := fun j hj _ => by
        rw [getElem_delAt_lt (by rw [length_delAt (by omega), hlen1] at hj; omega)]
        exact hd1.2 _ (List.getElem_mem _)
      have hpos2 : ∀ (j : ℕ) (hj : j < (delAt l2 (m - 1)).length), j < m - l2.getD (m - 1) 0 →
          1 ≤ (delAt l2 (m - 1))[j]'hj := fun j hj _ => by
        rw [getElem_delAt_lt (by rw [length_delAt (by omega), hlen2] at hj; omega)]
        exact hd2.2 _ (List.getElem_mem _)
      rwa [incPrefix_decPrefix hpos1, incPrefix_decPrefix hpos2] at h1
    have hr1 : insAt (delAt l1 (m - 1)) (m - 1) (l2.getD (m - 1) 0) = l1 := by
      have : l1[m - 1]'(by omega) = l2.getD (m - 1) 0 := by rw [← h1g, hp_eq]
      rw [← this]; exact insAt_delAt (by omega)
    have hr2 : insAt (delAt l2 (m - 1)) (m - 1) (l2.getD (m - 1) 0) = l2 := by
      have : l2[m - 1]'(by omega) = l2.getD (m - 1) 0 := h2g.symm
      rw [← this]; exact insAt_delAt (by omega)
    exact hr1.symm.trans (by rw [hdeq]; exact hr2)
  · intro mu hmu
    rcases Finset.mem_filter.mp hmu with ⟨hT, hu2, hult, hhi_mu⟩
    rcases Finset.mem_filter.mp hT with ⟨ha, hlen, hc1, hnp⟩
    rcases mem_allDescPos.mp ha with ⟨hd, hs⟩
    have hm3 : 3 ≤ m := by omega
    have hmu_last : mu.getLastD 0 = mu[m - 2]'(by omega) := by
      rw [getLastD_eq_getElem (by omega) 0]; simp [hlen, show m - 1 - 1 = m - 2 by omega]
    rw [hmu_last] at hu2 hult hhi_mu
    set u := mu[m - 2]'(by omega)
    have hhi_mu' : m ≤ u + mu[m - 1 - u]'(by omega) := by rwa [getD_eq_getElem' (by omega)] at hhi_mu
    let Q : ℕ → Prop := fun b => 2 ≤ b ∧ b ≤ u ∧ m ≤ b + mu.getD (m - 1 - b) 0
    have hQu : Q u := ⟨hu2, le_refl u, by rw [getD_eq_getElem' (by omega)]; omega⟩
    classical
    let k := Nat.find ⟨u, hQu⟩
    have hkQ : Q k := Nat.find_spec ⟨u, hQu⟩
    have hk_min : ∀ b < k, ¬ Q b := fun b hb => Nat.find_min ⟨u, hQu⟩ hb
    have hk2 : 2 ≤ k := hkQ.1
    have hku : k ≤ u := hkQ.2.1
    have hk_hi : m ≤ k + mu[m - 1 - k]'(by omega) := by have := hkQ.2.2; rwa [getD_eq_getElem' (by omega)] at this
    have hk_lo : k + mu[m - k]'(by omega) ≤ m := by
      by_cases hke2 : k = 2
      · have h1 : mu[m - k]'(by omega) = u := by
          have hg1 := getD_eq_getElem' (l := mu) (i := m - k) (by omega)
          have hg2 := getD_eq_getElem' (l := mu) (i := m - 2) (by omega)
          rw [← hg1, show m - k = m - 2 by omega, hg2]
        omega
      · have hnot := hk_min (k - 1) (by omega)
        by_contra hgt; apply hnot; refine ⟨by omega, by omega, ?_⟩
        rw [getD_eq_getElem' (by omega)]
        have h1 : mu[m - 1 - (k - 1)]'(by omega) = mu[m - k]'(by omega) := by
          rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
        rw [h1]; omega
    let l := incPrefix mu (m - k) ++ [k]
    have hl_len : l.length = m := by rw [List.length_append, incPrefix, List.length_mapIdx, List.length_singleton, hlen]; omega
    have hl_sum : l.sum = n := by rw [List.sum_append, sum_incPrefix (by omega), List.sum_singleton, hs]; omega
    have hget : ∀ j : ℕ, (hj : j < m) →
        l[j]'(by omega) = if j = m - 1 then k
          else if j < m - k then mu.getD j 0 + 1
          else mu.getD j 0 := fun j hj => by
      by_cases h1 : j = m - 1
      · simp only [h1, ↓reduceIte]; rw [List.getElem_append_right (by rw [incPrefix, List.length_mapIdx, hlen])]
        simp [incPrefix, hlen]
      · simp only [h1, ↓reduceIte]
        rw [List.getElem_append_left (by rw [incPrefix, List.length_mapIdx, hlen]; omega)]
        simp only [incPrefix, List.getElem_mapIdx]
        by_cases h2 : j < m - k
        · rw [if_pos h2, if_pos h2, getD_eq_getElem' (by omega : j < mu.length)]
        · rw [if_neg h2, if_neg h2, getD_eq_getElem' (by omega : j < mu.length)]
    have hl_pair : l.Pairwise (· ≥ ·) := by
      refine pairwise_ge_of_adj fun j hj => ?_
      rw [hget (j + 1) (by omega), hget j (by omega)]
      by_cases h1 : j + 1 = m - 1
      · simp only [h1, ↓reduceIte, show ¬(j = m - 1) by omega,
          getD_eq_getElem' (by omega : j < mu.length)]
        have hju : mu[j]'(by omega) = u := by
          have hg1 := getD_eq_getElem' (l := mu) (i := j) (by omega)
          have hg2 := getD_eq_getElem' (l := mu) (i := m - 2) (by omega)
          rw [← hg1, show j = m - 2 by omega, hg2]
        split_ifs <;> omega
      · simp only [h1, ↓reduceIte, show ¬(j = m - 1) by omega,
          getD_eq_getElem' (by omega : j + 1 < mu.length),
          getD_eq_getElem' (by omega : j < mu.length)]
        have hle := getElem_ge_of_le hd.1 (by omega : j < mu.length) (by omega : j + 1 < mu.length) (by omega)
        by_cases h2 : j + 1 < m - k
        · simp only [h2, show j < m - k by omega, ↓reduceIte]; omega
        · by_cases h3 : j < m - k
          · simp only [h2, h3, ↓reduceIte]; omega
          · simp only [h2, h3, ↓reduceIte]; omega
    have hl_pos : ∀ x ∈ l, 0 < x := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      rw [hget j (by omega)]
      split_ifs
      · omega
      · exact Nat.succ_pos _
      · rw [getD_eq_getElem' (by omega)]; exact hd.2 _ (List.getElem_mem (by omega))
    have hl_last : l[m - 1]'(by omega) = k := by rw [hget (m - 1) (by omega), if_pos rfl]
    have hl_c1 : l.count 1 = 0 := by
      have h1n : 1 ∉ l := fun h1 => by
        rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, hj1⟩
        have := getElem_ge_of_le hl_pair hj (by omega : m - 1 < l.length) (by omega); omega
      simp [List.count_eq_zero.mpr h1n]
    have hl_mid : l[m - k]'(by omega) = mu[m - k]'(by omega) := by
      rw [hget (m - k) (by omega), if_neg (by omega), if_neg (by omega), getD_eq_getElem' (by omega)]
    have hl_prev : l[m - k - 1]'(by omega) = mu[m - k - 1]'(by omega) + 1 := by
      rw [hget (m - k - 1) (by omega), if_neg (by omega), if_pos (by omega), getD_eq_getElem' (by omega)]
    have hl_lastD : l.getLastD 0 = k := by
      rw [getLastD_eq_getElem (by omega) 0]
      have : l[l.length - 1]'(by omega) = l[m - 1]'(by omega) := by congr 1; omega
      rw [this, hl_last]
    have hl_getD : l.getD (m - k) 0 = mu[m - k]'(by omega) := by rw [getD_eq_getElem' (by omega), hl_mid]
    have hdel : delAt l (m - 1) = incPrefix mu (m - k) := by
      have hdlen : (delAt l (m - 1)).length = m - 1 := by rw [length_delAt (by omega), hl_len]
      have hilen : (incPrefix mu (m - k)).length = m - 1 := by rw [incPrefix, List.length_mapIdx, hlen]
      refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
      rw [getElem_delAt_lt (by omega), List.getElem_append_left (by omega)]
    refine ⟨l, Finset.mem_filter.mpr ⟨(hD_iff l).mpr ⟨⟨hl_pair, hl_pos⟩, hl_sum, hl_len, by rw [hl_c1]; omega, by omega,
        Or.inr ⟨by rw [getD_eq_getElem' (by omega), hl_last]; omega,
                by rw [getD_eq_getElem' (by omega), hl_last]; omega,
                by rw [getD_eq_getElem' (by omega), hl_last, getD_eq_getElem' (by omega), hl_mid]; omega,
                by rw [getD_eq_getElem' (by omega), hl_last, getD_eq_getElem' (by omega), hl_prev]
                   have hidx : mu[m - k - 1]'(by omega) = mu[m - 1 - k]'(by omega) := by
                     rw [← getD_eq_getElem' (by omega), ← getD_eq_getElem' (by omega)]; congr 1; omega
                   rw [hidx]; omega⟩⟩,
      by rw [hl_lastD]; exact ⟨hk2, by omega, by rw [hl_getD]; exact hk_lo⟩⟩, ?_⟩
    change decPrefix (delAt l (m - 1)) (m - l.getLastD 0) = mu
    rw [hl_lastD, hdel, decPrefix_incPrefix]

lemma cNew3_two_eq (m n : ℕ) :
    cNew 3 2 m n = cNew 3 1 m n + if 1 ≤ m ∧ m ≤ n then cNew 3 2 (m - 1) (n - m) else 0 := by
  rw [cNew_eq_card_setC, cNew_eq_card_setC, cNew_eq_card_setC]
  have hsub : setC 3 1 m n ⊆ setC 3 2 m n := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨ha, hlen, hc1, hnp⟩
    have hd := (mem_allDescPos.mp ha).1
    refine Finset.mem_filter.mpr ⟨ha, hlen, by omega, ?_⟩
    cases m with
    | zero => rw [List.eq_nil_of_length_eq_zero hlen]; simp [newPart, newPartAux, getPart]
    | succ m' =>
      have hch := (newPart3_eq_zero_iff hd (by omega) (Or.inl rfl)).mp hnp
      rw [newPart3_eq_zero_iff hd (by omega) (Or.inr (Or.inl rfl))]
      simp only [↓reduceIte, show ¬(2 = 1) by omega, Nat.add_zero, show 3 - 1 = 2 by rfl,
        show 3 - 2 = 1 by rfl, hlen] at hch ⊢
      rcases hch with h | ⟨hlt, hsum⟩
      · exact Or.inl (by omega)
      · by_cases hlt' : l[m' + 1 - 1]'(by omega) < m' + 1
        · refine Or.inr ⟨hlt', ?_⟩
          have := hd.2 l[m' + 1 - 1] (List.getElem_mem (by omega))
          have hge := getElem_ge_of_le hd.1 (by omega : m' + 1 - l[m' + 1 - 1]'(by omega) - 1 < l.length)
            (by omega : m' + 1 + 1 - l[m' + 1 - 1]'(by omega) - 1 < l.length) (by omega)
          omega
        · exact Or.inl (by omega)
  have hsp : (setC 3 2 m n).card = (setC 3 1 m n).card + (diffD2 m n).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub; rw [diffD2]; omega
  rw [hsp]; congr 1
  -- Characterize `D := diffD2 m n` (exact 3-way partition).
  by_cases hcond : 1 ≤ m ∧ m ≤ n
  · rw [if_pos hcond]
    let D := diffD2 m n
    let T := setC 3 2 (m - 1) (n - m)
    -- Split `D = D1 ∪ D2 ∪ D3` and `T = T1 ∪ T2 ∪ T3` (all pairwise disjoint).
    let D1 := D1set m n
    let D2 := D2set m n
    let D3 := D3set m n
    let T1 := T1set m n
    let T2 := T2set m n
    let T3 := T3set m n
    have hD_part : D.card = D1.card + D2.card + D3.card := by
      have hd12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun l h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
      have hd13 : Disjoint D1 D3 := Finset.disjoint_left.mpr fun l h1 h3 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2.1; omega
      have hd23 : Disjoint D2 D3 := Finset.disjoint_left.mpr fun l h2 h3 => by
        have := (Finset.mem_filter.mp h2).2.2.2; have := (Finset.mem_filter.mp h3).2.2.2; omega
      have hunion : D = D1 ∪ D2 ∪ D3 := by
        ext l; simp only [Finset.mem_union, D1, D2, D3, D1set, D2set, D3set, Finset.mem_filter]
        constructor
        · intro hl
          rcases (diffD2_iff m n l).mp hl with ⟨_, _, hlen, _, hm, hcase⟩
          have hlast : l.getLastD 0 = l[m - 1]'(by omega) := by
            rw [getLastD_eq_getElem (by omega) 0]; simp [hlen]
          rw [getD_eq_getElem' (by omega)] at hcase
          rcases hcase with ⟨hp1, _⟩ | ⟨hp2, hlt, hle, _⟩
          · exact Or.inl (Or.inl ⟨hl, by rw [hlast, hp1]⟩)
          · rw [getD_eq_getElem' (by omega)] at hle
            have hg : l.getD (m - l[m - 1]'(by omega)) 0 = l[m - l[m - 1]'(by omega)]'(by omega) := getD_eq_getElem' (by omega)
            by_cases heq : l[m - 1]'(by omega) + l[m - l[m - 1]'(by omega)]'(by omega) = m + 1
            · exact Or.inl (Or.inr ⟨hl, by rw [hlast]; exact ⟨hp2, hlt, by rw [hg]; exact heq⟩⟩)
            · exact Or.inr ⟨hl, by rw [hlast]; exact ⟨hp2, hlt, by rw [hg]; omega⟩⟩
        · rintro ((⟨hl, _⟩ | ⟨hl, _⟩) | ⟨hl, _⟩) <;> exact hl
      rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12]
    have hT_part : T.card = T1.card + T2.card + T3.card := by
      have ht12 : Disjoint T1 T2 := Finset.disjoint_left.mpr fun mu h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.2.1; omega
      have ht13 : Disjoint T1 T3 := Finset.disjoint_left.mpr fun mu h1 h3 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2.2.1; omega
      have ht23 : Disjoint T2 T3 := Finset.disjoint_left.mpr fun mu h2 h3 => by
        have := (Finset.mem_filter.mp h2).2.2.2; have := (Finset.mem_filter.mp h3).2.2.2; omega
      have hunion : T = T1 ∪ T2 ∪ T3 := by
        ext mu; simp only [Finset.mem_union, T1, T2, T3, T1set, T2set, T3set, Finset.mem_filter]
        constructor
        · intro hmu
          by_cases hm1 : m = 1
          · exact Or.inl (Or.inl ⟨hmu, by omega⟩)
          · rcases Finset.mem_filter.mp hmu with ⟨ha, hlen, hc1, hnp⟩
            have hd := (mem_allDescPos.mp ha).1
            have hlast : mu.getLastD 0 = mu[m - 2]'(by omega) := by
              rw [getLastD_eq_getElem (by omega) 0]; simp [hlen, show m - 1 - 1 = m - 2 by omega]
            set u := mu[m - 2]'(by omega)
            have hu_pos : 1 ≤ u := hd.2 _ (List.getElem_mem _)
            by_cases hbig : m - 1 ≤ u
            · exact Or.inl (Or.inl ⟨hmu, by rw [hlast]; exact hbig⟩)
            · have hg : mu.getD (m - 1 - u) 0 = mu[m - 1 - u]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              by_cases hle : u + mu[m - 1 - u]'(by omega) ≤ m - 1
              · exact Or.inl (Or.inr ⟨hmu, by rw [hlast]; exact ⟨hu_pos, by omega, by rw [hg]; exact hle⟩⟩)
              · have hu2 : 2 ≤ u := by
                  by_contra h1; have hu1 : u = 1 := by omega
                  have hmu2 : mu.getD (m - 1 - u) 0 = 1 := by
                    rw [show m - 1 - u = m - 2 by omega, getD_eq_getElem' (by omega)]
                    rw [getLastD_eq_getElem (by omega) 0] at hlast
                    have : mu[mu.length - 1]'(by omega) = mu[m - 2]'(by omega) := by congr 1
                    omega
                  rw [← hg, hmu2, hu1] at hle; omega
                exact Or.inr ⟨hmu, by rw [hlast]; exact ⟨hu2, by omega, by rw [hg]; omega⟩⟩
        · rintro ((⟨hmu, _⟩ | ⟨hmu, _⟩) | ⟨hmu, _⟩) <;> exact hmu
      rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ht13, ht23⟩),
          Finset.card_union_of_disjoint ht12]
    show D.card = T.card
    rw [hD_part, hT_part]
    -- Bijection 1: `D1.card = T1.card`
    exact show (D1set m n).card + (D2set m n).card + (D3set m n).card =
        (T1set m n).card + (T2set m n).card + (T3set m n).card by
      rw [cNew3_two_B1 m n hcond, cNew3_two_B2 m n hcond, cNew3_two_B3 m n hcond]
  · rw [if_neg hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rcases (diffD2_iff m n l).mp hl with ⟨hd, hs, hlen, _, hm, _⟩
    have := length_le_sum_of_pos hd.2
    omega

/-- Part 3 (`r = 3`): `cNew 3 i m n = bGen 3 i m n` for all `i ∈ {1, 2, 3}`, `m, n ≥ 0`. -/
theorem cNew_three_eq_bGen (i m n : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    cNew 3 i m n = bGen 3 i m n := by
  induction n using Nat.strongRecOn generalizing i m with
  | _ n ih =>
    by_cases hm0 : m = 0
    · subst hm0
      cases n with
      | zero => rw [cNew_zero_zero _ _ (by omega), bGen_zero_zero]
      | succ n' => rw [cNew_zero_pos _ _ _ (by omega), bGen_zero_pos _ _ _ (by omega)]
    by_cases hgt : n < m
    · rw [cNew_gt _ _ _ _ hgt, bGen_gt _ _ _ _ hgt]
    have hmn : m ≤ n := by omega
    have h1 : cNew 3 1 m n = bGen 3 1 m n := by
      rw [cNew3_one_eq m n hmn, bGen_one_eq 3 m n (by omega) hmn]
      exact ih (n - m) (by omega) 3 m (Or.inr (Or.inr rfl))
    have h3 : cNew 3 3 m n = cNew 3 2 m n + if 2 ≤ m ∧ m ≤ n then bGen 3 1 (m - 2) (n - m) else 0 := by
      rw [cNew3_three_eq]; congr 1
      split_ifs with h
      · exact ih (n - m) (by omega) 1 (m - 2) (Or.inl rfl)
      · rfl
    have h2 : cNew 3 2 m n = cNew 3 1 m n + if 1 ≤ m ∧ m ≤ n then cNew 3 2 (m - 1) (n - m) else 0 :=
      cNew3_two_eq m n
    have hb2 : bGen 3 2 m n = bGen 3 1 m n + if 1 ≤ m ∧ m ≤ n then bGen 3 2 (m - 1) (n - m) else 0 :=
      bGen_step_eq 3 2 m n (by omega) (by omega) (by omega)
    have hb3 : bGen 3 3 m n = bGen 3 2 m n + if 2 ≤ m ∧ m ≤ n then bGen 3 1 (m - 2) (n - m) else 0 :=
      bGen_step_eq 3 3 m n (by omega) (by omega) (by omega)
    have h2_eq : cNew 3 2 m n = bGen 3 2 m n := by
      rw [h2, hb2, h1]; congr 1
      split_ifs with h
      · exact ih (n - m) (by omega) 2 (m - 1) (Or.inr (Or.inl rfl))
      · rfl
    rcases hi with rfl | rfl | rfl
    · exact h1
    · exact h2_eq
    · rw [h3, hb3, h2_eq]

/-! ## Section 4: Gordon's identities `B r i n = A r i n` for all `r ≥ 2, 1 ≤ i ≤ r, n ≥ 0` -/

/-- `q`-Pochhammer symbol `(q)_n = ∏_{j=1}^n (1 - X^j)` in `ℤ[X]`. -/
noncomputable def qPoch (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - X ^ (j + 1))

lemma qPoch_zero : qPoch 0 = 1 := by simp [qPoch]
lemma qPoch_succ (n : ℕ) : qPoch (n + 1) = qPoch n * (1 - X ^ (n + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

/-- `q`-binomial coefficient `[M choose j]_q` in `ℤ[X]`. -/
noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | M + 1, j + 1 => qBinom M (j + 1) + X ^ (M - j) * qBinom M j

lemma qBinom_eq_zero_of_lt : ∀ {M j : ℕ}, M < j → qBinom M j = 0
  | 0, _ + 1, _ => rfl
  | M + 1, j + 1, h => by
    simp [qBinom, qBinom_eq_zero_of_lt (by omega : M < j + 1),
      qBinom_eq_zero_of_lt (by omega : M < j)]

lemma qBinom_self (M : ℕ) : qBinom M M = 1 := by
  induction M with
  | zero => rfl
  | succ M ih => simp [qBinom, qBinom_eq_zero_of_lt (by omega : M < M + 1), ih]

lemma qBinom_zero_right (M : ℕ) : qBinom M 0 = 1 := by cases M <;> rfl

lemma qBinom_mul_qPoch : ∀ (M j : ℕ), j ≤ M →
    qBinom M j * qPoch j * qPoch (M - j) = qPoch M
  | 0, 0, _ => by simp [qBinom, qPoch]
  | M + 1, 0, _ => by simp [qBinom_zero_right, qPoch_zero]
  | M + 1, j + 1, h => by
    by_cases heq : j = M
    · subst heq
      simp only [Nat.sub_self, qPoch_zero, mul_one, qBinom_self, one_mul]
    · have hjM : j + 1 ≤ M := by omega
      have h1 := qBinom_mul_qPoch M (j + 1) hjM
      have h2 := qBinom_mul_qPoch M j (by omega)
      have hsub : M - j = (M - (j + 1)) + 1 := by omega
      have hsub2 : M + 1 - (j + 1) = M - j := by omega
      rw [hsub2, qBinom, qPoch_succ M]
      calc (qBinom M (j + 1) + X ^ (M - j) * qBinom M j) * qPoch (j + 1) * qPoch (M - j)
          = (qBinom M (j + 1) * qPoch (j + 1) * qPoch (M - (j + 1))) * (1 - X ^ (M - j)) +
            X ^ (M - j) * (qBinom M j * qPoch j * qPoch (M - j)) * (1 - X ^ (j + 1)) := by
              rw [hsub, qPoch_succ (M - (j + 1)), qPoch_succ j]
              have : M - (j + 1) + 1 = M - j := by omega
              rw [this]; ring
        _ = qPoch M * (1 - X ^ (M - j)) + X ^ (M - j) * qPoch M * (1 - X ^ (j + 1)) := by
              rw [h1, h2]
        _ = qPoch M * (1 - X ^ (M + 1)) := by
              have hxp : (X : Polynomial ℤ) ^ (M - j) * X ^ (j + 1) = X ^ (M + 1) := by
                rw [← pow_add]; congr 1; omega
              calc qPoch M * (1 - X ^ (M - j)) + X ^ (M - j) * qPoch M * (1 - X ^ (j + 1))
                  = qPoch M * (1 - (X ^ (M - j) * X ^ (j + 1))) := by ring
                _ = qPoch M * (1 - X ^ (M + 1)) := by rw [hxp]

/-- Alternative Pascal identity: `[M+1 choose j+1]_q = [M choose j]_q + X^(j+1) * [M choose j+1]_q`. -/
lemma qBinom_pascal2 (M j : ℕ) :
    qBinom (M + 1) (j + 1) = qBinom M j + X ^ (j + 1) * qBinom M (j + 1) := by
  induction M generalizing j with
  | zero => cases j <;> simp [qBinom]
  | succ M ih =>
    cases j with
    | zero =>
      have hL : qBinom (M + 2) 1 = qBinom (M + 1) 1 + X ^ (M + 1) := by
        show qBinom (M + 1) 1 + X ^ (M + 1 - 0) * qBinom (M + 1) 0 = qBinom (M + 1) 1 + X ^ (M + 1)
        rw [Nat.sub_zero, qBinom_zero_right, mul_one]
      have hS : qBinom (M + 1) 1 = qBinom M 1 + X ^ M := by
        show qBinom M 1 + X ^ (M - 0) * qBinom M 0 = qBinom M 1 + X ^ M
        rw [Nat.sub_zero, qBinom_zero_right, mul_one]
      have hIH := ih 0
      rw [qBinom_zero_right, pow_one] at hIH
      rw [qBinom_zero_right, pow_one]
      calc qBinom (M + 2) 1 = qBinom (M + 1) 1 + X ^ (M + 1) := hL
        _ = (1 + X * qBinom M 1) + X ^ (M + 1) := by rw [hIH]
        _ = 1 + X * (qBinom M 1 + X ^ M) := by rw [mul_add, ← pow_succ']; ring
        _ = 1 + X * qBinom (M + 1) 1 := by rw [← hS]
    | succ j' =>
      by_cases hgt : M < j'
      · rw [qBinom_eq_zero_of_lt (by omega : M + 2 < j' + 2),
            qBinom_eq_zero_of_lt (by omega : M + 1 < j' + 1),
            qBinom_eq_zero_of_lt (by omega : M + 1 < j' + 2)]; ring
      · have hstep : qBinom (M + 2) (j' + 2) = qBinom (M + 1) (j' + 2) + X ^ (M - j') * qBinom (M + 1) (j' + 1) := by
          show qBinom (M + 1) (j' + 2) + X ^ (M + 1 - (j' + 1)) * qBinom (M + 1) (j' + 1) = _
          rw [show M + 1 - (j' + 1) = M - j' by omega]
        rw [hstep, ih (j' + 1), ih j']
        by_cases hle : j' + 1 ≤ M
        · have hmid : qBinom M (j' + 1) + X ^ (M - j') * qBinom M j' =
              qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1) := by
            calc qBinom M (j' + 1) + X ^ (M - j') * qBinom M j' = qBinom (M + 1) (j' + 1) := rfl
              _ = qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1) := ih j'
          have hR_eq : qBinom M (j' + 1) + X ^ (j' + 1 + 1) * qBinom M (j' + 1 + 1) =
              qBinom (M + 1) (j' + 2) := (ih (j' + 1)).symm
          have hxp1 : (X : Polynomial ℤ) ^ (M - j') * X ^ (j' + 1) = X ^ (M + 1) := by
            rw [← pow_add]; congr 1; omega
          have hxp2 : (X : Polynomial ℤ) ^ (j' + 2) * X ^ (M - (j' + 1)) = X ^ (M + 1) := by
            rw [← pow_add]; congr 1; omega
          calc qBinom M (j' + 1) + X ^ (j' + 2) * qBinom M (j' + 2) +
                X ^ (M - j') * (qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1))
              = (qBinom M (j' + 1) + X ^ (M - j') * qBinom M j') +
                X ^ (j' + 2) * qBinom M (j' + 2) +
                (X ^ (M - j') * X ^ (j' + 1)) * qBinom M (j' + 1) := by ring
            _ = (qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1)) +
                X ^ (j' + 2) * qBinom M (j' + 2) +
                (X ^ (j' + 2) * X ^ (M - (j' + 1))) * qBinom M (j' + 1) := by rw [hmid, hxp1, hxp2]
            _ = qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1) +
                X ^ (j' + 2) * (qBinom M (j' + 2) + X ^ (M - (j' + 1)) * qBinom M (j' + 1)) := by ring
            _ = qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1) +
                X ^ (j' + 2) * qBinom (M + 1) (j' + 2) := rfl
            _ = qBinom M j' + X ^ (j' + 1) * qBinom M (j' + 1) +
                X ^ (j' + 2) * (qBinom M (j' + 1) + X ^ (j' + 2) * qBinom M (j' + 2)) := by rw [hR_eq]
        · have heq : j' = M := by omega
          subst heq
          simp [qBinom_self, qBinom_eq_zero_of_lt (by omega : j' < j' + 1),
            qBinom_eq_zero_of_lt (by omega : j' < j' + 2),
            qBinom_eq_zero_of_lt (by omega : j' + 1 < j' + 2)]

/-- Nonnegative exponent `E(a, b, m) = ((a + b) * m^2 + (b - a) * m) / 2` for `m ∈ ℤ`. -/
def symExp (a b : ℕ) (m : ℤ) : ℕ :=
  (((a + b : ℤ) * m * m + ((b : ℤ) - a) * m) / 2).toNat

lemma symExp_nonneg_even (a b : ℕ) (m : ℤ) :
    0 ≤ ((a + b : ℤ) * m * m + ((b : ℤ) - a) * m) ∧
    (2 : ℤ) ∣ ((a + b : ℤ) * m * m + ((b : ℤ) - a) * m) := by
  constructor
  · have : (a + b : ℤ) * m * m + ((b : ℤ) - a) * m =
        (a : ℤ) * m * (m - 1) + (b : ℤ) * m * (m + 1) := by ring
    rw [this]
    have h1 : 0 ≤ m * (m - 1) := by
      rcases lt_or_ge m 0 with h | h
      · nlinarith
      · rcases eq_or_lt_of_le h with rfl | h2 <;> nlinarith
    have h2 : 0 ≤ m * (m + 1) := by
      rcases lt_or_ge m 0 with h | h
      · rcases le_or_gt m (-1) with h2 | h2 <;> nlinarith
      · nlinarith
    nlinarith
  · have : (a + b : ℤ) * m * m + ((b : ℤ) - a) * m =
        (a : ℤ) * (m * (m - 1)) + (b : ℤ) * (m * (m + 1)) := by ring
    rw [this]
    have h1 : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
    have h2 : (2 : ℤ) ∣ m * (m + 1) := by
      rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

lemma symExp_coe (a b : ℕ) (m : ℤ) :
    2 * (symExp a b m : ℤ) = (a + b : ℤ) * m * m + ((b : ℤ) - a) * m := by
  have ⟨hnn, hdvd⟩ := symExp_nonneg_even a b m
  unfold symExp
  have hq : 0 ≤ ((a + b : ℤ) * m * m + ((b : ℤ) - a) * m) / 2 := Int.ediv_nonneg hnn (by omega)
  rw [Int.toNat_of_nonneg hq, Int.mul_ediv_cancel' hdvd]

lemma symExp_step_b (a b M2 : ℕ) (m : ℤ) (h : m ≤ M2 + 1) :
    symExp a b (m - 1) + (b + M2 * (a + b)) = symExp a b m + (M2 + 1 - m).toNat * (a + b) := by
  zify
  have h1 := symExp_coe a b (m - 1)
  have h2 := symExp_coe a b m
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ (M2 : ℤ) + 1 - m)]
  linarith

lemma symExp_step_a (a b M1 : ℕ) (m : ℤ) (h : 0 ≤ m + M1 + 1) :
    symExp a b (m + 1) + (a + M1 * (a + b)) = symExp a b m + (m + M1 + 1).toNat * (a + b) := by
  zify
  have h1 := symExp_coe a b (m + 1)
  have h2 := symExp_coe a b m
  rw [Int.toNat_of_nonneg h]
  linarith

/-- Symmetric finite `q`-binomial theorem in `ℤ[X]` (zero Laurent polynomials!). -/
lemma sym_qBinom_thm (a b : ℕ) (M1 M2 : ℕ) :
    (∏ s ∈ Finset.range M1, (1 - X ^ (a + s * (a + b)))) *
    (∏ s ∈ Finset.range M2, (1 - X ^ (b + s * (a + b)))) =
    ∑ j ∈ Finset.range (M1 + M2 + 1),
      ((-1 : Polynomial ℤ) ^ ((j : ℤ) - M1).natAbs) *
      X ^ symExp a b ((j : ℤ) - M1) *
      (qBinom (M1 + M2) j).comp (X ^ (a + b)) := by
  -- Helper: `(-1)^m.natAbs = (-1)^k.natAbs` when `m ≡ k (mod 2)`
  have hneg_step : ∀ z : ℤ, (-1 : Polynomial ℤ) ^ (z - 1).natAbs = -((-1 : Polynomial ℤ) ^ z.natAbs) := by
    intro z
    have hpar : ∀ k : ℤ, (-1 : ℤ) ^ k.natAbs = if 2 ∣ k then 1 else -1 := fun k => by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hd : (2 : ℤ) ∣ t + t := ⟨t, by ring⟩
        have he : Even (t + t).natAbs := ⟨t.natAbs, by omega⟩
        rw [if_pos hd, he.neg_one_pow]
      · have hnd : ¬((2 : ℤ) ∣ 2 * t + 1) := by omega
        have ho : Odd (2 * t + 1).natAbs := Nat.odd_iff.mpr (by omega)
        rw [if_neg hnd, ho.neg_one_pow]
    have hz : ((-1 : ℤ) ^ (z - 1).natAbs) = -((-1 : ℤ) ^ z.natAbs) := by
      rw [hpar, hpar]
      by_cases h : (2 : ℤ) ∣ z
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]; ring
    exact_mod_cast hz
  have hneg_add : ∀ z : ℤ, (-1 : Polynomial ℤ) ^ (z + 1).natAbs = -((-1 : Polynomial ℤ) ^ z.natAbs) := by
    intro z; have := hneg_step (z + 1); simp at this; rw [this, neg_neg]
  induction M2 generalizing M1 with
  | zero =>
    induction M1 with
    | zero => simp [symExp, qBinom]
    | succ M1 ih =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.add_zero] at ih ⊢
      rw [Finset.prod_range_succ, mul_comm _ ((1 : Polynomial ℤ) - X ^ (a + M1 * (a + b))), ih]
      -- Expand `(1 - X^(a + M1*q)) * sum`
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (M1 + 2),
          ((-1 : Polynomial ℤ) ^ ((j : ℤ) - (M1 + 1)).natAbs) *
            X ^ symExp a b ((j : ℤ) - (M1 + 1)) * (qBinom (M1 + 1) j).comp (X ^ (a + b)) =
          (if 1 ≤ j then ((-1 : Polynomial ℤ) ^ (((j - 1 : ℕ) : ℤ) - M1).natAbs) *
              X ^ symExp a b (((j - 1 : ℕ) : ℤ) - M1) * (qBinom M1 (j - 1)).comp (X ^ (a + b)) else 0) -
          (if j ≤ M1 then X ^ (a + M1 * (a + b)) * (((-1 : Polynomial ℤ) ^ ((j : ℤ) - M1).natAbs) *
              X ^ symExp a b ((j : ℤ) - M1) * (qBinom M1 j).comp (X ^ (a + b))) else 0) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        cases j with
        | zero =>
          simp only [Nat.not_le.mpr (by omega : 0 < 1), ↓reduceIte, Nat.zero_le, zero_sub,
            qBinom_zero_right, Polynomial.one_comp, mul_one, Nat.cast_zero]
          have hs := symExp_step_a a b M1 (-(M1 : ℤ) - 1) (by omega)
          have h0 : (-(M1 : ℤ) - 1) + 1 = -(M1 : ℤ) := by ring
          have h1 : ((-(M1 : ℤ) - 1) + M1 + 1).toNat = 0 := by omega
          rw [h0, h1, zero_mul, add_zero] at hs
          rw [show -((M1 : ℤ) + 1) = -(M1 : ℤ) - 1 by ring,
              hneg_step (-(M1 : ℤ)), ← hs, pow_add]; ring
        | succ j' =>
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
          have hm : ((j' + 1 : ℕ) : ℤ) - ((M1 : ℤ) + 1) = (j' : ℤ) - M1 := by push_cast; ring
          rw [hm, qBinom_pascal2 M1 j', Polynomial.add_comp, Polynomial.mul_comp,
              Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
          by_cases hle : j' + 1 ≤ M1
          · rw [if_pos hle]
            have hneg := hneg_add ((j' : ℤ) - M1)
            have hstep := symExp_step_a a b M1 ((j' : ℤ) - M1) (by omega)
            have hnat : ((j' : ℤ) - M1 + M1 + 1).toNat = j' + 1 := by omega
            rw [hnat] at hstep
            have heq_m : ((j' + 1 : ℕ) : ℤ) - M1 = (j' : ℤ) - M1 + 1 := by push_cast; ring
            rw [heq_m, hneg]
            have hpx : (X : Polynomial ℤ) ^ (a + M1 * (a + b)) * X ^ symExp a b ((j' : ℤ) - M1 + 1) =
                X ^ symExp a b ((j' : ℤ) - M1) * X ^ ((a + b) * (j' + 1)) := by
              rw [← pow_add, ← pow_add]; congr 1; linarith
            calc (-1 : Polynomial ℤ) ^ ((j' : ℤ) - M1).natAbs * X ^ symExp a b ((j' : ℤ) - M1) *
                  ((qBinom M1 j').comp (X ^ (a + b)) +
                    X ^ ((a + b) * (j' + 1)) * (qBinom M1 (j' + 1)).comp (X ^ (a + b)))
                = (-1 : Polynomial ℤ) ^ ((j' : ℤ) - M1).natAbs * X ^ symExp a b ((j' : ℤ) - M1) *
                    (qBinom M1 j').comp (X ^ (a + b)) +
                  (-1 : Polynomial ℤ) ^ ((j' : ℤ) - M1).natAbs *
                    (X ^ symExp a b ((j' : ℤ) - M1) * X ^ ((a + b) * (j' + 1))) *
                    (qBinom M1 (j' + 1)).comp (X ^ (a + b)) := by ring
              _ = _ := by rw [← hpx]; ring
          · rw [if_neg hle, qBinom_eq_zero_of_lt (by omega : M1 < j' + 1), Polynomial.zero_comp]
            ring
      rw [show (∑ j ∈ Finset.range (M1 + 2),
            (-1 : Polynomial ℤ) ^ ((j : ℤ) - ((M1 + 1 : ℕ) : ℤ)).natAbs *
              X ^ symExp a b ((j : ℤ) - ((M1 + 1 : ℕ) : ℤ)) * (qBinom (M1 + 1) j).comp (X ^ (a + b))) =
          ∑ j ∈ Finset.range (M1 + 2),
            ((if 1 ≤ j then (-1 : Polynomial ℤ) ^ (((j - 1 : ℕ) : ℤ) - M1).natAbs *
                X ^ symExp a b (((j - 1 : ℕ) : ℤ) - M1) * (qBinom M1 (j - 1)).comp (X ^ (a + b)) else 0) -
             (if j ≤ M1 then X ^ (a + M1 * (a + b)) * ((-1 : Polynomial ℤ) ^ ((j : ℤ) - M1).natAbs *
                X ^ symExp a b ((j : ℤ) - M1) * (qBinom M1 j).comp (X ^ (a + b))) else 0)) from
          Finset.sum_congr rfl fun j hj => by simpa [Nat.cast_add, Nat.cast_one] using hterm j hj,
          Finset.sum_sub_distrib]
      congr 1
      · conv_rhs => rw [Finset.sum_range_succ']
        rw [if_neg (by omega : ¬(1 ≤ 0)), add_zero]
        exact Finset.sum_congr rfl fun j _ => by rw [if_pos (by omega : 1 ≤ j + 1)]; simp only [Nat.add_sub_cancel]
      · conv_rhs => rw [Finset.sum_range_succ]
        rw [if_neg (by omega : ¬(M1 + 1 ≤ M1)), add_zero]
        exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  | succ M2 ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, mul_sub, mul_one, Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (M1 + (M2 + 1) + 1),
        ((-1 : Polynomial ℤ) ^ ((j : ℤ) - M1).natAbs) *
          X ^ symExp a b ((j : ℤ) - M1) *
          (qBinom (M1 + (M2 + 1)) j).comp (X ^ (a + b)) =
        (if j ≤ M1 + M2 then ((-1 : Polynomial ℤ) ^ ((j : ℤ) - M1).natAbs) *
            X ^ symExp a b ((j : ℤ) - M1) * (qBinom (M1 + M2) j).comp (X ^ (a + b)) else 0) -
        (if 1 ≤ j then ((-1 : Polynomial ℤ) ^ (((j - 1 : ℕ) : ℤ) - M1).natAbs) *
            X ^ symExp a b (((j - 1 : ℕ) : ℤ) - M1) *
            (qBinom (M1 + M2) (j - 1)).comp (X ^ (a + b)) * X ^ (b + M2 * (a + b)) else 0) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      cases j with
      | zero => simp [qBinom_zero_right]
      | succ j' =>
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rw [show M1 + (M2 + 1) = (M1 + M2) + 1 by omega, qBinom,
            Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
        have heq_m : ((j' + 1 : ℕ) : ℤ) - M1 - 1 = (j' : ℤ) - M1 := by push_cast; ring
        have hneg := hneg_step (((j' + 1 : ℕ) : ℤ) - M1)
        rw [heq_m] at hneg
        have hstep := symExp_step_b a b M2 (((j' + 1 : ℕ) : ℤ) - M1) (by omega)
        rw [heq_m] at hstep
        have hnat : ((M2 : ℤ) + 1 - (((j' + 1 : ℕ) : ℤ) - M1)).toNat = M1 + M2 - j' := by omega
        rw [hnat] at hstep
        have hpx : (X : Polynomial ℤ) ^ symExp a b (((j' + 1 : ℕ) : ℤ) - M1) * X ^ ((a + b) * (M1 + M2 - j')) =
            X ^ symExp a b ((j' : ℤ) - M1) * X ^ (b + M2 * (a + b)) := by
          rw [← pow_add, ← pow_add]; congr 1; linarith
        by_cases hle : j' + 1 ≤ M1 + M2
        · rw [if_pos hle, hneg]
          calc (-1 : Polynomial ℤ) ^ (((j' + 1 : ℕ) : ℤ) - M1).natAbs *
                X ^ symExp a b (((j' + 1 : ℕ) : ℤ) - M1) *
                ((qBinom (M1 + M2) (j' + 1)).comp (X ^ (a + b)) +
                  X ^ ((a + b) * (M1 + M2 - j')) * (qBinom (M1 + M2) j').comp (X ^ (a + b)))
              = (-1 : Polynomial ℤ) ^ (((j' + 1 : ℕ) : ℤ) - M1).natAbs *
                  X ^ symExp a b (((j' + 1 : ℕ) : ℤ) - M1) *
                  (qBinom (M1 + M2) (j' + 1)).comp (X ^ (a + b)) +
                (-1 : Polynomial ℤ) ^ (((j' + 1 : ℕ) : ℤ) - M1).natAbs *
                  (X ^ symExp a b (((j' + 1 : ℕ) : ℤ) - M1) * X ^ ((a + b) * (M1 + M2 - j'))) *
                  (qBinom (M1 + M2) j').comp (X ^ (a + b)) := by ring
            _ = _ := by rw [hpx]; ring
        · rw [if_neg hle, qBinom_eq_zero_of_lt (by omega : M1 + M2 < j' + 1), Polynomial.zero_comp, hneg]
          calc (-1 : Polynomial ℤ) ^ (((j' + 1 : ℕ) : ℤ) - M1).natAbs *
                X ^ symExp a b (((j' + 1 : ℕ) : ℤ) - M1) *
                (0 + X ^ ((a + b) * (M1 + M2 - j')) * (qBinom (M1 + M2) j').comp (X ^ (a + b)))
              = (-1 : Polynomial ℤ) ^ (((j' + 1 : ℕ) : ℤ) - M1).natAbs *
                  (X ^ symExp a b (((j' + 1 : ℕ) : ℤ) - M1) * X ^ ((a + b) * (M1 + M2 - j'))) *
                  (qBinom (M1 + M2) j').comp (X ^ (a + b)) := by ring
            _ = _ := by rw [hpx]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · have hrr : M1 + (M2 + 1) + 1 = (M1 + M2 + 1) + 1 := by omega
      rw [hrr]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [if_neg (by omega : ¬(M1 + M2 + 1 ≤ M1 + M2)), add_zero]
      exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    · conv_rhs => rw [Finset.sum_range_succ']
      rw [if_neg (by omega : ¬(1 ≤ 0)), add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [if_pos (by omega : 1 ≤ j + 1)]; simp only [Nat.add_sub_cancel]

/-- Truncated equality in `PowerSeries ℤ`: `f ≡ g (mod X^N)` means `∀ d < N, coeff d f = coeff d g`. -/
lemma coeff_eq_of_eq_mod {f g : PowerSeries ℤ} {N : ℕ}
    (h : ∃ h' : PowerSeries ℤ, f - g = PowerSeries.X ^ N * h') :
    ∀ d < N, PowerSeries.coeff d f = PowerSeries.coeff d g := by
  intro d hd
  rcases h with ⟨h', hh'⟩
  have := congrArg (PowerSeries.coeff d) hh'
  rw [map_sub, PowerSeries.coeff_X_pow_mul'] at this
  simp [show ¬(N ≤ d) by omega] at this
  omega

/-- Power series `∏_{s ∈ S} (1 - X^s)` as a polynomial coerced to `PowerSeries ℤ`. -/
noncomputable def prodOneSub (S : Finset ℕ) : PowerSeries ℤ :=
  ∏ s ∈ S, (1 - PowerSeries.X ^ s)

/-- Inverse of `(1 - X^s)` in `PowerSeries ℤ` for `s ≥ 1`. -/
noncomputable def invOneSub (s : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if s ∣ n ∧ 0 < s then 1 else 0

lemma mul_invOneSub (s : ℕ) (hs : 0 < s) :
    (1 - PowerSeries.X ^ s) * invOneSub s = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', invOneSub,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    have hns : ¬(s ≤ 0) := by omega
    simp [hs, hns]
  · simp only [hn, ↓reduceIte]
    by_cases hle : s ≤ n
    · rw [if_pos hle, PowerSeries.coeff_mk]
      have hdvd : s ∣ n ↔ s ∣ n - s := by
        constructor
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk; exact absurd hk hn
          | succ k => exact ⟨k, by rw [Nat.mul_succ] at hk; omega⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
      by_cases hd : s ∣ n
      · rw [if_pos ⟨hd, hs⟩, if_pos ⟨hdvd.mp hd, hs⟩, sub_self]
      · rw [if_neg (fun h => hd h.1), if_neg (fun h => hd (hdvd.mpr h.1)), sub_self]
    · rw [if_neg hle, sub_zero]
      have hnd : ¬(s ∣ n) := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact hn hk
        | succ k => rw [Nat.mul_succ] at hk; omega
      rw [if_neg (fun h => hnd h.1)]

/-- Finite product `∏_{s ∈ S} (1 - X^s)⁻¹` in `PowerSeries ℤ` (for `0 ∉ S`). -/
noncomputable def prodInvOneSub (S : Finset ℕ) : PowerSeries ℤ :=
  ∏ s ∈ S, invOneSub s

lemma prodOneSub_mul_prodInvOneSub (S : Finset ℕ) (h0 : 0 ∉ S) :
    prodOneSub S * prodInvOneSub S = 1 := by
  unfold prodOneSub prodInvOneSub
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun s hs => mul_invOneSub s (Nat.pos_of_ne_zero fun h => h0 (h ▸ hs))

/-- Congruence `qPoch M ≡ qPoch d (mod X^(d+1))` in `ℤ[X]` for `d ≤ M`. -/
lemma coeff_qPoch_eq {M d k : ℕ} (hMd : d ≤ M) (hk : k ≤ d) :
    (qPoch M).coeff k = (qPoch d).coeff k := by
  induction M with
  | zero =>
    have : d = 0 := by omega
    subst this; rfl
  | succ M ih =>
    by_cases heq : d = M + 1
    · subst heq; rfl
    · rw [qPoch_succ, mul_sub, mul_one, Polynomial.coeff_sub,
          Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]
      exact ih (by omega)

/-- For `K ≥ d` and `|m| ≤ d`, `((qPoch d) * (qBinom (2K) (K + m))).coeff k = (1 : ℤ[X]).coeff k` for all `k ≤ d`. -/
lemma coeff_qPoch_mul_qBinom {K d : ℕ} {m : ℤ} (hKd : 2 * d ≤ K) (hmd : m.natAbs ≤ d)
    (hKm : 0 ≤ (K : ℤ) + m) (hK2 : (K : ℤ) + m ≤ 2 * K) {k : ℕ} (hk : k ≤ d) :
    (qPoch d * qBinom (2 * K) ((K : ℤ) + m).toNat).coeff k = (1 : Polynomial ℤ).coeff k := by
  set j := ((K : ℤ) + m).toNat
  have h1 : qBinom (2 * K) j * qPoch j * qPoch (2 * K - j) = qPoch (2 * K) :=
    qBinom_mul_qPoch (2 * K) j (by omega)
  have hmd_le : -((d : ℤ)) ≤ m := by
    have ha : -|m| ≤ m := neg_abs_le m
    have hb : |m| = (m.natAbs : ℤ) := Int.abs_eq_natAbs m
    omega
  have hmd_z : (m.natAbs : ℤ) ≤ d := Int.ofNat_le.mpr hmd
  have hKm_ge : (d : ℤ) ≤ (K : ℤ) + m := by
    have : -((d : ℤ)) ≤ m := by
      have ha : -|m| ≤ m := neg_abs_le m
      rw [Int.abs_eq_natAbs] at ha
      linarith
    have hKd_z : 2 * (d : ℤ) ≤ K := by exact_mod_cast hKd
    linarith
  have hj_ge : d ≤ j := by
    have : (j : ℤ) = (K : ℤ) + m := Int.toNat_of_nonneg hKm
    omega
  have hmul : ∀ t ≤ d, (qPoch d * (qPoch d * qBinom (2 * K) j)).coeff t = (qPoch d).coeff t := by
    intro t ht
    have hcoeff_eq : ∀ (P Q R : Polynomial ℤ), (∀ u ≤ t, P.coeff u = Q.coeff u) →
        (P * R).coeff t = (Q * R).coeff t := fun P Q R hPQ => by
      simp only [Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => by
        rw [hPQ p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
    have h2 : (qPoch (2 * K)).coeff t = (qPoch d).coeff t := coeff_qPoch_eq (by omega) ht
    rw [← h2, ← h1]
    have h3 : (qPoch j * (qPoch (2 * K - j) * qBinom (2 * K) j)).coeff t =
        (qPoch d * (qPoch (2 * K - j) * qBinom (2 * K) j)).coeff t :=
      hcoeff_eq _ _ _ fun u hu => coeff_qPoch_eq hj_ge (by omega)
    have hK_bound : d ≤ 2 * K - j := by
      have hm_le : m ≤ (d : ℤ) := by
        have ha : m ≤ |m| := le_abs_self m
        have hb : |m| = (m.natAbs : ℤ) := Int.abs_eq_natAbs m
        linarith
      have : (j : ℤ) = (K : ℤ) + m := Int.toNat_of_nonneg hKm
      omega
    have h4 : (qPoch (2 * K - j) * (qPoch d * qBinom (2 * K) j)).coeff t =
        (qPoch d * (qPoch d * qBinom (2 * K) j)).coeff t :=
      hcoeff_eq _ _ _ fun u hu => coeff_qPoch_eq hK_bound (by omega)
    rw [show qBinom (2 * K) j * qPoch j * qPoch (2 * K - j) =
            qPoch j * (qPoch (2 * K - j) * qBinom (2 * K) j) by ring,
        h3,
        show qPoch d * (qPoch (2 * K - j) * qBinom (2 * K) j) =
            qPoch (2 * K - j) * (qPoch d * qBinom (2 * K) j) by ring,
        h4]
  have hconst : (qPoch d).coeff 0 = 1 := by
    suffices ∀ n : ℕ, (qPoch n).coeff 0 = 1 from this d
    intro n
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [qPoch_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih,
          Polynomial.coeff_mul_X_pow', if_neg (by omega : ¬(n + 1 ≤ 0)), sub_zero]
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have hm := hmul k hk
    have hdiff : (qPoch d * (qPoch d * qBinom (2 * K) j - 1)).coeff k = 0 := by
      rw [mul_sub, mul_one, Polynomial.coeff_sub, hm, sub_self]
    rw [Polynomial.coeff_mul] at hdiff
    have hsplit := Finset.add_sum_erase _ (fun x => (qPoch d).coeff x.1 * (qPoch d * qBinom (2 * K) j - 1).coeff x.2)
      ((Finset.HasAntidiagonal.mem_antidiagonal (a := (0, k))).mpr (Nat.zero_add k))
    rw [← hsplit] at hdiff
    have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
        (qPoch d).coeff x.1 * (qPoch d * qBinom (2 * K) j - 1).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hne : x.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (Prod.ext h0 (by omega))
      have hlt : x.2 < k := by omega
      rw [Polynomial.coeff_sub, ih x.2 hlt (by omega), sub_self, mul_zero]
    rw [hrest, add_zero, hconst, one_mul, Polynomial.coeff_sub] at hdiff
    linarith

/-- Bound `|m| ≤ d` from `symExp i (q0 - i) m ≤ d` when `1 ≤ i ≤ r` and `q0 = 2r + 1`. -/
lemma abs_le_of_symExp_le {r i d : ℕ} {m : ℤ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hle : symExp i (2 * r + 1 - i) m ≤ d) : m.natAbs ≤ d := by
  have hc := symExp_coe i (2 * r + 1 - i) m
  have hq0 : (2 * r + 1 - i : ℕ) = 2 * r + 1 - (i : ℤ) := by omega
  have habs_sq : m * m = (m.natAbs : ℤ) * (m.natAbs : ℤ) := by
    have := Int.abs_eq_natAbs m
    calc m * m = |m| * |m| := by rw [← abs_mul_abs_self]
      _ = (m.natAbs : ℤ) * (m.natAbs : ℤ) := by rw [this]
  have hge : (m.natAbs : ℤ) ≤ symExp i (2 * r + 1 - i) m := by
    have hcoeff_a : (5 : ℤ) ≤ (i : ℤ) + (2 * r + 1 - i : ℕ) := by omega
    have hcoeff_b : (1 : ℤ) ≤ ((2 * r + 1 - i : ℕ) : ℤ) - (i : ℤ) := by omega
    have hcoeff_c : ((2 * r + 1 - i : ℕ) : ℤ) - (i : ℤ) ≤ (i : ℤ) + (2 * r + 1 - i : ℕ) - 2 := by omega
    have h1 : 2 * (m.natAbs : ℤ) ≤ 2 * (symExp i (2 * r + 1 - i) m : ℤ) := by
      rw [hc]
      have hterm : (2 * (m.natAbs : ℤ)) ≤
          ((i : ℤ) + (2 * r + 1 - i : ℕ)) * (m.natAbs : ℤ) * (m.natAbs : ℤ) -
          (((2 * r + 1 - i : ℕ) : ℤ) - (i : ℤ)) * (m.natAbs : ℤ) := by
        have hm0 : (0 : ℤ) ≤ m.natAbs := Int.natCast_nonneg _
        rcases eq_or_lt_of_le hm0 with hz | hp
        · rw [← hz]; simp
        · have hge1 : (1 : ℤ) ≤ m.natAbs := hp
          have hlin : (2 : ℤ) ≤ ((i : ℤ) + (2 * r + 1 - i : ℕ)) * (m.natAbs : ℤ) -
              (((2 * r + 1 - i : ℕ) : ℤ) - (i : ℤ)) := by
            have : ((i : ℤ) + (2 * r + 1 - i : ℕ)) * (m.natAbs : ℤ) ≥ (i : ℤ) + (2 * r + 1 - i : ℕ) := by nlinarith
            linarith
          nlinarith
      cases m with
      | ofNat a =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hc hterm ⊢
        have hpos_t : 0 ≤ (((2 * r + 1 - i : ℕ) : ℤ) - (i : ℤ)) * (a : ℤ) :=
          mul_nonneg (by omega) (Int.natCast_nonneg a)
        rw [mul_assoc] at hc hterm
        linarith
      | negSucc a =>
        have hmeq : (Int.negSucc a : ℤ) = -((a + 1 : ℕ) : ℤ) := rfl
        have habs : (Int.negSucc a).natAbs = a + 1 := rfl
        rw [habs] at hterm ⊢
        rw [hmeq] at hc hle ⊢
        have hlin : ((↑i : ℤ) + ↑(2 * r + 1 - i)) * -↑(a + 1) * -↑(a + 1) +
            (↑(2 * r + 1 - i) - ↑i) * -↑(a + 1) =
            ((↑i : ℤ) + ↑(2 * r + 1 - i)) * ↑(a + 1) * ↑(a + 1) -
            (↑(2 * r + 1 - i) - ↑i) * ↑(a + 1) := by ring
        rw [hlin] at hc ⊢
        linarith
    omega
  omega

/-- Specialization of Jacobi triple product to `q₀ = 2r + 1`, `a = i`, `b = q₀ - i` in `PowerSeries ℤ`:
`∏_{1 ≤ s ≤ d, s ≡ 0, ±i (mod q₀)} (1 - X^s) ≡ ∑_{m ∈ [-d, d]} (-1)^|m| X^{symExp i (q₀-i) m} (mod X^{d+1})`. -/
lemma jtp_gordon (r i d : ℕ) (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    let q0 := 2 * r + 1
    let S0 := (Finset.Icc 1 d).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i)
    PowerSeries.coeff d (prodOneSub S0) =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        if symExp i (q0 - i) m = d then (-1 : ℤ) ^ m.natAbs else 0 := by
  intro q0 S0
  set K := 2 * d + 1
  have hab : i + (q0 - i) = q0 := by omega
  have hjtp := sym_qBinom_thm i (q0 - i) K K
  rw [hab] at hjtp
  -- Multiply both sides by `(qPoch d).comp (X ^ q0)` and evaluate coeff `d`!
  have hpoly := congrArg (fun P : Polynomial ℤ => ((qPoch d).comp (X ^ q0) * P).coeff d) hjtp
  -- Compute LHS coeff `d`!
  have hLHS : ((qPoch d).comp (X ^ q0) *
      ((∏ s ∈ Finset.range K, (1 - X ^ (i + s * q0))) *
       (∏ s ∈ Finset.range K, (1 - X ^ (q0 - i + s * q0))))).coeff d =
      PowerSeries.coeff d (prodOneSub S0) := by
    let P1 := (Finset.range d).image (fun j => (j + 1) * q0)
    let P2 := (Finset.range K).image (fun s => i + s * q0)
    let P3 := (Finset.range K).image (fun s => q0 - i + s * q0)
    have hdis12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
      have hm1 : ((j + 1) * q0) % q0 = 0 := Nat.mul_mod_left _ _
      have hm2 : (i + s * q0) % q0 = i := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < q0)]
      rw [heq] at hm2; omega
    have hdis13 : Disjoint P1 P3 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s, _, heq⟩
      have hm1 : ((j + 1) * q0) % q0 = 0 := Nat.mul_mod_left _ _
      have hm2 : (q0 - i + s * q0) % q0 = q0 - i := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q0 - i < q0)]
      rw [heq] at hm2; omega
    have hdis23 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, _, heq⟩
      have hm1 : (i + s1 * q0) % q0 = i := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : i < q0)]
      have hm2 : (q0 - i + s2 * q0) % q0 = q0 - i := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : q0 - i < q0)]
      rw [heq] at hm2; omega
    have hprod_eq : (qPoch d).comp (X ^ q0) *
        ((∏ s ∈ Finset.range K, (1 - X ^ (i + s * q0))) *
         (∏ s ∈ Finset.range K, (1 - X ^ (q0 - i + s * q0)))) =
        ∏ s ∈ P1 ∪ P2 ∪ P3, (1 - X ^ s) := by
      rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdis13, hdis23⟩),
          Finset.prod_union hdis12, mul_assoc]
      congr 1
      · simp only [qPoch, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp,
          Polynomial.pow_comp, Polynomial.X_comp, P1]
        rw [Finset.prod_image (fun a _ b _ h => by nlinarith)]
        refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
      · congr 1
        · rw [Finset.prod_image (fun a _ b _ h => by nlinarith)]
        · rw [Finset.prod_image (fun a _ b _ h => by nlinarith)]
    have hfilt : (P1 ∪ P2 ∪ P3).filter (· ≤ d) = S0 := by
      ext s; simp only [Finset.mem_filter, Finset.mem_union, P1, P2, P3, S0,
        Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨(⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩, hle⟩
        · exact ⟨⟨by nlinarith, hle⟩, Or.inl (by simp)⟩
        · exact ⟨⟨by omega, hle⟩, Or.inr (Or.inl (by simp [Nat.mod_eq_of_lt (by omega : i < q0)]))⟩
        · exact ⟨⟨by omega, hle⟩, Or.inr (Or.inr (by simp [Nat.mod_eq_of_lt (by omega : q0 - i < q0)]))⟩
      · rintro ⟨⟨h1, hle⟩, h0 | hi' | hq'⟩
        · refine ⟨Or.inl (Or.inl ⟨s / q0 - 1, ?_, ?_⟩), hle⟩
          · have hge : q0 ≤ s := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
            have hdiv1 : 1 ≤ s / q0 := Nat.div_pos hge (by omega)
            have hdivd : s / q0 ≤ d := le_trans (Nat.div_le_self s q0) hle
            omega
          · have hd := Nat.div_add_mod s q0
            have hge : q0 ≤ s := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
            have hdiv1 : 1 ≤ s / q0 := Nat.div_pos hge (by omega)
            rw [h0, add_zero] at hd
            rw [Nat.sub_add_cancel hdiv1, mul_comm]; exact hd
        · refine ⟨Or.inl (Or.inr ⟨s / q0, ?_, ?_⟩), hle⟩
          · have : s / q0 ≤ d := le_trans (Nat.div_le_self s q0) hle; omega
          · have hd := Nat.div_add_mod s q0; rw [hi'] at hd; rw [mul_comm (s / q0) q0]; omega
        · refine ⟨Or.inr ⟨s / q0, ?_, ?_⟩, hle⟩
          · have : s / q0 ≤ d := le_trans (Nat.div_le_self s q0) hle; omega
          · have hd := Nat.div_add_mod s q0; rw [hq'] at hd; rw [mul_comm (s / q0) q0]; omega
    have hdrop : ∀ (T : Finset ℕ),
        (∏ s ∈ T, (1 - (X : Polynomial ℤ) ^ s)).coeff d =
        (∏ s ∈ T.filter (· ≤ d), (1 - (X : Polynomial ℤ) ^ s)).coeff d := fun T => by
      have hsp := (Finset.prod_filter_mul_prod_filter_not T (· ≤ d) (fun s => 1 - (X : Polynomial ℤ) ^ s)).symm
      rw [hsp]
      suffices ∀ (U : Finset ℕ), (∀ s ∈ U, d < s) →
          ∀ (P : Polynomial ℤ), (P * ∏ s ∈ U, (1 - X ^ s)).coeff d = P.coeff d by
        exact this _ (fun s hs => by have := (Finset.mem_filter.mp hs).2; omega) _
      intro U hU
      induction U using Finset.induction_on with
      | empty => intro P; simp
      | insert a U ha ihU =>
        intro P
        rw [Finset.prod_insert ha, mul_comm (1 - X ^ a), ← mul_assoc,
          mul_sub, mul_one, Polynomial.coeff_sub,
          Polynomial.coeff_mul_X_pow', if_neg (by have := hU a (Finset.mem_insert_self _ _); omega), sub_zero,
          ihU (fun s hs => hU s (Finset.mem_insert_of_mem hs)) P]
    rw [hprod_eq, hdrop, hfilt]
    -- Coerce `Polynomial ℤ` product to `PowerSeries ℤ`
    have hcast : (∏ s ∈ S0, (1 - (X : Polynomial ℤ) ^ s)).toPowerSeries = prodOneSub S0 := by
      rw [prodOneSub]
      suffices ∀ T : Finset ℕ, (∏ s ∈ T, (1 - (X : Polynomial ℤ) ^ s)).toPowerSeries =
          ∏ s ∈ T, (1 - (PowerSeries.X : PowerSeries ℤ) ^ s) from this S0
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]
        simp [Polynomial.coe_sub, Polynomial.coe_pow]
    rw [← hcast, Polynomial.coeff_coe]
  -- Compute RHS coeff `d`!
  have hRHS : ((qPoch d).comp (X ^ q0) *
      ∑ j ∈ Finset.range (K + K + 1),
        ((-1 : Polynomial ℤ) ^ ((j : ℤ) - K).natAbs) *
        X ^ symExp i (q0 - i) ((j : ℤ) - K) *
        (qBinom (K + K) j).comp (X ^ q0)).coeff d =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        if symExp i (q0 - i) m = d then (-1 : ℤ) ^ m.natAbs else 0 := by
    rw [Finset.mul_sum, Polynomial.finset_sum_coeff]
    have hterm : ∀ j ∈ Finset.range (K + K + 1),
        ((qPoch d).comp (X ^ q0) *
          (((-1 : Polynomial ℤ) ^ ((j : ℤ) - K).natAbs) *
           X ^ symExp i (q0 - i) ((j : ℤ) - K) *
           (qBinom (K + K) j).comp (X ^ q0))).coeff d =
        if symExp i (q0 - i) ((j : ℤ) - K) = d then (-1 : ℤ) ^ ((j : ℤ) - K).natAbs else 0 := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      set m : ℤ := (j : ℤ) - K
      have hrearr : (qPoch d).comp (X ^ q0) *
          ((-1 : Polynomial ℤ) ^ m.natAbs * X ^ symExp i (q0 - i) m * (qBinom (K + K) j).comp (X ^ q0)) =
          (-1 : Polynomial ℤ) ^ m.natAbs *
            ((qPoch d * qBinom (2 * K) j).comp (X ^ q0) * X ^ symExp i (q0 - i) m) := by
        rw [Polynomial.mul_comp, show K + K = 2 * K by omega]; ring
      rw [hrearr, show (-1 : Polynomial ℤ) ^ m.natAbs = C ((-1 : ℤ) ^ m.natAbs) by simp,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      by_cases hle : symExp i (q0 - i) m ≤ d
      · rw [if_pos hle]
        have hm_abs : m.natAbs ≤ d := abs_le_of_symExp_le hr hi1 hir hle
        set rem := d - symExp i (q0 - i) m
        -- `((P.comp (X ^ q0)).coeff rem) = if q0 ∣ rem then P.coeff (rem / q0) else 0`
        have hcomp_coeff : ∀ (P : Polynomial ℤ) (t : ℕ),
            (P.comp (X ^ q0)).coeff t = if q0 ∣ t then P.coeff (t / q0) else 0 := fun P t => by
          induction P using Polynomial.induction_on' with
          | add p q ihp ihq =>
            rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq]; split_ifs <;> simp
          | monomial k c =>
            rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
            by_cases hdvd : q0 ∣ t
            · rw [if_pos hdvd]
              by_cases hkt : q0 * k = t
              · rw [if_pos hkt.symm, if_pos (Nat.eq_div_of_mul_eq_right (by omega) hkt), mul_one]
              · rw [if_neg (Ne.symm hkt), if_neg (fun h => hkt (by rw [h, Nat.mul_div_cancel' hdvd])), mul_zero]
            · rw [if_neg hdvd, if_neg (fun h => hdvd ⟨k, h⟩), mul_zero]

        rw [hcomp_coeff]
        by_cases hdvd : q0 ∣ rem
        · rw [if_pos hdvd]
          have hdiv_le : rem / q0 ≤ d := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
          have hj_eq : ((K : ℤ) + m).toNat = j := by omega
          have hcb := coeff_qPoch_mul_qBinom (K := K) (d := d) (m := m) (by omega) hm_abs (by omega) (by omega) hdiv_le
          rw [hj_eq] at hcb; rw [hcb, Polynomial.coeff_one]
          by_cases hrem0 : rem = 0
          · have heqd : symExp i (q0 - i) m = d := by omega
            simp [hrem0, heqd]
          · have hpos : rem / q0 ≠ 0 := fun h0 => by
              have hmul := Nat.mul_div_cancel' hdvd; rw [h0, mul_zero] at hmul; exact hrem0 hmul.symm
            have hne : symExp i (q0 - i) m ≠ d := by omega
            simp [hpos, hne]
        · rw [if_neg hdvd, mul_zero]
          have hne : symExp i (q0 - i) m ≠ d := fun heq => hdvd (by dsimp [rem]; rw [heq, Nat.sub_self]; exact dvd_zero q0)
          rw [if_neg hne]
      · rw [if_neg hle, mul_zero, if_neg (by omega)]
    rw [Finset.sum_congr rfl hterm]
    -- Reindex `j ∈ range (2K + 1)` to `m = j - K ∈ Icc (-d) d` (all `|m| > d` vanish!)
    refine Finset.sum_bij_ne_zero (fun j _ _ => (j : ℤ) - K) ?_ ?_ ?_ ?_
    · intro j _ hne
      split_ifs at hne with heq
      · have hm_le : ((j : ℤ) - K).natAbs ≤ d := abs_le_of_symExp_le hr hi1 hir (heq ▸ le_refl d)
        rw [Finset.mem_Icc]; omega
      · exact absurd rfl hne
    · intro j1 _ _ j2 _ _ h; omega
    · intro m hm hne
      rw [Finset.mem_Icc] at hm
      have hkm : (((K : ℤ) + m).toNat : ℤ) - K = m := by omega
      exact ⟨((K : ℤ) + m).toNat, Finset.mem_range.mpr (by omega),
        by rw [hkm]; exact hne, hkm⟩
    · intro j _ _; rfl
  rw [← hLHS, hpoly, hRHS]

/-- `B r i n` equals the `x = 1` specialization of the bivariate generating function of `bGen`. -/
noncomputable def gB (r i : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (bGen r i m n : ℤ)

/-- `gA r i` = `∏_{1 ≤ s, s ≢ 0, ±i (mod 2r+1)} (1 - X^s)⁻¹` (truncated dynamically at coeff `d`). -/
noncomputable def gA (r i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    let q0 := 2 * r + 1
    let Scomp := (Finset.Icc 1 d).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i)
    PowerSeries.coeff d (prodInvOneSub Scomp)

/-- `coeff d (gA r i) = A r i d`! -/
lemma coeff_gA_eq_A (r i d : ℕ) (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    PowerSeries.coeff d (gA r i) = (A r i d : ℤ) := by
  let q0 := 2 * r + 1
  let Scomp := (Finset.Icc 1 d).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i)
  rw [gA, PowerSeries.coeff_mk]
  show PowerSeries.coeff d (prodInvOneSub Scomp) = (A r i d : ℤ)
  -- Expand `∏_{s ∈ Scomp} ∑_{k ≥ 0} X^{s * k}`: coefficient of `X^d` counts functions `f : Scomp → ℕ` with `∑ s * f s = d`,
  -- which bijects with `A r i d` via multiplicities!
  have hS0 : ∀ s ∈ Scomp, 0 < s := fun s hs => (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
  have hcount : ∀ (S : Finset ℕ), (∀ s ∈ S, 0 < s) →
      ∀ (k : ℕ), PowerSeries.coeff k (prodInvOneSub S) =
        ((Finset.univ.filter (fun f : S → Fin (k + 1) => ∑ s : S, s.val * (f s).val = k)).card : ℤ) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      intro k
      simp only [prodInvOneSub, Finset.prod_empty, PowerSeries.coeff_one]
      cases k with
      | zero => simp
      | succ k' => simp
    | insert a S ha ihS =>
      intro k
      have ha_pos : 0 < a := hS a (Finset.mem_insert_self _ _)
      have hS_pos : ∀ s ∈ S, 0 < s := fun s hs => hS s (Finset.mem_insert_of_mem hs)
      rw [prodInvOneSub, Finset.prod_insert ha, ← prodInvOneSub, PowerSeries.coeff_mul]
      simp only [invOneSub, PowerSeries.coeff_mk, ha_pos, and_true]
      have hL : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            (if a ∣ p.1 then (1 : ℤ) else 0) * PowerSeries.coeff p.2 (prodInvOneSub S) =
          ∑ t ∈ Finset.range (k + 1), if a * t ≤ k then
            ((Finset.univ.filter (fun f : S → Fin (k - a * t + 1) =>
              ∑ s : S, s.val * (f s).val = k - a * t)).card : ℤ) else 0 := by
        refine Finset.sum_bij_ne_zero (fun p _ _ => p.1 / a) ?_ ?_ ?_ ?_
        · intro p hp _
          have hd' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          exact Finset.mem_range.mpr (by have := Nat.div_le_self p.1 a; omega)
        · intro p1 hp1 hne1 p2 hp2 hne2 hdiv
          have hd1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp1
          have hd2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp2
          have h1 : a ∣ p1.1 := by by_contra h; simp [h] at hne1
          have h2 : a ∣ p2.1 := by by_contra h; simp [h] at hne2
          have hx : p1.1 = p2.1 := by
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
          exact Prod.ext hx (by omega)
        · intro t _ hne
          have hle : a * t ≤ k := by by_contra h; simp [h] at hne
          refine ⟨(a * t, k - a * t), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ?_, Nat.mul_div_cancel_left t ha_pos⟩
          dsimp only
          rw [if_pos (Nat.dvd_mul_right a t), one_mul, ihS hS_pos (k - a * t)]
          rw [if_pos hle] at hne; exact hne
        · intro p hp hne
          have hd' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have h1 : a ∣ p.1 := by by_contra h; simp [h] at hne
          rw [if_pos h1, one_mul, if_pos (by have := Nat.mul_div_le p.1 a; omega),
              show k - a * (p.1 / a) = p.2 by rw [Nat.mul_div_cancel' h1]; omega, ihS hS_pos p.2]
      rw [hL]
      have hLcast : (∑ t ∈ Finset.range (k + 1), if a * t ≤ k then
            ((Finset.univ.filter (fun f : S → Fin (k - a * t + 1) => ∑ s : S, s.val * (f s).val = k - a * t)).card : ℤ) else 0) =
          ((∑ t ∈ Finset.range (k + 1), if a * t ≤ k then
            (Finset.univ.filter (fun f : S → Fin (k - a * t + 1) => ∑ s : S, s.val * (f s).val = k - a * t)).card else 0) : ℕ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      rw [hLcast]
      norm_cast
      rw [show (∑ t ∈ Finset.range (k + 1), if a * t ≤ k then
            (Finset.univ.filter (fun f : S → Fin (k - a * t + 1) => ∑ s : S, s.val * (f s).val = k - a * t)).card else 0) =
          ((Finset.range (k + 1)).sigma fun t =>
            if a * t ≤ k then Finset.univ.filter (fun f : S → Fin (k - a * t + 1) =>
              ∑ s : S, s.val * (f s).val = k - a * t) else ∅).card by
        rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp]
      have huniv_eq : (Finset.univ : Finset ↑(insert a S)) =
          insert ⟨a, Finset.mem_insert_self _ _⟩
            (Finset.univ.map ⟨fun s : S => ⟨s.val, Finset.mem_insert_of_mem s.property⟩,
              fun (u v : S) h => Subtype.ext (congrArg (fun z : ↑(insert a S) => z.val) h)⟩) := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.mk.injEq, true_iff, true_and]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · left; rfl
        · right; exact ⟨⟨x, hx'⟩, rfl⟩
      have hnotmem : (⟨a, Finset.mem_insert_self _ _⟩ : ↑(insert a S)) ∉
          Finset.univ.map ⟨fun s : S => ⟨s.val, Finset.mem_insert_of_mem s.property⟩,
            fun (u v : S) h => Subtype.ext (congrArg (fun z : ↑(insert a S) => z.val) h)⟩ := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
        have hxv : x.val = a := congrArg (fun z : ↑(insert a S) => z.val) hx
        exact ha (hxv ▸ x.property)
      refine Finset.card_bij
        (fun x hx s => if hs : s.val = a then ⟨x.1, Finset.mem_range.mp (Finset.mem_sigma.mp hx).1⟩
                       else ⟨(x.2 ⟨s.val, by rcases Finset.mem_insert.mp s.property with h | h; exact absurd h hs; exact h⟩).val,
                             by have := (x.2 ⟨s.val, by rcases Finset.mem_insert.mp s.property with h | h; exact absurd h hs; exact h⟩).isLt; omega⟩)
        ?_ ?_ ?_
      · intro ⟨t, f⟩ htf
        have ht_lt : t < k + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp htf).1
        have hf_mem := (Finset.mem_sigma.mp htf).2
        split_ifs at hf_mem with hle
        · rcases Finset.mem_filter.mp hf_mem with ⟨_, hsum⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [huniv_eq, Finset.sum_insert hnotmem, Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk, ↓reduceDIte]
          have htail : ∑ s : S, s.val * (if hs : s.val = a then (⟨t, ht_lt⟩ : Fin (k + 1))
              else ⟨(f ⟨s.val, by rcases Finset.mem_insert.mp (Finset.mem_insert_of_mem s.property) with h | h; exact absurd h hs; exact h⟩).val,
                    by have := (f ⟨s.val, by rcases Finset.mem_insert.mp (Finset.mem_insert_of_mem s.property) with h | h; exact absurd h hs; exact h⟩).isLt; omega⟩).val =
              ∑ s : S, s.val * (f s).val :=
            Finset.sum_congr rfl fun s _ => by simp [show s.val ≠ a from fun h => ha (h ▸ s.property)]
          exact (congrArg (a * t + ·) htail).trans ((congrArg (a * t + ·) hsum).trans (Nat.add_sub_of_le hle))
        · simp at hf_mem
      · intro ⟨t1, f1⟩ h1 ⟨t2, f2⟩ h2 heq
        have h1m := (Finset.mem_sigma.mp h1).2
        have h2m := (Finset.mem_sigma.mp h2).2
        split_ifs at h1m with hle1 <;> [skip; simp at h1m]
        split_ifs at h2m with hle2 <;> [skip; simp at h2m]
        have ht : t1 = t2 := by
          have := congrArg (fun g => (g ⟨a, Finset.mem_insert_self _ _⟩).val) heq
          simpa using this
        subst ht
        congr 1; funext s; apply Fin.ext
        have hne : s.val ≠ a := fun h => ha (h ▸ s.property)
        have := congrArg (fun g => (g ⟨s.val, Finset.mem_insert_of_mem s.property⟩).val) heq
        simpa [hne] using this
      · intro g hg
        have hsum := (Finset.mem_filter.mp hg).2
        set t := (g ⟨a, Finset.mem_insert_self _ _⟩).val
        have hsplit : a * t + ∑ s : S, s.val * (g ⟨s.val, Finset.mem_insert_of_mem s.property⟩).val = k := by
          have h := hsum
          conv_lhs at h => rw [huniv_eq, Finset.sum_insert hnotmem, Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk] at h
          exact h
        have hle : a * t ≤ k := by omega
        let f : S → Fin (k - a * t + 1) := fun s =>
          ⟨(g ⟨s.val, Finset.mem_insert_of_mem s.property⟩).val, by
            have hs_pos := hS_pos s.val s.property
            have hterm_le : s.val * (g ⟨s.val, Finset.mem_insert_of_mem s.property⟩).val ≤
                ∑ u : S, u.val * (g ⟨u.val, Finset.mem_insert_of_mem u.property⟩).val :=
              Finset.single_le_sum (f := fun u : S => u.val * (g ⟨u.val, Finset.mem_insert_of_mem u.property⟩).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
            have := Nat.le_mul_of_pos_left (g ⟨s.val, Finset.mem_insert_of_mem s.property⟩).val hs_pos
            omega⟩
        refine ⟨⟨t, f⟩, ?_, ?_⟩
        · have ht_le : t ≤ k := le_trans (Nat.le_mul_of_pos_left t ha_pos) hle
          refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le), ?_⟩
          rw [if_pos hle]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : ∑ s : S, s.val * (f s).val = ∑ s : S, s.val * (g ⟨s.val, Finset.mem_insert_of_mem s.property⟩).val := rfl
          rw [this]
          exact Nat.eq_sub_of_add_eq' hsplit
        · funext s; apply Fin.ext
          by_cases hs : s.val = a
          · have : s = ⟨a, Finset.mem_insert_self _ _⟩ := Subtype.ext hs
            subst this; simp [t]
          · simp [hs, f]
  rw [hcount Scomp hS0 d]; norm_cast
  unfold A
  let hf_to_ms : (Scomp → Fin (d + 1)) → Multiset ℕ := fun f =>
    ∑ s : Scomp, Multiset.replicate (f s).val s.val
  have hsum_ms : ∀ f : Scomp → Fin (d + 1), (hf_to_ms f).sum = ∑ s : Scomp, s.val * (f s).val := fun f => by
    dsimp only [hf_to_ms]
    rw [show (∑ s : Scomp, Multiset.replicate (f s).val s.val).sum =
      ∑ s : Scomp, (Multiset.replicate (f s).val s.val).sum from map_sum Multiset.sumAddMonoidHom _ _]
    exact Finset.sum_congr rfl fun s _ => by simp [mul_comm]
  have hcount_ms : ∀ (f : Scomp → Fin (d + 1)) (x : ℕ),
      (hf_to_ms f).count x = if hx : x ∈ Scomp then (f ⟨x, hx⟩).val else 0 := fun f x => by
    rw [show (hf_to_ms f).count x = ∑ s : Scomp, (Multiset.replicate (f s).val s.val).count x from
      map_sum (Multiset.countAddMonoidHom x) _ _]
    simp only [Multiset.count_replicate]
    by_cases hx : x ∈ Scomp
    · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro s _ hs; exact if_neg (fun h : s.val = x => hs (Subtype.ext h))
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [dif_neg hx]
      exact Finset.sum_eq_zero fun s _ => if_neg (fun h : s.val = x => hx (h ▸ s.property))
  refine Finset.card_bij
    (fun f hf => (⟨hf_to_ms f,
      fun hx => by
        have hc : 0 < (hf_to_ms f).count _ := Multiset.count_pos.mpr hx
        rw [hcount_ms] at hc; split_ifs at hc with hmem
        exact hS0 _ hmem; omega,
      by rw [hsum_ms]; exact (Finset.mem_filter.mp hf).2⟩ : d.Partition))
    ?_ ?_ ?_
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    have hc : 0 < (hf_to_ms f).count x := Multiset.count_pos.mpr hx
    rw [hcount_ms] at hc; split_ifs at hc with hmem
    · have hprop := (Finset.mem_filter.mp hmem).2
      simp only [q0, Nat.mod_eq_of_lt (by omega : i < 2 * r + 1),
        Nat.mod_eq_of_lt (by omega : 2 * r + 1 - i < 2 * r + 1)] at hprop ⊢
      exact hprop
    · omega
  · intro f1 _ f2 _ heq
    have hm : hf_to_ms f1 = hf_to_ms f2 := congrArg Nat.Partition.parts heq
    funext s; apply Fin.ext
    have := congrArg (Multiset.count s.val) hm
    simpa [hcount_ms, s.property] using this
  · intro p hp
    have hcond := (Finset.mem_filter.mp hp).2
    have hmem_S : ∀ x ∈ p.parts, x ∈ Scomp := fun x hx => by
      have hpos := p.parts_pos hx
      have hle : x ≤ d := by
        calc x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
          _ = d := p.parts_sum
      have hc := hcond x hx
      simp only [q0, Nat.mod_eq_of_lt (by omega : i < 2 * r + 1),
        Nat.mod_eq_of_lt (by omega : 2 * r + 1 - i < 2 * r + 1)] at hc ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hc⟩
    let f : Scomp → Fin (d + 1) := fun s =>
      ⟨p.parts.count s.val, by
        have h1 : s.val * p.parts.count s.val ≤ p.parts.sum := by
          have hle_ms : Multiset.replicate (p.parts.count s.val) s.val ≤ p.parts :=
            Multiset.le_iff_count.mpr fun a => by
              rw [Multiset.count_replicate]; split_ifs with h
              · subst h; rfl
              · exact Nat.zero_le _
          calc s.val * p.parts.count s.val
              = (Multiset.replicate (p.parts.count s.val) s.val).sum := by simp [mul_comm]
            _ ≤ (Multiset.replicate (p.parts.count s.val) s.val).sum +
                  (p.parts - Multiset.replicate (p.parts.count s.val) s.val).sum := Nat.le_add_right _ _
            _ = p.parts.sum := by rw [← Multiset.sum_add, add_tsub_cancel_of_le hle_ms]
        have h2 := Nat.le_mul_of_pos_left (p.parts.count s.val) (hS0 s.val s.property)
        rw [p.parts_sum] at h1; omega⟩
    have hf_eq : hf_to_ms f = p.parts := by
      ext x; rw [hcount_ms]
      by_cases hx : x ∈ Scomp
      · simp [hx, f]
      · simp only [hx, ↓reduceDIte]
        exact (Multiset.count_eq_zero.mpr (fun hm => hx (hmem_S x hm))).symm
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hsum_ms, hf_eq, p.parts_sum]⟩, Nat.Partition.ext hf_eq⟩

/-! ### Bivariate power series `R := PowerSeries (Polynomial ℤ)` and Andrews' `J_{k,i}(x, q)` -/

abbrev R := PowerSeries (Polynomial ℤ)

/-- `1 / (1 - x * q^d)` in `R` for `d ≥ 1`. -/
noncomputable def invOneSubXQ (d : ℕ) : R :=
  PowerSeries.mk fun n => if d ∣ n ∧ 0 < d then Polynomial.X ^ (n / d) else 0

/-- `1 / (1 - q^d)` in `R` for `d ≥ 1`. -/
noncomputable def invOneSubQ (d : ℕ) : R :=
  PowerSeries.mk fun n => if d ∣ n ∧ 0 < d then (1 : Polynomial ℤ) else 0

lemma mul_invOneSubXQ (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ d) * invOneSubXQ d = 1 := by
  ext n m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      invOneSubXQ, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; rw [if_neg (by omega : ¬(d ≤ 0))]; simp [hd]
  · simp only [hn, ↓reduceIte, map_zero, Polynomial.coeff_zero]
    by_cases hle : d ≤ n
    · rw [if_pos hle, PowerSeries.coeff_mk]
      have hdvd : d ∣ n ↔ d ∣ n - d := ⟨
        fun ⟨k, hk⟩ => by cases k with
          | zero => simp at hk; exact absurd hk hn
          | succ k => exact ⟨k, by rw [Nat.mul_succ] at hk; omega⟩,
        fun ⟨k, hk⟩ => ⟨k + 1, by rw [Nat.mul_succ]; omega⟩⟩
      by_cases h : d ∣ n
      · have h' : d ∣ n - d := hdvd.mp h
        have hdiv : n / d = (n - d) / d + 1 := by
          rcases h with ⟨k, hk⟩
          cases k with
          | zero => simp at hk; exact absurd hk hn
          | succ k =>
            have h1 : n - d = d * k := by rw [Nat.mul_succ] at hk; omega
            rw [h1, hk, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
        simp only [h, h', hd, and_self, ↓reduceIte, hdiv, pow_succ', Polynomial.coeff_sub]
        cases m with
        | zero => simp [Polynomial.coeff_X_mul_zero]
        | succ m' => simp [Polynomial.coeff_X_mul]
      · have h' : ¬ d ∣ n - d := fun hh => h (hdvd.mpr hh)
        simp [h, h', hd]
    · rw [if_neg hle, mul_zero, sub_zero]
      have hnd : ¬ d ∣ n := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact hn hk
        | succ k => rw [Nat.mul_succ] at hk; omega
      simp [hnd, hd]

lemma mul_invOneSubQ (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * invOneSubQ d = 1 := by
  ext n m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', invOneSubQ,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; rw [if_neg (by omega : ¬(d ≤ 0))]; simp [hd]
  · simp only [hn, ↓reduceIte, map_zero, Polynomial.coeff_zero]
    by_cases hle : d ≤ n
    · rw [if_pos hle, PowerSeries.coeff_mk]
      have hdvd : d ∣ n ↔ d ∣ n - d := ⟨
        fun ⟨k, hk⟩ => by cases k with
          | zero => simp at hk; exact absurd hk hn
          | succ k => exact ⟨k, by rw [Nat.mul_succ] at hk; omega⟩,
        fun ⟨k, hk⟩ => ⟨k + 1, by rw [Nat.mul_succ]; omega⟩⟩
      by_cases h : d ∣ n
      · rw [if_pos ⟨h, hd⟩, if_pos ⟨hdvd.mp h, hd⟩, sub_self, Polynomial.coeff_zero]
      · rw [if_neg (fun hh => h hh.1), if_neg (fun hh => h (hdvd.mpr hh.1)), sub_self, Polynomial.coeff_zero]
    · rw [if_neg hle, sub_zero]
      have hnd : ¬ d ∣ n := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact hn hk
        | succ k => rw [Nat.mul_succ] at hk; omega
      simp [hd, hnd]

/-- Finite product `∏_{j=1}^n (1 - q^j)⁻¹` in `R`. -/
noncomputable def qPochRInv (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, invOneSubQ (j + 1)

lemma qPochRInv_zero : qPochRInv 0 = 1 := by simp [qPochRInv]
lemma qPochRInv_succ (n : ℕ) : qPochRInv (n + 1) = qPochRInv n * invOneSubQ (n + 1) := by
  simp [qPochRInv, Finset.prod_range_succ]

lemma mul_qPochRInv_succ (n : ℕ) :
    (1 - PowerSeries.X ^ (n + 1)) * qPochRInv (n + 1) = qPochRInv n := by
  rw [qPochRInv_succ, ← mul_assoc, mul_comm (1 - _) (qPochRInv n), mul_assoc,
      mul_invOneSubQ (n + 1) (by omega), mul_one]

/-- Infinite tail product `∏_{j ≥ d} (1 - x * q^j)⁻¹` in `R` (for `d ≥ 1`). -/
noncomputable def xPochTailInv (d : ℕ) : R :=
  PowerSeries.mk fun N => PowerSeries.coeff N (∏ j ∈ Finset.Icc d N, invOneSubXQ j)

lemma coeff_mul_invOneSubXQ_eq {f : R} {j N : ℕ} (h : N < j) :
    PowerSeries.coeff N (f * invOneSubXQ j) = PowerSeries.coeff N f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (N, 0)]
  · simp [invOneSubXQ, PowerSeries.coeff_mk, show j ∣ 0 from dvd_zero j, show 0 < j by omega]
  · intro p hp hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2_pos : 0 < p.2 := by
      by_contra h0; exact hne (Prod.ext (by omega) (by omega))
    have hnd : ¬ j ∣ p.2 := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k => rw [Nat.mul_succ] at hk; omega
    simp [invOneSubXQ, PowerSeries.coeff_mk, hnd]
  · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h0

lemma coeff_xPochTailInv_eq {d M N : ℕ} (hd : 1 ≤ d) (hMN : N ≤ M) :
    PowerSeries.coeff N (xPochTailInv d) =
    PowerSeries.coeff N (∏ j ∈ Finset.Icc d M, invOneSubXQ j) := by
  rw [xPochTailInv, PowerSeries.coeff_mk]
  have hsp : Finset.Icc d M = Finset.Icc d N ∪ Finset.Icc (max d (N + 1)) M := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdis : Disjoint (Finset.Icc d N) (Finset.Icc (max d (N + 1)) M) :=
    Finset.disjoint_left.mpr fun j h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsp, Finset.prod_union hdis]
  symm
  suffices ∀ (U : Finset ℕ), (∀ j ∈ U, N < j) →
      ∀ (f : R), PowerSeries.coeff N (f * ∏ j ∈ U, invOneSubXQ j) = PowerSeries.coeff N f by
    exact this _ (fun j hj => by simp only [Finset.mem_Icc] at hj; omega) _
  intro U hU
  induction U using Finset.induction_on with
  | empty => intro f; simp
  | insert a U ha ihU =>
    intro f
    rw [Finset.prod_insert ha, mul_comm (invOneSubXQ a), ← mul_assoc,
        coeff_mul_invOneSubXQ_eq (hU a (Finset.mem_insert_self _ _)),
        ihU (fun j hj => hU j (Finset.mem_insert_of_mem hj)) f]

lemma mul_xPochTailInv (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ d) * xPochTailInv d = xPochTailInv (d + 1) := by
  ext N
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hle : d ≤ N
  · have h1 : PowerSeries.coeff N (xPochTailInv d) =
        PowerSeries.coeff N (∏ j ∈ Finset.Icc d N, invOneSubXQ j) := by simp [xPochTailInv]
    have h2 : PowerSeries.coeff (N - d) (xPochTailInv d) =
        PowerSeries.coeff (N - d) (∏ j ∈ Finset.Icc d N, invOneSubXQ j) :=
      coeff_xPochTailInv_eq hd (by omega)
    have h3 : PowerSeries.coeff N (xPochTailInv (d + 1)) =
        PowerSeries.coeff N (∏ j ∈ Finset.Icc (d + 1) N, invOneSubXQ j) := by simp [xPochTailInv]
    rw [if_pos hle, h1, h2, h3]
    have hprod : (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ d) *
        ∏ j ∈ Finset.Icc d N, invOneSubXQ j = ∏ j ∈ Finset.Icc (d + 1) N, invOneSubXQ j := by
      have hins : Finset.Icc d N = insert d (Finset.Icc (d + 1) N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp), ← mul_assoc, mul_invOneSubXQ d (by omega), one_mul]
    have h1eq := congrArg (PowerSeries.coeff N) hprod
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', if_pos hle] at h1eq
    exact congrArg (fun p : Polynomial ℤ => p.coeff _) h1eq
  · rw [if_neg hle, mul_zero, sub_zero]
    rw [xPochTailInv, PowerSeries.coeff_mk, xPochTailInv, PowerSeries.coeff_mk]
    have h1 : Finset.Icc d N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      rw [Finset.mem_Icc] at hj; omega
    have h2 : Finset.Icc (d + 1) N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      rw [Finset.mem_Icc] at hj; omega
    rw [h1, h2]

/-- Shift endomorphism `f(x, q) ↦ f(x * q, q)` on `R`. -/
noncomputable def shiftXQ (f : R) : R :=
  PowerSeries.mk fun N =>
    ∑ m ∈ Finset.range (N + 1), Polynomial.monomial m ((PowerSeries.coeff (N - m) f).coeff m)

lemma coeff_shiftXQ (f : R) (N m : ℕ) :
    (PowerSeries.coeff N (shiftXQ f)).coeff m =
      if m ≤ N then (PowerSeries.coeff (N - m) f).coeff m else 0 := by
  rw [shiftXQ, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff]
  by_cases hle : m ≤ N
  · rw [if_pos hle, Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [Polynomial.coeff_monomial, hk]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · rw [if_neg hle]
    exact Finset.sum_eq_zero fun k hk => by
      simp [Polynomial.coeff_monomial, show k ≠ m by have := Finset.mem_range.mp hk; omega]

lemma shiftXQ_add (f g : R) : shiftXQ (f + g) = shiftXQ f + shiftXQ g := by
  ext N m; simp [coeff_shiftXQ]; split_ifs <;> simp

lemma shiftXQ_sub (f g : R) : shiftXQ (f - g) = shiftXQ f - shiftXQ g := by
  ext N m; simp [coeff_shiftXQ]; split_ifs <;> simp

lemma shiftXQ_neg (f : R) : shiftXQ (-f) = -shiftXQ f := by
  ext N m; simp [coeff_shiftXQ]; split_ifs <;> simp

lemma shiftXQ_one : shiftXQ 1 = 1 := by
  ext N m; rw [coeff_shiftXQ, PowerSeries.coeff_one]
  cases N with
  | zero => cases m with | zero => simp | succ m' => simp [Polynomial.coeff_one]
  | succ N' =>
    simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      map_zero, Polynomial.coeff_zero]
    by_cases h1 : m ≤ N' + 1
    · rw [if_pos h1]
      by_cases h2 : N' + 1 - m = 0
      · simp [h2, Polynomial.coeff_one, show m ≠ 0 by omega]
      · simp [h2]
    · rw [if_neg h1]

lemma shiftXQ_X : shiftXQ PowerSeries.X = PowerSeries.X := by
  ext N m; rw [coeff_shiftXQ, PowerSeries.coeff_X]
  by_cases hN : N = 1
  · subst hN; cases m with
    | zero => simp [PowerSeries.coeff_X]
    | succ m' => cases m' with
      | zero => simp [PowerSeries.coeff_X, Polynomial.coeff_one]
      | succ m'' => simp [show ¬(m'' + 2 ≤ 1) by omega, Polynomial.coeff_one]
  · rw [show PowerSeries.coeff N (PowerSeries.X : R) = 0 by rw [PowerSeries.coeff_X, if_neg hN],
        Polynomial.coeff_zero]
    by_cases h1 : m ≤ N
    · rw [if_pos h1]
      by_cases h2 : N - m = 1
      · simp [h2, Polynomial.coeff_one, show m ≠ 0 by omega]
      · simp [h2]
    · rw [if_neg h1]

lemma shiftXQ_CX : shiftXQ (PowerSeries.C Polynomial.X) = PowerSeries.C Polynomial.X * PowerSeries.X := by
  ext N m
  rw [coeff_shiftXQ, mul_comm, ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
  cases N with
  | zero =>
    rw [if_neg (by omega : ¬(1 ≤ 0)), Polynomial.coeff_zero]
    cases m with | zero => simp | succ _ => simp
  | succ N' =>
    rw [if_pos (by omega : 1 ≤ N' + 1), Nat.add_sub_cancel]
    cases N' with
    | zero =>
      cases m with
      | zero => simp [PowerSeries.coeff_C, Polynomial.coeff_X]
      | succ m' =>
        cases m' with
        | zero => simp [PowerSeries.coeff_C, Polynomial.coeff_X]
        | succ m'' => simp [PowerSeries.coeff_C, Polynomial.coeff_X, show ¬(m'' + 2 ≤ 1) by omega]
    | succ N'' =>
      rw [show (PowerSeries.coeff (N'' + 1) (PowerSeries.C Polynomial.X) : Polynomial ℤ).coeff m = 0 by
            rw [PowerSeries.coeff_C, if_neg (by omega : ¬(N'' + 1 = 0)), Polynomial.coeff_zero]]
      by_cases h1 : m ≤ N'' + 2
      · rw [if_pos h1, PowerSeries.coeff_C]
        by_cases h0 : N'' + 2 - m = 0
        · rw [if_pos h0, Polynomial.coeff_X, if_neg (by omega : ¬(1 = m))]
        · rw [if_neg h0, Polynomial.coeff_zero]
      · rw [if_neg h1]

lemma shiftXQ_mul (f g : R) : shiftXQ (f * g) = shiftXQ f * shiftXQ g := by
  ext N m
  rw [coeff_shiftXQ, PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
  by_cases hle : m ≤ N
  · rw [if_pos hle, PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
    have hL : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (N - m),
          ((PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)).coeff m =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (N - m), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
          (PowerSeries.coeff p.1 f).coeff q.1 * (PowerSeries.coeff p.2 g).coeff q.2 :=
      Finset.sum_congr rfl fun _ _ => Polynomial.coeff_mul _ _ _
    have hR : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          ((PowerSeries.coeff p.1 (shiftXQ f) * PowerSeries.coeff p.2 (shiftXQ g))).coeff m =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
          (if q.1 ≤ p.1 then (PowerSeries.coeff (p.1 - q.1) f).coeff q.1 else 0) *
          (if q.2 ≤ p.2 then (PowerSeries.coeff (p.2 - q.2) g).coeff q.2 else 0) :=
      Finset.sum_congr rfl fun _ _ => by
        rw [Polynomial.coeff_mul]
        exact Finset.sum_congr rfl fun _ _ => by rw [coeff_shiftXQ, coeff_shiftXQ]
    rw [hL, hR, ← Finset.sum_product', ← Finset.sum_product']
    symm
    refine Finset.sum_bij_ne_zero (fun x _ _ => ((x.1.1 - x.2.1, x.1.2 - x.2.2), x.2)) ?_ ?_ ?_ ?_
    · intro ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ hx hne
      have h1 : m1 ≤ n1 := by by_contra h; simp [h] at hne
      have h2 : m2 ≤ n2 := by by_contra h; simp [h] at hne
      have hn : n1 + n2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hx).1
      have hm : m1 + m2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hx).2
      exact Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (show n1 - m1 + (n2 - m2) = N - m by omega), Finset.HasAntidiagonal.mem_antidiagonal.mpr hm⟩
    · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _ hne1 ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ _ hne2 heq
      have ha1 : b1 ≤ a1 := by by_contra h; simp [h] at hne1
      have ha2 : b2 ≤ a2 := by by_contra h; simp [h] at hne1
      have hc1 : d1 ≤ c1 := by by_contra h; simp [h] at hne2
      have hc2 : d2 ≤ c2 := by by_contra h; simp [h] at hne2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩
      subst e3; subst e4
      change b1 ≤ a1 at ha1; change b2 ≤ a2 at ha2
      change b1 ≤ c1 at hc1; change b2 ≤ c2 at hc2
      exact Prod.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega)) rfl
    · intro ⟨⟨a1, a2⟩, ⟨m1, m2⟩⟩ hx hne
      have ha : a1 + a2 = N - m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hx).1
      have hm : m1 + m2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_product.mp hx).2
      refine ⟨((a1 + m1, a2 + m2), (m1, m2)),
        Finset.mem_product.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (show a1 + m1 + (a2 + m2) = N by omega), Finset.HasAntidiagonal.mem_antidiagonal.mpr hm⟩,
        by simpa using hne, by simp⟩
    · intro ⟨⟨n1, n2⟩, ⟨m1, m2⟩⟩ _ hne
      have h1 : m1 ≤ n1 := by by_contra h; simp [h] at hne
      have h2 : m2 ≤ n2 := by by_contra h; simp [h] at hne
      simp [h1, h2]
  · rw [if_neg hle]; symm; rw [PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [coeff_shiftXQ, coeff_shiftXQ]
    by_cases h1 : q.1 ≤ p.1
    · rw [if_neg (show ¬ q.2 ≤ p.2 by omega), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma shiftXQ_pow (f : R) (n : ℕ) : shiftXQ (f ^ n) = shiftXQ f ^ n := by
  induction n with
  | zero => simp [shiftXQ_one]
  | succ n ih => rw [pow_succ, shiftXQ_mul, ih, pow_succ]

lemma shiftXQ_prod {ι : Type*} (s : Finset ι) (f : ι → R) :
    shiftXQ (∏ a ∈ s, f a) = ∏ a ∈ s, shiftXQ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftXQ_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, shiftXQ_mul, ih, Finset.prod_insert ha]

lemma shiftXQ_neg_one_pow (n : ℕ) : shiftXQ ((-1 : R) ^ n) = (-1 : R) ^ n := by
  induction n with
  | zero => simp [shiftXQ_one]
  | succ n ih => rw [pow_succ, shiftXQ_mul, ih, shiftXQ_neg, shiftXQ_one, ← pow_succ]

lemma shiftXQ_invOneSubQ (d : ℕ) (hd : 0 < d) : shiftXQ (invOneSubQ d) = invOneSubQ d := by
  ext N m; rw [coeff_shiftXQ, invOneSubQ, PowerSeries.coeff_mk]
  cases m with
  | zero => simp
  | succ m' =>
    by_cases h1 : m' + 1 ≤ N
    · rw [if_pos h1, PowerSeries.coeff_mk]
      by_cases h2 : d ∣ N - (m' + 1) <;> by_cases h3 : d ∣ N <;> simp [hd, h2, h3, Polynomial.coeff_one]
    · rw [if_neg h1, PowerSeries.coeff_mk]
      by_cases h3 : d ∣ N <;> simp [hd, h3, Polynomial.coeff_one]

lemma shiftXQ_qPochRInv (n : ℕ) : shiftXQ (qPochRInv n) = qPochRInv n := by
  unfold qPochRInv; rw [shiftXQ_prod]
  exact Finset.prod_congr rfl fun j _ => shiftXQ_invOneSubQ (j + 1) (by omega)

lemma shiftXQ_invOneSubXQ (d : ℕ) (hd : 0 < d) : shiftXQ (invOneSubXQ d) = invOneSubXQ (d + 1) := by
  ext N m; rw [coeff_shiftXQ, invOneSubXQ, invOneSubXQ, PowerSeries.coeff_mk]
  by_cases hle : m ≤ N
  · rw [if_pos hle, PowerSeries.coeff_mk]
    simp only [hd, show 0 < d + 1 by omega, and_true]
    by_cases h1 : d ∣ N - m
    · rw [if_pos h1, Polynomial.coeff_X_pow]
      by_cases h2 : (d + 1) ∣ N
      · rw [if_pos h2, Polynomial.coeff_X_pow]
        have hiff : m = (N - m) / d ↔ m = N / (d + 1) := by
          rcases h1 with ⟨k, hk⟩; rcases h2 with ⟨l, hl⟩
          rw [hk, hl, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ (by omega)]
          constructor
          · intro hm; have hN : N = d * k + k := by omega
            have hmul : (d + 1) * l = (d + 1) * k := by linarith
            have hkl : l = k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 1) hmul
            rw [hkl]; exact hm
          · intro hm; have hN : N - m = d * l := by rw [hl, hm]; zify [show l ≤ (d + 1) * l by nlinarith]; ring
            have hmul : d * l = d * k := by linarith
            have hkl : l = k := Nat.eq_of_mul_eq_mul_left hd hmul
            rw [← hkl]; exact hm
        by_cases hm : m = (N - m) / d
        · rw [if_pos hm, if_pos (hiff.mp hm)]
        · rw [if_neg hm, if_neg (fun h => hm (hiff.mpr h))]
      · rw [if_neg h2, Polynomial.coeff_zero]
        by_cases hm : m = (N - m) / d
        · exfalso; apply h2; rcases h1 with ⟨k, hk⟩
          rw [hk, Nat.mul_div_cancel_left _ hd] at hm
          exact ⟨k, by rw [Nat.add_mul, one_mul]; omega⟩
        · rw [if_neg hm]
    · rw [if_neg h1, Polynomial.coeff_zero]
      by_cases h2 : (d + 1) ∣ N
      · rw [if_pos h2, Polynomial.coeff_X_pow]
        by_cases hm : m = N / (d + 1)
        · exfalso; apply h1; rcases h2 with ⟨l, hl⟩
          rw [hl, Nat.mul_div_cancel_left _ (by omega)] at hm
          exact ⟨l, by rw [hl, hm]; zify [show l ≤ (d + 1) * l by nlinarith]; ring⟩
        · rw [if_neg hm]
      · rw [if_neg h2, Polynomial.coeff_zero]
  · rw [if_neg hle, PowerSeries.coeff_mk]
    simp only [show 0 < d + 1 by omega, and_true]
    by_cases h2 : (d + 1) ∣ N
    · rw [if_pos h2, Polynomial.coeff_X_pow, if_neg]
      have := Nat.div_le_self N (d + 1); omega
    · rw [if_neg h2, Polynomial.coeff_zero]

lemma shiftXQ_xPochTailInv (d : ℕ) (hd : 1 ≤ d) :
    shiftXQ (xPochTailInv d) = xPochTailInv (d + 1) := by
  ext N m
  rw [coeff_shiftXQ]
  by_cases hle : m ≤ N
  · rw [if_pos hle]
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff m) (coeff_xPochTailInv_eq hd (show N - m ≤ N by omega))
    rw [h1]
    have h2 : (PowerSeries.coeff N (shiftXQ (∏ j ∈ Finset.Icc d N, invOneSubXQ j))).coeff m =
        (PowerSeries.coeff (N - m) (∏ j ∈ Finset.Icc d N, invOneSubXQ j)).coeff m := by
      rw [coeff_shiftXQ, if_pos hle]
    rw [← h2, shiftXQ_prod]
    have hprod : (∏ j ∈ Finset.Icc d N, shiftXQ (invOneSubXQ j)) =
        ∏ j ∈ Finset.Icc (d + 1) (N + 1), invOneSubXQ j := by
      refine Finset.prod_bij (fun j _ => j + 1)
        (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun j hj => ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun j hj => shiftXQ_invOneSubXQ j (by simp only [Finset.mem_Icc] at hj; omega))
    rw [hprod, ← coeff_xPochTailInv_eq (by omega : 1 ≤ d + 1) (by omega : N ≤ N + 1)]
  · rw [if_neg hle]
    -- Also show `coeff N (xPochTailInv (d + 1))` has degree `≤ N`!
    symm
    have hdeg : ∀ (U : Finset ℕ), (∀ j ∈ U, 1 ≤ j) →
        ∀ k r : ℕ, k < r → (PowerSeries.coeff k (∏ j ∈ U, invOneSubXQ j)).coeff r = 0 := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => intro k r hk; cases k <;> simp [Polynomial.coeff_one, show r ≠ 0 by omega]
      | insert a U ha ihU =>
        intro k r hk
        rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        rw [invOneSubXQ, PowerSeries.coeff_mk]
        have ha1 := hU a (Finset.mem_insert_self _ _)
        by_cases hdiv : a ∣ p.1
        · rw [if_pos ⟨hdiv, by omega⟩, Polynomial.coeff_X_pow]
          by_cases hq1 : q.1 = p.1 / a
          · rw [if_pos hq1]
            have : q.1 ≤ p.1 := by rw [hq1]; exact Nat.div_le_self _ _
            rw [ihU (fun j hj => hU j (Finset.mem_insert_of_mem hj)) p.2 q.2 (by omega), mul_zero]
          · rw [if_neg hq1, zero_mul]
        · rw [if_neg (by simp [hdiv]), Polynomial.coeff_zero, zero_mul]
    rw [xPochTailInv, PowerSeries.coeff_mk]
    exact hdeg _ (fun j hj => by simp only [Finset.mem_Icc] at hj; omega) N m (by omega)

/-- Exponent `E(k, i, n) = k*n^2 + (k - i)*n + n*(n+1)/2 = symExp i (2k+1-i) n`. -/
def E_gordon (k i n : ℕ) : ℕ := k * n * n + (k - i) * n + n * (n + 1) / 2

lemma E_gordon_eq_symExp_pos (k i n : ℕ) (hik : i ≤ k) :
    E_gordon k i n = symExp i (2 * k + 1 - i) (n : ℤ) := by
  have h1 := symExp_coe i (2 * k + 1 - i) (n : ℤ)
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n |>.two_dvd)
  have h3 : (2 * k + 1 - i : ℕ) = 2 * (k : ℤ) + 1 - (i : ℤ) := by omega
  unfold E_gordon; zify [hik] at h2 ⊢; rw [h3] at h1; linarith

lemma E_gordon_add_eq_symExp_neg (k i n : ℕ) (hik : i ≤ k) :
    E_gordon k i n + i * (2 * n + 1) = symExp i (2 * k + 1 - i) (-(n + 1 : ℤ)) := by
  have h1 := symExp_coe i (2 * k + 1 - i) (-(n + 1 : ℤ))
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n |>.two_dvd)
  have h3 : (2 * k + 1 - i : ℕ) = 2 * (k : ℤ) + 1 - (i : ℤ) := by omega
  unfold E_gordon; zify [hik] at h2 ⊢; rw [h3] at h1; linarith

lemma E_gordon_ge_n (k i n : ℕ) (hk : 2 ≤ k) (hik : i ≤ k) : n ≤ E_gordon k i n := by
  unfold E_gordon
  have h1 : 2 * n ≤ n * (n + 1) := by
    cases n with | zero => simp | succ n' => nlinarith
  have : n ≤ n * (n + 1) / 2 := by omega
  omega

/-- Terms `u_{k,i}(n)` and `v_{k,i}(n)` of Andrews' series `J_{k,i}(x, q)`. -/
noncomputable def uTerm (k i n : ℕ) : R :=
  (-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n) * PowerSeries.X ^ E_gordon k i n *
    qPochRInv n * xPochTailInv (n + 1)

noncomputable def vTerm (k i n : ℕ) : R :=
  -((-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n + i) *
    PowerSeries.X ^ (E_gordon k i n + i * (2 * n + 1)) * qPochRInv n * xPochTailInv (n + 1))

/-- Andrews' series `J_{k,i}(x, q) = ∑_{n ≥ 0} (u_{k,i}(n) + v_{k,i}(n))` in `R`. -/
noncomputable def J_gordon (k i : ℕ) : R :=
  PowerSeries.mk fun N => PowerSeries.coeff N (∑ n ∈ Finset.range (N + 1), (uTerm k i n + vTerm k i n))

lemma coeff_uTerm_zero_of_lt {k i n N : ℕ} (hk : 2 ≤ k) (hik : i ≤ k) (h : N < n) :
    PowerSeries.coeff N (uTerm k i n) = 0 := by
  have he := E_gordon_ge_n k i n hk hik
  rw [uTerm, show (-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n) * PowerSeries.X ^ E_gordon k i n *
      qPochRInv n * xPochTailInv (n + 1) =
      PowerSeries.X ^ E_gordon k i n * ((-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n) *
      qPochRInv n * xPochTailInv (n + 1)) by ring,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

lemma coeff_vTerm_zero_of_lt {k i n N : ℕ} (hk : 2 ≤ k) (hik : i ≤ k) (h : N < n) :
    PowerSeries.coeff N (vTerm k i n) = 0 := by
  have he := E_gordon_ge_n k i n hk hik
  rw [vTerm, map_neg, show (-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n + i) *
      PowerSeries.X ^ (E_gordon k i n + i * (2 * n + 1)) * qPochRInv n * xPochTailInv (n + 1) =
      PowerSeries.X ^ (E_gordon k i n + i * (2 * n + 1)) *
      ((-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n + i) *
      qPochRInv n * xPochTailInv (n + 1)) by ring,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero]

lemma coeff_J_eq_sum {k i N M : ℕ} (hk : 2 ≤ k) (hik : i ≤ k) (hNM : N ≤ M) :
    PowerSeries.coeff N (J_gordon k i) =
    PowerSeries.coeff N (∑ n ∈ Finset.range (M + 1), (uTerm k i n + vTerm k i n)) := by
  rw [J_gordon, PowerSeries.coeff_mk, map_sum, map_sum]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => by
    rw [map_add, coeff_uTerm_zero_of_lt hk hik (by simp at hn; omega),
        coeff_vTerm_zero_of_lt hk hik (by simp at hn; omega), add_zero]

/-- Andrews identity 1: `J_{k,1}(x, q) = J_{k,k}(x * q, q)`. -/
lemma J_gordon_one (k : ℕ) (hk : 2 ≤ k) :
    J_gordon k 1 = shiftXQ (J_gordon k k) := by
  ext N m
  have hshift_u : ∀ n : ℕ, shiftXQ (uTerm k k n) =
      (-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * n) *
      PowerSeries.X ^ (E_gordon k k n + k * n) * qPochRInv n * xPochTailInv (n + 2) := fun n => by
    rw [uTerm, shiftXQ_mul, shiftXQ_mul, shiftXQ_mul, shiftXQ_mul, shiftXQ_neg_one_pow, shiftXQ_pow, shiftXQ_CX, shiftXQ_pow, shiftXQ_X, shiftXQ_qPochRInv, shiftXQ_xPochTailInv (n + 1) (by omega), mul_pow]
    have hpow : (PowerSeries.X : R) ^ (k * n) * PowerSeries.X ^ E_gordon k k n = PowerSeries.X ^ (E_gordon k k n + k * n) := by
      rw [← pow_add, add_comm]
    calc (-1 : R) ^ n * (PowerSeries.C Polynomial.X ^ (k * n) * PowerSeries.X ^ (k * n)) *
            PowerSeries.X ^ E_gordon k k n * qPochRInv n * xPochTailInv (n + 1 + 1)
        = (-1 : R) ^ n * PowerSeries.C Polynomial.X ^ (k * n) *
            (PowerSeries.X ^ (k * n) * PowerSeries.X ^ E_gordon k k n) * qPochRInv n * xPochTailInv (n + 2) := by ring
      _ = _ := by rw [hpow]
  have hshift_v : ∀ n : ℕ, shiftXQ (vTerm k k n) =
      -((-1 : R) ^ n * (PowerSeries.C Polynomial.X) ^ (k * (n + 1)) *
      PowerSeries.X ^ (E_gordon k k n + k * (2 * n + 1) + k * (n + 1)) *
      qPochRInv n * xPochTailInv (n + 2)) := fun n => by
    rw [vTerm, shiftXQ_neg, shiftXQ_mul, shiftXQ_mul, shiftXQ_mul, shiftXQ_mul, shiftXQ_neg_one_pow, shiftXQ_pow, shiftXQ_CX, shiftXQ_pow, shiftXQ_X, shiftXQ_qPochRInv, shiftXQ_xPochTailInv (n + 1) (by omega), mul_pow]
    rw [show k * n + k = k * (n + 1) by ring]
    ring_nf
  have h0 : uTerm k 1 0 + vTerm k 1 0 = shiftXQ (uTerm k k 0) := by
    rw [hshift_u 0]
    simp only [uTerm, vTerm, pow_zero, mul_zero, E_gordon, Nat.zero_add, zero_mul, Nat.zero_div,
      one_mul, mul_one, qPochRInv_zero, one_mul, pow_one,
      show 0 + 1 = 1 by rfl, show 0 + 2 = 2 by rfl]
    calc xPochTailInv 1 + -(PowerSeries.C Polynomial.X * PowerSeries.X * xPochTailInv 1)
        = (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 1) * xPochTailInv 1 := by ring
      _ = xPochTailInv 2 := mul_xPochTailInv 1 (by omega)
  have hstep : ∀ n : ℕ,
      uTerm k 1 (n + 1) + vTerm k 1 (n + 1) = shiftXQ (uTerm k k (n + 1)) + shiftXQ (vTerm k k n) := fun n => by
    rw [hshift_u (n + 1), hshift_v n]
    have hE1 : E_gordon k k (n + 1) + k * (n + 1) = E_gordon k 1 (n + 1) + (n + 1) := by
      unfold E_gordon; simp only [Nat.sub_self, zero_mul, add_zero]
      zify [show 1 ≤ k by omega]; ring
    have hE2 : E_gordon k k n + k * (2 * n + 1) + k * (n + 1) = E_gordon k 1 (n + 1) := by
      have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
        have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1) |>.two_dvd)
        have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n |>.two_dvd)
        have h3 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      unfold E_gordon; simp only [Nat.sub_self, zero_mul, add_zero]
      rw [htri]; set T := n * (n + 1) / 2
      zify [show 1 ≤ k by omega]; ring
    rw [uTerm, vTerm, hE1, ← hE2]
    have hq_inv : qPochRInv n = (1 - PowerSeries.X ^ (n + 1)) * qPochRInv (n + 1) :=
      (mul_qPochRInv_succ n).symm
    have hx_inv : xPochTailInv (n + 3) =
        (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ (n + 2)) * xPochTailInv (n + 2) :=
      (mul_xPochTailInv (n + 2) (by omega)).symm
    have hneg : (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) := by rw [pow_succ]; ring
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega, hx_inv, hq_inv, hneg]
    rw [pow_succ (PowerSeries.C Polynomial.X) (k * (n + 1)),
        pow_add (PowerSeries.X : R) (E_gordon k k n + k * (2 * n + 1) + k * (n + 1)) (1 * (2 * (n + 1) + 1)),
        pow_add (PowerSeries.X : R) (E_gordon k k n + k * (2 * n + 1) + k * (n + 1)) (n + 1),
        show 1 * (2 * (n + 1) + 1) = (n + 1) + (n + 2) by omega,
        pow_add (PowerSeries.X : R) (n + 1) (n + 2)]
    ring
  -- Sum up to `N + 1`!
  have hL : (PowerSeries.coeff N (J_gordon k 1)).coeff m =
      (PowerSeries.coeff N (∑ n ∈ Finset.range (N + 1), (uTerm k 1 n + vTerm k 1 n))).coeff m := by
    rw [J_gordon, PowerSeries.coeff_mk]
  have hR : (PowerSeries.coeff N (shiftXQ (J_gordon k k))).coeff m =
      (PowerSeries.coeff N (shiftXQ (∑ n ∈ Finset.range (N + 1), (uTerm k k n + vTerm k k n)))).coeff m := by
    rw [coeff_shiftXQ, coeff_shiftXQ]
    split_ifs with hle
    · rw [coeff_J_eq_sum hk le_rfl (by omega : N - m ≤ N)]
    · rfl
  rw [hL, hR]
  have hsum_eq : ∑ n ∈ Finset.range (N + 1), (uTerm k 1 n + vTerm k 1 n) =
      shiftXQ (∑ n ∈ Finset.range (N + 1), (uTerm k k n + vTerm k k n)) - shiftXQ (vTerm k k N) := by
    rw [show shiftXQ (∑ n ∈ Finset.range (N + 1), (uTerm k k n + vTerm k k n)) =
          ∑ n ∈ Finset.range (N + 1), (shiftXQ (uTerm k k n) + shiftXQ (vTerm k k n)) by
        clear hL hR; induction N + 1 with
        | zero => simp [show shiftXQ 0 = 0 by ext a b; simp [coeff_shiftXQ]]
        | succ t ih => rw [Finset.sum_range_succ, shiftXQ_add, shiftXQ_add, ih, Finset.sum_range_succ]]
    clear hL hR
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1), hstep N]
      rw [Finset.sum_range_succ]; ring
  rw [hsum_eq, map_sub, Polynomial.coeff_sub]
  -- Show `coeff N (shiftXQ (vTerm k k N)) = 0` since q-exp `≥ 2k + N > N`!
  have hv0 : PowerSeries.coeff N (shiftXQ (vTerm k k N)) = 0 := by
    ext r; rw [coeff_shiftXQ]
    split_ifs with hle
    · have hexp : N < E_gordon k k N + k * (2 * N + 1) := by
        have h1 := E_gordon_ge_n k k N hk le_rfl
        have h2 : 1 ≤ k * (2 * N + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      have : PowerSeries.coeff (N - r) (vTerm k k N) = 0 := by
        rw [vTerm, map_neg, show (-1 : R) ^ N * (PowerSeries.C Polynomial.X) ^ (k * N + k) *
            PowerSeries.X ^ (E_gordon k k N + k * (2 * N + 1)) * qPochRInv N * xPochTailInv (N + 1) =
            PowerSeries.X ^ (E_gordon k k N + k * (2 * N + 1)) *
            ((-1 : R) ^ N * (PowerSeries.C Polynomial.X) ^ (k * N + k) * qPochRInv N * xPochTailInv (N + 1)) by ring,
            PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero]
      rw [this, Polynomial.coeff_zero]
    · rfl
  rw [hv0, Polynomial.coeff_zero, sub_zero]

lemma coeff_CX_pow_mul (f : R) (k N m : ℕ) :
    (PowerSeries.coeff N ((PowerSeries.C Polynomial.X * PowerSeries.X) ^ k * f)).coeff m =
      if k ≤ N ∧ k ≤ m then (PowerSeries.coeff (N - k) f).coeff (m - k) else 0 := by
  rw [mul_pow, show PowerSeries.C Polynomial.X ^ k * PowerSeries.X ^ k * f =
        PowerSeries.X ^ k * (PowerSeries.C (Polynomial.X ^ k) * f) by rw [map_pow]; ring,
      PowerSeries.coeff_X_pow_mul']
  by_cases hN : k ≤ N
  · rw [if_pos hN, PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases hm : k ≤ m <;> simp [hN, hm]
  · simp [hN]

/-- Andrews identity 2: `J_{k,i}(x, q) - J_{k,i-1}(x, q) = (x*q)^(i-1) * J_{k,k-i+1}(x*q, q)` for `2 ≤ i ≤ k`. -/
lemma J_gordon_step (k i : ℕ) (hk : 2 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k) :
    J_gordon k i - J_gordon k (i - 1) =
    (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) * shiftXQ (J_gordon k (k - i + 1)) := by
  have hu0 : uTerm k i 0 - uTerm k (i - 1) 0 = 0 := by
    simp [uTerm, E_gordon]
  have hshift_u : ∀ n : ℕ,
      (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) * shiftXQ (uTerm k (k - i + 1) n) =
      vTerm k i n - vTerm k (i - 1) n := fun n => by
    have hE1 : E_gordon k (i - 1) n = E_gordon k i n + n := by
      unfold E_gordon; zify [show i - 1 ≤ k by omega, hik, show 1 ≤ i by omega]; ring
    have hE2 : (i - 1) + k * n + E_gordon k (k - i + 1) n = E_gordon k i n + (2 * i - 1) * n + (i - 1) := by
      unfold E_gordon; zify [show i - 1 ≤ k by omega, hik, show k - i + 1 ≤ k by omega, show 1 ≤ i by omega, show 1 ≤ 2 * i by omega]; ring
    have hE3 : E_gordon k i n + i * (2 * n + 1) = E_gordon k i n + (2 * i - 1) * n + (i - 1) + (n + 1) := by
      zify [show 1 ≤ i by omega, show 1 ≤ 2 * i by omega]; ring
    have hE4 : E_gordon k (i - 1) n + (i - 1) * (2 * n + 1) = E_gordon k i n + (2 * i - 1) * n + (i - 1) := by
      rw [hE1]; zify [show 1 ≤ i by omega, show 1 ≤ 2 * i by omega]; ring
    simp only [uTerm, shiftXQ_mul, shiftXQ_pow, shiftXQ_neg, shiftXQ_one, shiftXQ_CX, shiftXQ_X,
      shiftXQ_qPochRInv, shiftXQ_xPochTailInv (n + 1) (by omega), mul_pow, ← pow_mul, ← pow_add]
    rw [vTerm, vTerm, hE3, hE4, ← hE2, show n + 1 + 1 = n + 2 by omega]
    have hx := (mul_xPochTailInv (n + 1) (by omega)).symm
    rw [hx]
    have hkn : k * n + i = k * n + (i - 1) + 1 := by omega
    rw [hkn, show (PowerSeries.C Polynomial.X : R) ^ (k * n + (i - 1) + 1) =
          PowerSeries.C Polynomial.X * PowerSeries.C Polynomial.X ^ (i - 1) * PowerSeries.C Polynomial.X ^ (k * n) by
        rw [← pow_succ', ← pow_add]; congr 1; omega]
    ring
  have hshift_v : ∀ n : ℕ,
      (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) * shiftXQ (vTerm k (k - i + 1) n) =
      uTerm k i (n + 1) - uTerm k (i - 1) (n + 1) := fun n => by
    have hE1 : E_gordon k (i - 1) (n + 1) = E_gordon k i (n + 1) + (n + 1) := by
      unfold E_gordon; zify [show i - 1 ≤ k by omega, hik, show 1 ≤ i by omega]; ring
    have hE2 : (i - 1) + (k * n + (k - i + 1)) + E_gordon k (k - i + 1) n + (k - i + 1) * (2 * n + 1) =
        E_gordon k i (n + 1) := by
      have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
        have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1) |>.two_dvd)
        have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n |>.two_dvd)
        have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
        omega
      unfold E_gordon
      have hk1 : k - (k - i + 1) = i - 1 := by omega
      rw [hk1, htri]
      zify [show i - 1 ≤ k by omega, hik, show 1 ≤ i by omega]
      ring
    rw [vTerm, shiftXQ_neg, shiftXQ_mul, shiftXQ_mul, shiftXQ_mul, shiftXQ_mul, shiftXQ_neg_one_pow,
        shiftXQ_pow, shiftXQ_CX, shiftXQ_pow, shiftXQ_X, shiftXQ_qPochRInv,
        shiftXQ_xPochTailInv (n + 1) (by omega), mul_pow, mul_pow, show n + 1 + 1 = n + 2 by omega]
    have hC1 : (PowerSeries.C Polynomial.X : R) ^ (i - 1) * PowerSeries.C Polynomial.X ^ (k * n + (k - i + 1)) =
        PowerSeries.C Polynomial.X ^ (k * (n + 1)) := by
      rw [← pow_add]; congr 1; zify [show 1 ≤ i by omega, hik]; ring
    have hX1 : (PowerSeries.X : R) ^ (i - 1) * (PowerSeries.X ^ (k * n + (k - i + 1)) *
        PowerSeries.X ^ (E_gordon k (k - i + 1) n + (k - i + 1) * (2 * n + 1))) =
        PowerSeries.X ^ (E_gordon k i (n + 1)) := by
      rw [← pow_add, ← pow_add, ← hE2]; congr 1; omega
    have hq := (mul_qPochRInv_succ n).symm
    have hneg : (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) := by rw [pow_succ]; ring
    calc (PowerSeries.C Polynomial.X : R) ^ (i - 1) * PowerSeries.X ^ (i - 1) *
            -((-1 : R) ^ n * (PowerSeries.C Polynomial.X ^ (k * n + (k - i + 1)) *
              PowerSeries.X ^ (k * n + (k - i + 1))) *
              PowerSeries.X ^ (E_gordon k (k - i + 1) n + (k - i + 1) * (2 * n + 1)) *
              qPochRInv n * xPochTailInv (n + 2))
        = (-((-1 : R) ^ n)) *
            (PowerSeries.C Polynomial.X ^ (i - 1) * PowerSeries.C Polynomial.X ^ (k * n + (k - i + 1))) *
            (PowerSeries.X ^ (i - 1) * (PowerSeries.X ^ (k * n + (k - i + 1)) *
              PowerSeries.X ^ (E_gordon k (k - i + 1) n + (k - i + 1) * (2 * n + 1)))) *
            qPochRInv n * xPochTailInv (n + 2) := by ring
      _ = (-1 : R) ^ (n + 1) * PowerSeries.C Polynomial.X ^ (k * (n + 1)) *
            PowerSeries.X ^ (E_gordon k i (n + 1)) * ((1 - PowerSeries.X ^ (n + 1)) * qPochRInv (n + 1)) *
            xPochTailInv (n + 2) := by rw [← hneg, hC1, hX1, hq]
      _ = uTerm k i (n + 1) - uTerm k (i - 1) (n + 1) := by
          rw [uTerm, uTerm, hE1, pow_add (PowerSeries.X : R) (E_gordon k i (n + 1)) (n + 1),
              show n + 1 + 1 = n + 2 by omega]; ring
  ext N m
  have hsum_eq : ∑ n ∈ Finset.range (N + 1), ((uTerm k i n + vTerm k i n) - (uTerm k (i - 1) n + vTerm k (i - 1) n)) =
      (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
        shiftXQ (∑ n ∈ Finset.range (N + 1), (uTerm k (k - i + 1) n + vTerm k (k - i + 1) n)) -
      (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) * shiftXQ (vTerm k (k - i + 1) N) := by
    rw [show shiftXQ (∑ n ∈ Finset.range (N + 1), (uTerm k (k - i + 1) n + vTerm k (k - i + 1) n)) =
          ∑ n ∈ Finset.range (N + 1), (shiftXQ (uTerm k (k - i + 1) n) + shiftXQ (vTerm k (k - i + 1) n)) by
        induction N + 1 with
        | zero => ext a b; simp [coeff_shiftXQ]
        | succ t ih => rw [Finset.sum_range_succ, shiftXQ_add, shiftXQ_add, ih, Finset.sum_range_succ]]
    rw [Finset.mul_sum]
    induction N with
    | zero =>
      rw [Finset.sum_range_one, Finset.sum_range_one, mul_add, hshift_u 0]
      linear_combination hu0
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1), mul_add, hshift_u (N + 1), hshift_v N]
      ring
  have hL : (PowerSeries.coeff N (J_gordon k i - J_gordon k (i - 1))).coeff m =
      (PowerSeries.coeff N (∑ n ∈ Finset.range (N + 1),
        ((uTerm k i n + vTerm k i n) - (uTerm k (i - 1) n + vTerm k (i - 1) n)))).coeff m := by
    rw [map_sub, J_gordon, J_gordon, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ← map_sub, Finset.sum_sub_distrib]
  have hR : (PowerSeries.coeff N ((PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
        shiftXQ (J_gordon k (k - i + 1)))).coeff m =
      (PowerSeries.coeff N ((PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
        shiftXQ (∑ n ∈ Finset.range (N + 1), (uTerm k (k - i + 1) n + vTerm k (k - i + 1) n)))).coeff m := by
    rw [coeff_CX_pow_mul, coeff_CX_pow_mul]
    split_ifs with hle
    · rw [coeff_shiftXQ, coeff_shiftXQ]
      split_ifs with hle2
      · rw [coeff_J_eq_sum hk (by omega) (by omega : N - (i - 1) - (m - (i - 1)) ≤ N)]
      · rfl
    · rfl
  rw [hL, hR, hsum_eq, map_sub, Polynomial.coeff_sub]
  have hv0 : PowerSeries.coeff N ((PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
      shiftXQ (vTerm k (k - i + 1) N)) = 0 := by
    ext r
    rw [coeff_CX_pow_mul, Polynomial.coeff_zero]
    split_ifs with hle
    · rw [coeff_shiftXQ]
      split_ifs with hle3
      · have hexp : N < E_gordon k (k - i + 1) N + (k - i + 1) * (2 * N + 1) := by
          have h1 := E_gordon_ge_n k (k - i + 1) N hk (by omega)
          have h2 : 1 ≤ (k - i + 1) * (2 * N + 1) := Nat.mul_pos (by omega) (by omega)
          omega
        rw [vTerm, map_neg, show (-1 : R) ^ N * (PowerSeries.C Polynomial.X) ^ (k * N + (k - i + 1)) *
            PowerSeries.X ^ (E_gordon k (k - i + 1) N + (k - i + 1) * (2 * N + 1)) *
            qPochRInv N * xPochTailInv (N + 1) =
            PowerSeries.X ^ (E_gordon k (k - i + 1) N + (k - i + 1) * (2 * N + 1)) *
            ((-1 : R) ^ N * (PowerSeries.C Polynomial.X) ^ (k * N + (k - i + 1)) *
            qPochRInv N * xPochTailInv (N + 1)) by ring,
            PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero, Polynomial.coeff_zero]
      · rfl
    · rfl
  rw [hv0, Polynomial.coeff_zero, sub_zero]

/-- Constant-in-`x` coefficient of `J_{k,i}` is `1` at `q^0` and `0` at `q^N` for `N ≥ 1`. -/
lemma coeff_J_x_zero (k i N : ℕ) (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (PowerSeries.coeff N (J_gordon k i)).coeff 0 = if N = 0 then 1 else 0 := by
  rw [J_gordon, PowerSeries.coeff_mk, map_sum, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp only [uTerm, vTerm, map_add, pow_zero, mul_zero, E_gordon, zero_mul, Nat.zero_add,
      Nat.zero_div, one_mul, mul_one, qPochRInv_zero, map_neg]
    have hv : (PowerSeries.coeff N (PowerSeries.C Polynomial.X ^ i * PowerSeries.X ^ i * xPochTailInv 1)).coeff 0 = 0 := by
      rw [← map_pow, mul_comm (PowerSeries.C _), mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      · rfl
    have hu : (PowerSeries.coeff N (xPochTailInv 1)).coeff 0 = if N = 0 then 1 else 0 := by
      rw [xPochTailInv, PowerSeries.coeff_mk]
      suffices ∀ (U : Finset ℕ), (∀ j ∈ U, 1 ≤ j) → ∀ (M : ℕ),
          (PowerSeries.coeff M (∏ j ∈ U, invOneSubXQ j)).coeff 0 = if M = 0 then 1 else 0 by
        exact this _ (fun j hj => (Finset.mem_Icc.mp hj).1) N
      intro U
      induction U using Finset.induction_on with
      | empty => intro _ M; cases M <;> simp [PowerSeries.coeff_one, Polynomial.coeff_one]
      | insert a U ha ihU =>
        intro hU M
        rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Polynomial.finset_sum_coeff]
        rw [Finset.sum_eq_single (0, M)]
        · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          rw [invOneSubXQ, PowerSeries.coeff_mk, if_pos ⟨dvd_zero a, by have := hU a (Finset.mem_insert_self _ _); omega⟩,
              Nat.zero_div, pow_zero, Polynomial.coeff_one_zero, one_mul]
          exact ihU (fun j hj => hU j (Finset.mem_insert_of_mem hj)) M
        · intro p hp hne
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1_pos : 0 < p.1 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          simp only [invOneSubXQ, PowerSeries.coeff_mk]
          have ha1 := hU a (Finset.mem_insert_self _ _)
          by_cases hd : a ∣ p.1
          · rw [if_pos ⟨hd, by omega⟩, Polynomial.coeff_X_pow,
                if_neg (by have := Nat.div_pos (Nat.le_of_dvd hp1_pos hd) (by omega); omega), zero_mul]
          · rw [if_neg (by simp [hd]), Polynomial.coeff_zero, zero_mul]
        · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_neg, hv, neg_zero, add_zero, hu]
  · intro n _ hn
    have hpos : 1 ≤ k * n := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hn)
    rw [uTerm, vTerm, map_add, map_neg]
    have hzero : ∀ (a b : ℕ), 1 ≤ a →
        (PowerSeries.coeff N (PowerSeries.C Polynomial.X ^ a * PowerSeries.X ^ b *
          (qPochRInv n * xPochTailInv (n + 1)))).coeff 0 = 0 := fun a b ha => by
      rw [← map_pow, mul_comm (PowerSeries.C _), mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      · rfl
    have h1 := hzero (k * n) (E_gordon k i n) hpos
    have h2 := hzero (k * n + i) (E_gordon k i n + i * (2 * n + 1)) (by omega)
    rw [show (-1 : R) ^ n * PowerSeries.C Polynomial.X ^ (k * n) * PowerSeries.X ^ E_gordon k i n *
          qPochRInv n * xPochTailInv (n + 1) =
          (-1 : R) ^ n * (PowerSeries.C Polynomial.X ^ (k * n) * PowerSeries.X ^ E_gordon k i n *
          (qPochRInv n * xPochTailInv (n + 1))) by ring,
        show (-1 : R) ^ n * PowerSeries.C Polynomial.X ^ (k * n + i) *
          PowerSeries.X ^ (E_gordon k i n + i * (2 * n + 1)) * qPochRInv n * xPochTailInv (n + 1) =
          (-1 : R) ^ n * (PowerSeries.C Polynomial.X ^ (k * n + i) *
          PowerSeries.X ^ (E_gordon k i n + i * (2 * n + 1)) * (qPochRInv n * xPochTailInv (n + 1))) by ring]
    simp [show ∀ f : R, (PowerSeries.coeff N ((-1 : R) ^ n * f)).coeff 0 = (-1 : ℤ) ^ n * (PowerSeries.coeff N f).coeff 0 by
      intro f; rw [show (-1 : R) ^ n = PowerSeries.C ((-1 : Polynomial ℤ) ^ n) by simp, PowerSeries.coeff_C_mul,
        show (-1 : Polynomial ℤ) ^ n = Polynomial.C ((-1 : ℤ) ^ n) by simp, Polynomial.coeff_C_mul], h1, h2]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-- `gB r i` equals `J_gordon r i` identically in `R`! -/
lemma gB_eq_J_gordon (r i : ℕ) (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    gB r i = J_gordon r i := by
  ext N m
  induction N using Nat.strongRecOn generalizing i m with
  | _ N ih =>
    cases N with
    | zero =>
      rw [gB, PowerSeries.coeff_mk, Finset.range_one, Finset.sum_singleton, Polynomial.monomial_zero_left,
          bGen_zero_zero, Nat.cast_one, coeff_J_eq_sum hr hir le_rfl]
      simp only [Finset.range_one, Finset.sum_singleton, uTerm, vTerm, pow_zero, mul_zero,
        E_gordon, zero_mul, Nat.zero_add, Nat.zero_div, one_mul, mul_one, qPochRInv_zero]
      have hv : PowerSeries.coeff 0 (PowerSeries.C Polynomial.X ^ i * PowerSeries.X ^ i * xPochTailInv 1) = 0 := by
        rw [← map_pow, mul_comm (PowerSeries.C _), mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      simp [hv, xPochTailInv, PowerSeries.coeff_mk, Polynomial.coeff_one]
      rw [zero_pow (by omega : i ≠ 0), mul_zero, Polynomial.coeff_zero]
    | succ N' =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [gB, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff,
            Finset.sum_eq_single 0 (fun k _ hk => by simp [Polynomial.coeff_monomial, hk]) (by simp),
            Polynomial.coeff_monomial_same, bGen_zero_pos _ _ _ (by omega), Nat.cast_zero,
            coeff_J_x_zero r i (N' + 1) hr hi1 hir, if_neg (by omega)]
      · induction i generalizing m with
        | zero => omega
        | succ i' ihi =>
          cases i' with
          | zero =>
            have h1 := congrArg (fun f : R => (PowerSeries.coeff (N' + 1) f).coeff m) (J_gordon_one r hr)
            rw [coeff_shiftXQ] at h1
            rw [h1, gB, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff]
            by_cases hle : m ≤ N' + 1
            · rw [if_pos hle, Finset.sum_eq_single m (fun k _ hk => by simp [Polynomial.coeff_monomial, hk])
                    (fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0),
                  Polynomial.coeff_monomial_same, bGen_one_eq r m (N' + 1) hr hle]
              have hrec := @ih (N' + 1 - m) (by omega) r (by omega) le_rfl m
              rw [gB, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff] at hrec
              by_cases hlm : m ≤ N' + 1 - m
              · rw [Finset.sum_eq_single m (fun k _ hk => by simp [Polynomial.coeff_monomial, hk])
                      (fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0),
                    Polynomial.coeff_monomial_same] at hrec
                exact hrec
              · rw [bGen_gt _ _ _ _ (by omega), Nat.cast_zero]
                rw [Finset.sum_eq_zero (fun k hk => by simp [Polynomial.coeff_monomial, show k ≠ m by have := Finset.mem_range.mp hk; omega])] at hrec
                exact hrec
            · rw [if_neg hle, Finset.sum_eq_zero (fun k hk => by simp [Polynomial.coeff_monomial, show k ≠ m by have := Finset.mem_range.mp hk; omega])]
          | succ i'' =>
            have hstep := congrArg (fun f : R => (PowerSeries.coeff (N' + 1) f).coeff m)
              (J_gordon_step r (i'' + 2) hr (by omega) hir)
            rw [map_sub, Polynomial.coeff_sub] at hstep
            have hJeq : (PowerSeries.coeff (N' + 1) (J_gordon r (i'' + 2))).coeff m =
                (PowerSeries.coeff (N' + 1) (J_gordon r (i'' + 1))).coeff m +
                (PowerSeries.coeff (N' + 1) ((PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i'' + 1) *
                  shiftXQ (J_gordon r (r - (i'' + 2) + 1)))).coeff m := by
              have : (i'' + 2) - 1 = i'' + 1 := by omega
              rw [this] at hstep; linarith
            rw [show i'' + 1 + 1 = i'' + 2 by omega, hJeq]
            have hprev := ihi (by omega) (by omega) m hm0
            rw [gB, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff] at hprev ⊢
            by_cases hle : m ≤ N' + 1
            · rw [Finset.sum_eq_single m (fun k _ hk => by simp [Polynomial.coeff_monomial, hk])
                    (fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0),
                  Polynomial.coeff_monomial_same,
                  bGen_step_eq r (i'' + 2) m (N' + 1) hr (by omega) hir, Nat.cast_add]
              have hprev' : (bGen r (i'' + 1) m (N' + 1) : ℤ) =
                  (PowerSeries.coeff (N' + 1) (J_gordon r (i'' + 1))).coeff m := by
                rw [Finset.sum_eq_single m (fun k _ hk => by simp [Polynomial.coeff_monomial, hk])
                      (fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0),
                    Polynomial.coeff_monomial_same] at hprev
                exact hprev
              rw [show i'' + 2 - 1 = i'' + 1 by rfl, hprev']; congr 1
              rw [coeff_CX_pow_mul]
              by_cases hc : i'' + 1 ≤ m
              · rw [if_pos ⟨hc, hle⟩, if_pos ⟨by omega, hc⟩, coeff_shiftXQ, if_pos (by omega)]
                have hrec := @ih (N' + 1 - m) (by omega) (r - (i'' + 2) + 1) (by omega) (by omega) (m - (i'' + 1))
                rw [gB, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff] at hrec
                rw [show N' + 1 - (i'' + 1) - (m - (i'' + 1)) = N' + 1 - m by omega]
                by_cases hlm : m - (i'' + 1) ≤ N' + 1 - m
                · rw [Finset.sum_eq_single (m - (i'' + 1)) (fun k _ hk => by simp [Polynomial.coeff_monomial, hk])
                        (fun h0 => absurd (Finset.mem_range.mpr (by omega)) h0),
                      Polynomial.coeff_monomial_same] at hrec
                  exact hrec
                · rw [bGen_gt _ _ _ _ (by omega), Nat.cast_zero]
                  rw [Finset.sum_eq_zero (fun k hk => by simp [Polynomial.coeff_monomial, show k ≠ m - (i'' + 1) by have := Finset.mem_range.mp hk; omega])] at hrec
                  exact hrec
              · rw [if_neg (by omega), if_neg (by omega)]; exact Nat.cast_zero
            · rw [Finset.sum_eq_zero (fun k hk => by simp [Polynomial.coeff_monomial, show k ≠ m by have := Finset.mem_range.mp hk; omega])]
              rw [Finset.sum_eq_zero (fun k hk => by simp [Polynomial.coeff_monomial, show k ≠ m by have := Finset.mem_range.mp hk; omega])] at hprev
              rw [← hprev, zero_add, coeff_CX_pow_mul]
              split_ifs with h1
              · rw [coeff_shiftXQ, if_neg (by omega)]
              · rfl

/-- Evaluation at `x = 1`: `R →+* PowerSeries ℤ`. -/
noncomputable def eval1 : R →+* PowerSeries ℤ := PowerSeries.map (Polynomial.evalRingHom 1)

lemma eval1_gB (r i d : ℕ) : PowerSeries.coeff d (eval1 (gB r i)) = (B r i d : ℤ) := by
  rw [eval1, PowerSeries.coeff_map, gB, PowerSeries.coeff_mk, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  rw [← Nat.cast_sum]; norm_cast
  have hB : B r i d = ∑ m ∈ Finset.range (d + 1), bGen r i m d := by
    simp_rw [bGen_eq_card_setB]
    rw [show B r i d = ((allDescPos d).filter (fun l => isGordonB r i l)).card from
      card_filter_partition_eq
        (fun p => isGordonB r i (partsDesc p))
        (fun l => isGordonB r i l)
        (fun _ => Iff.rfl) _ (fun l => by simp [mem_allDescPos]; tauto)]
    have hunion : (allDescPos d).filter (fun l => isGordonB r i l) =
        (Finset.range (d + 1)).biUnion (fun m => setB r i m d) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, setB]
      constructor
      · rintro ⟨ha, hg⟩
        have hlen := length_le_sum_of_pos (mem_allDescPos.mp ha).1.2
        rw [(mem_allDescPos.mp ha).2] at hlen
        exact ⟨l.length, by omega, ha, rfl, hg⟩
      · rintro ⟨_, _, ha, _, hg⟩; exact ⟨ha, hg⟩
    rw [hunion, Finset.card_biUnion fun m1 _ m2 _ hne => Finset.disjoint_left.mpr fun l h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)]
  exact hB.symm

/-- Full Gordon's identities (`Theorem 2.1`): `B r i n = A r i n` for all `r ≥ 2, 1 ≤ i ≤ r, n ≥ 0`. -/
theorem gordon_B_eq_A (r i n : ℕ) (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    B r i n = A r i n := by
  let q0 := 2 * r + 1
  let S0 := (Finset.Icc 1 n).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i)
  let Scomp := (Finset.Icc 1 n).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i)
  have hS_dis : Disjoint S0 Scomp := Finset.disjoint_left.mpr fun s h1 h2 => by
    have p1 := (Finset.mem_filter.mp h1).2; have p2 := (Finset.mem_filter.mp h2).2; tauto
  have hS_union : S0 ∪ Scomp = Finset.Icc 1 n := by
    ext s; simp only [Finset.mem_union, S0, Scomp, Finset.mem_filter]; tauto
  have hP_eq : prodOneSub S0 * prodOneSub Scomp = prodOneSub (Finset.Icc 1 n) := by
    unfold prodOneSub; rw [← Finset.prod_union hS_dis, hS_union]
  -- Key congruence: for all `d ≤ n`, `coeff d (prodOneSub (Icc 1 n) * eval1 (J_gordon r i)) = coeff d (prodOneSub S0)`!
  have hkey : ∀ d ≤ n,
      PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * eval1 (J_gordon r i)) =
      PowerSeries.coeff d (prodOneSub S0) := by
    intro d hd
    have hRHS := jtp_gordon r i d hr hi1 hir
    have hS0_eq : PowerSeries.coeff d (prodOneSub S0) =
        PowerSeries.coeff d (prodOneSub ((Finset.Icc 1 d).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i))) := by
      unfold prodOneSub
      have hsp : S0 = (Finset.Icc 1 d).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i) ∪
          (Finset.Icc (d + 1) n).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i) := by
        ext s; simp only [S0, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
      have hdis : Disjoint ((Finset.Icc 1 d).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i))
          ((Finset.Icc (d + 1) n).filter (fun s => s % q0 = 0 ∨ s % q0 = i ∨ s % q0 = q0 - i)) :=
        Finset.disjoint_left.mpr fun s h1 h2 => by simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
      rw [hsp, Finset.prod_union hdis]
      suffices ∀ (U : Finset ℕ), (∀ s ∈ U, d < s) →
          ∀ (f : PowerSeries ℤ), PowerSeries.coeff d (f * ∏ s ∈ U, (1 - PowerSeries.X ^ s)) = PowerSeries.coeff d f by
        exact this _ (fun s hs => by simp only [Finset.mem_filter, Finset.mem_Icc] at hs; omega) _
      intro U hU
      induction U using Finset.induction_on with
      | empty => intro f; simp
      | insert a U ha ihU =>
        intro f; rw [Finset.prod_insert ha, mul_comm (1 - PowerSeries.X ^ a), ← mul_assoc,
          mul_sub, mul_one, map_sub,
          PowerSeries.coeff_mul_X_pow', if_neg (by have := hU a (Finset.mem_insert_self _ _); omega), sub_zero,
          ihU (fun s hs => hU s (Finset.mem_insert_of_mem hs)) f]
    rw [hS0_eq, hRHS]
    -- Compute LHS: `prodOneSub (Icc 1 n) * eval1 (uTerm r i k)` = `(-1)^k X^{E_gordon r i k}` mod `X^{d+1}`!
    have hcoeff_J : PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * eval1 (J_gordon r i)) =
        PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) *
          ∑ k ∈ Finset.range (d + 1), (eval1 (uTerm r i k) + eval1 (vTerm r i k))) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      congr 1
      rw [eval1, PowerSeries.coeff_map, coeff_J_eq_sum hr hir (by omega : p.2 ≤ d),
          map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [eval1, PowerSeries.coeff_map]
    have hcancel : ∀ k ≤ d, ∀ e : ℕ,
        PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) *
          (PowerSeries.X ^ e * eval1 (qPochRInv k * xPochTailInv (k + 1)))) =
        if e = d then 1 else 0 := by
      intro k hk e
      have heval_q : eval1 (qPochRInv k) = prodInvOneSub (Finset.Icc 1 k) := by
        unfold qPochRInv prodInvOneSub eval1
        rw [map_prod]
        refine Finset.prod_bij (fun j _ => j + 1)
          (fun j hj => by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨j - 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
          (fun j _ => by ext t; simp [invOneSubQ, invOneSub, PowerSeries.coeff_map, PowerSeries.coeff_mk])
      have heval_x : ∀ t ≤ d, PowerSeries.coeff t (eval1 (xPochTailInv (k + 1))) =
          PowerSeries.coeff t (prodInvOneSub (Finset.Icc (k + 1) n)) := fun t ht => by
        rw [eval1, PowerSeries.coeff_map, coeff_xPochTailInv_eq (by omega) (by omega : t ≤ n),
            ← PowerSeries.coeff_map, map_prod]
        congr 1; unfold prodInvOneSub
        exact Finset.prod_congr rfl fun j _ => by
          ext u; simp [invOneSubXQ, invOneSub, PowerSeries.coeff_map, PowerSeries.coeff_mk]; split_ifs <;> simp
      have hprod_id : prodOneSub (Finset.Icc 1 n) *
          (prodInvOneSub (Finset.Icc 1 k) * prodInvOneSub (Finset.Icc (k + 1) n)) = 1 := by
        have hdis : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) :=
          Finset.disjoint_left.mpr fun j h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
        have hun : Finset.Icc 1 k ∪ Finset.Icc (k + 1) n = Finset.Icc 1 n := by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [show prodInvOneSub (Finset.Icc 1 k) * prodInvOneSub (Finset.Icc (k + 1) n) =
              prodInvOneSub (Finset.Icc 1 n) by unfold prodInvOneSub; rw [← Finset.prod_union hdis, hun]]
        exact prodOneSub_mul_prodInvOneSub _ (by simp)
      rw [mul_comm (PowerSeries.X ^ e), ← mul_assoc, mul_comm _ (PowerSeries.X ^ e), PowerSeries.coeff_X_pow_mul']
      by_cases hed : e ≤ d
      · rw [if_pos hed]
        have heq_c : PowerSeries.coeff (d - e) (prodOneSub (Finset.Icc 1 n) *
            eval1 (qPochRInv k * xPochTailInv (k + 1))) =
            PowerSeries.coeff (d - e) (prodOneSub (Finset.Icc 1 n) *
              (prodInvOneSub (Finset.Icc 1 k) * prodInvOneSub (Finset.Icc (k + 1) n))) := by
          rw [show eval1 (qPochRInv k * xPochTailInv (k + 1)) = eval1 (qPochRInv k) * eval1 (xPochTailInv (k + 1)) from map_mul eval1 _ _, heval_q, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => by
            have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            congr 1; rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            exact Finset.sum_congr rfl fun q hq => by
              have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
              congr 1; exact heval_x q.2 (by omega)
        rw [heq_c, hprod_id, PowerSeries.coeff_one]
        by_cases h0 : d - e = 0
        · simp [h0, show e = d by omega]
        · simp [h0, show e ≠ d by omega]
      · rw [if_neg hed, if_neg (by omega)]
    rw [hcoeff_J, Finset.mul_sum, map_sum]
    have hterm : ∀ k ∈ Finset.range (d + 1),
        PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * (eval1 (uTerm r i k) + eval1 (vTerm r i k))) =
        (if E_gordon r i k = d then (-1 : ℤ) ^ k else 0) +
        (if E_gordon r i k + i * (2 * k + 1) = d then (-1 : ℤ) ^ (k + 1) else 0) := fun k hk => by
      have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
      have hu : PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * eval1 (uTerm r i k)) =
          if E_gordon r i k = d then (-1 : ℤ) ^ k else 0 := by
        rw [uTerm, show eval1 ((-1 : R) ^ k * PowerSeries.C Polynomial.X ^ (r * k) *
              PowerSeries.X ^ E_gordon r i k * qPochRInv k * xPochTailInv (k + 1)) =
              PowerSeries.C ((-1 : ℤ) ^ k) *
              (PowerSeries.X ^ E_gordon r i k * eval1 (qPochRInv k * xPochTailInv (k + 1))) by
            simp [eval1, map_mul, map_pow]; ring,
            mul_comm (prodOneSub _), mul_assoc, mul_comm _ (prodOneSub _), PowerSeries.coeff_C_mul,
            hcancel k hkd (E_gordon r i k)]
        split_ifs <;> simp
      have hv : PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * eval1 (vTerm r i k)) =
          if E_gordon r i k + i * (2 * k + 1) = d then (-1 : ℤ) ^ (k + 1) else 0 := by
        rw [vTerm, map_neg, mul_neg, map_neg,
            show eval1 ((-1 : R) ^ k * PowerSeries.C Polynomial.X ^ (r * k + i) *
              PowerSeries.X ^ (E_gordon r i k + i * (2 * k + 1)) * qPochRInv k * xPochTailInv (k + 1)) =
              PowerSeries.C ((-1 : ℤ) ^ k) *
              (PowerSeries.X ^ (E_gordon r i k + i * (2 * k + 1)) * eval1 (qPochRInv k * xPochTailInv (k + 1))) by
            simp [eval1, map_mul, map_pow]; ring,
            mul_comm (prodOneSub _), mul_assoc, mul_comm _ (prodOneSub _), PowerSeries.coeff_C_mul,
            hcancel k hkd (E_gordon r i k + i * (2 * k + 1))]
        split_ifs <;> simp [pow_succ]
      rw [mul_add, map_add, hu, hv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Match `∑_{k ∈ range (d+1)} (pos k + neg k)` with `∑_{m ∈ Icc (-d) d}`!
    have hsp : Finset.Icc (-(d : ℤ)) (d : ℤ) =
        ((Finset.range (d + 1)).image fun k : ℕ => (k : ℤ)) ∪
        ((Finset.range d).image fun k : ℕ => -((k + 1 : ℕ) : ℤ)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        by_cases h0 : 0 ≤ m
        · left; exact ⟨m.toNat, by omega, by omega⟩
        · right; exact ⟨(-m - 1).toNat, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdis : Disjoint ((Finset.range (d + 1)).image fun k : ℕ => (k : ℤ))
        ((Finset.range d).image fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
      Finset.disjoint_left.mpr fun m h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩; omega
    rw [hsp, Finset.sum_union hdis,
        Finset.sum_image (fun _ _ _ _ h => by omega),
        Finset.sum_image (fun _ _ _ _ h => by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by
        rw [← E_gordon_eq_symExp_pos r i k hir]; simp
    · rw [Finset.sum_range_succ]
      have hlast : E_gordon r i d + i * (2 * d + 1) ≠ d := by
        have h1 := E_gordon_ge_n r i d hr hir
        have h2 : 1 ≤ i * (2 * d + 1) := Nat.mul_pos hi1 (by omega)
        omega
      rw [if_neg hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ => by
        rw [E_gordon_add_eq_symExp_neg r i k hir]
        have heq_m : -((k + 1 : ℕ) : ℤ) = -(k + 1 : ℤ) := by push_cast; ring
        rw [heq_m, show (-(k + 1 : ℤ)).natAbs = k + 1 by omega]
  -- Cancel `prodOneSub (Icc 1 n)` from `prodOneSub (Icc 1 n) * (eval1 (gB r i) - gA r i) ≡ 0 (mod X^(n+1))`!
  have hzero_prod : ∀ d ≤ n,
      PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * (eval1 (gB r i) - gA r i)) = 0 := by
    intro d hd
    rw [mul_sub, map_sub, gB_eq_J_gordon r i hr hi1 hir, hkey d hd]
    have hgA_c : PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * gA r i) =
        PowerSeries.coeff d (prodOneSub S0) := by
      have hcomp_eq : ∀ t ≤ n, PowerSeries.coeff t (gA r i) =
          PowerSeries.coeff t (prodInvOneSub Scomp) := fun t ht => by
        rw [gA, PowerSeries.coeff_mk]
        have hsp : Scomp = ((Finset.Icc 1 t).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i)) ∪
            ((Finset.Icc (t + 1) n).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i)) := by
          ext s; simp only [Scomp, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
        have hdis : Disjoint ((Finset.Icc 1 t).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i))
            ((Finset.Icc (t + 1) n).filter (fun s => s % q0 ≠ 0 ∧ s % q0 ≠ i ∧ s % q0 ≠ q0 - i)) :=
          Finset.disjoint_left.mpr fun s h1 h2 => by simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
        rw [hsp]; unfold prodInvOneSub; rw [Finset.prod_union hdis]
        symm
        suffices ∀ (U : Finset ℕ), (∀ s ∈ U, t < s) →
            ∀ (f : PowerSeries ℤ), PowerSeries.coeff t (f * ∏ s ∈ U, invOneSub s) = PowerSeries.coeff t f by
          exact this _ (fun s hs => by simp only [Finset.mem_filter, Finset.mem_Icc] at hs; omega) _
        intro U hU
        induction U using Finset.induction_on with
        | empty => intro f; simp
        | insert a U ha ihU =>
          intro f; rw [Finset.prod_insert ha, mul_comm (invOneSub a), ← mul_assoc,
            PowerSeries.coeff_mul, Finset.sum_eq_single (t, 0)]
          · rw [invOneSub, PowerSeries.coeff_mk, if_pos ⟨dvd_zero a, by have := hU a (Finset.mem_insert_self _ _); omega⟩, mul_one]
            exact ihU (fun s hs => hU s (Finset.mem_insert_of_mem hs)) f
          · intro p hp hne
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hp2_pos : 0 < p.2 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
            have hnd : ¬ a ∣ p.2 := by
              rintro ⟨k, hk⟩; have := hU a (Finset.mem_insert_self _ _)
              cases k with | zero => simp at hk; omega | succ k => rw [Nat.mul_succ] at hk; omega
            simp [invOneSub, PowerSeries.coeff_mk, hnd]
          · intro h0; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h0
      rw [PowerSeries.coeff_mul]
      have : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff p.1 (prodOneSub (Finset.Icc 1 n)) * PowerSeries.coeff p.2 (gA r i) =
          PowerSeries.coeff d (prodOneSub (Finset.Icc 1 n) * prodInvOneSub Scomp) := by
        rw [PowerSeries.coeff_mul]
        exact Finset.sum_congr rfl fun p hp => by
          rw [hcomp_eq p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      rw [this, ← hP_eq, mul_assoc,
          prodOneSub_mul_prodInvOneSub Scomp (by simp [Scomp]), mul_one]
    rw [hgA_c, sub_self]
  have hconst : PowerSeries.coeff 0 (prodOneSub (Finset.Icc 1 n)) = 1 := by
    unfold prodOneSub
    suffices ∀ (U : Finset ℕ), (∀ s ∈ U, 0 < s) →
        PowerSeries.coeff (R := ℤ) 0 (∏ s ∈ U, (1 - PowerSeries.X ^ s)) = 1 by
      exact this _ (fun s hs => (Finset.mem_Icc.mp hs).1)
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ihU =>
      rw [Finset.prod_insert ha, sub_mul, one_mul, map_sub,
          PowerSeries.coeff_X_pow_mul', if_neg (by have := hU a (Finset.mem_insert_self _ _); omega),
          sub_zero, ihU (fun s hs => hU s (Finset.mem_insert_of_mem hs))]
  have hdiff0 : ∀ d ≤ n, PowerSeries.coeff d (eval1 (gB r i) - gA r i) = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro hd
      have hz := hzero_prod d hd
      rw [PowerSeries.coeff_mul] at hz
      rw [← Finset.add_sum_erase _ (fun p => PowerSeries.coeff p.1 (prodOneSub (Finset.Icc 1 n)) *
          PowerSeries.coeff p.2 (eval1 (gB r i) - gA r i))
        ((Finset.HasAntidiagonal.mem_antidiagonal (a := (0, d))).mpr (by omega))] at hz
      have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
          PowerSeries.coeff p.1 (prodOneSub (Finset.Icc 1 n)) *
          PowerSeries.coeff p.2 (eval1 (gB r i) - gA r i) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
          have hne : p.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hp).1 (Prod.ext h0 (by omega))
          rw [ih p.2 (by omega) (by omega), mul_zero]
      rw [hrest, add_zero, hconst, one_mul] at hz
      exact hz
  have hfin := hdiff0 n le_rfl
  rw [map_sub, eval1_gB, coeff_gA_eq_A r i n hr hi1 hir] at hfin
  omega

/-- Part 3 consequence: `CNew r i n = B r i n` for `r ∈ {2, 3}`, `1 ≤ i ≤ r`, `n ≥ 0`. -/
theorem CNew_eq_B (r i n : ℕ) (hr : r = 2 ∨ r = 3) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    CNew r i n = B r i n := by
  have hC : CNew r i n = ∑ m ∈ Finset.range (n + 1), cNew r i m n := by
    simp_rw [cNew_eq_card_setC]
    rw [show CNew r i n = ((allDescPos n).filter (fun l => l.count 1 ≤ i - 1 ∧ newPart i l r = 0)).card from
      card_filter_partition_eq
        (fun p => p.parts.count 1 ≤ i - 1 ∧ newPart i (partsDesc p) r = 0)
        (fun l => l.count 1 ≤ i - 1 ∧ newPart i l r = 0)
        (fun p => by simp only [count_partsDesc]) _
        (fun l => by simp only [Finset.mem_filter, mem_allDescPos]; tauto)]
    have hunion : (allDescPos n).filter (fun l => l.count 1 ≤ i - 1 ∧ newPart i l r = 0) =
        (Finset.range (n + 1)).biUnion (fun m => setC r i m n) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, setC]
      constructor
      · rintro ⟨ha, hc, hnp⟩
        have hlen := length_le_sum_of_pos (mem_allDescPos.mp ha).1.2
        rw [(mem_allDescPos.mp ha).2] at hlen
        exact ⟨l.length, by omega, ha, rfl, hc, hnp⟩
      · rintro ⟨_, _, ha, _, hc, hnp⟩; exact ⟨ha, hc, hnp⟩
    rw [hunion, Finset.card_biUnion fun m1 _ m2 _ hne => Finset.disjoint_left.mpr fun l h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)]
  have hB : B r i n = ∑ m ∈ Finset.range (n + 1), bGen r i m n := by
    simp_rw [bGen_eq_card_setB]
    rw [show B r i n = ((allDescPos n).filter (fun l => isGordonB r i l)).card from
      card_filter_partition_eq
        (fun p => isGordonB r i (partsDesc p))
        (fun l => isGordonB r i l)
        (fun _ => Iff.rfl) _ (fun l => by simp [mem_allDescPos]; tauto)]
    have hunion : (allDescPos n).filter (fun l => isGordonB r i l) =
        (Finset.range (n + 1)).biUnion (fun m => setB r i m n) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, setB]
      constructor
      · rintro ⟨ha, hg⟩
        have hlen := length_le_sum_of_pos (mem_allDescPos.mp ha).1.2
        rw [(mem_allDescPos.mp ha).2] at hlen
        exact ⟨l.length, by omega, ha, rfl, hg⟩
      · rintro ⟨_, _, ha, _, hg⟩; exact ⟨ha, hg⟩
    rw [hunion, Finset.card_biUnion fun m1 _ m2 _ hne => Finset.disjoint_left.mpr fun l h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)]
  rw [hC, hB]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases hr with rfl | rfl
  · exact cNew_two_eq_bGen i m n (by omega)
  · exact cNew_three_eq_bGen i m n (by omega)

end OMA.P_arxiv_2006_09216_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_09216_c2.main :=
  ⟨fun n m k i hk hi => OMA.P_arxiv_2006_09216_c2.parent_thm41 n m k i hk hi,
   fun r i n hr hi1 hir => OMA.P_arxiv_2006_09216_c2.gordon_B_eq_A r i n hr hi1 hir,
   fun r i m n hr hi1 hir => by
     rcases hr with rfl | rfl
     · exact OMA.P_arxiv_2006_09216_c2.cNew_two_eq_bGen i m n (by omega)
     · exact OMA.P_arxiv_2006_09216_c2.cNew_three_eq_bGen i m n (by omega),
   fun r i n hr hi1 hir =>
     ⟨OMA.P_arxiv_2006_09216_c2.CNew_eq_B r i n hr hi1 hir,
      OMA.P_arxiv_2006_09216_c2.gordon_B_eq_A r i n (by omega) hi1 hir⟩⟩
