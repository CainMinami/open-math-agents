import OMAStatements.S_mo_456138

namespace OMA.MO456138Aux

open OMA.S_mo_456138

def kOfList : List ℕ → ℕ
  | [] => 0
  | q :: t => 2 ^ (q + t.length - 2) + kOfList t

theorem a_step (l r : ℕ) (hr : r < 2 ^ l) :
    a (2 ^ l + r) = 2 ^ (l - ((Nat.digits 2 (a r)).count 1 - 1)) * (2 * a r + 1) := by
  have hl : Nat.log 2 (2 ^ l + r) = l :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l + r = n + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  rw [hn, a]
  simp only [← hn, hl, Nat.add_sub_cancel_left]
  split_ifs with h <;> simp [h, mul_comm]

theorem bound (q : ℕ) (t : List ℕ) (h : (q :: t ++ [2]).Pairwise (· ≥ ·)) :
    kOfList t < 2 ^ (q + t.length - 2) := by
  induction t generalizing q with
  | nil => exact Nat.two_pow_pos _
  | cons x s ih =>
    have h1 : x ≤ q := List.rel_of_pairwise_cons h (by simp)
    have h2 : 2 ≤ x := List.rel_of_pairwise_cons h.of_cons (by simp)
    have := ih x h.of_cons
    have := Nat.pow_le_pow_right two_pos
      (show x + s.length - 2 + 1 ≤ q + (x :: s).length - 2 by simp; omega)
    rw [pow_succ] at this
    rw [kOfList]
    omega

theorem surj (k : ℕ) : ∃ D : List ℕ, (D ++ [2]).Pairwise (· ≥ ·) ∧ kOfList D = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨[], List.pairwise_singleton _ _, rfl⟩
    have h1 := Nat.pow_log_le_self 2 hk
    have h2 := Nat.lt_pow_succ_log_self one_lt_two k
    rw [pow_succ] at h2
    have := Nat.two_pow_pos (Nat.log 2 k)
    obtain ⟨t, ht, e⟩ := ih (k - 2 ^ Nat.log 2 k) (by omega)
    have key : ∀ y ∈ t ++ [2], y ≤ Nat.log 2 k + 2 - t.length := by
      cases t with
      | nil => simp
      | cons x s =>
        have : 2 ^ (x + s.length - 2) < 2 ^ Nat.log 2 k := by rw [kOfList] at e; omega
        rw [Nat.pow_lt_pow_iff_right one_lt_two] at this
        have hx : x ≤ Nat.log 2 k + 2 - (x :: s).length := by simp; omega
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact (List.rel_of_pairwise_cons ht hy).trans hx
    refine ⟨(Nat.log 2 k + 2 - t.length) :: t, List.pairwise_cons.2 ⟨key, ht⟩, ?_⟩
    have := key 2 (by simp)
    rw [kOfList, show Nat.log 2 k + 2 - t.length + t.length - 2 = Nat.log 2 k by omega]
    omega

theorem key (D : List ℕ) (h : (D ++ [2]).Pairwise (· ≥ ·)) :
    (Nat.digits 2 (a (kOfList D))).count 1 = D.length ∧
      2 ^ D.sum ≤ 4 * a (kOfList D) + 1 ∧ a (kOfList D) < 2 ^ (D.sum - 1) := by
  induction D with
  | nil => simp [kOfList, a]
  | cons q t ih =>
    obtain ⟨h1, h2, h3⟩ := ih h.of_cons
    have hq : 2 ≤ q := List.rel_of_pairwise_cons h (by simp)
    rw [kOfList, a_step _ _ (bound _ _ h), h1]
    refine ⟨?_, ?_⟩
    · rw [Nat.digits_base_pow_mul one_lt_two (Nat.add_pos_right _ one_pos), add_comm (2 * _),
        Nat.digits_add 2 one_lt_two 1 _ one_lt_two (.inl one_ne_zero)]
      simp [List.count_replicate, h1]
    cases t with
    | nil =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
      have := Nat.two_pow_pos m
      simp [kOfList, a, pow_succ]
      omega
    | cons x s =>
      have : 2 ≤ x := List.rel_of_pairwise_cons h.of_cons (by simp)
      obtain ⟨S, hS⟩ : ∃ S, (x :: s).sum = S + 1 := ⟨x + s.sum - 1, by simp; omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      rw [hS, Nat.add_sub_cancel] at h3
      rw [hS, pow_succ] at h2
      rw [List.sum_cons, hS,
        show m + 1 + (x :: s).length - 2 - ((x :: s).length - 1) = m by simp; omega,
        show 2 ^ (m + 1 + (S + 1)) = 2 ^ m * (4 * 2 ^ S) by ring,
        show m + 1 + (S + 1) - 1 = m + (S + 1) by omega, pow_add]
      have := Nat.mul_le_mul_left (2 ^ m)
        (show 4 * 2 ^ S ≤ 4 * (2 * a (kOfList (x :: s)) + 1) by omega)
      exact ⟨by linarith, Nat.mul_lt_mul_of_pos_left (by rw [pow_succ]; omega) (Nat.two_pow_pos m)⟩

theorem inj (D E : List ℕ) (hD : (D ++ [2]).Pairwise (· ≥ ·)) (hE : (E ++ [2]).Pairwise (· ≥ ·))
    (h : a (kOfList D) = a (kOfList E)) : D = E := by
  have hlen : D.length = E.length := by rw [← (key D hD).1, h, (key E hE).1]
  induction D generalizing E with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons q t ih =>
    cases E with
    | nil => simp at hlen
    | cons x s =>
      have hq : 2 ≤ q := List.rel_of_pairwise_cons hD (by simp)
      have hx : 2 ≤ x := List.rel_of_pairwise_cons hE (by simp)
      rw [kOfList, kOfList, a_step _ _ (bound _ _ hD), a_step _ _ (bound _ _ hE),
        (key t hD.of_cons).1, (key s hE.of_cons).1] at h
      have he := congrArg Nat.bitIndices h
      simp only [Nat.bitIndices_two_pow_mul, Nat.bitIndices_two_mul_add_one, List.map_cons,
        List.cons.injEq, zero_add] at he
      rw [he.1] at h
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
      obtain rfl := ih s hD.of_cons hE.of_cons (by omega) (by simpa using hlen)
      congr
      omega

def sortD {n : ℕ} (P : n.Partition) : List ℕ := (P.parts.filter (2 ≤ ·)).sort (· ≥ ·)

theorem parts_eq {n : ℕ} (P : n.Partition) :
    (sortD P).sum ≤ n ∧ P.parts = (sortD P : Multiset ℕ) + Multiset.replicate (n - (sortD P).sum) 1 := by
  have h := Multiset.filter_add_not (2 ≤ ·) P.parts
  have h1 := Multiset.eq_replicate_card.2
    (show ∀ x ∈ P.parts.filter (¬ 2 ≤ ·), x = 1 from fun x hx => by
      rw [Multiset.mem_filter] at hx
      have := P.parts_pos hx.1
      omega)
  have h2 := congrArg Multiset.sum h
  rw [Multiset.sum_add, P.parts_sum, h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at h2
  rw [← Multiset.sum_coe, sortD, Multiset.sort_eq, tsub_eq_of_eq_add_rev h2.symm, ← h1, h]
  exact ⟨by omega, rfl⟩

theorem sortD_surj (n : ℕ) (D : List ℕ) (h : (D ++ [2]).Pairwise (· ≥ ·)) (hs : D.sum ≤ n) :
    ∃ P : n.Partition, sortD P = D := by
  obtain ⟨hD, -, h2⟩ := List.pairwise_append.1 h
  refine ⟨⟨(D : Multiset ℕ) + Multiset.replicate (n - D.sum) 1, fun hi => ?_, by simp; omega⟩, ?_⟩
  · rcases Multiset.mem_add.1 hi with hi | hi
    · exact two_pos.trans_le (h2 _ hi 2 (by simp))
    · simp [Multiset.eq_of_mem_replicate hi]
  · rw [sortD, Multiset.filter_add, Multiset.filter_eq_self.2 (fun x hx => h2 x hx 2 (by simp)),
      Multiset.filter_eq_nil.2 (fun x hx => by simp [Multiset.eq_of_mem_replicate hx]),
      add_zero, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hD

end OMA.MO456138Aux

open OMA.S_mo_456138 OMA.MO456138Aux in
theorem OMA.solution : type_of% @OMA.S_mo_456138.main :=
  by
  classical
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hP : ∃ k, a k = 2 ^ N := ⟨2 ^ N, by simpa [a] using a_step N 0 (Nat.two_pow_pos N)⟩
  have good (P : Nat.Partition (N + 1)) : (sortD P ++ [2]).Pairwise (· ≥ ·) :=
    List.pairwise_append.2 ⟨Multiset.pairwise_sort _ _, List.pairwise_singleton _ _, by simp [sortD]⟩
  refine (congrArg (Nat.nth _) ?_).trans (Nat.nth_count hP)
  rw [Nat.count_eq_card_filter_range, ← Finset.card_univ]
  refine Finset.card_bij (fun P _ => a (kOfList (sortD P))) (fun P _ => ?_) (fun P _ Q _ h => ?_)
    (fun m hm => ?_)
  · rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨(key _ (good P)).2.2.trans_le (Nat.pow_le_pow_right two_pos ?_), _, rfl⟩
    have := (parts_eq P).1
    omega
  · exact Nat.Partition.ext (by rw [(parts_eq P).2, (parts_eq Q).2, inj _ _ (good P) (good Q) h])
  · obtain ⟨hm, k, rfl⟩ := Finset.mem_filter.1 hm
    rw [Finset.mem_range, Nat.add_sub_cancel] at hm
    obtain ⟨D, hD, rfl⟩ := surj k
    have := (key D hD).2.1
    have : 2 ^ D.sum < 2 ^ (N + 2) := by rw [pow_add]; omega
    rw [Nat.pow_lt_pow_iff_right one_lt_two] at this
    obtain ⟨P, rfl⟩ := sortD_surj (N + 1) D hD (by omega)
    exact ⟨P, Finset.mem_univ _, rfl⟩
