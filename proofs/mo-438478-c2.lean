import OMAStatements.S_mo_438478_c2

open OMA.S_mo_438478_c2
open Equiv.Perm

namespace CharacterCheck

private def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | k+1, n, m =>
    if n = 0 then [[]] else
      (List.range (min n m)).flatMap fun i =>
        (partitions k (n - (i+1)) (i+1)).map ((i+1) :: ·)

private lemma complete (p : List ℕ) (k n m : ℕ) (hp : IsPartition n p)
    (hk : n ≤ k) (hm : ∀ a ∈ p, a ≤ m) : p ∈ partitions k n m := by
  induction p generalizing k n m with
  | nil =>
    have hn := hp.2.2
    simp at hn
    subst n
    cases k <;> simp [partitions]
  | cons a p ih =>
    obtain ⟨hord, hpos, hsum⟩ := hp
    obtain ⟨hle, hord⟩ := List.pairwise_cons.mp hord
    have ha := hpos a (by simp)
    have ham := hm a (by simp)
    rw [List.sum_cons] at hsum
    cases k with
    | zero => omega
    | succ k =>
      rw [partitions, if_neg (by omega), List.mem_flatMap]
      refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel ha, List.mem_map]
      exact ⟨p, ih k (n-a) a ⟨hord, fun x hx => hpos x (by simp [hx]), by omega⟩
        (by omega) hle, rfl⟩

/- Two nonsplit classes of 4-divisible order at each rank suffice for elimination.
They are only necessary tests. The converse below treats every such element. -/
private def firstType : ℕ → List ℕ
  | 12 => [4,3,3,2]
  | 13 => [4,3,2,2,2]
  | 14 => [4,4,3,3]
  | _ => [4,4,3,2,2]

private def secondType : ℕ → List ℕ
  | 12 => [4,4,2,2]
  | 13 => [5,4,4]
  | 14 => [4,4,4,2]
  | _ => [9,4,2]

private def sixType : List ℕ := [2,2,2,2,2,2]

private def passes (n : ℕ) (p : List ℕ) : Bool :=
  row n p (firstType n) == 0 && row n p (secondType n) == 0 &&
    let x := (row n p sixType).natAbs
    x == 2 ^ x.log2

private def labels (n : ℕ) : List (List ℕ) :=
  examples.flatMap fun e => if n = e.1 then [e.2.1, transpose e.2.1] else []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma audit (n : ℕ) (hl : 12 ≤ n) (hu : n ≤ 15) :
    (partitions n n n).all (fun p => !passes n p || (labels n).contains p) = true := by
  interval_cases n <;> decide +kernel

private def Admissible (n : ℕ) (c : List ℕ) : Prop :=
  c.sum ≤ n ∧ (∀ a ∈ c, 2 ≤ a) ∧ (c.sum + c.length) % 2 = 0

private lemma realise {n : ℕ} {c : List ℕ} (h : Admissible n c) :
    ∃ t : alternatingGroup (Fin n), t.val.cycleType = (c : Multiset ℕ) := by
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (Fin n) (m := ↑c)).2
    ⟨by simpa using h.1, by simpa using h.2.1⟩
  have hg' : g ∈ alternatingGroup (Fin n) := by
    rw [mem_alternatingGroup, sign_of_cycleType, hg, Multiset.sum_coe, Multiset.coe_card]
    exact (Nat.even_iff.mpr h.2.2).neg_one_pow
  exact ⟨⟨g, hg'⟩, hg⟩

private lemma six_value {n : ℕ} (p : List ℕ) {t : alternatingGroup (Fin n)} (h : Six t) :
    value p t = row n p sixType := by
  unfold value
  change t.val.cycleType = (sixType : Multiset ℕ) at h
  rw [h, Multiset.coe_sort, List.mergeSort_eq_self (· ≥ ·) (by decide : sixType.Pairwise (· ≥ ·))]

private lemma necessary {n : ℕ} {p : List ℕ} (hu : n ≤ 15) (hp : IsPartition n p)
    (hs : Special n p) : ∃ q d v, (n, q, d, v) ∈ examples ∧ (p = q ∨ p = transpose q) := by
  obtain ⟨hz, t, ht, k, hk⟩ := hs
  have hl : 12 ≤ n := by
    have h := sum_cycleType_le t.val
    rw [ht, Multiset.sum_coe, Fintype.card_fin] at h
    exact h
  have zero (c : List ℕ) (hc : Admissible n c ∧ 4 ∈ c ∧
      c.Pairwise (· ≥ ·)) : row n p c = 0 := by
    obtain ⟨g, hg⟩ := realise hc.1
    have hm : 4 ∈ g.val.cycleType := by rw [hg]; exact hc.2.1
    have h := hz g (dvd_of_mem_cycleType hm)
    unfold value at h
    rw [hg, Multiset.coe_sort, List.mergeSort_eq_self (· ≥ ·) hc.2.2] at h
    exact h
  have h₁ : row n p (firstType n) = 0 := by
    apply zero
    interval_cases n <;> unfold Admissible <;> decide +kernel
  have h₂ : row n p (secondType n) = 0 := by
    apply zero
    interval_cases n <;> unfold Admissible <;> decide +kernel
  rw [six_value p ht] at hk
  have hpass : passes n p = true := by
    simp [passes, h₁, h₂, hk, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  have hmem := complete p n n n hp le_rfl (fun a ha => by
    have hb := Multiset.le_sum_of_mem (m := (p : Multiset ℕ)) (a := a) ha
    rwa [Multiset.sum_coe, hp.2.2] at hb)
  have hlab := List.all_eq_true.mp (audit n hl hu) p hmem
  have hl' : p ∈ labels n := by simpa [hpass] using hlab
  rw [labels, List.mem_flatMap] at hl'
  obtain ⟨⟨m, q, d, v⟩, he, h⟩ := hl'
  change p ∈ (if n = m then [q, transpose q] else []) at h
  split at h
  next hnm => subst m; exact ⟨q,d,v,he,by simpa using h⟩
  next => simp at h

/- The lcm of the lengths from 2 to 15 excluding 4, 8 and 12 is 90090.
Thus the first cycle processed has one of the three exceptional lengths. -/
private lemma first_cycle {n : ℕ} (hn : n ≤ 15) (g : Equiv.Perm (Fin n))
    (hg : 4 ∣ orderOf g) :
    ∃ r rs, cycles n (g.cycleType.sort (· ≥ ·)) = r :: rs ∧ (r = 4 ∨ r = 8 ∨ r = 12) := by
  have bound (a : ℕ) (ha : a ∈ g.cycleType) : 2 ≤ a ∧ a ≤ 15 := by
    have h := g.sum_cycleType_le
    rw [Fintype.card_fin] at h
    exact ⟨two_le_of_mem_cycleType ha, (Multiset.le_sum_of_mem ha).trans (h.trans hn)⟩
  let c := g.cycleType.sort (· ≥ ·)
  have hne : c.filter (fun a => a % 4 == 0) ≠ [] := by
    intro he
    have hd : orderOf g ∣ 90090 := by
      rw [← lcm_cycleType, Multiset.lcm_dvd]
      intro a ha
      obtain ⟨hl, hu⟩ := bound a ha
      have hmod := List.filter_eq_nil_iff.mp he a ((Multiset.mem_sort _).mpr ha)
      simp only [beq_iff_eq] at hmod
      interval_cases a <;> first | decide | omega
    exact (by decide : ¬ 4 ∣ 90090) (hg.trans hd)
  obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil hne
  have hm : r ∈ c.filter (fun a => a % 4 == 0) := by rw [hr]; simp
  obtain ⟨hrc, hmod⟩ := List.mem_filter.mp hm
  obtain ⟨hl, hu⟩ := bound r ((Multiset.mem_sort _).mp hrc)
  simp only [beq_iff_eq] at hmod
  unfold cycles
  rw [hr]
  exact ⟨r, _, rfl, by omega⟩

private lemma certify {n : ℕ} {p : List ℕ} {d v : ℤ}
    (data : 12 ≤ n ∧ n ≤ 15 ∧ IsPartition n p ∧
      gaps (beads p) 4 = 0 ∧ gaps (beads p) 8 = 0 ∧ gaps (beads p) 12 = 0 ∧
      row n p [] = d ∧ row n p sixType = v ∧ v.natAbs = 2 ^ v.natAbs.log2) :
    IsPartition n p ∧ Special n p ∧ value p (1 : alternatingGroup (Fin n)) = d ∧
    ∀ t : alternatingGroup (Fin n), Six t → value p t = v := by
  obtain ⟨hl, hu, hp, h4, h8, h12, hd, hv, hk⟩ := data
  refine ⟨hp, ⟨?_, ?_⟩, ?_, fun t ht => (six_value p ht).trans hv⟩
  · intro g hg
    obtain ⟨r, rs, hc, hr⟩ := first_cycle hu g.val hg
    have hgap : gaps (beads p) r = 0 := by
      rcases hr with rfl | rfl | rfl <;> assumption
    have hne : g.val.cycleType.sort (· ≥ ·) ≠ [] := by
      intro he
      have hzero : g.val.cycleType = 0 := by
        rw [← Multiset.sort_eq g.val.cycleType (· ≥ ·), he]; rfl
      rw [← lcm_cycleType, hzero, Multiset.lcm_zero] at hg
      exact (by decide : ¬ 4 ∣ 1) hg
    have hz : mn (r :: rs) (beads p) = 0 := by rw [mn, hgap, hookSum]; simp
    simp [value, row, hne, hc, hz]
  · have ha : Admissible n sixType := ⟨hl, by decide, by decide⟩
    obtain ⟨t, ht⟩ := realise ha
    exact ⟨t, ht, v.natAbs.log2, by rw [six_value p ht, hv]; exact hk⟩
  · simpa [value] using hd

set_option maxHeartbeats 1000000 in
private lemma listed (n : ℕ) (q : List ℕ) (d v : ℤ) (he : (n, q, d, v) ∈ examples) :
    q ≠ transpose q ∧ ∀ p, p = q ∨ p = transpose q →
        IsPartition n p ∧ Special n p ∧ value p (1 : alternatingGroup (Fin n)) = d ∧
        ∀ t : alternatingGroup (Fin n), Six t → value p t = v := by
  simp only [examples, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals
    refine ⟨by decide, ?_⟩
    rintro p (rfl | rfl)
  all_goals
    apply certify
    unfold IsPartition
    decide +kernel

end CharacterCheck

theorem OMA.solution : type_of% @OMA.S_mo_438478_c2.main := by
  refine ⟨?_, CharacterCheck.listed⟩
  intro n _ hu p hp
  refine ⟨CharacterCheck.necessary hu hp, ?_⟩
  rintro ⟨q, d, v, he, h⟩
  exact ((CharacterCheck.listed n q d v he).2 p h).2.1
