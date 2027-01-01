import OMAStatements.S_oeis_a372556

namespace JacobsthalCoins

open OMA.S_oeis_a372556
open Multiset

private theorem step (i : ℕ) :
    (Even i → jac (i + 1) = 2 * jac i + 1) ∧
    (Odd i → 2 * jac i = jac (i + 1) + 1) := by
  induction i with
  | zero => simp [jac]
  | succ i ih =>
    constructor
    · intro he
      have h := ih.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he))
      rw [jac]
      omega
    · intro ho
      have h := ih.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho))
      rw [jac]
      omega

private theorem evenTwo (i : ℕ) (hi : Even i) :
    jac (i + 2) = 4 * jac i + 1 := by
  rw [jac, (step i).1 hi]
  omega

private theorem coin_le (i n : ℕ) : jac i ≤ n ↔ i ≤ greedyIndex n := by
  have hp : jac i + jac (i+1) = 2 ^ i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, jac]; omega
  rw [greedyIndex, Nat.le_log_iff_pow_le (by decide) (by omega)]
  rcases Nat.even_or_odd i with h | h
  · have := (step i).1 h; omega
  · have := (step i).2 h; omega

@[local simp] private theorem valueAdd (s t : Multiset ℕ) :
    value (s + t) = value s + value t := by simp [value]

@[local simp] private theorem valueRep (c i : ℕ) :
    value (replicate c i) = c * jac i := by simp [value]

@[local simp] private theorem valueOne (i : ℕ) : value {i} = jac i := by simp [value]

/-- The exponential score favors larger coins in the exchanges below. -/
private def score (s : Multiset ℕ) : ℕ := (s.map fun i => 3 ^ i).sum

@[local simp] private theorem scoreAdd (s t : Multiset ℕ) :
    score (s + t) = score s + score t := by simp [score]

@[local simp] private theorem scoreRep (c i : ℕ) :
    score (replicate c i) = c * 3 ^ i := by simp [score]

@[local simp] private theorem scoreOne (i : ℕ) : score {i} = 3 ^ i := by simp [score]

private def Preferred (m : Multiset ℕ) : Prop :=
  optimal (value m) m ∧
    ∀ t, represents (value m) t → t.card = m.card → score t ≤ score m

private theorem preferredPart {m s : Multiset ℕ} (hm : Preferred m) (hs : s ≤ m) :
    Preferred s := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hs
  have hu : ∀ j ∈ u, 2 ≤ j := fun j hj => hm.1.1.1 j (mem_add.mpr (Or.inr hj))
  have join (t : Multiset ℕ) (ht : represents (value s) t) :
      represents (value (s + u)) (t + u) := by
    refine ⟨?_, by simp [ht.2]⟩
    intro j hj
    exact (mem_add.mp hj).elim (ht.1 j) (hu j)
  refine ⟨⟨⟨fun j hj => hm.1.1.1 j (mem_add.mpr (Or.inl hj)), rfl⟩, ?_⟩, ?_⟩
  · intro t ht
    have h := hm.1.2 (t + u) (join t ht)
    simpa using h
  · intro t ht hc
    have h := hm.2 (t + u) (join t ht) (by simp [hc])
    simpa using h

private theorem noReplacement {m s t : Multiset ℕ} (hm : Preferred m) (hs : s ≤ m)
    (ht : ∀ j ∈ t, 2 ≤ j) (hv : value t = value s)
    (hc : t.card ≤ s.card) (hw : score s < score t) : False := by
  have hp := preferredPart hm hs
  have hr : represents (value s) t := ⟨ht, hv⟩
  have he : t.card = s.card := Nat.le_antisymm hc (hp.1.2 t hr)
  exact (not_lt_of_ge (hp.2 t hr he)) hw

private theorem splitAt (m : Multiset ℕ) (i : ℕ) :
    replicate (count i m) i + m.filter (· ≠ i) = m := by
  simpa only [Multiset.filter_eq'] using Multiset.filter_add_not (· = i) m

private theorem extraCoin {m : Multiset ℕ} {c i j : ℕ}
    (h : c ≤ count i m) (hj : j ∈ m) (hne : j ≠ i) :
    replicate c i + {j} ≤ m := by
  conv_rhs => rw [← splitAt m i]
  exact add_le_add (Multiset.replicate_le_replicate i |>.2 h)
    (Multiset.singleton_le.mpr (Multiset.mem_filter.mpr ⟨hj, hne⟩))

/-- Two odd-indexed coins can be replaced by the next coin and a unit coin. -/
private theorem noOddDouble {m : Multiset ℕ} (hm : Preferred m) {i : ℕ}
    (hi : Odd i) (h : 2 ≤ count i m) : False := by
  have hstep := (step i).2 hi
  have hi' : 2 ≤ i := hm.1.1.1 i (Multiset.count_pos.mp (by omega))
  apply noReplacement hm (le_count_iff_replicate_le.mp h) (t := ({i + 1} + {2} : Multiset ℕ))
  · simp only [mem_add, mem_singleton]
    intro j hj
    rcases hj with rfl | rfl <;> omega
  · simp only [valueAdd, valueOne, valueRep]
    change jac (i + 1) + 1 = 2 * jac i
    omega
  · simp
  · simp only [scoreAdd, scoreOne, scoreRep, pow_succ]
    have hp : 0 < 3 ^ i := by positivity
    omega

/-- A repeated even index forces every smaller index in the representation to be even. -/
private theorem noOddBelowDouble {m : Multiset ℕ} (hm : Preferred m) {i j : ℕ}
    (hi : Even i) (h : 2 ≤ count i m) (hj : j ∈ m) (ho : Odd j) (hji : j ≤ i) : False := by
  have hne : j ≠ i := fun e => (Nat.not_even_iff_odd.mpr ho) (e ▸ hi)
  have hi' : 2 ≤ i := hm.1.1.1 i (Multiset.count_pos.mp (by omega))
  have hj' := hm.1.1.1 j hj
  have hj3 : 3 ≤ j := by
    rcases ho with ⟨k, hk⟩
    omega
  have hprev : Even (j - 1) := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (by
    rw [show j - 1 + 1 = j by omega]
    exact ho))
  have hstep := (step i).1 hi
  have hstep' := (step (j - 1)).1 hprev
  rw [show j - 1 + 1 = j by omega] at hstep'
  apply noReplacement hm (extraCoin h hj hne) (t := ({i + 1} + replicate 2 (j - 1)))
  · simp only [mem_add, mem_singleton, mem_replicate]
    intro a ha
    rcases ha with rfl | ⟨_, rfl⟩ <;> omega
  · simp only [valueAdd, valueOne, valueRep]
    omega
  · simp
  · simp only [scoreAdd, scoreOne, scoreRep, pow_succ]
    have hp : 3 ^ j ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hji
    have hp' : 0 < 3 ^ (j - 1) := by positivity
    omega

/-- Four even-indexed coins and a fifth coin at a smaller or equal even index can be exchanged. -/
private theorem noFourthWithEven {m : Multiset ℕ} (hm : Preferred m) {i j : ℕ}
    (hi : Even i) (hj : Even j) (hji : j ≤ i)
    (hs : replicate 4 i + {j} ≤ m) : False := by
  have hi' : 2 ≤ i := hm.1.1.1 i (Multiset.mem_of_le hs (by simp))
  have hj' : 2 ≤ j := hm.1.1.1 j (Multiset.mem_of_le hs (by simp))
  have hstep := evenTwo i hi
  have hp : 3 ^ j ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hji
  have hp' : 0 < 3 ^ i := by positivity
  by_cases h2 : j = 2
  · subst j
    apply noReplacement hm hs (t := {i + 2})
    · simp only [mem_singleton]
      rintro _ rfl
      omega
    · simp only [valueAdd, valueOne, valueRep]
      change jac (i + 2) = 4 * jac i + 1
      exact hstep
    · simp
    · simp only [scoreAdd, scoreOne, scoreRep, pow_add]
      change 4 * 3 ^ i + 3 ^ 2 < 3 ^ i * 9
      omega
  · have hj4 : 4 ≤ j := by
      rcases hj with ⟨k, hk⟩
      omega
    have he : Even (j - 2) := by
      rcases hj with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hprev := evenTwo (j - 2) he
    rw [show j - 2 + 2 = j by omega] at hprev
    apply noReplacement hm hs (t := ({i + 2} + replicate 4 (j - 2)))
    · simp only [mem_add, mem_singleton, mem_replicate]
      intro a ha
      rcases ha with rfl | ⟨_, rfl⟩ <;> omega
    · simp only [valueAdd, valueOne, valueRep]
      omega
    · simp
    · simp only [scoreAdd, scoreOne, scoreRep, pow_add]
      change 4 * 3 ^ i + 3 ^ j < 3 ^ i * 9 + 4 * 3 ^ (j - 2)
      omega

private theorem filterMember {m : Multiset ℕ} {i j : ℕ} (hj : j ∈ m.filter (· ≠ i)) :
    j ∈ m ∧ j ≠ i := Multiset.mem_filter.mp hj

private theorem filterPreferred {m : Multiset ℕ} (hm : Preferred m) (i : ℕ) :
    Preferred (m.filter (· ≠ i)) := preferredPart hm (Multiset.filter_le _ _)

private theorem valueSplit (m : Multiset ℕ) (i : ℕ) :
    value m = count i m * jac i + value (m.filter (· ≠ i)) := by
  conv_lhs => rw [← splitAt m i]
  simp only [valueAdd, valueRep]

/-- A preferred representation capped at index i is worth less than coin i+2.
With at most one top coin, remove it and descend by one. A repeated
top coin forces all indices to be even, allowing a descent by two. -/
private theorem allBound (i : ℕ) (m : Multiset ℕ) (hm : Preferred m)
    (hb : ∀ j ∈ m, j ≤ i) : value m < jac (i+2) := by
  induction i using Nat.strong_induction_on generalizing m with
  | h i ih =>
    by_cases hi2 : 2 ≤ i
    swap
    · have hz : m = 0 := eq_zero_of_forall_notMem fun j hj =>
        (hi2 ((hm.1.1.1 j hj).trans (hb j hj)))
      rw [hz]; interval_cases i <;> decide
    have aux (j : ℕ) (hj : j ∈ m.filter (· ≠ i)) : j ∈ m ∧ j < i := by
      obtain ⟨h, ne⟩ := filterMember hj
      exact ⟨h, lt_of_le_of_ne (hb j h) ne⟩
    by_cases hc : 2 ≤ count i m
    swap
    · have ht := ih (i-1) (by omega) _ (filterPreferred hm i)
        (fun j hj => by have := (aux j hj).2; omega)
      have hprod := Nat.mul_le_mul_right (jac i) (show count i m ≤ 1 by omega)
      rw [show i-1+2 = i+1 by omega] at ht
      rw [valueSplit m i, jac]
      omega
    have hi := Nat.not_odd_iff_even.mp (fun h => noOddDouble hm h hc)
    have even (j : ℕ) (hj : j ∈ m) := Nat.not_odd_iff_even.mp (fun h =>
      noOddBelowDouble hm hi hc hj h (hb j hj))
    rw [evenTwo i hi]
    by_cases hc4 : 4 ≤ count i m
    · obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (le_count_iff_replicate_le.mp hc4)
      have hz : u = 0 := by
        apply eq_zero_of_forall_notMem
        intro j hj
        have hs : replicate 4 i + {j} ≤ m := by
          rw [hu]; exact Multiset.add_le_add_left (Multiset.singleton_le.mpr hj)
        have hjm : j ∈ m := Multiset.mem_of_le hs (by simp)
        exact noFourthWithEven hm hi (even j hjm) (hb j hjm) hs
      rw [hu, hz, add_zero, valueRep]; omega
    · have ht := ih (i-2) (by omega) _ (filterPreferred hm i) (by
        intro j hj
        obtain ⟨hjm, hlt⟩ := aux j hj
        obtain ⟨a, ha⟩ := even j hjm
        obtain ⟨b, hb⟩ := hi
        omega)
      rw [Nat.sub_add_cancel hi2] at ht
      have hprod := Nat.mul_le_mul_right (jac i) (show count i m ≤ 3 by omega)
      rw [valueSplit m i]
      omega

private theorem coinLeValue {m : Multiset ℕ} {j : ℕ} (hj : j ∈ m) :
    jac j ≤ value m := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.singleton_le.mpr hj)
  rw [hu, valueAdd, valueOne]
  omega

private theorem preferredExists (n : ℕ) :
    ∃ m : Multiset ℕ, value m = n ∧ Preferred m := by
  classical
  let R (c : ℕ) := ∃ m : Multiset ℕ, represents n m ∧ m.card = c
  have hR : ∃ c, R c := by
    refine ⟨n, replicate n 2, ⟨?_, ?_⟩, by simp⟩
    · intro j hj
      have hj' := (mem_replicate.mp hj).2
      omega
    · simp only [valueRep]
      change n * 1 = n
      simp
  let c := Nat.find hR
  let P (s : ℕ) := ∃ m : Multiset ℕ, represents n m ∧ m.card = c ∧ score m = s
  have scoreBound (t : Multiset ℕ) (ht : represents n t) (hc : t.card = c) :
      score t ≤ c * 3 ^ greedyIndex n := by
    have h := Multiset.sum_le_card_nsmul
      (s := t.map fun i => 3 ^ i) (n := 3 ^ greedyIndex n) (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
        exact Nat.pow_le_pow_right (by decide) ((coin_le j n).mp ((coinLeValue hj).trans_eq ht.2)))
    simpa [score, hc, nsmul_eq_mul] using h
  obtain ⟨m, hm, hmc⟩ := Nat.find_spec hR
  have hp : P (score m) := ⟨m, hm, hmc, rfl⟩
  obtain ⟨t, ht, htc, hts⟩ := Nat.findGreatest_spec (scoreBound m hm hmc) hp
  refine ⟨t, ht.2, ?_⟩
  unfold Preferred
  rw [ht.2]
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · intro u hu
    rw [htc]
    exact Nat.find_min' hR (show R u.card from ⟨u, hu, rfl⟩)
  · intro u hu huc
    have huc' : u.card = c := huc.trans htc
    rw [hts]
    exact Nat.le_findGreatest (scoreBound u hu huc') (show P (score u) from ⟨u, hu, huc', rfl⟩)

theorem existsOptimal (n : ℕ) (hn : 0 < n) :
    ∃ m : Multiset ℕ, optimal n m ∧
      (greedyIndex n ∈ m ∨ greedyIndex n - 1 ∈ m) := by
  obtain ⟨m, hv, hm⟩ := preferredExists n
  have hopt := hm.1
  rw [hv] at hopt
  refine ⟨m, hopt, ?_⟩
  let k := greedyIndex n
  change k ∈ m ∨ k - 1 ∈ m
  have hhigh := (coin_le k n).mpr le_rfl
  have hk : 2 ≤ k := (coin_le 2 n).mp hn
  by_contra hbad
  push Not at hbad
  have hlt (j : ℕ) (hj : j ∈ m) : j ≤ k - 2 := by
    have hle : j ≤ k := (coin_le j n).mp ((coinLeValue hj).trans_eq hv)
    have hne : j ≠ k := fun e => hbad.1 (e ▸ hj)
    have hne' : j ≠ k - 1 := fun e => hbad.2 (e ▸ hj)
    omega
  have hb := allBound (k - 2) m hm hlt
  rw [Nat.sub_add_cancel hk, hv] at hb
  omega

end JacobsthalCoins

theorem OMA.solution : type_of% @OMA.S_oeis_a372556.main := by
  constructor
  · refine ⟨⟨by simp, by simp [OMA.S_oeis_a372556.value]⟩, ?_⟩
    intro r _
    simp
  · exact JacobsthalCoins.existsOptimal
