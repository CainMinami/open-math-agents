import OMAStatements.S_oeis_a002123_c2

open OMA.S_oeis_a002123_c2

private lemma memP {n q : ℕ} :
    q ∈ primesBelow n ↔ q < n ∧ q.Prime ∧ 3 ≤ q := by
  simp [primesBelow]

private def seq (s : ℤ) (n : ℕ) : ℤ :=
  if 2 < n then weight n - s * ∑ q ∈ (primesBelow n).attach, seq s (n - q.val)
  else 0
termination_by n
decreasing_by
  have := memP.mp q.property
  omega

private lemma existsSeq (s : ℤ) : ∃ a, Recurrence s a := by
  refine ⟨seq s, ?_, ?_, ?_, ?_⟩
  · rw [seq, if_neg (by decide)]
  · rw [seq, if_neg (by decide)]
  · rw [seq, if_neg (by decide)]
  intro n hn
  rw [seq, if_pos hn, Finset.sum_attach (primesBelow n) (fun q => seq s (n - q))]
  ring

private lemma signs (a b) (ha : Recurrence 1 a) (hb : Recurrence (-1) b) (n : ℕ) :
    a n = (if n % 2 = 0 then -b n else b n) := by
  obtain ⟨a0,a1,a2,A⟩ := ha
  obtain ⟨b0,b1,b2,B⟩ := hb
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 < n
    · specialize A n hn
      specialize B n hn
      split
      next he =>
        have hw : weight n = 0 := by
          unfold weight
          exact if_neg (fun hp => by have := hp.eq_two_or_odd; omega)
        have e : (∑ q ∈ primesBelow n, a (n-q)) = ∑ q ∈ primesBelow n, b (n-q) := by
          apply Finset.sum_congr rfl
          intro q hq
          obtain ⟨h,p,l⟩ := memP.mp hq
          have := p.eq_two_or_odd
          rw [ih _ (by omega), if_neg (by omega)]
        linarith
      next ho =>
        have e : (∑ q ∈ primesBelow n, a (n-q)) = -∑ q ∈ primesBelow n, b (n-q) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro q hq
          obtain ⟨h,p,l⟩ := memP.mp hq
          have := p.eq_two_or_odd
          rw [ih _ (by omega), if_pos (by omega)]
        linarith
    · interval_cases n <;> simp [a0,a1,a2,b0,b1,b2]

private lemma positive (b) (hb : Recurrence (-1) b) (n : ℕ) :
    0 ≤ b n ∧ (if n = 3 ∨ 5 ≤ n then 0 < b n else b n = 0) := by
  obtain ⟨b0,b1,b2,B⟩ := hb
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 < n
    · specialize B n hn
      have nn : ∀ q ∈ primesBelow n, 0 ≤ b (n-q) := by
        intro q hq
        have := memP.mp hq
        exact (ih _ (by omega)).1
      have sw := Finset.sum_nonneg nn
      have w : 0 ≤ weight n := by unfold weight; split <;> simp
      refine ⟨by linarith, ?_⟩
      by_cases h4 : n = 4
      · subst n
        have e : primesBelow 4 = {3} := by decide
        rw [e, Finset.sum_singleton, show 4 - 3 = (1 : ℕ) by decide, b1,
          show weight 4 = 0 by decide] at B
        rw [if_neg (by decide)]
        linarith
      rw [if_pos (by omega)]
      by_cases p : n = 3 ∨ n = 5 ∨ n = 7
      · have wp : 0 < weight n := by rcases p with rfl|rfl|rfl <;> decide
        linarith
      have lb := Finset.single_le_sum nn (show 3 ∈ primesBelow n from
        memP.mpr ⟨by omega, by decide, le_rfl⟩)
      have hp := (ih (n-3) (by omega)).2
      rw [if_pos (by omega)] at hp
      linarith
    · interval_cases n <;> simp [b0,b1,b2]

private lemma grow (b) (hb : Recurrence (-1) b) (n : ℕ) : 2 * b n ≤ b (n+8) := by
  have bound (m : ℕ) (hm : 2 < m) :
      (∑ q ∈ primesBelow m, b (m-q)) ≤ b m := by
    have w : 0 ≤ weight m := by unfold weight; split <;> simp
    linarith [hb.2.2.2 m hm]
  have nn (m : ℕ) : ∀ q ∈ primesBelow m, 0 ≤ b (m-q) :=
    fun q _ => (positive b hb _).1
  by_cases h : n = 0
  · rw [h,hb.1]
    simpa using (positive b hb 8).1
  have step (q : ℕ) (p : q.Prime) (l : 3 ≤ q) : b n ≤ b (n+q) := by
    have t := Finset.single_le_sum (nn (n+q))
      (show q ∈ primesBelow (n+q) from memP.mpr ⟨by omega,p,l⟩)
    rw [Nat.add_sub_cancel] at t
    exact t.trans (bound _ (by omega))
  have sub : ({3,5} : Finset ℕ) ⊆ primesBelow (n+8) := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl <;> exact memP.mpr ⟨by omega,by decide,by decide⟩
  have t := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun q hq _ => nn (n+8) q hq)).trans (bound _ (by omega))
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    show n+8-3 = n+5 by omega, show n+8-5 = n+3 by omega] at t
  linarith [step 3 (by decide) (by decide),step 5 (by decide) (by decide)]

theorem OMA.solution : type_of% @OMA.S_oeis_a002123_c2.main := by
  constructor
  · obtain ⟨a,ha⟩ := existsSeq 1
    obtain ⟨b,hb⟩ := existsSeq (-1)
    exact ⟨a,b,ha,hb⟩
  intro a b ha hb n
  refine ⟨signs a b ha hb n, (positive b hb n).2, ?_⟩
  have e (k : ℕ) : |a k| = b k := by
    rw [signs a b ha hb k]
    split <;> simp [abs_of_nonneg (positive b hb k).1]
  rw [e,e]
  exact grow b hb n
