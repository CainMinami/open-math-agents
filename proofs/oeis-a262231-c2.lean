import OMAStatements.S_oeis_a262231_c2

open scoped Classical

namespace OMA.S_oeis_a262231_c2

private def keep (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ k : ℕ, k < n → keep k → ¬ (k + 1) ∣ n
termination_by n
decreasing_by assumption

private lemma lower {n : ℕ} (h : keep n) : 2 ≤ n := by
  rw [keep] at h
  exact h.1

private lemma near {p : ℕ} (hp : p.Prime) :
    ∃ x, keep x ∧ x ≤ p ∧ p ≤ x + 1 := by
  by_cases h : keep (p - 1)
  · exact ⟨p - 1, h, by omega, by omega⟩
  refine ⟨p, ?_, le_rfl, by omega⟩
  rw [keep]
  refine ⟨hp.two_le, ?_⟩
  intro k _ hk hd
  have := lower hk
  rcases (Nat.dvd_prime hp).mp hd with e | e
  · omega
  · exact h (by rwa [show p - 1 = k by omega])

private lemma infKeep : (Set.ofPred keep).Infinite := by
  intro hf
  obtain ⟨b, hb⟩ := hf.bddAbove
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (b + 2)
  obtain ⟨x, hx, _, hpx⟩ := near hp
  have : x ≤ b := hb (show x ∈ Set.ofPred keep from hx)
  omega

private noncomputable def greedyTerms := Nat.nth keep

private lemma monoSeq : StrictMono greedyTerms := Nat.nth_strictMono infKeep
private lemma memSeq (n : ℕ) : keep (greedyTerms n) := Nat.nth_mem_of_infinite infKeep n

private lemma greedySeq : Greedy greedyTerms := by
  constructor
  · have h : keep 2 := by
      rw [keep]
      exact ⟨le_rfl, fun k hk h' => by have := lower h'; omega⟩
    have hu := monoSeq.monotone (Nat.zero_le (Nat.count keep 2))
    unfold greedyTerms at hu
    rw [Nat.nth_count h] at hu
    exact le_antisymm hu (lower (memSeq 0))
  intro n
  constructor
  · refine ⟨monoSeq (Nat.lt_succ_self n), ?_⟩
    intro i hi
    have h := memSeq (n + 1)
    rw [keep] at h
    exact h.2 _ (monoSeq (by omega : i < n + 1)) (memSeq i)
  rintro m ⟨hm, hd⟩
  by_contra! h
  have km : keep m := by
    rw [keep]
    refine ⟨(lower (memSeq n)).trans hm.le, ?_⟩
    intro k hk hkeep
    have he : greedyTerms (Nat.count keep k) = k := Nat.nth_count hkeep
    have hi : Nat.count keep k ≤ n := by
      by_contra! hn
      have := monoSeq.monotone (show n + 1 ≤ Nat.count keep k by omega)
      omega
    simpa only [he] using hd _ hi
  exact (not_le.mpr hm) (Nat.le_nth_of_lt_nth_succ h km)

private lemma uniqueSeq (a : ℕ → ℕ) (ha : Greedy a) : a = greedyTerms := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ha.1.trans greedySeq.1.symm
    | succ n =>
      have e : ∀ i ≤ n, a i = greedyTerms i := fun i hi => ih i (by omega)
      have aux := ha.2 n
      have eqSet : {m : ℕ | a n < m ∧ ∀ i ≤ n, ¬ (a i + 1) ∣ m} =
          {m : ℕ | greedyTerms n < m ∧ ∀ i ≤ n, ¬ (greedyTerms i + 1) ∣ m} := by
        ext m
        simp only [Set.mem_ofPred_eq, e n le_rfl]
        exact and_congr_right fun _ => forall_congr' fun i =>
          forall_congr' fun hi => by rw [e i hi]
      rw [eqSet] at aux
      exact aux.unique (greedySeq.2 n)

end OMA.S_oeis_a262231_c2

open OMA.S_oeis_a262231_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a262231_c2.main := by
  refine ⟨⟨greedyTerms, greedySeq, uniqueSeq⟩, ?_⟩
  intro twin a ha N
  rw [uniqueSeq a ha]
  obtain ⟨p, hp, h₁, h₂⟩ := twin (greedyTerms N + 1)
  obtain ⟨x, hx, xu, xl⟩ := near h₁
  obtain ⟨y, hy, yu, yl⟩ := near h₂
  let i := Nat.count keep x
  let j := Nat.count keep y
  have ex : greedyTerms i = x := Nat.nth_count hx
  have ey : greedyTerms j = y := Nat.nth_count hy
  have hi : N < i := monoSeq.lt_iff_lt.mp (by omega)
  have hij : i < j := monoSeq.lt_iff_lt.mp (by omega)
  have hu := monoSeq.monotone (show i + 1 ≤ j by omega)
  obtain ⟨hl, hd⟩ := (greedySeq.2 i).1
  have ne : greedyTerms i + 1 ≠ greedyTerms (i + 1) := fun e => hd i le_rfl (dvd_of_eq e)
  exact ⟨i, hi, by omega, by omega⟩
