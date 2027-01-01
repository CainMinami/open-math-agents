import OMAReductions.R_oeis_a391038_R1_H2_R1_H2_R1_H2_R1

namespace OMA.SumBits
open OMA.S_oeis_a391038

def choices : List ℕ := [1,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

lemma valid (x : ℕ) (hx : x ∈ choices) : OneOrOddPrime x := by
  have h : ∀ i ∈ choices, i = 1 ∨ (i.Prime ∧ i % 2 = 1) := by decide +kernel
  simpa only [OneOrOddPrime, Nat.odd_iff] using h x hx

-- Bit n is set when n can be reached after adding one more summand.
def extend (f : ℕ → ℕ) (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::l => (s <<< f i) ||| extend f s l

lemma read {l : List ℕ} (hl : l ⊆ choices) {f : ℕ → ℕ} {s n : ℕ}
    (h : (extend f s l).testBit n = true) :
    ∃ i m, OneOrOddPrime i ∧ s.testBit m = true ∧ n = m + f i := by
  induction l with
  | nil => simp [extend] at h
  | cons i l ih =>
    simp only [extend, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hi,hb⟩ | h
    · exact ⟨i, n-f i, valid _ (hl (by simp)), hb, by omega⟩
    · exact ih (fun _ hx => hl (List.mem_cons_of_mem _ hx)) h

def sums : ℕ :=
  let a := extend (fun p => (p-1)^4/8) 1 (choices.take 4)
  let b := extend (fun q => (q-1)^2/4) a choices
  let c := extend (fun r => (r-1)^2/4) b choices
  extend (fun s => (s+1)^2/4) c choices

lemma covered (n : ℕ) (hn : 0 < n) (hu : n ≤ 1435) : sums.testBit n = true := by
  have h : (sums ||| 1) &&& (2^1436-1) = 2^1436-1 := by decide +kernel
  have e := congrArg (fun x : ℕ => x.testBit n) h
  have hz : Nat.testBit 1 n = false := by
    exact (Nat.testBit_two_pow_sub_one 1 n).trans (decide_eq_false (by omega))
  simpa only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hz,
    decide_eq_true (show n < 1436 by omega), Bool.or_false, Bool.and_true] using e

end OMA.SumBits

open OMA.SumBits in
theorem OMA.solution : OMA.R_oeis_a391038_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu hn
  have hit := covered n hn (by omega)
  unfold sums at hit
  dsimp only at hit
  obtain ⟨s,a,hs,ha,rfl⟩ := OMA.SumBits.read (List.Subset.refl choices) hit
  obtain ⟨r,b,hr,hb,rfl⟩ := OMA.SumBits.read (List.Subset.refl choices) ha
  obtain ⟨q,c,hq,hc,rfl⟩ := OMA.SumBits.read (List.Subset.refl choices) hb
  obtain ⟨p,d,hp,hd,rfl⟩ := OMA.SumBits.read (List.take_subset 4 choices) hc
  have hd' := (Nat.testBit_two_pow_sub_one 1 d).symm.trans hd
  have : d = 0 := by have := of_decide_eq_true hd'; omega
  exact ⟨p,q,r,s,hp,hq,hr,hs,by simp [this]⟩
