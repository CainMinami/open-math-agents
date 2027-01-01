import OMAReductions.R_oeis_a235925_R1
import Mathlib

/-!
A235925. Even lengths in #426584 by @adavidzh.
One finite prime run of each requested length suffices. Its seed need
not vary or be large relative to the length. Growth starting at 5 lets
us shift a shorter window to obtain arbitrarily large first terms.
The indices 2 and 3 would instead give constant prime runs.

Source https://oeis.org/A235925, conjecture of Zhi-Wei Sun.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a235925_R1_H1_R1
open OMA.S_oeis_a235925

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → 2*n < pr n

def H2 : Prop := ∀ L : ℕ, ∃ p : ℕ, 5 ≤ p ∧
  ∀ i < L, ((fun x : ℕ => pr x + 1 - x)^[i] p).Prime

theorem growth : H1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    change 2*5 < Nat.nth Nat.Prime 4
    rw [Nat.nth_prime_four_eq_eleven]
    decide
  | succ n hn ih =>
    have inc : pr n < pr (n+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n-1 < n+1-1 by omega)
    have a : (pr n).Prime := Nat.prime_nth_prime _
    have b : (pr (n+1)).Prime := Nat.prime_nth_prime _
    have ha := a.eq_two_or_odd
    have hb := b.eq_two_or_odd
    omega

lemma shift (grow : H1) (m B : ℕ) {p : ℕ} (hp : 5 ≤ p)
    (run : ∀ i < B+m, ((fun x : ℕ => pr x + 1 - x)^[i] p).Prime) :
    ∃ c : Fin m → ℕ, (∀ k, B < c k) ∧ StrictMono c ∧ (∀ k, (c k).Prime) ∧
      ∀ k : Fin m, ∀ h : k.val+1 < m, c ⟨k.val+1,h⟩ + c k = pr (c k) + 1 := by
  let f (n : ℕ) := pr n + 1 - n
  let u (i : ℕ) := f^[i] p
  have step (i : ℕ) : u (i+1) = pr (u i) + 1 - u i := Function.iterate_succ_apply' f i p
  have low (i : ℕ) : i + 5 ≤ u i := by
    induction i with
    | zero => exact hp
    | succ i ih =>
      have h := grow (u i) (by omega)
      rw [step]
      omega
  have mono : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hi := low i
    have h := grow (u i) (by omega)
    rw [step]
    omega
  refine ⟨fun k => u (B+k.val), ?_, ?_, ?_, ?_⟩
  · intro k
    exact lt_of_lt_of_le (by omega) (low (B+k.val))
  · intro i j hij
    have h : i.val < j.val := hij
    exact mono (show B+i.val < B+j.val by omega)
  · intro k
    exact run (B+k.val) (by omega)
  · intro k hk
    change u (B + (k.val+1)) + u (B+k.val) = pr (u (B+k.val)) + 1
    rw [← Nat.add_assoc, step]
    have hi := low (B+k.val)
    have h := grow (u (B+k.val)) (by omega)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a235925_R1.H1 := by
  intro grow runs m _ hm
  let S := {c : Fin m → ℕ | StrictMono c ∧ (∀ k, (c k).Prime) ∧
    ∀ k : Fin m, ∀ h : k.val+1 < m, c ⟨k.val+1,h⟩ + c k = pr (c k) + 1}
  change S.Infinite
  intro hs
  let start : Fin m := ⟨0, by omega⟩
  obtain ⟨B, hB⟩ := (hs.image fun c => c start).bddAbove
  obtain ⟨p, hp, run⟩ := runs (B+m)
  obtain ⟨c, large, chain⟩ := shift grow m B hp run
  exact (not_le_of_gt (large start)) (hB ⟨c, chain, rfl⟩)

end OMA.R_oeis_a235925_R1_H1_R1
