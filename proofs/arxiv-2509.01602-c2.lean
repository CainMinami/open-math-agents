import OMAStatements.S_arxiv_2509_01602_c2
import Mathlib

namespace P250901602

open OMA.S_arxiv_2509_01602_c2

theorem hecke {R : Type} [CommRing R] (a b : R) (hab : a * b = 1) :
    ∀ n : ℕ, (a + b) * h a b (n + 1) = h a b (n + 2) + h a b n := by
  intro n
  induction n with
  | zero =>
    simp only [h]
    linear_combination hab
  | succ n ih =>
    have e1 : h a b (n + 1 + 1) = a ^ (n + 2) + b * h a b (n + 1) := rfl
    have e2 : h a b (n + 1 + 2) = a ^ (n + 3) + b * h a b (n + 2) := rfl
    have e3 : h a b (n + 2) = a ^ (n + 2) + b * h a b (n + 1) := rfl
    rw [e1, e2, e3]
    have e4 : h a b (n + 1) = a ^ (n + 1) + b * h a b n := rfl
    rw [e3] at ih
    linear_combination b * ih + a ^ (n + 1) * hab - e4

theorem closed {R : Type} [CommRing R] (a b : R) :
    ∀ n : ℕ, h a b n = ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i) := by
  intro n
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [h, ih, Finset.sum_range_succ _ (n + 1), Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
      ring
    · simp

end P250901602

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602_c2.main :=
  fun a b hab => ⟨P250901602.hecke a b hab, P250901602.closed a b⟩
