import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1
import Mathlib

/-!
# Saturating a finite bound for survivor counts

Five initial digits are fixed. Each additional surviving residue is
one or two. The resulting binary words separate the initial values,
so at most 2^d representatives survive. It is enough to attain this
number above any prescribed cutoff at some finite depth.
-/
namespace OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  let f := fun x : ℕ => x * (x / 3)
  ∀ d : ℕ, ((range (3^(d+5))).filter fun n =>
    n % 243 = 115 ∧ ∀ i < d+5, f^[i] n % 3 ≠ 0).card ≤ 2^d

def H2 : Prop :=
  ∀ d n : ℕ, (∀ i < d, (fun x : ℕ => x * (x / 3))^[i] n % 3 ≠ 0) ↔
    (∀ i < d, (fun x : ℕ => x * (x / 3) % 3^d)^[i] n % 3 ≠ 0)

def H3 : Prop :=
  ∀ B : ℕ, ∃ d : ℕ, 2^d ≤ ((range (3^(d+5))).filter fun n =>
    B < n ∧ n % 243 = 115 ∧
      ∀ i < d+5, (fun x : ℕ => x * (x / 3) % 3^(d+5))^[i] n % 3 ≠ 0).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087666_R1_H1_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ n _ h27 h9 _
  let f := fun x : ℕ => x * (x / 3)
  obtain ⟨d,hd⟩ := h₃ n
  let S := (range (3^(d+5))).filter fun a =>
    a % 243 = 115 ∧ ∀ i < d+5, f^[i] a % 3 ≠ 0
  let T := (range (3^(d+5))).filter fun a =>
    n < a ∧ a % 243 = 115 ∧ ∀ i < d+5, (fun x : ℕ => x * (x / 3) % 3^(d+5))^[i] a % 3 ≠ 0
  have hsub : T ⊆ S := by
    intro a ha
    obtain ⟨h0,h1,h2,h3⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h0,h2,(h₂ _ _).mpr h3⟩
  have hcard : S.card ≤ T.card := (h₁ d).trans hd
  have he := eq_of_subset_of_card_le hsub hcard
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by positivity : 0 < 2^d) hd)
  have hn := ((mem_filter.mp ha).2.1).trans (mem_range.mp (mem_filter.mp ha).1)
  by_contra h
  have hm : n ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr hn,by omega,?_⟩
    intro i _ hz
    exact h ⟨i, by rw [OMA.R_oeis_a087666_R1.b_eq]; exact OMA.R_oeis_a087666_R1.den_third _ hz⟩
  rw [← he] at hm
  exact (Nat.lt_irrefl n) (mem_filter.mp hm).2.1

end OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1
