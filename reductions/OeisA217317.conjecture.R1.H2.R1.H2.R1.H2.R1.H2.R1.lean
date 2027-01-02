import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Sift the offsets by small primes using one factorial. Every prime q larger
than the window removes at most one remaining offset, given by the least
positive residue of the negative square. The last estimate excludes a
singleton survivor at the right endpoint.
-/

namespace OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n d : ℕ, 8000000000000002000 < n → 0 < d → d < (Nat.log 2 n + 1)^2 →
    (n^2+d).Prime →
    let S := (Icc 1 d).filter fun e => Nat.Coprime (n^2+e) d.factorial
    let V := ((Icc (d+1) n).filter Nat.Prime).image fun q => q - n^2 % q
    d ≤ n ∧ d ∈ S ∧ d ∉ V

def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → d ≤ n →
    (¬ ∃ e : ℕ, 0 < e ∧ e < d ∧ (n^2+e).Prime) →
    let S := (Icc 1 d).filter fun e => Nat.Coprime (n^2+e) d.factorial
    let V := ((Icc (d+1) n).filter Nat.Prime).image fun q => q - n^2 % q
    S.erase d ⊆ V

def H3 : Prop :=
  ∀ n d : ℕ, 8000000000000002000 < n → d < (Nat.log 2 n + 1)^2 →
    (Real.logb 2 (n:ℝ))^2 < (d:ℝ) →
    let S := (Icc 1 d).filter fun e => Nat.Coprime (n^2+e) d.factorial
    let V := ((Icc (d+1) n).filter Nat.Prime).image fun q => q - n^2 % q
    d ∈ S → d ∉ V → 1 < (S \ V).card

theorem main : H1 → H2 → H3 → OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn d hu hm hp
  have hl : 0 < d := by exact_mod_cast lt_of_le_of_lt (sq_nonneg _) hm
  let S := (Icc 1 d).filter fun e => Nat.Coprime (n^2+e) d.factorial
  let V := ((Icc (d+1) n).filter Nat.Prime).image fun q => q - n^2 % q
  obtain ⟨hd,hs,hv⟩ := h1 n d hn hl hu hp
  by_contra h
  have sub : S.erase d ⊆ V := h2 n d (by omega) hd h
  have hs' : S \ V ⊆ {d} := by
    intro e he
    obtain ⟨he,hout⟩ := mem_sdiff.mp he
    apply mem_singleton.mpr
    by_contra ne
    exact hout (sub (mem_erase.mpr ⟨ne,he⟩))
  have le := card_le_card hs'
  rw [card_singleton] at le
  exact (not_lt_of_ge le) (h3 n d hn hu hm hs hv)

end OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
