import OMAReductions.R_oeis_a194943_R1
import Mathlib

/-!
# A moment determinant for the strong least-prime bound

The moment matrix of prime residues is a Gram matrix. A vector in
its kernel gives a polynomial vanishing on the observed residues.
The Vandermonde determinant rules out full coverage, producing a
progression whose least prime lies beyond the prescribed cutoff.
-/
namespace OMA.R_oeis_a194943_R1_H2_R1

open OMA.S_oeis_a194943 Filter Real Finset Matrix

def H1 : Prop :=
  ∀ (U S : Finset ℕ) (x : ℕ → ℕ) (m : ℕ), U.card = m →
    (Matrix.of fun i j : Fin m => ∑ p ∈ S, (x p : ℚ)^(i.val+j.val)).det = 0 →
    ∃ b ∈ U, b ∉ S.image x

def H2 : Prop :=
  ∀ n L : ℕ, 2 ≤ n →
    (∃ b ∈ (range n).filter (Nat.Coprime n),
      b ∉ ((range (n*L)).filter fun p => p.Prime ∧ n.Coprime p).image (fun p => p % n)) →
    L ≤ a n

def H3 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop,
    let L := ⌈c * log n ^ 2 * (n.totient : ℝ) / n⌉₊
    let S := (range (n*L)).filter fun p => p.Prime ∧ n.Coprime p
    (Matrix.of fun i j : Fin n.totient => ∑ p ∈ S, ((p % n : ℕ) : ℚ)^(i.val+j.val)).det = 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a194943_R1.H2 := by
  rintro h₁ h₂ ⟨c,hc,h⟩
  refine ⟨c,not_le.mpr hc,zero_lt_one.trans hc,?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n hd hn
  let L := ⌈c * log n ^ 2 * (n.totient : ℝ) / n⌉₊
  let S := (range (n*L)).filter fun p => p.Prime ∧ n.Coprime p
  have he := h₁ ((range n).filter (Nat.Coprime n)) S (fun p => p % n) n.totient
    (Nat.totient_eq_card_coprime n).symm hd
  have hl := h₂ n L hn he
  exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hl)

end OMA.R_oeis_a194943_R1_H2_R1
