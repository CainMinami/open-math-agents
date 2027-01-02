import OMAReductions.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1

/-
Source: Bourgain, Rudnick and Sarnak, https://arxiv.org/pdf/1606.05880#page=23, §6.
Credit: @djinyus.

Two nested integer square roots give the unconditional fourth power bound
(gap - 1)^4 ≤ 64 n. Hence a gap starting below h^4 costs at most 4h.
Above h^4 we allow up to h exceptional starts for intervals of length h.
A single gap longer than 2h would already give h+1 different exceptions.
H1 is the open counting problem. H2 just selects an integer scale.
-/

namespace OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1_H2_R1
open OMA.S_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, ∀ h : ℕ, B ≤ h → 0 < h →
    ((Ioc (h^4) (2*h^k)).filter fun x =>
      ¬ ∃ a b : ℕ, x < a^2+b^2 ∧ a^2+b^2 ≤ x+h).card ≤ h

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 5 ≤ k ∧
    ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ h : ℕ, B ≤ h ∧ 0 < h ∧ n ≤ h^k ∧ (h : ℝ) ≤ C * (n : ℝ)^ε

theorem gap_le {n m : ℤ} (hn : 0 < n)
    (empty : ¬ ∃ z ∈ S, n < z ∧ z < m) (a b : ℕ) (h : n.toNat < a^2+b^2) :
    m.toNat ≤ a^2+b^2 := by
  by_contra! hlt
  have above : n < (a : ℤ)^2 + (b : ℤ)^2 := by
    have := (show n ≤ (n.toNat : ℤ) by omega).trans_lt (Int.ofNat_lt.mpr h)
    simpa using this
  have below : (a : ℤ)^2 + (b : ℤ)^2 < m := by
    have hm : (m.toNat : ℤ) = m := by omega
    simpa [hm] using Int.ofNat_lt.mpr hlt
  exact empty ⟨_, ⟨hn.trans above, a, b, rfl⟩, above, below⟩

theorem fourth {n m : ℤ} (hn : 0 < n) (empty : ¬ ∃ z ∈ S, n < z ∧ z < m) :
    (m.toNat - n.toNat - 1)^4 ≤ 64*n.toNat := by
  let a := Nat.sqrt n.toNat
  let r := n.toNat - a^2
  let b := Nat.sqrt r
  have low : a^2 ≤ n.toNat := Nat.sqrt_le' _
  have split : n.toNat = a^2 + r := by unfold r; omega
  have rem : r ≤ 2*a := by
    have up : n.toNat < (a+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith
  have bl : b^2 ≤ r := Nat.sqrt_le' _
  have bu : r < (b+1)^2 := Nat.lt_succ_sqrt' _
  have upper := gap_le hn empty a (b+1) (by omega)
  have bd : m.toNat - n.toNat - 1 ≤ 2*b := by
    have e : (b+1)^2 = b^2+2*b+1 := by ring
    omega
  calc
    _ ≤ (2*b)^4 := Nat.pow_le_pow_left bd _
    _ = 16*(b^2)^2 := by ring
    _ ≤ 16*(2*a)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bl.trans rem) _)
    _ = 64*a^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

theorem uniform {n m : ℤ} (hn : 0 < n) (empty : ¬ ∃ z ∈ S, n < z ∧ z < m)
    (h k : ℕ) (hh : 0 < h) (hk : 5 ≤ k) (size : n.toNat ≤ h^k)
    (few : ((Ioc (h^4) (2*h^k)).filter fun x =>
      ¬ ∃ a b : ℕ, x < a^2+b^2 ∧ a^2+b^2 ≤ x+h).card ≤ h) :
    m.toNat ≤ n.toNat + 4*h := by
  by_cases small : n.toNat ≤ h^4
  · have bound : (m.toNat - n.toNat - 1)^4 ≤ (3*h)^4 := by
      calc
        _ ≤ 64*n.toNat := fourth hn empty
        _ ≤ 64*h^4 := Nat.mul_le_mul_left _ small
        _ ≤ (3*h)^4 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
    by_contra! big
    exact (not_lt.mpr bound) (Nat.pow_lt_pow_left (by omega) (by decide))
  by_contra! big
  have high : h ≤ h^k := Nat.le_self_pow (by omega) _
  have sub : Icc n.toNat (n.toNat+h) ⊆ ((Ioc (h^4) (2*h^k)).filter fun x =>
      ¬ ∃ a b : ℕ, x < a^2+b^2 ∧ a^2+b^2 ≤ x+h) := by
    intro x hx
    obtain ⟨lo, hi⟩ := mem_Icc.mp hx
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    rintro ⟨a, b, ha, hb⟩
    have := gap_le hn empty a b (lo.trans_lt ha)
    omega
  have count := (card_le_card sub).trans few
  rw [Nat.card_Icc] at count
  omega

theorem main : H1 → H2 → OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1.H2 := by
  intro sparse scale ε _ he
  obtain ⟨k, hk, chooseScale⟩ := scale ε he
  obtain ⟨B, count⟩ := sparse k hk
  obtain ⟨C, hc, pick⟩ := chooseScale B
  refine ⟨4*C, by positivity, ?_⟩
  intro n m hn _ hnm empty
  have pos : 0 < n := hn.1
  obtain ⟨h, hb, hh, size, cost⟩ := pick n.toNat (by omega)
  have up := uniform pos empty h k hh hk size (count h hb hh)
  have realUp : (m : ℝ) ≤ (n : ℝ) + 4*(h : ℝ) := by
    exact_mod_cast (show m ≤ n + 4*(h : ℤ) by omega)
  rw [show (n.toNat : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg pos.le] at cost
  linarith

end OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1_H2_R1
