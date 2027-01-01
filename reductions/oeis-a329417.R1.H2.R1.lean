import OMAReductions.R_oeis_a329417_R1
import Mathlib

/-!
# Giuga's criterion for the odd composite case of A329417

If `n > 1` and `1^(n-1) + ... + (n-1)^(n-1) ≡ -1 (mod n)`, then every prime `p ∣ n`
satisfies `p ∣ n / p - 1` and `p - 1 ∣ n / p - 1` (Giuga 1950). Modulo `p`, the sum is
`n / p` copies of `∑ x : ZMod p, x ^ (n - 1)`, which is `-1` when `p - 1 ∣ n - 1` and `0`
otherwise (`FiniteField.sum_pow_units`). The remaining question is split by the number of
distinct prime factors: at least three (`H1`) or at most two (`H2`).
-/

namespace OMA.R_oeis_a329417_R1_H2_R1

open Finset

/-- Odd composite numbers with at least three distinct prime factors satisfy no Giuga condition. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 < n → ¬ n.Prime → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 ∧ p - 1 ∣ n / p - 1) → False

/-- Odd composite numbers with at most two distinct prime factors satisfy no Giuga condition. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 1 < n → ¬ n.Prime → n.primeFactors.card ≤ 2 →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 ∧ p - 1 ∣ n / p - 1) → False

theorem sum_zmod_pow (p : ℕ) [Fact p.Prime] {e : ℕ} (he : e ≠ 0) :
    ∑ x : ZMod p, x ^ e = if p - 1 ∣ e then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.ne_zero, fun h => ⟨Units.mk0 x h, rfl⟩⟩
  calc ∑ x : ZMod p, x ^ e = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ e := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow he,
          add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ e : ZMod p) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := by rw [FiniteField.sum_pow_units, ZMod.card]

theorem sum_range_mul (p : ℕ) [Fact p.Prime] (e m : ℕ) :
    ∑ i ∈ range (p * m), ((i : ℕ) : ZMod p) ^ e = (m : ZMod p) * ∑ x : ZMod p, x ^ e := by
  have base : ∑ i ∈ range p, ((i : ℕ) : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
    refine Finset.sum_bij' (fun (a : ℕ) _ => ((a : ℕ) : ZMod p)) (fun (x : ZMod p) _ => x.val)
      ?_ ?_ ?_ ?_ ?_
    · intro a _
      exact mem_univ _
    · intro x _
      exact mem_range.mpr (ZMod.val_lt x)
    · intro a ha
      exact ZMod.val_natCast_of_lt (mem_range.mp ha)
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro a _
      rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    have hs : ∀ x ∈ range p, ((p * m + x : ℕ) : ZMod p) ^ e = ((x : ℕ) : ZMod p) ^ e := by
      intro x _
      push_cast
      simp
    rw [sum_congr rfl hs, base]
    push_cast
    ring

private theorem mul_sub_one_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b - 1 = (a - 1) * b + (b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show (a + 1) * (b + 1) = a * (b + 1) + b + 1 by ring, Nat.add_sub_cancel]

/-- Giuga's necessary condition. -/
theorem giuga {n : ℕ} (hn : 1 < n) (hS : (∑ i ∈ Ico 1 n, i ^ (n - 1)) % n = n - 1) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 ∧ p - 1 ∣ n / p - 1 := by
  intro p hp hpn
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left m hp.pos]
  set S := ∑ i ∈ Ico 1 (p * m), i ^ (p * m - 1) with hSdef
  have h1 : p * m ∣ S + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hS, Nat.mod_eq_of_lt hn,
      Nat.sub_add_cancel hn.le, Nat.mod_self]
  have h2 : ((S : ℕ) : ZMod p) = -1 := by
    have h0 : ((S + 1 : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact (Dvd.intro m rfl).trans h1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have he : p * m - 1 ≠ 0 := by omega
  have h3 : ((S : ℕ) : ZMod p) = ∑ i ∈ range (p * m), ((i : ℕ) : ZMod p) ^ (p * m - 1) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.mul_pos hp.pos hm), hSdef]
    push_cast
    simp [zero_pow he]
  rw [h3, sum_range_mul, sum_zmod_pow p he] at h2
  split_ifs at h2 with hd
  · have hm1 : ((m - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      linear_combination -h2
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp hm1, ?_⟩
    rw [mul_sub_one_eq p m hp.one_lt.le hm] at hd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
  · simp at h2

theorem main : H1 → H2 → OMA.R_oeis_a329417_R1.H2 := by
  intro h1 h2 n hodd hn hnp hS
  have hg := giuga hn hS
  by_cases hc : 3 ≤ n.primeFactors.card
  · exact h1 n hodd hn hnp hc hg
  · exact h2 n hodd hn hnp (by omega) hg

end OMA.R_oeis_a329417_R1_H2_R1
