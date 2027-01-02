import OMAStatements.S_mo_91850_c2
import Mathlib

open OMA.S_mo_91850_c2

namespace W2C91850

theorem neg_one_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (g : ZMod p) (hg : orderOf g = p - 1) :
    g ^ ((p - 1) / 2) = -1 := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hodd : (p - 1) / 2 * 2 = p - 1 := by
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · exfalso; have := this (Nat.dvd_of_mod_eq_zero h); omega
      · exact h
    omega
  have hsq : g ^ ((p - 1) / 2) * g ^ ((p - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, mul_comm, hodd, ← hg, pow_orderOf_eq_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exfalso
    exact pow_ne_one_of_lt_orderOf (by omega) (by rw [hg]; omega) h
  · exact h

theorem neg_iff1 {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (g : ZMod p) :
    orderOf g = p - 1 → orderOf (-g) = p - 1 := by
  intro hg
  have hp : p ≠ 2 := by omega
  have e : -g = g ^ ((p - 1) / 2 + 1) := by
    rw [pow_succ, neg_one_eq hp g hg]; ring
  rw [e, Nat.Coprime.orderOf_pow, hg]
  rw [hg]
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 4 * k := ⟨(p - 1) / 4, by omega⟩
  rw [hk, show 4 * k / 2 + 1 = 1 + 2 * k by omega]
  apply Nat.Coprime.mul_left
  · rw [show 4 = 2 ^ 2 by rfl]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    exact ⟨k, by ring⟩
  · rw [Nat.coprime_comm, show 1 + 2 * k = 1 + k * 2 by ring, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left k

theorem neg_iff {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1) (g : ZMod p) :
    orderOf (-g) = p - 1 ↔ orderOf g = p - 1 :=
  ⟨fun h => by simpa using neg_iff1 h4 (-g) h, neg_iff1 h4 g⟩

theorem cast_sub {p : ℕ} (x : ℕ) (hx : x ≤ p) : ((p - x : ℕ) : ZMod p) = -(x : ZMod p) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub]

end W2C91850

open W2C91850 in
theorem OMA.solution : type_of% @OMA.S_mo_91850_c2.main := by
  intro p _
  have hp2 := (Fact.out : p.Prime).two_le
  refine ⟨?_, ?_, ?_⟩
  · rw [← IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (by rw [ZMod.card_units p])]
    symm
    apply Finset.card_bij (fun (u : (ZMod p)ˣ) (_ : u ∈ Finset.univ.filter (fun a : (ZMod p)ˣ => orderOf a = p - 1)) => (u : ZMod p).val)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_filter, Finset.mem_Icc, P]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero]; exact u.ne_zero
      · have := ZMod.val_lt (u : ZMod p); omega
      · rw [ZMod.natCast_zmod_val, orderOf_units, hu]
    · intro a _ b _ h
      exact Units.ext (ZMod.val_injective p h)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, P] at hx
      have hfin : IsOfFinOrder (x : ZMod p) := by
        apply orderOf_pos_iff.mp; omega
      refine ⟨hfin.isUnit.unit, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← orderOf_units, IsUnit.unit_spec, hx.2]
      · rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (by omega)]
  · intro h4 a ha
    apply Finset.card_nbij' (fun x => p - x) (fun x => p - x)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, P] at hx ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [cast_sub x (by omega), neg_iff h4]; exact hx.2
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq, P] at hx ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [cast_sub x (by omega), neg_iff h4]; exact hx.2
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx
      simp only; omega
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx
      simp only; omega
  · intro h4 x h1 h2 hx hn
    unfold P at hx hn
    rw [cast_sub x (by omega)] at hn
    have hp : p ≠ 2 := by omega
    have e := neg_one_eq hp _ hx
    have hm : (p - 1) / 2 % 2 = 1 := by omega
    have hone : (-(x : ZMod p)) ^ ((p - 1) / 2) = 1 := by
      rw [Odd.neg_pow (Nat.odd_iff.mpr hm), e, neg_neg]
    have := orderOf_le_of_pow_eq_one (by omega) hone
    omega
