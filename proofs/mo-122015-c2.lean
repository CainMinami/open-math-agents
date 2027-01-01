import OMAStatements.S_mo_122015_c2
import Mathlib

namespace Hurwitz122015

theorem pair {H : Type} [Group H] (u w : H) {p q : ℕ} (hpq : Nat.Coprime p q)
    (hu : orderOf u ∣ p) (hw : orderOf w ∣ q) (h : u * w = 1) : u = 1 ∧ w = 1 := by
  have hw' : w = u⁻¹ := eq_inv_of_mul_eq_one_right h
  have hw2 : orderOf u ∣ q := by rw [hw', orderOf_inv] at hw; exact hw
  have h1 : orderOf u = 1 := Nat.eq_one_of_dvd_coprimes hpq hu hw2
  have hu1 : u = 1 := orderOf_eq_one_iff.mp h1
  refine ⟨hu1, ?_⟩
  rw [hw', hu1, inv_one]

theorem triple {H : Type} [Group H] (x y z : H) (hx : orderOf x ∣ 2) (hy : orderOf y ∣ 3)
    (hz : orderOf z ∣ 7) (h : x * y * z = 1) (h1 : x = 1 ∨ y = 1 ∨ z = 1) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  rcases h1 with rfl | rfl | rfl
  · rw [one_mul] at h
    obtain ⟨h2, h3⟩ := pair y z (by norm_num) hy hz h
    exact ⟨rfl, h2, h3⟩
  · rw [mul_one] at h
    obtain ⟨h2, h3⟩ := pair x z (by norm_num) hx hz h
    exact ⟨h2, rfl, h3⟩
  · rw [mul_one] at h
    obtain ⟨h2, h3⟩ := pair x y (by norm_num) hx hy h
    exact ⟨h2, h3, rfl⟩

theorem prime_order {H : Type} [Group H] (x : H) {p : ℕ} (hp : p.Prime) (hx : orderOf x ∣ p)
    (hne : x ≠ 1) : orderOf x = p := by
  rcases (Nat.dvd_prime hp).mp hx with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hne
  · exact h

end Hurwitz122015

open Hurwitz122015 in
theorem OMA.solution : type_of% @OMA.S_mo_122015_c2.main := by
  intro G _ a b c ha hb hc habc hgen N _ hN
  have hx : orderOf (a : G ⧸ N) ∣ 2 := ha ▸ orderOf_map_dvd (QuotientGroup.mk' N) a
  have hy : orderOf (b : G ⧸ N) ∣ 3 := hb ▸ orderOf_map_dvd (QuotientGroup.mk' N) b
  have hz : orderOf (c : G ⧸ N) ∣ 7 := hc ▸ orderOf_map_dvd (QuotientGroup.mk' N) c
  have hprod : (a : G ⧸ N) * (b : G ⧸ N) * (c : G ⧸ N) = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, habc, QuotientGroup.mk_one]
  have hall : ¬ ((a : G ⧸ N) = 1 ∨ (b : G ⧸ N) = 1 ∨ (c : G ⧸ N) = 1) := by
    intro h1
    obtain ⟨h2, h3, h4⟩ := triple _ _ _ hx hy hz hprod h1
    rw [QuotientGroup.eq_one_iff] at h2 h3 h4
    apply hN
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4
  simp only [not_or] at hall
  obtain ⟨na, nb, nc⟩ := hall
  exact ⟨prime_order _ Nat.prime_two hx na, prime_order _ Nat.prime_three hy nb,
    prime_order _ (by norm_num) hz nc⟩
