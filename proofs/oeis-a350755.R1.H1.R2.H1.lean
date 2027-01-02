import OMAReductions.R_oeis_a350755_R1_H1_R2
import Mathlib

-- Credit: @SultanovIlnur
-- Source: https://oeis.org/A350755 (Gupta's conjecture), reduction R1.H1.R2, H1.
-- We upgrade the prime-divisor result to the entire cofactor, with multiplicities.
namespace RepunitCofactor350755

-- Credit: @survexman
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a350755.R1.H1.R1.H1.lean (via LTS Wiki)
private theorem prime_length_dvd :
    ∀ m p : ℕ, m.Prime → p.Prime → p ∣ 10 ^ m - 1 → ¬ p ∣ 9 → m ∣ p - 1 := by
  intro m p hm hp hd h9
  have := Fact.mk hp
  have hpos : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h0 : ((10 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have h1 : (10 : ZMod p) ^ m = 1 := by
    rw [Nat.cast_sub hpos] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hne : (10 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne_zero] at h1
    exact zero_ne_one h1
  have hord : orderOf (10 : ZMod p) ∣ m := orderOf_dvd_of_pow_eq_one h1
  rcases (Nat.dvd_prime hm).1 hord with h | h
  · exfalso
    rw [orderOf_eq_one_iff] at h
    apply h9
    have : ((9 : ℕ) : ZMod p) = 0 := by
      have : (10 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h
      push_cast
      linear_combination this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  · rw [← h]
    exact ZMod.orderOf_dvd_card_sub_one hne

private lemma product_one (m : ℕ) (l : List ℕ) (h : ∀ p ∈ l, p ≡ 1 [MOD m]) :
    l.prod ≡ 1 [MOD m] := by
  induction l with
  | nil => exact Nat.ModEq.refl 1
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simpa only [List.prod_cons, one_mul] using hp.mul hl

end RepunitCofactor350755

open RepunitCofactor350755

theorem OMA.solution : OMA.R_oeis_a350755_R1_H1_R2.H1 := by
  intro m t hm hm2 _ ht hd h3
  have ht0 : t ≠ 0 := by omega
  have cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm2
  have residues : ∀ p ∈ t.primeFactorsList, p ≡ 1 [MOD 2 * m] := by
    intro p hmem
    obtain ⟨hp, hpt⟩ := (Nat.mem_primeFactorsList ht0).mp hmem
    have hpd := dvd_trans hpt hd
    have h9 : ¬ p ∣ 9 := by
      intro h
      have hthree := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from h)
      exact h3 p hp hpt ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hthree).symm
    have hm1 := prime_length_dvd m p hm hp hpd h9
    have h2 : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd with rfl | odd
      · have hpow : 2 ∣ 10 ^ m := dvd_pow (by decide) hm.ne_zero
        have hpos : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
        omega
      · omega
    exact ((Nat.modEq_iff_dvd' hp.one_le).mpr (cop.mul_dvd_of_dvd_of_dvd h2 hm1)).symm
  have h := product_one (2 * m) t.primeFactorsList residues
  rw [Nat.prod_primeFactorsList ht0] at h
  change t % (2 * m) = 1 % (2 * m) at h
  exact Eq.trans h (Nat.mod_eq_of_lt (by have := hm.two_le; omega : 1 < 2 * m))
