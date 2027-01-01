import OMAStatements.S_mo_56144_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56144_c2.main := by
  intro q _ a
  refine ⟨fun ha N => ?_, fun ha N => ?_⟩
  · have htot : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
    rw [eq_inv_mul_iff_mul_eq₀ htot]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold OMA.S_mo_56144_c2.primesIn
    rw [Finset.filter_filter]
    congr 1
    ext p
    simp [eq_comm]
  · rw [Finset.card_le_one]
    intro p1 h1 p2 h2
    unfold OMA.S_mo_56144_c2.primesIn at h1 h2
    simp only [Finset.mem_filter] at h1 h2
    obtain ⟨_, hp1, e1⟩ := h1
    obtain ⟨_, hp2, e2⟩ := h2
    have hd : p1 ∣ q := by
      by_contra hnd
      have hc : Nat.Coprime p1 q := (Nat.Prime.coprime_iff_not_dvd hp1).mpr hnd
      exact ha (e1 ▸ (ZMod.unitOfCoprime p1 hc).isUnit)
    have hm : p1 ≡ p2 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff, e1, e2]
    have hm' : p1 ≡ p2 [MOD p1] := Nat.ModEq.of_dvd hd hm
    have : p1 ∣ p2 := by
      have := hm'.symm
      unfold Nat.ModEq at this
      rw [Nat.mod_self] at this
      exact Nat.dvd_of_mod_eq_zero this
    exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp this
