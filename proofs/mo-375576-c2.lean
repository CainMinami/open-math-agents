import OMAStatements.S_mo_375576_c2
import Mathlib

namespace PfMO375576
open OMA.S_mo_375576_c2

lemma mem_of {A : Type} [CommRing A] (u : Aˣ) (y : A) : y * ((u : A) ^ 2 - 1) ∈ N A :=
  AddSubgroup.subset_closure ⟨u, y, by ring⟩

lemma le_of {A : Type} [CommRing A] (I : Ideal A) (h : ∀ u : Aˣ, (u : A) ^ 2 - 1 ∈ I) :
    N A ≤ I.toAddSubgroup := by
  apply (AddSubgroup.closure_le _).2
  rintro x ⟨u, a, rfl⟩
  have : (u : A) ^ 2 * a - a = a * ((u : A) ^ 2 - 1) := by ring
  rw [this]
  exact I.mul_mem_left a (h u)

lemma unit_of {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact h

lemma exact_case {p : ℕ} [Fact p.Prime] (n : ℕ) (c : ℤ_[p]) (hc : c = (p : ℤ_[p]) ^ n)
    (u0 : ℤ_[p]ˣ) (hu0 : (u0 : ℤ_[p]) ^ 2 - 1 = c)
    (hsq : ∀ v : (ZMod (p ^ n))ˣ, (v : ZMod (p ^ n)) ^ 2 = 1) :
    (N ℤ_[p] : Set ℤ_[p]) = {x | c ∣ x} := by
  ext x
  constructor
  · intro hx
    have h := le_of (Ideal.span {c}) (fun u => by
      rw [hc, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
      exact hsq (Units.map (PadicInt.toZModPow n).toMonoidHom u)) hx
    exact Ideal.mem_span_singleton.1 h
  · rintro ⟨y, rfl⟩
    have := mem_of u0 y
    rw [hu0, mul_comm] at this
    exact this

end PfMO375576

open OMA.S_mo_375576_c2 PfMO375576 in
theorem OMA.solution : type_of% @OMA.S_mo_375576_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h5 _
    have h2 : IsUnit (2 : ℤ_[p]) := unit_of _ (by
      rw [map_ofNat]
      intro h
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd (by norm_num) this
      omega)
    have h3 : IsUnit (3 : ℤ_[p]) := unit_of _ (by
      rw [map_ofNat]
      intro h
      have := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd (by norm_num) this
      omega)
    rw [eq_top_iff]
    intro x _
    have := mem_of h2.unit (x * (h3.unit⁻¹ : ℤ_[p]ˣ))
    have e : ((h2.unit : ℤ_[p]) ^ 2 - 1) = h3.unit := by simp; norm_num
    rw [e, mul_assoc, Units.inv_mul, mul_one] at this
    exact this
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have h2 : IsUnit (2 : ℤ_[3]) := unit_of _ (by rw [map_ofNat]; intro h; have := (ZMod.natCast_eq_zero_iff 2 3).1 (by exact_mod_cast h); norm_num at this)
    exact exact_case 1 3 (by norm_num) h2.unit (by simp; norm_num) (by decide)
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have h3 : IsUnit (3 : ℤ_[2]) := unit_of _ (by rw [map_ofNat]; intro h; have := (ZMod.natCast_eq_zero_iff 3 2).1 (by exact_mod_cast h); norm_num at this)
    exact exact_case 3 8 (by norm_num) h3.unit (by simp; norm_num) (by decide)
