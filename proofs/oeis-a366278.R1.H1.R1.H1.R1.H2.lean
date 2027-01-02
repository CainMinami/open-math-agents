import OMAReductions.R_oeis_a366278_R1_H1_R1_H1_R1
import Mathlib

open Finset

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a366278_R1_H1_R1_H1_R1.H2 := by
  intro x w a ha eq
  constructor
  · have hx : x%17 ≡ x [MOD 17] := Nat.mod_mod _ _
    have hw : w%17 ≡ w [MOD 17] := Nat.mod_mod _ _
    have h := (hx.pow 4).add (hw.mul_left 15)
    rw [eq] at h
    have cert : ∀ u v : Fin 17, 17 ∣ u.val^4+15*v.val → v.val ∈ [0,2,8,9,15] := by decide
    exact cert ⟨x%17,by omega⟩ ⟨w%17,by omega⟩
      ((h.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _))
  · intro b hw
    subst w
    have modpow (q : ℕ) (hq : 2^24 ≡ 1 [MOD q]) (t : ℕ) :
        2^t ≡ 2^(t%24) [MOD q] := by
      have e := (hq.pow (t/24)).mul_left (2^(t%24))
      rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at e
    have localSol (q : ℕ) (hp : 0 < q) (hq : 2^24 ≡ 1 [MOD q]) :
        ∃ z : Fin q, (z.val^4 + 15*(1+2^(b%24))) % q = (17*2^(a%24)) % q := by
      refine ⟨⟨x%q,Nat.mod_lt x hp⟩,?_⟩
      have hx : x%q ≡ x [MOD q] := Nat.mod_mod x q
      have lhs := (hx.pow 4).add (((modpow q hq b).symm.add_left 1).mul_left 15)
      rw [eq] at lhs
      exact lhs.trans ((modpow q hq a).mul_left 17)
    have cert : ∀ u v : Fin 24, u.val%4=3 →
        (∃ z : Fin 13, (z.val^4 + 15*(1+2^v.val))%13 = (17*2^u.val)%13) →
        (∃ z : Fin 17, (z.val^4 + 15*(1+2^v.val))%17 = (17*2^u.val)%17) →
        (∃ z : Fin 241, (z.val^4 + 15*(1+2^v.val))%241 = (17*2^u.val)%241) →
        u.val = 3 ∧ v.val = 3 := by decide +kernel
    exact cert ⟨a%24,by omega⟩ ⟨b%24,by omega⟩ (by dsimp; omega)
      (localSol 13 (by decide) (by decide)) (localSol 17 (by decide) (by decide))
      (localSol 241 (by decide) (by decide))
