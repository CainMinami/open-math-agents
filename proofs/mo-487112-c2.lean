import OMAStatements.S_mo_487112_c2
-- Problem: mo-487112-c2
-- Upstream: open-math-agents statements/mo-487112-c2.lean (declaration OMA.S_mo_487112_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! `(2x)! = x! · (x+1)^(x rising)`; for x < p the factor x! is a unit mod p, and for p ≤ 2x it
makes `(2x)! ≡ 0` while `x! ≢ 0`. Since p itself solves the congruence mod p, the least solution
is p or below p/2; solutions mod N are solutions mod every divisor d. -/

namespace OMA.P487
open OMA.S_mo_487112_c2

lemma fact2 (x : ℕ) : Nat.factorial (2 * x) = Nat.factorial x * (x + 1).ascFactorial x := by
  rw [Nat.factorial_mul_ascFactorial, two_mul]

lemma cop (p x : ℕ) (hp : p.Prime) (hx : x < p) : Nat.Coprime p (Nat.factorial x) :=
  (hp.coprime_iff_not_dvd).mpr (fun h => by rw [hp.dvd_factorial] at h; omega)

lemma part1 (p x : ℕ) (hp : p.Prime) (hx : x < p) :
    (Nat.factorial x ≡ Nat.factorial (2 * x) [MOD p] ↔
      (x + 1).ascFactorial x ≡ 1 [MOD p]) := by
  rw [fact2]
  constructor
  · intro h
    have h' : Nat.factorial x * (x + 1).ascFactorial x ≡ Nat.factorial x * 1 [MOD p] := by
      rw [mul_one]; exact h.symm
    exact Nat.ModEq.cancel_left_of_coprime (cop p x hp hx) h'
  · intro h
    have := Nat.ModEq.mul_left (Nat.factorial x) h
    rw [mul_one] at this; exact this.symm

lemma part2 (p x : ℕ) (hp : p.Prime) (hx : x < p) (h2 : p ≤ 2 * x) :
    ¬ (Nat.factorial x ≡ Nat.factorial (2 * x) [MOD p]) := by
  intro h
  have hd : p ∣ Nat.factorial (2 * x) := (hp.dvd_factorial).mpr h2
  have h0 : Nat.factorial (2 * x) ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr hd
  have : p ∣ Nat.factorial x := (Nat.modEq_zero_iff_dvd).mp (h.trans h0)
  rw [hp.dvd_factorial] at this; omega

lemma part3 (p m : ℕ) (hp : p.Prime) (hm : IsLeast (Sol p) m) : 2 * m < p ∨ m = p := by
  have hpS : p ∈ Sol p := by
    refine ⟨hp.pos, ?_⟩
    have a : Nat.factorial p ≡ 0 [MOD p] :=
      (Nat.modEq_zero_iff_dvd).mpr ((hp.dvd_factorial).mpr le_rfl)
    have b : Nat.factorial (2 * p) ≡ 0 [MOD p] :=
      (Nat.modEq_zero_iff_dvd).mpr ((hp.dvd_factorial).mpr (by omega))
    exact a.trans b.symm
  have hle : m ≤ p := hm.2 hpS
  rcases lt_or_eq_of_le hle with h | h
  · left
    by_contra hc
    exact part2 p m hp h (by omega) hm.1.2
  · right; exact h

lemma part4 (N d m n : ℕ) (hd : d ∣ N) (hm : IsLeast (Sol N) m) (hn : IsLeast (Sol d) n) :
    n ≤ m :=
  hn.2 ⟨hm.1.1, Nat.ModEq.of_dvd hd hm.1.2⟩

theorem sol_aux : type_of% @OMA.S_mo_487112_c2.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P487

theorem OMA.solution : type_of% @OMA.S_mo_487112_c2.main := OMA.P487.sol_aux
