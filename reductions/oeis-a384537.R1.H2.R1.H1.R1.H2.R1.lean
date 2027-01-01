import OMAReductions.R_oeis_a384537_R1_H2_R1_H1_R1
import Mathlib

/-!
# Recovering the bases from the exponent and prime

For even a and odd q the two digit polynomials are injective modulo
2^a on the standard representatives. The bases lie in that interval,
so both are forced by a and q. Sieving at three and five further
restricts the parameters of the remaining two-variable problem.
-/

namespace OMA.R_oeis_a384537_R1_H2_R1_H1_R1_H2_R1

/-- The odd linear coefficient makes a root unique modulo 2^a. -/
def H1 : Prop := ∀ a q e : ℕ, Even a → Odd q →
    ∀ x y : ℕ, x < 2^a → y < 2^a →
      2^a ∣ 2*x^(e+1) + a*x^e + q*x + 2 →
      2^a ∣ 2*y^(e+1) + a*y^e + q*y + 2 → x = y

/-- Two modular obstructions. -/
def H2 : Prop := ∀ a q b c : ℕ, Even a → q.Prime → 300 < q →
    2^a * q^2 = 2*b^4 + a*b^3 + q*b + 2 →
    2^a * q^2 = 2*c^3 + a*c^2 + q*c + 2 →
    3 ∣ a + q ∧ a % 20 ≠ 2 ∧ a % 20 ≠ 4

/-- Test just the two canonical roots, with no Davis predicates or digit tests. -/
def H3 : Prop := ∀ a q : ℕ, 300 < q → q.Prime → 4 ≤ a → Even a →
    2^a < 3*q^2 → q < 2^(a-1) → 3 ∣ a + q → a % 20 ≠ 2 → a % 20 ≠ 4 →
    let R := fun e : ℕ => sInf {x : ℕ | 2^a ∣ 2*x^(e+1) + a*x^e + q*x + 2}
    let b := R 3
    let c := R 2
    a < b → b < c →
    2*b^4 + a*b^3 + q*b + 2 ≠ 2^a * q^2 ∨
      2*c^3 + a*c^2 + q*c + 2 ≠ 2^a * q^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384537_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 q a b c hq hp h2q _ _ ha high _ _ hbc hb _ _ eb ec _ ha4 low _ _
  have hqt : q < 2^a := low.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : c < 2^a := by
    by_contra! hx
    have hlt : 2^a * q^2 < (2^a)^3 := by
      rw [pow_succ (2^a) 2, mul_comm (2^a) (q^2)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hqt (by decide)) (by positivity)
    have hle := Nat.pow_le_pow_left hx 3
    omega
  let R := fun e : ℕ => sInf {x : ℕ | 2^a ∣ 2*x^(e+1) + a*x^e + q*x + 2}
  have pin (x e : ℕ) (hx : x < 2^a)
      (eq : 2^a * q^2 = 2*x^(e+1) + a*x^e + q*x + 2) : R e = x := by
    let S := {y : ℕ | 2^a ∣ 2*y^(e+1) + a*y^e + q*y + 2}
    have hm : x ∈ S := ⟨q^2, eq.symm⟩
    exact h1 a q e ha (hp.odd_of_ne_two (by omega)) (sInf S) x
      ((Nat.sInf_le hm).trans_lt hx) hx (Nat.sInf_mem ⟨x, hm⟩) hm
  obtain ⟨hmod, hne, hne'⟩ := h2 a q b c ha hp hq eb ec
  have test := h3 a q hq hp ha4 ha (by omega) low hmod hne hne'
  dsimp only at test
  have rb := pin b 3 (hbc.trans hc) eb
  have rc := pin c 2 hc ec
  unfold R at rb rc
  rw [rb, rc] at test
  exact (test (by omega) hbc).elim (fun h => h eb.symm) (fun h => h ec.symm)

end OMA.R_oeis_a384537_R1_H2_R1_H1_R1_H2_R1
