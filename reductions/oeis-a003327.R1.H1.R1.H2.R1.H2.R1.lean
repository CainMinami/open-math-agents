import OMAReductions.R_oeis_a003327_R1_H1_R1_H2_R1
import Mathlib

/-! With d the nonnegative difference of the two displacements, the
weighted sum of their squares yields an ordinary square after subtracting
m*k*d^2. Recover both displacements by congruence and linear inequalities.
For each input the remaining search has three bounded indices. -/
namespace OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H2_R1

open Nat

def H1 : Prop :=
  ∀ N m k u v d : ℕ, 0 < m → u = v+d →
    (N = m^3+k^3+3*(m*u^2+k*v^2) ↔
      (m+k)*N = (m+k)*(m^3+k^3) +
        3*((m*d+(m+k)*v)^2+m*k*d^2))

def H2 : Prop :=
  ∀ m k d z : ℕ, 0 < m → m*d ≤ z → z < m*d+(m+k)*k →
    z+k*d < (m+k)*m → z ≡ m*d [MOD m+k] →
    ∃ u v : ℕ, u < m ∧ v < k ∧ u = v+d ∧ z = m*d+(m+k)*v

def H3 : Prop :=
  ∀ N : ℕ, 7373170280034 < 6*N+4 →
    (∀ q e : ℕ, 1 < e → 6*N+4 = q*e^3 → q ≤ 7373170279850) →
    ∃ m k d : ℕ, 0 < m ∧ 0 < k ∧ (m+k)%3 = 2 ∧ m^3+k^3 ≤ 3*N+2 ∧ d < m ∧
      let R := (3*N+2-(m^3+k^3))/3
      let W := (m+k)*R - m*k*d^2
      let z := Nat.sqrt W
      m*k*d^2 ≤ (m+k)*R ∧ z^2 = W ∧ z ≡ m*d [MOD m+k] ∧
      m*d ≤ z ∧ z < m*d+(m+k)*k ∧ z+k*d < (m+k)*m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003327_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hr _ hev hn hl
  let N := n/6
  have he : n = 6*N+4 := by unfold N; omega
  obtain ⟨m,k,d,hm,_,hs,hb,_,hh⟩ := h₃ N (by omega) (by rw [← he]; exact hn)
  let R := (3*N+2-(m^3+k^3))/3
  let W := (m+k)*R - m*k*d^2
  let z := Nat.sqrt W
  obtain ⟨hp,hz,hc,hlo,hup,hend⟩ := hh
  obtain ⟨u,v,hu,hv,hd,hv'⟩ := h₂ m k d z hm hlo hup hend hc
  refine ⟨m,k,u,v,hu,hv,?_⟩
  have cube (x : ℕ) : x^3 % 3 = x%3 := by
    rw [Nat.pow_mod]
    rcases show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega with h|h|h <;> rw [h]
  have ha : n/2 = m^3+k^3+3*R := by
    have hm' := cube m
    have hk' := cube k
    unfold R
    omega
  have hw : (m+k)*R = z^2+m*k*d^2 := by
    change z^2 = (m+k)*R - m*k*d^2 at hz
    change m*k*d^2 ≤ (m+k)*R at hp
    omega
  apply (h₁ (n/2) m k u v d hm hd).mpr
  rw [← hv', ha, ← hw]
  ring

end OMA.R_oeis_a003327_R1_H1_R1_H2_R1_H2_R1
