import OMAReductions.R_oeis_a260411_R1
import Mathlib

/-! A sieve by prime classes modulo eight for the shifted cube problem. -/

open OMA.R_oeis_a260411_R1

namespace OMA.R_oeis_a260411_R1_H1_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → (p%8 = 1 ∨ p%8 = 3) →
  ∃ a b : ℕ, a^2 + 2*b^2 = p

def H2 : Prop := ∀ P : ℕ → Prop, P 1 →
  (∀ p : ℕ, p.Prime → (p%8 = 1 ∨ p%8 = 3) → P p) →
  (∀ a b : ℕ, P a → P b → P (a*b)) →
  ∀ m : ℕ, (m%8 = 1 ∨ m%8 = 3) →
  (∀ p : ℕ, p.Prime → p ∣ m → p^2 ≤ m → p%8 = 1 ∨ p%8 = 3) → P m

def H3 : Prop := ∀ m a b : ℕ, m%5 = 2 → a^2 + 2*b^2 = 8*m+1 →
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ y^2 + z*(z+1)/2 = m

def H4 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  ¬(∃ x p q : ℕ, 0 < x ∧ p%2=1 ∧ (p%3≠0 ∨ q%3≠0) ∧
    8*n+1=8*x^3+9^2*(p^2+8*q^2)) →
  ∃ x : ℕ, 0 < x ∧ x^3 < n ∧ (n-x^3)%5 = 2 ∧
    ∀ p : ℕ, p.Prime → p ∣ 8*(n-x^3)+1 → p^2 ≤ 8*(n-x^3)+1 →
      p%8 = 1 ∨ p%8 = 3

lemma compose_norms (u v : ℕ)
    (hu : ∃ a b : ℕ, a^2+2*b^2 = u) (hv : ∃ c d : ℕ, c^2+2*d^2 = v) :
    ∃ e f : ℕ, e^2+2*f^2 = u*v := by
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  refine ⟨((a:ℤ)*c-2*b*d).natAbs,a*d+b*c,?_⟩
  zify
  rw [sq_abs]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a260411_R1.H1 := by
  intro prime sieve decode residual
  obtain ⟨N,h⟩ := residual
  refine ⟨N,fun n hn avoid => ?_⟩
  obtain ⟨x,hx,hxn,h5,htest⟩ := h n hn avoid
  obtain ⟨a,b,he⟩ := sieve (fun t => ∃ a b : ℕ, a^2+2*b^2 = t)
    ⟨1,0,by decide⟩ prime compose_norms (8*(n-x^3)+1) (Or.inl (by omega)) htest
  obtain ⟨y,z,hy,hz,eqn⟩ := decode (n-x^3) a b h5 he
  have hle : z ≤ z*(z+1)/2 := by
    have := tri z
    have := Nat.le_self_pow (by decide : 2 ≠ 0) z
    nlinarith
  exact ⟨(x,y),(test n x y).mpr ⟨hx,hy,z,hz,by omega,by omega⟩⟩

end OMA.R_oeis_a260411_R1_H1_R1
