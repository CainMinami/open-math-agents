import OMAReductions.R_oeis_a083561_R2_H2_R1_H1_R1
import Mathlib

/-! A descent blocks reuse of the previous maximizing summand. -/

open OMA.S_oeis_a083561

namespace Drop

def key (b v : ℕ) : ℕ := b * (b+1) - 3 * (v+1) + (3 * (v+1) - b * (b+1))

theorem obstruction (a : ℕ → ℕ)
    (prev : ∀ i : ℕ, 0 < i → ∃ j < i, a i = i + a j)
    (lift : ∀ i b : ℕ, 0 < i → i < b → b.Coprime (a i) → b + a i ≤ a b)
    (zero : a 0 = 0) (k : ℕ) (he : a (6*k+3) % 6 = 2) (hd : a (6*k+4) < a (6*k+3)) :
    ∃ d : ℕ, d.Prime ∧ d ∣ 3*k+2 ∧ d ∣ key (6*k+4) (a (6*k+3)) := by
  obtain ⟨i,hi,hx⟩ := prev (6*k+3) (by omega)
  have hp : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega, zero] at hx
    omega
  have nc : ¬ (6*k+4).Coprime (a i) := by
    intro hc
    have := lift i (6*k+4) hp (by omega) hc
    omega
  obtain ⟨d,hdp,hb,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have hx' : d ∣ a (6*k+3) + 1 := by
    rw [hx, show 6*k+3+a i+1 = 6*k+4+a i by omega]
    exact dvd_add hb hv
  have h2 : ¬ d ∣ 2 := by
    intro ht
    have eq := (Nat.dvd_prime Nat.prime_two).mp ht
    have := hdp.two_le
    rw [show d = 2 by omega] at hx'
    omega
  have hhalf : d ∣ 3*k+2 := by
    rw [show 6*k+4 = 2*(3*k+2) by omega] at hb
    exact (hdp.dvd_mul.mp hb).resolve_left h2
  have h₁ := dvd_mul_of_dvd_left hb (6*k+4+1)
  have h₂ := dvd_mul_of_dvd_right hx' 3
  exact ⟨d,hdp,hhalf,dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)⟩

end Drop

theorem OMA.solution : OMA.R_oeis_a083561_R2_H2_R1_H1_R1.H1 := by
  obtain ⟨p,hp⟩ := OMA.R_oeis_a083561_R2.parents
  have prev (i : ℕ) (hi : 0 < i) : ∃ j < i, a i = i + a j :=
    ⟨p i, (hp i hi).1, (hp i hi).2.2⟩
  have lift (i b : ℕ) (hi : 0 < i) (lt : i < b) (hc : b.Coprime (a i)) :
      b + a i ≤ a b := by
    obtain ⟨j,_,_,le,_,eq⟩ := OMA.R_oeis_a083561_R2.transfer_parent hi lt hc
    rw [eq]
    exact Nat.add_le_add_left le b
  intro k he hd
  exact Drop.obstruction a prev lift rfl k he hd
