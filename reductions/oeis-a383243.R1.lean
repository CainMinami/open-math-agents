import OMAStatements.S_oeis_a383243

-- Reduction oeis-a383243.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A383243. Statement by @niclorusso.
-- Gap two fails beyond the pair (3,5). For gap four the expression
-- becomes the quadratic (2*p+4)^2 - 17, and the pair is consecutive.

namespace OMA.R_oeis_a383243_R1

open OMA.S_oeis_a383243

/-- Recover consecutive one-based indices from a prime-free open interval. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ t : ℕ, p < t → t < q → ¬ t.Prime) →
    ∃ k : ℕ, 1 ≤ k ∧ prime k = p ∧ prime (k+1) = q

/-- The obstruction to a rational root after completing the square. -/
def H2 : Prop := ∀ y : ℚ, y^2 ≠ 17

/-- A simultaneous prime-values assertion for just two linear forms
and one quadratic, without any prime indexing or consecutiveness. -/
def H3 : Prop :=
  (∀ x : ℚ, (2*x+4)^2 - 17 ≠ 0) →
  (∀ d : ℕ, 1 < d → ∃ x : ℕ, 0 < x ∧ ¬ d ∣ x*(x+4)*((2*x+4)^2 - 17)) →
  ∀ B : ℕ, ∃ x > B, x.Prime ∧ (x+4).Prime ∧ ((2*x+4)^2 - 17).Prime

/-- Why the smaller fixed gap cannot give an infinite family. -/
theorem no_twins (p : ℕ) (large : 3 < p) (hp : p.Prime) (hq : (p+2).Prime) :
    ¬ (p*(p+2)*2-1).Prime := by
  have h : p % 3 ≠ 0 := by
    intro he
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  have h' : (p+2)%3 ≠ 0 := by
    intro he
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  obtain ⟨k,rfl⟩ : ∃ k, p = 3*k+2 := ⟨p/3, by omega⟩
  rw [show (3*k+2)*(3*k+2+2)*2 = 3*(6*k^2+12*k+5)+1 by ring, Nat.add_sub_cancel]
  intro hr
  have := hr.eq_one_or_self_of_dvd 3 (dvd_mul_right _ _)
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a383243.main := by
  intro index nonsquare many
  have root : ∀ x : ℚ, (2*x+4)^2 - 17 ≠ 0 :=
    fun x e => nonsquare (2*x+4) (sub_eq_zero.mp e)
  have adm : ∀ d : ℕ, 1 < d → ∃ x : ℕ, 0 < x ∧ ¬ d ∣ x*(x+4)*((2*x+4)^2 - 17) := by
    intro d hd
    by_contra! divides
    have h := Nat.dvd_gcd (divides 1 (by decide)) (divides 2 (by decide))
    change d ∣ 1 at h
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h)) hd
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨p,big,hp,hq,hv⟩ := many root adm (max 3 B)
  have gap : ∀ t : ℕ, p < t → t < p+4 → ¬ t.Prime := by
    intro t ht ht' h
    have ho := hp.eq_two_or_odd
    have ho' := h.eq_two_or_odd
    have bad (u : ℕ) (hu : u.Prime) (l : 3 < u) : u%3 ≠ 0 := by
      intro e
      have := hu.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e)
      omega
    have hp3 := bad p hp (by omega)
    have hq3 := bad (p+4) hq (by omega)
    have ht3 := bad t h (by omega)
    have eq : t = p+2 := by omega
    rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with e | e
    · apply ht3
      rw [eq, Nat.add_mod p 2 3, e] <;> decide
    · apply hq3
      rw [Nat.add_mod p 4 3, e] <;> decide
  obtain ⟨k,hk,e,f⟩ := index p (p+4) hp hq (by omega) gap
  refine ⟨(2*p+4)^2 - 17, ⟨hv, k, hk, ?_⟩, ?_⟩
  · rw [e, f, Nat.add_sub_cancel_left]
    have : (2*p+4)^2 = p*(p+4)*4+16 := by ring
    omega
  · have h : B < p := by omega
    have : 3 < p := by omega
    have sq : B+17 < (2*p+4)^2 := by nlinarith
    omega

end OMA.R_oeis_a383243_R1
