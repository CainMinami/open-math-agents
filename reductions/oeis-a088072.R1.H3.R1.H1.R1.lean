import OMAReductions.R_oeis_a088072_R1_H3_R1
import Mathlib

/-! Use a short vector in the congruence lattice for a square root of two.
Its norm has absolute value exactly the base. Coprimality of the conjugate
factors then turns the exponent question into a unit times a power having
second coefficient one in the ring of integers of the real quadratic field. -/

namespace OMA.R_oeis_a088072_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b e : ℕ, 1 < a → 3 ≤ e → a^e+2=b^2 →
    Odd e ∧ a % 8 = 7 ∧ Odd b

def H2 : Prop :=
  ∀ a b : ℕ, 1 < a → a % 8 = 7 → (a:ℤ) ∣ (b:ℤ)^2-2 →
    ∃ z : Zsqrtd 2, z.norm.natAbs = a ∧ z.re^2 ≤ a ∧ z.im^2 ≤ a ∧
      (a:ℤ) ∣ z.re - b*z.im

def H3 : Prop :=
  ∀ a b e : ℕ, 1 < a → 3 ≤ e → Odd b → a^e+2=b^2 →
    ∀ z : Zsqrtd 2, z.norm.natAbs = a → (a:ℤ) ∣ z.re - b*z.im →
      ∃ u : Zsqrtd 2, u.norm.natAbs = 1 ∧ (u*z^e).im = 1

def H4 : Prop :=
  ∃ E : ℕ, ∀ (z u : Zsqrtd 2) (e : ℕ), 3 ≤ e → Odd e →
    1 < z.norm.natAbs → z.norm.natAbs % 8 = 7 →
    z.re^2 ≤ (z.norm.natAbs:ℤ) → z.im^2 ≤ (z.norm.natAbs:ℤ) →
    u.norm.natAbs = 1 → (u*z^e).im = 1 → e ≤ E

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088072_R1_H3_R1.H1 := by
  rintro hres hgen hpeel ⟨E,hE⟩
  refine ⟨E, ?_⟩
  intro a b e ha he h
  obtain ⟨ho,h8,hb⟩ := hres a b e ha he h
  have hd : (a:ℤ) ∣ (b:ℤ)^2-2 := by
    have hh : (a:ℤ)^e + 2 = (b:ℤ)^2 := by exact_mod_cast h
    rw [← hh, add_sub_cancel_right]
    exact dvd_pow_self _ (by omega)
  obtain ⟨z,hz,hx,hy,hg⟩ := hgen a b ha h8 hd
  obtain ⟨u,hu,hcoef⟩ := hpeel a b e ha he hb h z hz hg
  refine hE z u e he ho ?_ ?_ ?_ ?_ hu hcoef
  · rwa [hz]
  · rwa [hz]
  · rwa [hz]
  · rwa [hz]

end OMA.R_oeis_a088072_R1_H3_R1_H1_R1
