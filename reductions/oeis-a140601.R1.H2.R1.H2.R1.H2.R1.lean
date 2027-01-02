import OMAReductions.R_oeis_a140601_R1_H2_R1_H2_R1
import Mathlib

/-! Cancel the column factorials before applying Legendre's digit formula.
Only the sum of two falling products of length b-a remains to be evaluated.
The prime checks have an explicit finite cutoff and imply the width bound. -/
namespace OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a140601_R1_H2_R1 (fixed_offset_iff)

def H1 : Prop :=
  ∀ a b y : ℕ, a < b → b ≤ y →
    (((b.descFactorial (b-a) + y.descFactorial (b-a)) * (y-b).factorial *
      (a+b).factorial ∣ y.factorial * b.factorial) ↔
    ((b.choose (b-a) + y.choose (b-a)) * (a+b).choose a ∣ y.choose b * b.choose (b-a)))

def H2 : Prop :=
  ∀ D r s u v : ℕ, 0 < D →
    (D*r.factorial*s.factorial ∣ u.factorial*v.factorial ↔
      ∀ p ≤ max D (max r s), p.Prime →
        (p-1)*D.factorization p + r+s + (p.digits u).sum + (p.digits v).sum ≤
          u+v + (p.digits r).sum + (p.digits s).sum)

def H3 : Prop :=
  ∀ K : ℕ, 300 < K →
    ∃ a b y : ℕ, K < a ∧ a < b ∧ 2*b < y ∧
      let d := b-a
      let D := b.descFactorial d + y.descFactorial d
      ∀ p ≤ max D y, p.Prime →
        (p-1)*D.factorization p + (p.digits y).sum + (p.digits b).sum ≤
          d + (p.digits (y-b)).sum + (p.digits (a+b)).sum

theorem main : H1 → H2 → H3 → OMA.R_oeis_a140601_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ K hK
  obtain ⟨a,b,y,ha,hb,hy,h⟩ := h₃ K hK
  let D := b.descFactorial (b-a) + y.descFactorial (b-a)
  have hd : 0 < D := Nat.add_pos_left (Nat.descFactorial_pos.mpr (Nat.sub_le ..)) _
  have H : D*(y-b).factorial*(a+b).factorial ∣ y.factorial*b.factorial := by
    apply (h₂ D (y-b) (a+b) y b hd).mpr
    intro p hle hp
    have e : (p-1)*D.factorization p + (p.digits y).sum + (p.digits b).sum ≤
        b-a + (p.digits (y-b)).sum + (p.digits (a+b)).sum :=
      h p (show p ≤ max D y by omega) hp
    omega
  have hn := (h₁ a b y hb (by omega)).mp H
  have hrow := (PascalA140601.normalized_ratio_iff hb (by omega)).mpr hn
  have he := (fixed_offset_iff a b y hb hy).mp hrow
  exact ⟨a,b,y,ha,hb,he.1,hy,he.2⟩

end OMA.R_oeis_a140601_R1_H2_R1_H2_R1_H2_R1
