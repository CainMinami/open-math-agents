import OMAReductions.R_oeis_a083758_R1_H2_R1_H1_R1
import Mathlib

/-! # Avoiding a finite family of bilinear forms in the decimal prefix

The suffix has three digits. Once the smaller of the two factor residues
is known, inversion modulo 1000 determines the other. Their product gives
a fixed carry for that form.
-/

namespace OMA.R_oeis_a083758_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a083758

/-- Split off two blocks of three digits and compute the exact carry. -/
def H1 : Prop := ∀ p X : ℕ, 150 < p → p ≤ 300 → ¬(concat10 X p).Prime →
    ∃ r s a b : ℕ, r ≤ s ∧ s < 1000 ∧ (r*s)%1000 = p ∧
      1 < 1000*a+r ∧ 1 < 1000*b+s ∧ a ≤ X ∧ b ≤ X ∧
      X = 1000*a*b + a*s + b*r + (r*s)/1000

/-- The second residue is a function of the first. -/
def H2 : Prop := ∀ p r s : ℕ, p.Prime → 150 < p → p ≤ 300 → s < 1000 →
    (r*s)%1000 = p → r.Coprime 1000 ∧ s = ((r:ZMod 1000)⁻¹ * p).val

/-- The greedy prefixes escape the union of the bilinear images
at arbitrarily large indices. -/
def H3 : Prop := ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → ∀ N : ℕ, ∃ n ≥ N,
    let X := concatList (seqRev n).reverse
    ∀ r : ℕ, r < 1000 → r.Coprime 1000 →
      let s := ((r:ZMod 1000)⁻¹ * p).val
      r ≤ s → ∀ a b : ℕ, a ≤ X → b ≤ X → 1 < 1000*a+r → 1 < 1000*b+s →
        X ≠ 1000*a*b + a*s + b*r + (r*s)/1000

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083758_R1_H2_R1_H1_R1.H2 := by
  intro factors invert avoid p hl hu hp _ _ N
  obtain ⟨n,hn,ha⟩ := avoid p hl hu hp N
  refine ⟨n,hn,?_⟩
  by_contra h
  obtain ⟨r,s,a,b,hrs,hs,he,h1,h2,ha',hb,hx⟩ := factors p _ hl hu h
  obtain ⟨hc,hi⟩ := invert p r s hp hl hu hs he
  have hh := ha r (hrs.trans_lt hs) hc
  dsimp only at hh
  rw [← hi] at hh
  exact hh hrs a b ha' hb h1 h2 hx

end OMA.R_oeis_a083758_R1_H2_R1_H1_R1_H2_R1
