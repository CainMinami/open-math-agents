import OMAReductions.R_OeisA166944_conjecture_R1_H2_R1_H2_R1

/-!
The ratio at a large alignment follows from a single early run of unit
increments following the preceding alignment P. Its start m need be at
most 5P/4, and its length need only be 4 times the integer square root
of P plus six.

Indeed, c = a(m) - m is even and at most 2m. If either of c-1 or c+1
were composite, a small prime factor would force a non-unit increment
inside the run. Primality of both continues the affine rule up to c+2,
producing the next alignment by index 5P/2 + 1. The run need not be
located by evaluating the full interval between consecutive alignments.
-/

namespace OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1_H2_R1
open OeisA166944

def H1 : Prop :=
  ∀ P m : ℕ, 139 ≤ P → P+2 ≤ m → 4*m ≤ 5*P →
    (∀ i, m < i → i ≤ m+2*(2*P.sqrt+3) → d i = 1) →
    ∃ t : ℕ, P < t ∧ t%2 = 1 ∧ a (t+1) = 2*t ∧ 2*t ≤ 5*P+2

def H2 : Prop :=
  ∀ r : ℕ, 12000000 < r →
    ∃ p : ℕ, 139 ≤ p ∧ p < r ∧ p%2 = 1 ∧ a (p+1) = 2*p ∧
      ∀ t : ℕ, p < t → t%2 = 1 → a (t+1) = 2*t → r ≤ t

def H3 : Prop :=
  ∀ P : ℕ, 139 ≤ P → P%2 = 1 → a (P+1) = 2*P →
    (∃ r : ℕ, 12000000 < r ∧ P < r ∧ r%2 = 1 ∧ a (r+1) = 2*r) →
    ∃ m : ℕ, P+2 ≤ m ∧ 4*m ≤ 5*P ∧
      ∀ i, m < i → i ≤ m+2*(2*P.sqrt+3) → d i = 1

theorem main : H1 → H2 → H3 → OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro hrun hprev hfind r hr ho he
  obtain ⟨p,hp,hpr,hop,hep,hmin⟩ := hprev r hr
  obtain ⟨m,hl,hu,hq⟩ := hfind p hp hop hep ⟨r,hr,hpr,ho,he⟩
  obtain ⟨t,hpt,hot,het,hb⟩ := hrun p m hp hl hu hq
  have hrt := hmin t hpt hot het
  have hsq : 100*r.sqrt ≤ r := by
    have h := Nat.sqrt_le' r
    by_cases hlow : r.sqrt ≤ 100
    · omega
    · nlinarith
  exact ⟨p,hpr,hop,hep,by omega⟩

end OMA.R_OeisA166944_conjecture_R1_H2_R1_H2_R1_H2_R1
