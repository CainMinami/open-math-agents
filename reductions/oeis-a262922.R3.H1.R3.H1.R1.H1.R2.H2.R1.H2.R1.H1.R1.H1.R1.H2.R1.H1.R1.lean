import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1`

Split of the scan leaf of the reduction above (the first hypothesis of the
power-of-two reduction of the large-pump, two-mod-six branch: pumps occur
cofinally, the slack at every sufficiently large power-of-two row is zero
modulo four — a scan — and the seed sits inside the linear envelope of the
pure iteration `next (k, x) = (k+1, (x + 2*k + 3 + R) / gcd (x + R - 1) (2*k + 4))`)
by the distance from the last pump to the next power-of-two row.

A pump is a coefficient of at least six. Between a pump and the next
power-of-two row only small coefficients (two through five) occur: a
coefficient two halves the slack (`E' = E/2`), and a coefficient three,
four or five kicks it back up to at least `(2*k + R + 1)/3`. So the
behaviour at a power-of-two row depends on how long the small-coefficient
window before it has run. Call a power-of-two row **near** when some pump
occurs within the `R` rows before it, and **far** otherwise. Every
sufficiently large power row is near, or far power rows occur cofinally —
the two conditions are exact complements, so the leaf splits by excluded
middle into:

* H1 — *near is deadly*. From a seed inside the envelope, with cofinal
  pumps, a scan at every sufficiently large power row, and a pump within
  the `R` rows before every sufficiently large power row, a unit
  coefficient is reached. The window between the pump and the power row
  is short and its entries are small coefficients; the pump drives the
  next value into the lower third, and the finitely many residue patterns
  of the pump (`d ∣ R - 3`, `k ≡ -2 [MOD d]`, `E ≡ W [MOD 2d]` with
  `W = 2R - 6`) are a finite audit.
* H2 — *far is deadly*. The same hypotheses, but far power rows occur
  cofinally. After more than `R` small steps the halvings dominate the
  kicks and the slack at the far power row is small — the scan reads a
  slack near zero, and zero is absorbing under scans (the ceiling rider);
  the next pump must then come through the arithmetic channel
  (`d ∣ R - 3`, `k ≡ -2 [MOD d]`, `E ≡ W [MOD 2d]`), a finite window again.
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- The complement of "every sufficiently large power row is near" is
"far power rows occur cofinally"; the split below uses this classical
restatement. -/
private theorem cofinal_far_of_not_eventual_near {P : ℕ → Prop}
    (h : ¬ ∃ J : ℕ, ∀ a : ℕ, J ≤ a → P a) :
    ∀ J : ℕ, ∃ a : ℕ, J ≤ a ∧ ¬ P a := by
  intro J
  refine Classical.byContradiction fun hcof => h ⟨J, fun a ha => ?_⟩
  exact Classical.byContradiction fun hpa => hcof ⟨a, ha, hpa⟩

/-- **A pump near every large power row is deadly.** If the seed sits
inside the linear envelope, pumps occur cofinally, the slack at every
sufficiently large power-of-two row is zero modulo four, and some pump
occurs within the `R` rows before every sufficiently large power-of-two
row, a unit coefficient is reached. -/
def H1 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=2 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∀ M : ℕ, ∃ j : ℕ, M ≤ (next^[j] (k,x)).1 ∧
        6 ≤ coeff (next^[j] (k,x))) →
      (∃ A : ℕ, ∀ a : ℕ, A ≤ a → k ≤ 2^a-2 ∧
        (2*(2^a-2)+R-1-(next^[2^a-2-k] (k,x)).2) % 4 = 0) →
      (∃ J : ℕ, ∀ a : ℕ, J ≤ a →
        ∃ i : ℕ, i+1 ≤ 2^a-2-k ∧ 2^a-2-k ≤ i+R ∧
          6 ≤ coeff (next^[i] (k,x))) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **Far power rows cofinally is deadly.** The same statement with far
power rows — rows with no pump within the `R` rows before them —
occurring cofinally. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=2 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∀ M : ℕ, ∃ j : ℕ, M ≤ (next^[j] (k,x)).1 ∧
        6 ≤ coeff (next^[j] (k,x))) →
      (∃ A : ℕ, ∀ a : ℕ, A ≤ a → k ≤ 2^a-2 ∧
        (2*(2^a-2)+R-1-(next^[2^a-2-k] (k,x)).2) % 4 = 0) →
      (∀ J : ℕ, ∃ a : ℕ, J ≤ a ∧
        ¬ ∃ i : ℕ, i+1 ≤ 2^a-2-k ∧ 2^a-2-k ≤ i+R ∧
          6 ≤ coeff (next^[i] (k,x))) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **The reduction.** The scan leaf of the reduction above follows from
the near leaf and the far leaf. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hnear hfar R hR hReven hmod
  refine fun k x hx henv hpumps hscan => ?_
  rcases Classical.em (∃ J : ℕ, ∀ a : ℕ, J ≤ a →
      ∃ i : ℕ, i+1 ≤ 2^a-2-k ∧ 2^a-2-k ≤ i+R ∧
        6 ≤ Nat.gcd
          (((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[i] (k,x)).2+R-1)
          (2*((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[i] (k,x)).1+4))
    with hnearwin | hfarwin
  · exact hnear R hR hReven hmod k x hx henv hpumps hscan hnearwin
  · refine hfar R hR hReven hmod k x hx henv hpumps hscan ?_
    exact cofinal_far_of_not_eventual_near
      (P := fun a => ∃ i : ℕ, i+1 ≤ 2^a-2-k ∧ 2^a-2-k ≤ i+R ∧
        6 ≤ Nat.gcd
          (((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[i] (k,x)).2+R-1)
          (2*((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[i] (k,x)).1+4))
      hfarwin

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
