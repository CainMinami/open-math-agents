import OMAReductions.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1
/-!
Normalize the three simultaneous divisibilities by a single unit modulo
d = abc. The resulting count uses just three fixed affine forms on a
plain initial interval. The second step transfers its logarithmic density
through the integer cutoff for the cubic inequality.
-/

namespace OMA.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1_H1_R1
open Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    let d := a*b*c
    ∃ r : ℕ, 0 < r ∧ r < d ∧ d ∣ r*(a*b+a*c+b*c)+(a+b+c) ∧
      ∃ N : ℕ → ℕ, (∀ X, X < (d*(N X+1)+r)^3*d) ∧
        (∀ X, 0 < N X → (d*N X+r)^3*d ≤ X) ∧
        ∀ X, ((Icc 1 X).filter fun g => d < g ∧ g^3*d ≤ X ∧
          a ∣ g*(b*c)+(b+c) ∧ b ∣ g*(a*c)+(a+c) ∧ c ∣ g*(a*b)+(a+b) ∧
          (g*a+1).Prime ∧ (g*b+1).Prime ∧ (g*c+1).Prime).card =
        ((Icc 1 (N X)).filter fun n =>
          ((d*n+r)*a+1).Prime ∧ ((d*n+r)*b+1).Prime ∧ ((d*n+r)*c+1).Prime).card

def H2 : Prop :=
  ∀ (d r : ℕ) (N : ℕ → ℕ), 0 < d →
    (∀ X, X < (d*(N X+1)+r)^3*d) → (∀ X, 0 < N X → (d*N X+r)^3*d ≤ X) →
    ∀ (F : ℕ → ℝ) (L : ℝ),
    Tendsto (fun n : ℕ => F n * (Real.log n ^ 3 / n)) atTop (nhds L) →
    ∃ M : ℝ, Tendsto (fun X : ℕ =>
      F (N X) * (Real.log X ^ 3 / (X:ℝ)^(1/3:ℝ))) atTop (nhds M)

def H3 : Prop :=
  ∀ a b c : ℕ, 150 < a → a ≤ 300 → a < b → b < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    let d := a*b*c
    ∀ r : ℕ, 0 < r → r < d → d ∣ r*(a*b+a*c+b*c)+(a+b+c) →
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      (↑((Icc 1 n).filter fun j =>
        ((d*j+r)*a+1).Prime ∧ ((d*j+r)*b+1).Prime ∧ ((d*j+r)*c+1).Prime).card : ℝ) *
        (Real.log n ^ 3 / n)) atTop (nhds L)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro linear transfer density a b c ha hb _ _ hab hbc ab ac bc
  let d := a*b*c
  obtain ⟨r,hr,rd,good,N,upper,lower,eq⟩ :=
    linear a b c (by omega) hab hbc ab ac bc
  let F := fun n : ℕ => (↑((Icc 1 n).filter fun j =>
    ((d*j+r)*a+1).Prime ∧ ((d*j+r)*b+1).Prime ∧ ((d*j+r)*c+1).Prime).card : ℝ)
  obtain ⟨L,hL⟩ := density a b c ha hb hab hbc ab ac bc r hr rd good
  obtain ⟨M,hM⟩ := transfer d r N (hr.trans rd) upper lower F L hL
  refine ⟨M,by intro h; omega,?_⟩
  simp_rw [eq]
  exact hM

end OMA.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1_H1_R1

