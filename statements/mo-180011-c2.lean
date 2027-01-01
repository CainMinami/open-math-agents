-- corrects: mo-180011
import Mathlib

/-!
MathOverflow 180011, connected Cayley graphs from (2,3,n)-triples.
We take the characteristic two option, where the subfield PSL and PGL coincide.
We require actual connectedness, independently of the order exclusion.
A simple cycle of length L through each vertex gives girth at most L.
The diameter bound uses the Rayleigh characterization of the second adjacency
eigenvalue on the orthogonal complement of constants. The last estimate applies
to every real adjacency eigenvalue (in particular the least), with eigenvectors
scaled to maximum absolute value one and sign chosen to attain one.
-/

namespace OMA.S_mo_180011_c2

abbrev PSL (F : Type) [Field F] := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

def eligible {F : Type} [Field F] (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] [CharP K 2] (H : Subgroup (PSL F)),
    H ≠ ⊤ → Nonempty (PSL K ≃* H) → ∀ g : H, orderOf g ≠ n

def graph {G : Type} [Group G] (a b c : G) :=
  SimpleGraph.mulCayley ({a,b,c} : Set G)

noncomputable def adjacency {G : Type} [Group G] (a b c : G) (f : G → ℝ) (x : G) :=
  f (x*a) + f (x*b) + f (x*c)

def secondLE {G : Type} [Group G] [Fintype G] (a b c : G) (r : ℝ) : Prop :=
  ∀ f : G → ℝ, (∑ x, f x) = 0 →
    (∑ x, f x * adjacency a b c f x) ≤ r * ∑ x, f x ^ 2

def cycleAt {G : Type} (Γ : SimpleGraph G) (L : ℕ) (x : G) : Prop :=
  3 ≤ L ∧ ∃ p : ℕ → G, p 0 = x ∧ p L = x ∧
    Set.InjOn p (Set.Iio L) ∧ ∀ i < L, Γ.Adj (p i) (p (i+1))

theorem main :
    ∀ (F : Type) [Field F] [Finite F] [CharP F 2] [Fintype (PSL F)]
      (A B : PSL F) (n : ℕ),
      orderOf A = 2 → orderOf B = 3 → orderOf (A*B) = n → eligible (F := F) n →
      Subgroup.closure ({A,B} : Set _) = ⊤ →
      let b := B*A*B⁻¹
      let c := B⁻¹*A*B
      let Γ := graph A b c
      let L := Nat.lcm n 3
      Γ.Connected →
      (∀ x, cycleAt Γ L x) ∧
      (∀ r : ℝ, secondLE A b c r → r < 2 → ∀ x y, Γ.dist x y ≤ L + 1) ∧
      (Odd L → ∀ (r : ℝ) (f : PSL F → ℝ), (∀ x, |f x| ≤ 1) → (∃ x, f x = 1) →
        (∀ x, adjacency A b c f x = r * f x) → 4 ≤ (r + 3) * (3 ^ L - 1)) := by
  sorry

end OMA.S_mo_180011_c2
