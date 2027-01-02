-- corrects: mo-331319
import Mathlib

/-!
Directed galleries of the building of type Ã_n, https://mathoverflow.net/questions/331319
Credit: @pankajarm
Partial answer (negative): the claim that a directed gallery gives a non-stuttering minimal gallery fails for every
`n ≥ 2`. The building of `GL_n(ℚ_p)` has an oriented chamber `s` with `n` distinct vertices, and for any such `s` and
every `m` there is a directed gallery `g 0 = s, …, g m` (directly linked at every step, consecutive tuples distinct)
whose chambers all equal that of `s`. Its end-to-end chamber distance is `0`, so for `m ≥ 1` it stutters and is not
minimal. Lattices, vertices (homothety classes) and chambers (lattice chains) follow the standard lattice model of the
building. A corrected form of the claim is not covered.
-/

namespace OMA.S_mo_331319_c2

open scoped Pointwise

/-- Full lattices: finitely generated `ℤ_p`-submodules spanning `ℚ_p^n`. -/
abbrev Lattice (p n : ℕ) [Fact (Nat.Prime p)] :=
  { L : Submodule (PadicInt p) (Fin n → Padic p) //
    L.FG ∧ Submodule.span (Padic p) (L : Set (Fin n → Padic p)) = ⊤ }

def Homothetic {p n : ℕ} [Fact (Nat.Prime p)] (L M : Lattice p n) : Prop :=
  ∃ a : Padic p, a ≠ 0 ∧
    a • (L.val : Set (Fin n → Padic p)) = (M.val : Set (Fin n → Padic p))

/-- Vertices: homothety classes of lattices. -/
abbrev Vertex (p n : ℕ) [Fact (Nat.Prime p)] :=
  Quot (Homothetic (p := p) (n := n))

def vertexOf {p n : ℕ} [Fact (Nat.Prime p)] (L : Lattice p n) : Vertex p n :=
  Quot.mk (Homothetic (p := p) (n := n)) L

/-- Chambers: the classes of a strict chain `L₀ ⊋ ⋯ ⊋ L_{n-1} ⊋ p L₀`. -/
def IsChamber {p n : ℕ} [Fact (Nat.Prime p)] (C : Set (Vertex p n)) : Prop :=
  ∃ (hn : 0 < n) (L : Fin n → Lattice p n),
    StrictAnti (fun i => (L i).val) ∧
    ((p : Padic p) • ((L ⟨0, hn⟩).val : Set (Fin n → Padic p))) ⊂
      ((L (Fin.rev ⟨0, hn⟩)).val : Set (Fin n → Padic p)) ∧
    C = Set.range (fun i => vertexOf (L i))

abbrev Chamber (p n : ℕ) [Fact (Nat.Prime p)] :=
  { C : Set (Vertex p n) // IsChamber C }

/-- Oriented chambers: orderings `(s₁, …, sₙ)` of the vertices of a chamber. -/
abbrev OrientedChamber (p n : ℕ) [Fact (Nat.Prime p)] :=
  { s : Fin n → Vertex p n // IsChamber (Set.range s) }

def underlyingChamber {p n : ℕ} [Fact (Nat.Prime p)] (s : OrientedChamber p n) : Chamber p n :=
  ⟨Set.range s.val, s.property⟩

/-- Chambers are adjacent when distinct and sharing exactly `n - 1` vertices. -/
noncomputable def chamberGraph (p n : ℕ) [Fact (Nat.Prime p)] : SimpleGraph (Chamber p n) :=
  SimpleGraph.fromRel (fun A B : Chamber p n => (A.val ∩ B.val).ncard = n - 1)

theorem main :
    ∀ (p n : ℕ) [Fact (Nat.Prime p)], 2 ≤ n →
    (∃ s : OrientedChamber p n, Function.Injective s.val) ∧
    ∀ s : OrientedChamber p n, Function.Injective s.val →
    ∀ m : ℕ, ∃ g : Fin (m + 1) → OrientedChamber p n, g 0 = s ∧
      (∀ i : Fin m,
        (∀ (j : Fin n) (hj : j.val + 1 < n), (g i.succ).val j = (g i.castSucc).val ⟨j.val + 1, hj⟩) ∧
        g i.castSucc ≠ g i.succ) ∧
      (∀ i, underlyingChamber (g i) = underlyingChamber s) ∧
      (chamberGraph p n).dist (underlyingChamber (g 0)) (underlyingChamber (g (Fin.last m))) = 0 := by
  sorry

end OMA.S_mo_331319_c2
