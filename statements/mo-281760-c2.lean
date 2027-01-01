-- corrects: mo-281760
import Mathlib

namespace OMA.S_mo_281760_c2
noncomputable section

/-!
We use oriented simplex disks as characteristic disks. The group has the
discrete topology throughout, so continuity of the action is tested one
group element at a time. Cell coordinates are (dimension, orbit, translate).
-/
abbrev Disk (n : ℕ) := stdSimplex ℝ (Fin (n+1))
def Inside {n : ℕ} (t : Disk n) : Prop := ∀ i, 0 < t.val i

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

structure Cells (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] where
  rank : ℕ → ℕ
  bounded : ∃ N, ∀ n, N < n → rank n = 0
  disk : ∀ n, Fin (rank n) → Disk n → X

def Cells.skel (C : Cells G X) (n : ℕ) : Set X :=
  {x | ∃ k < n, ∃ i : Fin (C.rank k), ∃ g : G, ∃ t, g • C.disk k i t = x}

/-- The skeleton indexed by n contains the cells of dimension strictly below n.
Local finiteness plus compactness of the disks gives closure finiteness. -/
structure IsFreeCW (C : Cells G X) : Prop where
  action : ∀ g : G, Continuous (fun x : X => g • x)
  free : ∀ (g : G) (x : X), g • x = x → g = 1
  proper : ∀ K : Set X, IsCompact K → {g : G | ∃ x ∈ K, g • x ∈ K}.Finite
  continuous : ∀ n i, Continuous (C.disk n i)
  embedding : ∀ n i, Topology.IsEmbedding
    (fun t : {t : Disk n // Inside t} => C.disk n i t.val)
  attaching : ∀ n i t, ¬ Inside t → C.disk n i t ∈ C.skel n
  cover : ∀ x : X, ∃ n i, ∃ g : G, ∃ t : Disk n, Inside t ∧ g • C.disk n i t = x
  disjoint : ∀ n i (g : G) t m j (h : G) u, Inside t → Inside u →
    g • C.disk n i t = h • C.disk m j u → n = m ∧ i.val = j.val ∧ g = h
  weak : ∀ S : Set X, (∀ n i (g : G), IsClosed ((fun t => g • C.disk n i t) ⁻¹' S)) →
    IsClosed S
  locallyFinite : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ n i, {g : G | ∃ t, g • C.disk n i t ∈ U}.Finite

abbrev Chains (X : Type) (n : ℕ) := (Disk n → X) →₀ ℤ

def SupportedIn {n : ℕ} (z : Chains X n) (S : Set X) : Prop :=
  ∀ f ∈ z.support, Continuous f ∧ ∀ t, f t ∈ S

def bd {n : ℕ} (f : Disk (n+1) → X) : Chains X n :=
  ∑ i : Fin (n+2), Finsupp.single (f ∘ stdSimplex.map i.succAbove) ((-1 : ℤ)^i.val)

abbrev GR (G : Type) [Group G] := MonoidAlgebra ℤ G
abbrev Incidence (G : Type) [Group G] (r : ℕ → ℕ) :=
  ∀ n : ℕ, Fin (r (n+1)) → Fin (r n) → GR G

/-- The boundary of each characteristic simplex represents the indicated
sum of oriented cells in H_n(X^n, X^(n-1)). Equality there means the
difference is a singular boundary in X^n plus a chain in X^(n-1). -/
def Cellular (C : Cells G X) (D : Incidence G C.rank) : Prop :=
  ∀ n i, ∃ b : Chains X (n+1), ∃ a : Chains X n,
    SupportedIn b (C.skel (n+1)) ∧ SupportedIn a (C.skel n) ∧
    bd (C.disk (n+1) i) =
      (∑ j : Fin (C.rank n), (D n i j).coeff.sum fun g z =>
        Finsupp.single (fun t => g • C.disk n j t) z) +
      b.sum (fun f z => z • bd f) + a

/-!
In the cellular basis, Hom over the group ring is a column of group
ring values, with scalars acting on the right. For a finite group Q
this also parametrizes all integral cochains by taking the coefficient
at 1 on each cell (value on translate q is the coefficient at q⁻¹).
-/
abbrev Co (G : Type) [Group G] (r : ℕ → ℕ) (n : ℕ) := Fin (r n) → GR G
variable {r : ℕ → ℕ}

def cob (D : Incidence G r) (n : ℕ) (a : Co G r n) : Co G r (n+1) :=
  fun i => ∑ j, D n i j * a j

def Boundary (D : Incidence G r) : ∀ n, Co G r n → Prop
  | 0, a => a = 0
  | n+1, a => ∃ b, cob D n b = a

/-- Representatives of cohomology classes. The span is isomorphic to
the regular module iff it has a generator b with zero annihilator.
Mutual membership is expressed modulo coboundaries. -/
def FreeSpan (D : Incidence G r) (n : ℕ) (a : Co G r n) : Prop :=
  ∃ b : Co G r n, cob D n b = 0 ∧
    (∃ s : GR G, Boundary D n (fun i => a i - b i * s)) ∧
    (∃ s : GR G, Boundary D n (fun i => b i - a i * s)) ∧
    ∀ s : GR G, Boundary D n (fun i => b i * s) → s = 0

/-- The quotient retains the orbit representatives. Each translated
cell g maps to the cell indexed by gH, both in the attaching chains
and in the sum of cochain values over the fibre. -/
def push (H : Subgroup G) [H.Normal] : GR G →+* GR (G ⧸ H) :=
  MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' H)

def quotientBoundary (H : Subgroup G) [H.Normal] (D : Incidence G r) :
    Incidence (G ⧸ H) r := fun n i j => push H (D n i j)

def transfer (H : Subgroup G) [H.Normal] {n : ℕ} (a : Co G r n) :
    Co (G ⧸ H) r n := fun i => push H (a i)

theorem main : ∀ (G : Type) [Group G] [Countable G] [Infinite G]
    (X : Type) [TopologicalSpace X] [T2Space X] [MulAction G X]
    (C : Cells G X), IsFreeCW C → ∀ D : Incidence G C.rank, Cellular C D →
    ∀ (H : Subgroup G) [H.Normal] [H.FiniteIndex] (n : ℕ) (a : Co G C.rank n),
    cob D n a = 0 → FreeSpan D n a →
    FreeSpan (quotientBoundary H D) n (transfer H a) := by sorry

end
end OMA.S_mo_281760_c2
