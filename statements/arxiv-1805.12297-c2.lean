-- corrects: arxiv-1805.12297
import Mathlib

/-!
Conormal Varieties on the Cominuscule Grassmannian - II (the type independent conjecture, usual Grassmannian),
https://arxiv.org/abs/1805.12297
Credit: @Harry-Jing

What the source asks. Rahul Singh conjectures (Section `A Type Independent Conjecture`), for every Schubert variety
`X_w` in every cominuscule Grassmannian `X`, the equality `T*_X X_w = π⁻¹(X_w) ∩ μ⁻¹(μ(T*_X X_w))`, where `T*_X X_w` is
the conormal variety, `π : T*X → X` is the structure map and `μ : T*X → N` is the Springer map. The question is posed
both set-theoretically and scheme-theoretically.

What this edition states. A partial answer: the conjectured equality, set-theoretically, for every Schubert variety in
every usual Grassmannian `Gr(d, n)` (type A) over an algebraically closed field. The source announces this case as a
consequence of its results on the defining equations of `T*_X X_w` and of `μ(T*_X X_w)`; the formal proof does not
rely on that system of equations, it works with a larger system of rank conditions.

Not covered: the scheme-theoretic equality, the symplectic Grassmannian and type B (which the source also announces
set-theoretically), and types D and E, which the source leaves open.

The earlier statement was only Lemma 3.10 of the paper, a counting fact about truncated rank conditions; it mentioned
neither conormal varieties nor the conjectured equality.

Conventions. All are those of the source. `E(j)` is the span of the first `j` coordinate vectors of `K^n`, `B` is the
group of invertible upper triangular matrices. Points of `X = Gr(d, n)` are the `d`-dimensional subspaces `V` of
`K^n`, and `T*X` is the set of pairs `(V, x)` with `im x ⊆ V ⊆ ker x`; so `π(V, x) = V` and `μ(V, x) = x`. The Schubert
cell and the Schubert variety of a permutation `w` are given by the rank (in)equalities of the source. The conormal
variety is the Zariski closure in `T*X` of the conormal bundle of the Schubert cell. The closure is computed on frames:
`T*X` is the quotient of the set of pairs `(A, x)`, with `A` an `n × d` matrix whose columns are a basis of `V`, by the
free action of `GL_d`, and the quotient map is open, so `(V, x)` is in the closure of `S` exactly when `(A, x)` is in
the Zariski closure, in the affine space of pairs of matrices, of the set of all frames of points of `S`.
Indices of `Fin n` start at `0`, so the index `a` is among the first `j` when `a < j`.
-/

namespace OMA.S_arxiv_1805_12297_c2

/-- The subspace `E(j)` of `K^n` spanned by the first `j` coordinate vectors: the vectors whose coordinates of index
at least `j` vanish. -/
def coordFlag (K : Type*) [Field K] (n j : ℕ) : Submodule K (Fin n → K) where
  carrier := {v | ∀ a : Fin n, j ≤ a.val → v a = 0}
  add_mem' := by
    intro u v hu hv a ha
    simp [hu a ha, hv a ha]
  zero_mem' := by
    intro a _
    rfl
  smul_mem' := by
    intro s v hv a ha
    simp [hv a ha]

/-- The number `m_w(j, d)`: how many of the first `d` values of the permutation `w` are among the first `j`
indices. -/
def rankNumber {n : ℕ} (w : Equiv.Perm (Fin n)) (d j : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k.val < d ∧ (w k).val < j)).card

/-- The Schubert cell `C_w` in `Gr(d, n)`: the `d`-dimensional `V` with `dim (V ∩ E(j)) = m_w(j, d)` for all `j`. -/
def schubertCell (K : Type*) [Field K] {n : ℕ} (d : ℕ) (w : Equiv.Perm (Fin n)) :
    Set (Submodule K (Fin n → K)) :=
  {V | Module.finrank K V = d ∧
    ∀ j ≤ n, Module.finrank K (V ⊓ coordFlag K n j : Submodule K (Fin n → K)) = rankNumber w d j}

/-- The Schubert variety `X_w` in `Gr(d, n)`: the `d`-dimensional `V` with `dim (V ∩ E(j)) ≥ m_w(j, d)` for all
`j`. -/
def schubertVariety (K : Type*) [Field K] {n : ℕ} (d : ℕ) (w : Equiv.Perm (Fin n)) :
    Set (Submodule K (Fin n → K)) :=
  {V | Module.finrank K V = d ∧
    ∀ j ≤ n, rankNumber w d j ≤ Module.finrank K (V ⊓ coordFlag K n j : Submodule K (Fin n → K))}

/-- The cotangent bundle `T*X` of `X = Gr(d, n)`: the pairs `(V, x)` with `dim V = d` and `im x ⊆ V ⊆ ker x`. -/
def cotangentBundle (K : Type*) [Field K] (n d : ℕ) :
    Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K) :=
  {p | Module.finrank K p.1 = d ∧ LinearMap.range p.2.mulVecLin ≤ p.1 ∧ p.1 ≤ LinearMap.ker p.2.mulVecLin}

/-- The conormal bundle of the Schubert cell `C_w` in `X`. The cell is a `B`-orbit, so its tangent space at `V` is the
image of the upper triangular matrices `b` in `Hom(V, K^n / V)`, and the cotangent vector `x` takes the value
`trace (x b)` on the tangent vector given by `b`. The fibre at `V` is the annihilator of the tangent space of the
cell. -/
def conormalBundleOfCell (K : Type*) [Field K] {n : ℕ} (d : ℕ) (w : Equiv.Perm (Fin n)) :
    Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K) :=
  {p | p ∈ cotangentBundle K n d ∧ p.1 ∈ schubertCell K d w ∧
    ∀ b : Matrix (Fin n) (Fin n) K, b.BlockTriangular id → Matrix.trace (p.2 * b) = 0}

/-- The Zariski closure in `T*X` of a set `S` of points of `T*X`, computed on frames: `(V, x)` is in it when every
polynomial in the entries of an `n × d` matrix and an `n × n` matrix which vanishes at all `(B, y)` with
`(column space of B, y) ∈ S` also vanishes at `(A, x)`, for every `n × d` matrix `A` with column space `V`. -/
def zariskiClosure (K : Type*) [Field K] (n d : ℕ)
    (S : Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K)) :
    Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K) :=
  {p | p ∈ cotangentBundle K n d ∧
    ∀ A : Matrix (Fin n) (Fin d) K, LinearMap.range A.mulVecLin = p.1 →
      ∀ f : MvPolynomial ((Fin n × Fin d) ⊕ (Fin n × Fin n)) K,
        (∀ (B : Matrix (Fin n) (Fin d) K) (y : Matrix (Fin n) (Fin n) K),
          (LinearMap.range B.mulVecLin, y) ∈ S →
            MvPolynomial.eval (Sum.elim (fun s => B s.1 s.2) (fun s => y s.1 s.2)) f = 0) →
        MvPolynomial.eval (Sum.elim (fun s => A s.1 s.2) (fun s => p.2 s.1 s.2)) f = 0}

/-- The conormal variety `T*_X X_w` of the Schubert variety `X_w`: the closure in `T*X` of the conormal bundle of the
Schubert cell. -/
def conormalVariety (K : Type*) [Field K] {n : ℕ} (d : ℕ) (w : Equiv.Perm (Fin n)) :
    Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K) :=
  zariskiClosure K n d (conormalBundleOfCell K d w)

/-- The equality `T*_X X_w = π⁻¹(X_w) ∩ μ⁻¹(μ(T*_X X_w))` of subsets of `T*X`, for every Schubert variety `X_w` of every
usual Grassmannian `X = Gr(d, n)`; here `π` is the first projection and `μ` is the second projection. -/
theorem main : ∀ {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}, d ≤ n → ∀ w : Equiv.Perm (Fin n),
    conormalVariety K d w =
      cotangentBundle K n d ∩ (Prod.fst ⁻¹' schubertVariety K d w) ∩
        (Prod.snd ⁻¹' (Prod.snd '' conormalVariety K d w)) := by sorry

end OMA.S_arxiv_1805_12297_c2
