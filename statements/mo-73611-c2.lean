-- corrects: mo-73611
import Mathlib

/-!
Surveys of relational algebra and calculus, https://mathoverflow.net/questions/73611
Credit: @pankajarm
Codd's theorem in both directions, full-domain set semantics: rows of arity `n` are `Fin n → D`,
`Formula` is relational calculus (atoms, equality, `∧`, `¬`, `∃`), `Alg` is relational algebra
(tables, diagonal, column renaming `pull`, intersection, complement, projection). `toFormula` is an
explicit translation of algebra into calculus, correct for every interpretation `I`; with the
translation `compile` the other way, a relation is algebra-definable iff calculus-definable.
Background result: survey references and the categorical reading asked for are not covered.
-/

namespace OMA.S_mo_73611_c2

abbrev Row (D : Type) (n : ℕ) := Fin n → D

inductive Formula (R : ℕ → Type) : ℕ → Type where
  | atom {n k} : R k → (Fin k → Fin n) → Formula R n
  | equal {n} : Fin n → Fin n → Formula R n
  | conj {n} : Formula R n → Formula R n → Formula R n
  | neg {n} : Formula R n → Formula R n
  | ex {n} : Formula R (n + 1) → Formula R n

inductive Alg (R : ℕ → Type) : ℕ → Type where
  | table {k} : R k → Alg R k
  | diag : Alg R 2
  | pull {k n} : (Fin k → Fin n) → Alg R k → Alg R n
  | meet {n} : Alg R n → Alg R n → Alg R n
  | compl {n} : Alg R n → Alg R n
  | project {n} : Alg R (n + 1) → Alg R n

variable {D : Type} {R : ℕ → Type}

/-- Satisfaction of a calculus formula by a row. -/
def holds (I : ∀ k, R k → Set (Row D k)) : ∀ {n}, Formula R n → Row D n → Prop
  | _, .atom r s, x => (x ∘ s) ∈ I _ r
  | _, .equal i j, x => x i = x j
  | _, .conj p q, x => holds I p x ∧ holds I q x
  | _, .neg p, x => ¬ holds I p x
  | _, .ex p, x => ∃ d : D, holds I p (Fin.cons d x)

/-- Value of an algebra expression. -/
def evalAlg (I : ∀ k, R k → Set (Row D k)) : ∀ {n}, Alg R n → Set (Row D n)
  | _, .table r => I _ r
  | _, .diag => {x | x 0 = x 1}
  | _, .pull s a => (fun x => x ∘ s) ⁻¹' evalAlg I a
  | _, .meet a b => evalAlg I a ∩ evalAlg I b
  | _, .compl a => (evalAlg I a)ᶜ
  | _, .project a => (fun x => x ∘ Fin.succ) '' evalAlg I a

/-- Calculus to algebra. -/
def compile : ∀ {n}, Formula R n → Alg R n
  | _, .atom r s => .pull s (.table r)
  | _, .equal i j => .pull ![i, j] .diag
  | _, .conj p q => .meet (compile p) (compile q)
  | _, .neg p => .compl (compile p)
  | _, .ex p => .project (compile p)

/-- Renaming the free variables of a formula along `σ`. -/
def rename : ∀ {k n}, (Fin k → Fin n) → Formula R k → Formula R n
  | _, _, σ, .atom r s => .atom r (σ ∘ s)
  | _, _, σ, .equal i j => .equal (σ i) (σ j)
  | _, _, σ, .conj p q => .conj (rename σ p) (rename σ q)
  | _, _, σ, .neg p => .neg (rename σ p)
  | _, _, σ, .ex p => .ex (rename (Fin.cases 0 (fun i => (σ i).succ)) p)

/-- Algebra to calculus. -/
def toFormula : ∀ {n}, Alg R n → Formula R n
  | _, .table r => .atom r id
  | _, .diag => .equal 0 1
  | _, .pull s a => rename s (toFormula a)
  | _, .meet a b => .conj (toFormula a) (toFormula b)
  | _, .compl a => .neg (toFormula a)
  | _, .project a => .ex (toFormula a)

theorem main : ∀ (D : Type) (R : ℕ → Type) (I : ∀ k, R k → Set (Row D k)) (n : ℕ),
    (∀ (a : Alg R n) (x : Row D n), x ∈ evalAlg I a ↔ holds I (toFormula a) x) ∧
    (∀ S : Set (Row D n),
      (∃ a : Alg R n, evalAlg I a = S) ↔ ∃ p : Formula R n, {x | holds I p x} = S) := by sorry

end OMA.S_mo_73611_c2
