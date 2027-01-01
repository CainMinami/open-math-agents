-- corrects: mo-198280
import Mathlib

/-!
# Adding a row to a Young tableau via Novelli–Pak–Stoyanovskii

Source: https://mathoverflow.net/questions/198280, asked by Alex R.

For a partition `λ` let `T_λ` be its set of standard Young tableaux and `f_λ = |T_λ|`. For
`μ ≥ λ₁` let `μ ∪ λ` be the shape obtained by pushing a new top row of length `μ` onto `λ`. The
hook-length formula gives `f_{μ∪λ} = f_λ · ((|λ|+μ)!/|λ|!) / ∏_{j ≤ μ} h(1,j)`.
Question 1 asks whether one can go directly from a uniformly random `t ∈ T_λ` to a uniformly
random `q ∈ T_{μ∪λ}`, or back from a uniformly random `q` to a uniformly random `t` by deleting
the new row and flattening the remaining entries. Question 2 asks whether the factorization comes
from a bijection between `T_{μ∪λ}` and pairs `(t, h)` with `t ∈ T_λ` and `h` in a set `H` of the
displayed size.

The earlier statement mo-198280 asserted an equivalence between the two tableau sets after
multiplying each by a gcd-adjusted `Fin` factor; that holds for any finite sets of those sizes and
says nothing about tableaux.

`main` answers both questions, for the general `λ` and `μ ≥ λ₁` that the question is about.
* Question 2 (first conjunct): not always is there a set `H` with a bijection
  `T_{μ∪λ} ≃ T_λ × H`. `H` may have any size at all, so this covers the displayed size and any
  bijection compatible with flattening. It fails at `λ = (2,1)`, `μ = 2`, where `f_λ = 2`,
  `f_{μ∪λ} = 5`, and the displayed ratio is `(5!/3!)/(4·2) = 5/2`.
* Question 1, backward (second conjunct): deleting the first row of a uniformly random `q` and
  flattening the rest (`flatten`) gives a uniformly random `t` exactly when `λ` has at most one
  row or at most one column (`λ.rowLen 1 = 0 ∨ λ.colLen 1 = 0`), that is, exactly in the trivial
  case `f_λ = 1`. "The image of the uniform distribution is uniform" is written as: every `t` is
  hit with probability `1/f_λ`. The third conjunct adds that for some `λ, μ` no map
  `T_{μ∪λ} → T_λ` whatsoever does this, so no other deterministic flattening rule helps either.
* Question 1, forward (fourth conjunct): a random procedure that extends `t` by a new first row,
  that is a kernel `K` with `K t` supported on the `q` that flatten to `t`, and turns a uniformly
  random `t` into a uniformly random `q` (the mixture `∑ₜ K t q / f_λ` equals `1/f_{μ∪λ}` for
  every `q`), exists exactly in the same trivial case. The requirement that `q` extends `t` is
  what "given `t`, construct `q`" means here; a procedure that ignores `t` would trivially give a
  uniform `q`, so that reading has no content.
So both answers are negative except when `λ` is a single row or a single column.

Conventions: `λ` is a Mathlib `YoungDiagram` (English notation, rows and columns counted from `0`);
the cells of `μ ∪ λ` are built by `pushRow`. Tableau labels are `0, …, n-1` instead of `1, …, n`.
The remaining wording of the post ("natural correspondence", "is there a better way", the
suggestion to modify the Novelli–Pak–Stoyanovskii algorithm) is informal and is not formalized.

Prior work: none found. The post has no answers or comments. The Novelli–Pak–Stoyanovskii
bijection (Discrete Math. Theor. Comput. Sci. 1 (1997), http://www.dmtcs.org/pdfpapers/dm010104.pdf)
and the hook-length formula are the background cited by the asker.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_198280_c2

open scoped ENNReal

/-- The cells of the shape `μ ∪ λ`: a new top row `(0, 0), …, (0, μ - 1)` of length `μ`, and every
cell `(i, j)` of the Young diagram `λ` moved down one row to `(i + 1, j)`. For `μ ≥ λ₁` this is the
Young diagram with rows `μ, λ₁, λ₂, …`. -/
def pushRow (μ : ℕ) (la : YoungDiagram) : Finset (ℕ × ℕ) :=
  (Finset.range μ).image (fun j => (0, j)) ∪ la.cells.image (fun c => (c.1 + 1, c.2))

/-- The standard Young tableaux with cell set `s`: fillings of the cells with the labels
`0, 1, …, |s| - 1`, each used exactly once, increasing from left to right along every row and
from top to bottom along every column. -/
def SYT (s : Finset (ℕ × ℕ)) : Type :=
  {f : s → Fin s.card // Function.Bijective f ∧
    ∀ c d : s, (c.1.1 = d.1.1 ∧ c.1.2 < d.1.2) ∨ (c.1.2 = d.1.2 ∧ c.1.1 < d.1.1) → f c < f d}

noncomputable instance (s : Finset (ℕ × ℕ)) : Fintype (SYT s) := by
  unfold SYT; exact Fintype.ofFinite _

/-- The labels of a tableau, as natural numbers. -/
def SYT.labels {s : Finset (ℕ × ℕ)} (t : SYT s) : s → ℕ := fun c => (t.1 c : ℕ)

/-- The cell `(i + 1, j)` of `μ ∪ λ` to which the cell `(i, j)` of `λ` moves. -/
def down (μ : ℕ) (la : YoungDiagram) (c : la.cells) : pushRow μ la :=
  ⟨(c.1.1 + 1, c.1.2), Finset.mem_union_right _ (Finset.mem_image_of_mem _ c.2)⟩

/-- Kill the first row of `q` and flatten the rest: cell `c` of `λ` gets the rank (counting from
`0`) of the entry of `q` in cell `down c` among all entries of `q` below the first row. -/
def flatten {μ : ℕ} {la : YoungDiagram} (q : SYT (pushRow μ la)) : la.cells → ℕ := fun c =>
  (Finset.univ.filter fun d : la.cells => q.1 (down μ la d) < q.1 (down μ la c)).card

/-- (Q2) `T_{μ∪λ}` is not always in bijection with `T_λ × H` for a set `H`.
(Q1, backward) Deleting the first row of a uniformly random `q ∈ T_{μ∪λ}` and flattening gives a
uniformly random `t ∈ T_λ` if and only if `λ` has at most one row or at most one column; and for
some `λ, μ` no map `T_{μ∪λ} → T_λ` at all carries uniform to uniform.
(Q1, forward) A random extension of `t` by a new first row turning a uniformly random `t ∈ T_λ`
into a uniformly random `q ∈ T_{μ∪λ}` exists if and only if `λ` has at most one row or at most
one column. -/
theorem main :
    (¬ ∀ (la : YoungDiagram) (μ : ℕ), la.rowLen 0 ≤ μ →
        ∃ H : Type, Nonempty (SYT (pushRow μ la) ≃ SYT la.cells × H)) ∧
    (∀ (la : YoungDiagram) (μ : ℕ), la.rowLen 0 ≤ μ →
      ((∀ t : SYT la.cells,
          (Nat.card {q : SYT (pushRow μ la) // flatten q = t.labels} : ℚ) /
            Nat.card (SYT (pushRow μ la)) = 1 / Nat.card (SYT la.cells)) ↔
        (la.rowLen 1 = 0 ∨ la.colLen 1 = 0))) ∧
    (¬ ∀ (la : YoungDiagram) (μ : ℕ), la.rowLen 0 ≤ μ →
        ∃ F : SYT (pushRow μ la) → SYT la.cells, ∀ t : SYT la.cells,
          (Nat.card {q : SYT (pushRow μ la) // F q = t} : ℚ) /
            Nat.card (SYT (pushRow μ la)) = 1 / Nat.card (SYT la.cells)) ∧
    (∀ (la : YoungDiagram) (μ : ℕ), la.rowLen 0 ≤ μ →
      ((∃ K : SYT la.cells → PMF (SYT (pushRow μ la)),
          (∀ t q, K t q ≠ 0 → flatten q = t.labels) ∧
          ∀ q : SYT (pushRow μ la),
            ∑ t : SYT la.cells, K t q / (Nat.card (SYT la.cells) : ℝ≥0∞) =
              1 / (Nat.card (SYT (pushRow μ la)) : ℝ≥0∞)) ↔
        (la.rowLen 1 = 0 ∨ la.colLen 1 = 0))) := by
  sorry

end OMA.S_mo_198280_c2
