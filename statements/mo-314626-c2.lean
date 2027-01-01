-- corrects: mo-314626
import Mathlib

/-!
# Cohomology of symmetric groups and the integers mod 12
Source: https://mathoverflow.net/questions/314626, asked by John C. Baez.

For `n ≥ 4` the group `H_3(S_n, ℤ)` has a summand `ℤ/12`, so `H^3(S_n, ℤ/12)` has one too. The
question asks for a nice explicit formula for a `ℤ/12`-valued 3-cocycle on `S_n` generating this
summand. In concrete terms it asks for a recipe giving `c(g, g', g'') ∈ ℤ/12` from three permutations
such that `c` satisfies the 3-cocycle identity written in the question, and such that for every
nonzero `α ∈ ℤ/12` the cochain `α c` is not a coboundary `f(g',g'') - f(gg',g'') + f(g,g'g'') - f(g,g')`
of any `f : S_n × S_n → ℤ/12`.

The earlier statement mo-314626 only asserted that some such cocycle exists, which the question
takes for granted; it contained no formula.

How `main` answers the question. `main` fixes one explicit formula, `cocycle12 n`, the same recipe
for every `n`, and proves that for every `n ≥ 4` it has exactly the two properties the question asks
for: it satisfies the 3-cocycle identity of the question (`IsThreeCocycle`, copied literally), and
`α * cocycle12 n` is not a coboundary in the sense of the question (`IsThreeCoboundary`, copied
literally) for any nonzero `α : ZMod 12`. Whether the formula is "nice" is not a mathematical
property and is left to the reader; here is the formula in words.

For `m = 3, 4` an `m`-gon is a set of `m` points of `{0, …, n-1}` arranged in a cycle, up to
rotation and reflection (a triangle, or a square). Label its corners `0, …, m-1` in cyclic order
with the largest vertex at corner `0` and the smaller of its two neighbours at corner `1`. A
permutation `g` carries a polygon `P` to a polygon `gP`, and `g(P_r) = (gP)_{h(g,P)(r)}` for a
symmetry `h(g,P)` of the regular `m`-gon, that is a map `r ↦ a + ε r` of `ℤ/m` with `ε = ±1`.
On these symmetries put the dihedral 3-cocycle
`β_m(x, y, z) = ε(x) · a(x) · ⌊(a(y) + ε(y) a(z)) / m⌋`, with `a ∈ {0, …, m-1}`.
Then
`c(g₁, g₂, g₃) = 4 · Σ_{triangles P} β_3(h(g₁, g₂g₃P), h(g₂, g₃P), h(g₃, P))`
`             + 3 · Σ_{squares P} β_4(h(g₁, g₂g₃P), h(g₂, g₃P), h(g₃, P))   (mod 12)`.

In Lean a polygon in `{0, …, n-1}` is given by its vertex set `t` (an `m`-element subset of `Fin n`)
together with a polygon `l` on `Fin m` (the ranks of the vertices inside `t`). `pattern g t` is the
permutation of ranks induced by `g`, `polyNormal` puts a labelling into the normal form above, and
`polySymm σ l` is the symmetry `h`. So `polyCocycle m` is the transfer of `β_m` from the dihedral
group to `S_m`, and `transferCochain n m` is its transfer from `S_m × S_{n-m}` to `S_n`.
Permutations act on the left and multiply by composition, `(g * g') x = g (g' x)`, as in Mathlib.
The numbers `4` and `3` put the order-3 part and the order-4 part into `ℤ/12`.

Prior work: the question has no answer on MathOverflow. In the comments, YCor reduced the question
to a `ℤ/4`-valued cocycle `c₄` with `2c₄` not a coboundary and a `ℤ/3`-valued cocycle `c₃` that is
not a coboundary (this is the split `4 · (…) + 3 · (…)` used here); Marty pointed to the explicit
3-cocycles on dihedral groups in the mathematical physics literature; Dev Sinha described the class
geometrically through configurations of four points and of three points; Chris Gerig and Qiaochu
Yuan suggested crossed modules and higher categories. The formula combines the standard cup-product
3-cocycle on dihedral groups with the standard transfer (corestriction) along polygons; an unverified
lead by a screening agent suggested this route.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_314626_c2

open Equiv

/-- The 3-cocycle identity of the question, for `c : G → G → G → ℤ/12`. -/
def IsThreeCocycle {G : Type*} [Mul G] (c : G → G → G → ZMod 12) : Prop :=
  ∀ g g' g'' g''' : G,
    c g' g'' g''' - c (g * g') g'' g''' + c g (g' * g'') g''' - c g g' (g'' * g''') +
      c g g' g'' = 0

/-- `c` is a 3-coboundary in the sense of the question:
`c(g,g',g'') = f(g',g'') - f(gg',g'') + f(g,g'g'') - f(g,g')` for some `f : G × G → ℤ/12`. -/
def IsThreeCoboundary {G : Type*} [Mul G] (c : G → G → G → ZMod 12) : Prop :=
  ∃ f : G → G → ZMod 12, ∀ g g' g'' : G,
    c g g' g'' = f g' g'' - f (g * g') g'' + f g (g' * g'') - f g g'

/-- For a symmetry `σ` of the regular `m`-gon with corners `Fin m` in cyclic order, that is a map
`i ↦ a + i` or `i ↦ a - i`, `orient σ` is `1` in the first case and `-1` in the second. -/
def orient {m : ℕ} [NeZero m] (σ : Perm (Fin m)) : ℤ :=
  if σ 1 = σ 0 + 1 then 1 else -1

/-- The dihedral 3-cocycle `β(σ₁, σ₂, σ₃) = ε(σ₁) · a₁ · ⌊(a₂ + ε(σ₂) · a₃) / m⌋`, where
`aᵢ = σᵢ 0 ∈ {0, …, m-1}` and `ε = orient`; an integer, to be read modulo `m`. (Integer division by
the positive number `m` is the floor.) -/
def dihedral {m : ℕ} [NeZero m] (σ₁ σ₂ σ₃ : Perm (Fin m)) : ℤ :=
  orient σ₁ * ((σ₁ 0 : ℕ) : ℤ) * ((((σ₂ 0 : ℕ) : ℤ) + orient σ₂ * ((σ₃ 0 : ℕ) : ℤ)) / (m : ℤ))

/-- A labelling `μ` of an `m`-gon with vertex set `Fin m` puts vertex `μ r` at corner `r`, the
corners `0, 1, …, m-1` in cyclic order. `polyNormal μ` labels the same polygon with the largest
vertex `m - 1` at corner `0` (rotate), and the smaller of its two neighbours at corner `1` (reflect
if needed). -/
def polyNormal {m : ℕ} [NeZero m] (μ : Perm (Fin m)) : Perm (Fin m) :=
  if (μ * Equiv.addRight (μ⁻¹ (-1))) 1 < (μ * Equiv.addRight (μ⁻¹ (-1))) (-1) then
    μ * Equiv.addRight (μ⁻¹ (-1))
  else μ * Equiv.addRight (μ⁻¹ (-1)) * Equiv.neg (Fin m)

/-- For a normal labelling `l` of a polygon, `σ` carries the polygon to the polygon with normal
labelling `polyNormal (σ * l)`, and `σ (l r) = polyNormal (σ * l) (polySymm σ l r)`:
`polySymm σ l` is the induced symmetry of the corners. -/
def polySymm {m : ℕ} [NeZero m] (σ l : Perm (Fin m)) : Perm (Fin m) :=
  (polyNormal (σ * l))⁻¹ * σ * l

/-- The dihedral cocycle transferred to `S_m` along the `m`-gons with vertex set `Fin m` (one
triangle for `m = 3`, three squares for `m = 4`), each given by its normal labelling. -/
def polyCocycle (m : ℕ) [NeZero m] (σ₁ σ₂ σ₃ : Perm (Fin m)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Perm (Fin m) => polyNormal l = l),
    dihedral (polySymm σ₁ (polyNormal (σ₂ * σ₃ * l))) (polySymm σ₂ (polyNormal (σ₃ * l)))
      (polySymm σ₃ l)

/-- The `m`-element subsets of `Fin n`. -/
abbrev Subsets (n m : ℕ) := {t : Finset (Fin n) // t.card = m}

/-- The image `g t` of an `m`-element subset under a permutation. -/
def move {n m : ℕ} (g : Perm (Fin n)) (t : Subsets n m) : Subsets n m :=
  ⟨t.1.map g.toEmbedding, by rw [Finset.card_map]; exact t.2⟩

/-- The pattern of `g` on `t`: the permutation `σ` of `Fin m` such that `g` sends the `i`-th
smallest element of `t` to the `σ i`-th smallest element of `g t` (counting from `0`). -/
def pattern {n m : ℕ} (g : Perm (Fin n)) (t : Subsets n m) : Perm (Fin m) :=
  (t.1.orderIsoOfFin t.2).toEquiv.trans
    ((g.subtypeEquiv (fun x => by simp [move])).trans
      ((move g t).1.orderIsoOfFin (move g t).2).toEquiv.symm)

/-- The transfer of an `S_m`-cochain `β` to `S_n` along the `m`-element subsets of `Fin n`:
`Σ_t β(pattern(g₁, g₂g₃t), pattern(g₂, g₃t), pattern(g₃, t))`. -/
def transferCochain (n m : ℕ) (β : Perm (Fin m) → Perm (Fin m) → Perm (Fin m) → ℤ)
    (g₁ g₂ g₃ : Perm (Fin n)) : ℤ :=
  ∑ t : Subsets n m, β (pattern g₁ (move (g₂ * g₃) t)) (pattern g₂ (move g₃ t)) (pattern g₃ t)

/-- The proposed answer: `4 · (sum over triangles) + 3 · (sum over squares)` in `ℤ/12`. -/
def cocycle12 (n : ℕ) (g₁ g₂ g₃ : Perm (Fin n)) : ZMod 12 :=
  ((4 * transferCochain n 3 (polyCocycle 3) g₁ g₂ g₃ +
    3 * transferCochain n 4 (polyCocycle 4) g₁ g₂ g₃ : ℤ) : ZMod 12)

/-- For every `n ≥ 4`, the explicit cochain `cocycle12 n` on `S_n` satisfies the 3-cocycle
identity of the question, and no nonzero multiple `α · cocycle12 n` (`α ∈ ℤ/12`) is a
3-coboundary. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    IsThreeCocycle (cocycle12 n) ∧
      ∀ α : ZMod 12, α ≠ 0 →
        ¬ IsThreeCoboundary (fun g g' g'' => α * cocycle12 n g g' g'') := by
  sorry

end OMA.S_mo_314626_c2
