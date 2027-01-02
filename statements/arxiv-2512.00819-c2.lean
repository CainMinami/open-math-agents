-- corrects: arxiv-2512.00819
import Mathlib

/-!
Freidel-Maillet type equations on fused K-matrices over the positive part of `U_q(sl2^)`:
the fused K-matrices and the quasi R-matrix, https://arxiv.org/abs/2512.00819
Credit: @Harry-Jing

What the source asks. C. Ruan defines, for every spin `j`, a `(2j+1) x (2j+1)` matrix `K^(j)(t)` whose entries are
explicit generating functions in the q-shuffle algebra on two letters (Definition 3.9 there, built on weighted sums of
Catalan words), and conjectures (abstract, and the last conjecture of Appendix D) that for every `j` this matrix is a
Cartan correction of Lusztig's quasi R-matrix `R~` evaluated on the `(2j+1)`-dimensional irreducible module, that is,
that it is, up to a scalar multiple and normalization, the evaluation of `xi^(-1) R~`, where `xi` acts on a vector of
weight `lambda` by `q^((lambda,lambda)/2)`.

What this edition states. The question itself, for every spin `j = N/2`, `N >= 1`, answered positively in this precise
form: for every `n`, the coefficient of `t^n` in `K^(j)(t)`, with the order of its rows reversed, equals one fixed
scalar times the coefficient of `t^n` in the matrix of `xi^(-1) R~` on the evaluation module `V^(j)`, in the weight
basis rescaled by an explicit invertible diagonal matrix `gauge`. The first part of the statement says that the matrices
used for `V^(j)` are an irreducible representation of `U_q(sl2^)`; the last part says that `K^(j)(t)` has no negative
powers of `t`.

Two points where the conjecture had to be read with care. First, the rows of `K^(j)(t)` are reversed. Without this the
equality would be false in a weight basis: the constant term of `R~` is `1`, while the constant term of `K^(j)(t)` is an
antidiagonal matrix. The reversal corresponds to the sign convention that the paper mentions when it compares its
diagonal matrix `q^(2 diag(j1,..,-j1) tensor diag(j2,..,-j2))` with `q^(-Omega)`. Second, `xi^(-1)` acts here on the
same leg as the module, the first leg of `R~`, which is the leg on which the conjecture evaluates; the entries then lie
in the positive part, as those of `K^(j)(t)` do. (In its general discussion the paper writes `xi^(-1)` on the second
leg, which is the matrix leg there.)

Whose result. The conjecture is Ruan's. A brief search found no published proof; the proof supplied with this statement
was worked out for this edition and uses the standard action of `U_q(sl2^)` on the q-shuffle algebra.

What the earlier statement got wrong: it only said that a diagonal matrix of the paper splits into diagonal blocks.

What is not covered. The existence of the quasi R-matrix is Lusztig's theorem (Introduction to Quantum Groups, Theorem
4.1.2) and is not reproved: the statement is about every family with its defining property. The expected relation with
the universal K-matrix of the q-Onsager algebra (a remark in the paper) is not addressed.

Conventions. `qh` is a square root of `q`; `r n` is a chosen square root of the q-integer `[n]`, and every square root
in the paper's formula is the corresponding product of these. Rows and columns are indexed from `0`. `U_q(sl2^)` is
given by the Drinfeld-Jimbo generators and relations, without degree operator; the letter `x` stands for the node whose
generator is the paper's `A`, and `y` for the other node, whose generator is `B`. The coproduct is
`D(E) = E (x) 1 + K (x) E`, `D(F) = F (x) K^(-1) + 1 (x) F`, and `R = q^Omega R~` satisfies `R D(u) = D^op(u) R`, which
is the relation `R~ D(u) = D'(u) R~` used below, with `D'` the bar conjugate of `D`; these are the conventions of the
paper's reference for this part (Appel and Vlaar, https://arxiv.org/abs/2007.09218, section on the universal R-matrix).
So `R~` is the bar conjugate of Lusztig's `Theta`, which is the inverse of `Theta`.
The parameter `t` enters through the grading: each `F` acts on `V^(j)` with one factor `t`, so that the coefficient of
`t^n` only involves the component `Theta n` of `R~` of height `n`.
-/

namespace OMA.S_arxiv_2512_00819_c2

open TensorProduct

/-- The two letters, which also label the two nodes of the Dynkin diagram of affine `sl2`. -/
inductive Letter
  | x
  | y
  deriving DecidableEq

/-- The symmetric form `<x,x> = <y,y> = 2`, `<x,y> = <y,x> = -2`. -/
def pair : Letter → Letter → ℤ
  | .x, .x => 2
  | .y, .y => 2
  | .x, .y => -2
  | .y, .x => -2

/-- The q-integer `[n] = (q^n - q^(-n)) / (q - q^(-1))`. -/
def qnum {k : Type*} [Field k] (q : k) (n : ℤ) : k := (q ^ n - q ^ (-n)) / (q - q⁻¹)

/-- The q-factorial `[n]! = [1][2]...[n]`. -/
def qfact {k : Type*} [Field k] (q : k) (n : ℕ) : k := ∏ i ∈ Finset.range n, qnum q ((i : ℤ) + 1)

/-! ### The q-shuffle algebra -/

/-- The vector space `V` with basis the words in `x`, `y`. -/
abbrev Shuffle (k : Type*) [Field k] := List Letter →₀ k

/-- The q-shuffle product of two words, by Green's recursion: the first letter of the product is either the first
letter of `u`, or the first letter `b` of the second word, which then gets the factor `q^(<b,u_1>+...+<b,u_r>)`. -/
noncomputable def starWord {k : Type*} [Field k] (q : k) : List Letter → List Letter → Shuffle k
  | [], v => Finsupp.single v 1
  | u, [] => Finsupp.single u 1
  | a :: u, b :: v =>
      Finsupp.mapDomain (List.cons a) (starWord q u (b :: v)) +
        q ^ ((a :: u).map (pair b)).sum • Finsupp.mapDomain (List.cons b) (starWord q (a :: u) v)
  termination_by u v => u.length + v.length

/-- The q-shuffle product on `V`, the bilinear extension of `starWord`. -/
noncomputable def star {k : Type*} [Field k] (q : k) (f g : Shuffle k) : Shuffle k :=
  f.sum fun u a => g.sum fun v b => (a * b) • starWord q u v

/-- The image `i_1 * (i_2 * (... * i_n))` of the monomial `E_(i_1) ... E_(i_n)` of the positive part under the Rosso
embedding, which sends the generators to the letters. -/
noncomputable def rosso {k : Type*} [Field k] (q : k) : List Letter → Shuffle k
  | [] => Finsupp.single [] 1
  | i :: w => star q (Finsupp.single [i] 1) (rosso q w)

/-- All words of length `n`. -/
def words : ℕ → Finset (List Letter)
  | 0 => {[]}
  | n + 1 => (words n).image (List.cons .x) ∪ (words n).image (List.cons .y)

/-! ### The K-matrices of the paper (Definitions 3.6, 3.7, 3.8, 3.9) -/

/-- `x` counts `+1` and `y` counts `-1`. -/
def bar : Letter → ℤ
  | .x => 1
  | .y => -1

/-- The word is Catalan when this holds for `h = 0`: starting from the height `h`, all partial sums are nonnegative
and the total is `0`. -/
def IsCatalanFrom : ℤ → List Letter → Prop
  | h, [] => h = 0
  | h, a :: w => 0 ≤ h + bar a ∧ IsCatalanFrom (h + bar a) w

/-- The product over the letters `a_i` of the word of
`[a_1 + ... + a_(i-1) + m (a_i + 1)/2]`, where `h` is the partial sum before the first letter. -/
def catWeight {k : Type*} [Field k] (q : k) (m : ℤ) : ℤ → List Letter → k
  | _, [] => 1
  | h, a :: w => qnum q (h + m * ((bar a + 1) / 2)) * catWeight q m (h + bar a) w

open Classical in
/-- The element `Delta^(m)_n`, the weighted sum of all Catalan words of length `2n`. -/
noncomputable def catDelta {k : Type*} [Field k] (q : k) (m : ℤ) (n : ℕ) : Shuffle k :=
  ∑ w ∈ (words (2 * n)).filter (IsCatalanFrom 0), Finsupp.single w (catWeight q m 0 w)

/-- The operator `v ↦ x^(-1) v`: remove a first letter `x`, and send the words that do not begin with `x` to `0`. -/
noncomputable def stripX {k : Type*} [Field k] (v : Shuffle k) : Shuffle k :=
  Finsupp.comapDomain (fun w => Letter.x :: w) v (by intro a _ b _ h; simpa using h)

/-- The operator `v ↦ v y^(-1)`: remove a last letter `y`, and send the words that do not end with `y` to `0`. -/
noncomputable def stripY {k : Type*} [Field k] (v : Shuffle k) : Shuffle k :=
  Finsupp.comapDomain (fun w => w ++ [Letter.y]) v (by intro a _ b _ h; simpa using h)

/-- Twice the exponent `rho(a,b,j)` of the paper, for `N = 2j`; here `a`, `b` are the paper's indices, from `1` to
`2j+1`. (The division is exact.) -/
def twoRho (N a b : ℤ) : ℤ :=
  a ^ 2 + b ^ 2 + (3 * N ^ 2 + 13 * N) / 2 + 4 * a * b - 3 * a * N - 3 * b * N - 6 * a - 6 * b + 6

/-- The chosen square root of `[n]!`. -/
def sqrtFact {k : Type*} [Field k] (r : ℕ → k) (n : ℕ) : k := ∏ i ∈ Finset.range n, r (i + 1)

/-- The scalar `phi(a,b,j)` of the paper, for `N = 2j` and indices `a`, `b` counted from `0`. -/
noncomputable def phi {k : Type*} [Field k] (qh : k) (r : ℕ → k) (N a b : ℕ) : k :=
  qh ^ twoRho N (a + 1) (b + 1) * (qfact (qh ^ 2) N)⁻¹ *
    (sqrtFact r a * sqrtFact r (N - b) / (sqrtFact r b * sqrtFact r (N - a)))

/-- The coefficient of `t^n` in the `(a,b)` entry (indices from `0`) of the K-matrix
`K^(j)(t)`, `N = 2j`, where the entry is `phi(a,b,j) t^(a-b-2j) x^(1-b) Delta^(-2j)(-t^2) y^(a-2j-1)`. The summation
index `m` is the power of `-t^2`. -/
noncomputable def kCoeff {k : Type*} [Field k] (qh : k) (r : ℕ → k) (N : ℕ) (n : ℤ) (a b : Fin (N + 1)) :
    Shuffle k :=
  ∑ᶠ m : ℕ, if 2 * (m : ℤ) + (a : ℤ) - (b : ℤ) - (N : ℤ) = n then
    (phi qh r N a b * (-1) ^ m) • stripX^[(b : ℕ)] (stripY^[N - (a : ℕ)] (catDelta (qh ^ 2) (-(N : ℤ)) m))
  else 0

/-! ### The quantum affine algebra and the quasi R-matrix -/

/-- The Drinfeld-Jimbo generators. -/
inductive Gen
  | E (i : Letter)
  | F (i : Letter)
  | K (i : Letter)
  | Kinv (i : Letter)

/-- The free generator attached to `g`. -/
def fr (k : Type*) [Field k] (g : Gen) : FreeAlgebra k Gen := FreeAlgebra.ι k g

/-- The left side of the q-Serre relation `a^3 b - [3] a^2 b a + [3] a b a^2 - b a^3 = 0`. -/
def serre {k : Type*} [Field k] (q : k) {A : Type*} [Ring A] [Algebra k A] (a b : A) : A :=
  a * a * a * b - qnum q 3 • (a * a * b * a) + qnum q 3 • (a * b * a * a) - b * a * a * a

/-- The defining relations of `U_q(sl2^)`. -/
inductive UqRel {k : Type*} [Field k] (q : k) : FreeAlgebra k Gen → FreeAlgebra k Gen → Prop
  | KKinv (i) : UqRel q (fr k (.K i) * fr k (.Kinv i)) 1
  | KinvK (i) : UqRel q (fr k (.Kinv i) * fr k (.K i)) 1
  | KK (i j) : UqRel q (fr k (.K i) * fr k (.K j)) (fr k (.K j) * fr k (.K i))
  | KE (i j) : UqRel q (fr k (.K i) * fr k (.E j)) (q ^ pair i j • (fr k (.E j) * fr k (.K i)))
  | KF (i j) : UqRel q (fr k (.K i) * fr k (.F j)) (q ^ (-pair i j) • (fr k (.F j) * fr k (.K i)))
  | EF (i) : UqRel q (fr k (.E i) * fr k (.F i) - fr k (.F i) * fr k (.E i))
      ((q - q⁻¹)⁻¹ • (fr k (.K i) - fr k (.Kinv i)))
  | EFne (i j) (h : i ≠ j) : UqRel q (fr k (.E i) * fr k (.F j)) (fr k (.F j) * fr k (.E i))
  | serreE (i j) (h : i ≠ j) : UqRel q (serre q (fr k (.E i)) (fr k (.E j))) 0
  | serreF (i j) (h : i ≠ j) : UqRel q (serre q (fr k (.F i)) (fr k (.F j))) 0

/-- The quantum affine algebra `U_q(sl2^)`. -/
abbrev Uq {k : Type*} [Field k] (q : k) := RingQuot (UqRel q)

/-- The class in `U_q(sl2^)` of a generator. -/
noncomputable def gen {k : Type*} [Field k] (q : k) (g : Gen) : Uq q := RingQuot.mkAlgHom k (UqRel q) (fr k g)

/-- The monomial `E_(i_1) ... E_(i_n)`. -/
noncomputable def monoE {k : Type*} [Field k] (q : k) (w : List Letter) : Uq q :=
  (w.map fun i => gen q (.E i)).prod

/-- The monomial `F_(i_1) ... F_(i_n)`. -/
noncomputable def monoF {k : Type*} [Field k] (q : k) (w : List Letter) : Uq q :=
  (w.map fun i => gen q (.F i)).prod

/-- `T` is the element `sum c(u,v) F_u (x) E_v` of `U^- (x) U^+`, the sum over the pairs of words of length `n`, and
`c(u,v) = 0` unless `u` and `v` have the same weight, that is, are permutations of each other. -/
def IsExpansion {k : Type*} [Field k] (q : k) (n : ℕ) (c : List Letter → List Letter → k) (T : Uq q ⊗[k] Uq q) :
    Prop :=
  (∀ u v, ¬ u.Perm v → c u v = 0) ∧
    T = ∑ u ∈ words n, ∑ v ∈ words n, c u v • (monoF q u ⊗ₜ[k] monoE q v)

/-- The defining property of the quasi R-matrix `R~ = sum_n Theta n`, where `Theta n` is the sum of the components of
`R~` in `U^-_(-nu) (x) U^+_nu` over the weights `nu` of height `n`: the component of height `0` is `1`, and
`R~ D(u) = D'(u) R~` for the generators `u = E_i` and `u = F_i`, written height by height, where
`D(E_i) = E_i (x) 1 + K_i (x) E_i`, `D(F_i) = F_i (x) K_i^(-1) + 1 (x) F_i` and `D'` is obtained from `D` by exchanging
`K_i` and `K_i^(-1)`. (For `u = K_i` the relation holds by homogeneity.) -/
structure IsQuasiR {k : Type*} [Field k] (q : k) (Theta : ℕ → Uq q ⊗[k] Uq q) : Prop where
  homogeneous : ∀ n, ∃ c, IsExpansion q n c (Theta n)
  zero : Theta 0 = 1
  intertwineE : ∀ n i,
    Theta (n + 1) * (gen q (.E i) ⊗ₜ[k] 1) + Theta n * (gen q (.K i) ⊗ₜ[k] gen q (.E i)) =
      (gen q (.E i) ⊗ₜ[k] 1) * Theta (n + 1) + (gen q (.Kinv i) ⊗ₜ[k] gen q (.E i)) * Theta n
  intertwineF : ∀ n i,
    Theta (n + 1) * (1 ⊗ₜ[k] gen q (.F i)) + Theta n * (gen q (.F i) ⊗ₜ[k] gen q (.Kinv i)) =
      (1 ⊗ₜ[k] gen q (.F i)) * Theta (n + 1) + (gen q (.F i) ⊗ₜ[k] gen q (.K i)) * Theta n

/-! ### The evaluation module and the evaluated quasi R-matrix -/

/-- The generators on the evaluation module `V^(j)` of dimension `N + 1 = 2j + 1` with parameter `z`, in the weight
basis `v_0, ..., v_N`: `F_x v_h = z [N-h] v_(h+1)`, `F_y v_h = z [h] v_(h-1)`, `E_x v_h = z^(-1) [h] v_(h-1)`,
`E_y v_h = z^(-1) [N-h] v_(h+1)`, `K_x v_h = q^(N-2h) v_h`, `K_y = K_x^(-1)`. The entry `(i,h)` is the coefficient of
`v_i` in the image of `v_h`. -/
noncomputable def evalGen {k : Type*} [Field k] (q z : k) (N : ℕ) : Gen → Matrix (Fin (N + 1)) (Fin (N + 1)) k
  | .F .x => Matrix.of fun i h => if (i : ℕ) = h + 1 then z * qnum q ((N : ℤ) - (h : ℤ)) else 0
  | .F .y => Matrix.of fun i h => if (i : ℕ) + 1 = h then z * qnum q (h : ℤ) else 0
  | .E .x => Matrix.of fun i h => if (i : ℕ) + 1 = h then z⁻¹ * qnum q (h : ℤ) else 0
  | .E .y => Matrix.of fun i h => if (i : ℕ) = h + 1 then z⁻¹ * qnum q ((N : ℤ) - (h : ℤ)) else 0
  | .K .x => Matrix.diagonal fun h => q ^ ((N : ℤ) - 2 * (h : ℤ))
  | .Kinv .y => Matrix.diagonal fun h => q ^ ((N : ℤ) - 2 * (h : ℤ))
  | .K .y => Matrix.diagonal fun h => q ^ (2 * (h : ℤ) - (N : ℤ))
  | .Kinv .x => Matrix.diagonal fun h => q ^ (2 * (h : ℤ) - (N : ℤ))

/-- The action on `V^(j)` of the monomial `F_(i_1) ... F_(i_n)`. -/
noncomputable def evalF {k : Type*} [Field k] (q z : k) (N : ℕ) (w : List Letter) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) k :=
  (w.map fun i => evalGen q z N (.F i)).prod

/-- The matrix of `xi^(-1)` on `V^(j)`, without the constant factor `q^(-N^2/4)`: the vector `v_h` has weight
`lambda = (N/2 - h) alpha`, and `-(lambda,lambda)/2 = h (N-h) - N^2/4`. -/
noncomputable def xiInv {k : Type*} [Field k] (q : k) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) k :=
  Matrix.diagonal fun h => q ^ ((h : ℤ) * ((N : ℤ) - (h : ℤ)))

/-- The diagonal matrix that rescales the weight basis of `V^(j)`. -/
noncomputable def gauge {k : Type*} [Field k] (qh : k) (r : ℕ → k) (N : ℕ) : Fin (N + 1) → k :=
  fun h => sqrtFact r h * sqrtFact r (N - h) * qh ^ (-((h : ℤ) * ((N : ℤ) - (h : ℤ))))

/-- The coefficient of `t^n` in the matrix of `xi^(-1) R~` on `V^(j)` with parameter `z t`, in the weight basis
rescaled by `gauge`; the entries are in the q-shuffle algebra, which contains the positive part by the Rosso
embedding. Here `c` is an expansion of the component of height `n` of `R~`. -/
noncomputable def evalR {k : Type*} [Field k] (qh z : k) (r : ℕ → k) (N n : ℕ) (c : List Letter → List Letter → k) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (Shuffle k) :=
  Matrix.of fun i h => ∑ u ∈ words n, ∑ v ∈ words n,
    (c u v * (Matrix.diagonal (gauge qh r N) * (xiInv (qh ^ 2) N * evalF (qh ^ 2) z N u) *
      Matrix.diagonal (fun h => (gauge qh r N h)⁻¹)) i h) • rosso (qh ^ 2) v

/-- For every spin `j = N/2` the K-matrix `K^(j)(t)` of the paper, with its rows in reversed order, is a scalar
multiple of the evaluation of `xi^(-1) R~` on the evaluation module `V^(j)`, in a rescaled weight basis. -/
theorem main : ∀ {k : Type*} [Field k] [CharZero k] (qh : k) (_ : qh ≠ 0)
    (_ : ∀ n : ℕ, 0 < n → (qh ^ 2) ^ n ≠ 1)
    (r : ℕ → k) (_ : ∀ n : ℕ, r n ^ 2 = qnum (qh ^ 2) n)
    (N : ℕ) (_ : 1 ≤ N),
    (∀ z : k, z ≠ 0 →
      (∃ π : Uq (qh ^ 2) →ₐ[k] Matrix (Fin (N + 1)) (Fin (N + 1)) k,
        ∀ g, π (gen (qh ^ 2) g) = evalGen (qh ^ 2) z N g) ∧
      ∀ W : Submodule k (Fin (N + 1) → k),
        (∀ g, ∀ v ∈ W, (evalGen (qh ^ 2) z N g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ h, gauge qh r N h ≠ 0) ∧
    (∀ Theta : ℕ → Uq (qh ^ 2) ⊗[k] Uq (qh ^ 2), IsQuasiR (qh ^ 2) Theta →
      ∀ (n : ℕ) (c : List Letter → List Letter → k), IsExpansion (qh ^ 2) n c (Theta n) →
        ∀ a b : Fin (N + 1),
          kCoeff qh r N n a b =
            qh ^ (-((N : ℤ) * ((N : ℤ) - 1) / 2)) •
              evalR qh (qh ^ 2 / (qh ^ 2 - (qh ^ 2)⁻¹)) r N n c a.rev b) ∧
    (∀ n : ℤ, n < 0 → ∀ a b : Fin (N + 1), kCoeff qh r N n a b = 0) := by sorry

end OMA.S_arxiv_2512_00819_c2
