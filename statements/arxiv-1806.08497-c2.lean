-- corrects: arxiv-1806.08497
import Mathlib

/-!
Oriented percolation and the Holmes-Perkins conditions for convergence of the range,
https://arxiv.org/abs/1806.08497 (M. Holmes, E. Perkins, On the range of lattice models in high
dimensions - extended version)
Credit: @Harry-Jing

What the source asks. The paper gives Conditions 1 to 7 on a critical lattice model with an ancestral
relation under which the rescaled ranges converge to the range of super-Brownian motion, proves them
for the voter model and for lattice trees, and conjectures that they also hold for spread-out oriented
percolation (and the contact process) in dimension d > 4. For oriented percolation the paper (Section 10
and Theorem 6) reduces this conjecture to one bound on the spatial moments of the two-point function,
which it conjectures with exponent 6 and leaves open.

What this edition states: a partial answer (not the conjecture itself), namely what the paper settles
about oriented percolation. For the spread-out oriented percolation model of the paper, in every
dimension, for every range L and every bond parameter, hence in particular at the critical one:
(a) the process and its connection relation form an ancestral system in the sense of the paper
(the standing assumption on the process, and (AR)(i), (ii), (iv); (AR)(iii) is about continuous time);
(b) given Condition 1 (asymptotics of the survival probability) and Condition 2 (bounded expected
population), which for d > 4, L large and the critical parameter are theorems of van der Hofstad,
den Hollander, Slade and Holmes that the paper quotes, the following hold: Condition 3, Condition 5 for
every exponent above 4, Condition 7, and Condition 4 with exponent q holds if and only if the two-point
function satisfies the moment bound sum_x |x|^q P(x in T_n) <= c (max n 1)^(q/2);
(c) part (op1) of Theorem 6: if moreover this moment bound holds for some q > 4 (the paper
conjectures it for q = 6), the system of ancestral paths has the uniform modulus of continuity of
Theorem 1' for all exponents allowed there.
The results are those of Holmes and Perkins (Section 10, Theorem 1' and Theorem 6 (op1) of the paper).

What the earlier statement got wrong: it was the exponential moment of a geometric law (the pure birth
process used for the voter model) and said nothing about oriented percolation or any condition.

NOT covered: the conjectured moment bound itself (open), the proofs of Conditions 1 and 2 at
criticality (they are hypotheses here), Condition 6 (convergence of integrated measures to
super-Brownian motion, quoted from the literature in the paper), hence the convergence of the range
(op2) and the one-arm asymptotics (op3); and the contact process.

Conventions. Time is discrete, I = {0, 1, 2, ...}; conditions are stated for times in I, and a real
time t is read as its integer part, as in the paper. Condition 7 is stated in its discrete form, the one
that the paper verifies for oriented percolation; the lemma at the end of Section 2.1 of the paper shows
that this form implies Condition 7.
A configuration is the set of occupied bonds, a function from bonds to Prop; the bond (n, x, y) goes
from (n, x) to (n + 1, y). D is uniform on the box of radius L without the origin. Expectations of
nonnegative quantities are Lebesgue integrals with values in [0, infinity], so no finiteness is hidden;
conditional probabilities are conditional expectations of indicators. |x| is the Euclidean norm.
-/

namespace OMA.S_arxiv_1806_08497_c2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The lattice Z^d. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Bonds: `(n, x, y)` is the directed bond from `(n, x)` to `(n + 1, y)`. -/
abbrev Bond (d : ℕ) := ℕ × Site d × Site d

/-- Configurations: `ω b` says that the bond `b` is occupied. -/
abbrev Config (d : ℕ) := Bond d → Prop

/-- The uniform distribution `D` on the box `[-L, L]^d` without the origin. -/
noncomputable def stepD (d L : ℕ) (x : Site d) : ℝ :=
  open Classical in
  if x ≠ 0 ∧ ∀ i, |x i| ≤ (L : ℤ) then 1 / ((2 * (L : ℝ) + 1) ^ d - 1) else 0

/-- `P` is the law of spread-out oriented percolation with range `L` and parameter `p`: bonds are
independent and `(n, x, y)` is occupied with probability `p D(y - x)`, where `0 ≤ p` and `p D ≤ 1`. -/
structure IsOrientedPercolation {d : ℕ} (P : Measure (Config d)) (L : ℕ) (p : ℝ) : Prop where
  /-- `P` is a probability measure. -/
  prob : IsProbabilityMeasure P
  /-- The parameter lies in the range considered in the paper. -/
  param : 0 ≤ p ∧ ∀ x : Site d, p * stepD d L x ≤ 1
  /-- The states of the bonds are independent. -/
  indep : iIndepFun (fun (b : Bond d) (ω : Config d) => ω b) P
  /-- The occupation probabilities. -/
  occ : ∀ (n : ℕ) (x y : Site d), P {ω | ω (n, x, y)} = ENNReal.ofReal (p * stepD d L (y - x))

/-- There is a path of `k` occupied bonds from `(n, x)` to `(n + k, y)`. -/
def Reach {d : ℕ} (ω : Config d) (n : ℕ) (x : Site d) : ℕ → Site d → Prop
  | 0, y => y = x
  | k + 1, y => ∃ z, Reach ω n x k z ∧ ω (n + k, z, y)

/-- `(n, x) → (n', x')`: there is an occupied path from `(n, x)` to `(n', x')`. -/
def Conn {d : ℕ} (ω : Config d) (n : ℕ) (x : Site d) (n' : ℕ) (x' : Site d) : Prop :=
  n ≤ n' ∧ Reach ω n x (n' - n) x'

/-- The set `T_n` of sites `x` with `(0, o) → (n, x)`. -/
def T {d : ℕ} (ω : Config d) (n : ℕ) : Set (Site d) := {x | Conn ω 0 0 n x}

/-- The ancestral relation: `(0, o) → (n, x)` and `(n, x) → (n', x')`. -/
def Anc {d : ℕ} (ω : Config d) (n : ℕ) (x : Site d) (n' : ℕ) (x' : Site d) : Prop :=
  Conn ω 0 0 n x ∧ Conn ω n x n' x'

/-- The sigma-field `F_n` generated by the bonds that end at time `n` or before. -/
def Fil (d n : ℕ) : MeasurableSpace (Config d) :=
  ⨆ b ∈ {b : Bond d | b.1 < n}, MeasurableSpace.comap (fun ω : Config d => ω b) ⊤

/-- The Euclidean norm of a lattice point. -/
noncomputable def nrm {d : ℕ} (x : Site d) : ℝ := √(∑ i, (x i : ℝ) ^ 2)

/-- The survival probability `θ(t) = P(S > t)`, where `S` is the first time with `T` empty. -/
noncomputable def theta {d : ℕ} (P : Measure (Config d)) (t : ℝ) : ℝ :=
  P.real {ω | (T ω ⌊t⌋₊).Nonempty}

/-- The standing assumptions of the paper on the process and (AR): an ancestral system. -/
structure AncestralSystem {d : ℕ} (P : Measure (Config d)) : Prop where
  /-- The process starts at the origin. -/
  start : ∀ ω : Config d, T ω 0 = {0}
  /-- The occupied sets are finite. -/
  finite : ∀ᵐ ω ∂P, ∀ n, (T ω n).Finite
  /-- `F_n` is a filtration. -/
  filtration : Monotone (Fil d) ∧ ∀ n, Fil d n ≤ MeasurableSpace.pi
  /-- (AR)(i), first line. -/
  same : ∀ (ω : Config d) s x y, Anc ω s y s x ↔ x = y ∧ y ∈ T ω s
  /-- (AR)(i), second line. -/
  mem : ∀ (ω : Config d) s y t x, Anc ω s y t x → s ≤ t ∧ y ∈ T ω s ∧ x ∈ T ω t
  /-- (AR)(i), third line. -/
  root : ∀ (ω : Config d) t x, Anc ω 0 0 t x ↔ x ∈ T ω t
  /-- (AR)(ii), transitivity. -/
  trans : ∀ (ω : Config d) s₁ y₁ s₂ y₂ s₃ y₃, s₁ < s₂ → s₂ < s₃ →
    Anc ω s₁ y₁ s₂ y₂ → Anc ω s₂ y₂ s₃ y₃ → Anc ω s₁ y₁ s₃ y₃
  /-- (AR)(ii), intermediate ancestors exist. -/
  between : ∀ (ω : Config d) s₁ y₁ s₂ s₃ y₃, s₁ < s₂ → s₂ < s₃ → Anc ω s₁ y₁ s₃ y₃ →
    ∃ y₂ ∈ T ω s₂, Anc ω s₁ y₁ s₂ y₂ ∧ Anc ω s₂ y₂ s₃ y₃
  /-- (AR)(iv), adaptedness. -/
  adapted : ∀ s t (x y : Site d), MeasurableSet[Fil d t] {ω : Config d | Anc ω s y t x}

/-- Condition 1 (survival probability) with normalising function `m`. -/
def Cond1 {d : ℕ} (P : Measure (Config d)) (m : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 < m t) ∧ MonotoneOn m (Set.Ici 0) ∧ Tendsto m atTop atTop ∧
  (∃ sD : ℝ, 0 < sD ∧ Asymptotics.IsEquivalent atTop (theta P) (fun t => sD / m t)) ∧
  (∀ s, 0 < s → Tendsto (fun t => m (s * t) / m t) atTop (𝓝 s)) ∧
  ∃ c : ℝ, 1 ≤ c ∧ ∀ s n : ℝ, 1 ≤ s → 1 ≤ n →
    m (s * n) / m n ≤ c * s ∧ (s ≤ n → m n / m (s * n) ≤ c * (1 / s))

/-- Condition 2: the expected number of particles is bounded. -/
def Cond2 {d : ℕ} (P : Measure (Config d)) : Prop :=
  ∃ c : ℝ≥0, ∀ n : ℕ, ∫⁻ ω, ((T ω n).encard : ℝ≥0∞) ∂P ≤ c

/-- Condition 3: given the past, a particle at time `s` has a descendant at time `s + t` with
conditional probability at most `c / m(t)`. -/
def Cond3 {d : ℕ} (P : Measure (Config d)) (m : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (s t : ℕ), 0 < t → ∀ y : Site d, ∀ᵐ ω ∂P, y ∈ T ω s →
    (P[Set.indicator {ω' : Config d | ∃ z, Anc ω' s y (s + t) z} (fun _ => (1 : ℝ)) | Fil d s]) ω
      ≤ c / m t

/-- Condition 4 with exponent `q`: the spatial moment bound for ancestors. -/
def Cond4 {d : ℕ} (P : Measure (Config d)) (q : ℝ) : Prop :=
  ∃ c : ℝ≥0, ∀ s t : ℕ, 0 < s → s ≤ t →
    ∫⁻ ω, ∑' x : Site d, ∑' y : Site d, Set.indicator {ω' : Config d | Anc ω' (t - s) y t x}
      (fun _ => ENNReal.ofReal (nrm (x - y) ^ q)) ω ∂P
      ≤ c * ENNReal.ofReal ((max (s : ℝ) 1) ^ (q / 2))

/-- Condition 5 with exponent `κ`: increments over at most two time units. -/
def Cond5 {d : ℕ} (P : Measure (Config d)) (κ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (s : ℕ) (y : Site d) (N : ℝ), 0 < N → ∀ᵐ ω ∂P, y ∈ T ω s →
    (P[Set.indicator {ω' : Config d | ∃ t x, s ≤ t ∧ t ≤ s + 2 ∧ Anc ω' s y t x ∧ N ≤ nrm (y - x)}
      (fun _ => (1 : ℝ)) | Fil d s]) ω ≤ c * N ^ (-κ)

/-- Condition 7 in the discrete form verified in the paper: particles with descendants `m` time units
later but few descendants afterwards. -/
def Cond7 {d : ℕ} (P : Measure (Config d)) : Prop :=
  ∃ c : ℝ≥0, ∀ l m : ℕ, 4 ≤ m → ∀ M : ℝ, 0 < M →
    ∫⁻ ω, ∑' x : Site d, Set.indicator {ω' : Config d | x ∈ T ω' l ∧
        (∃ x', Anc ω' l x (l + m) x') ∧
        (({a : ℕ × Site d | l + m + 2 ≤ a.1 ∧ a.1 ≤ l + 2 * m - 1 ∧ Anc ω' l x a.1 a.2}.encard :
          ℝ≥0∞) ≤ ENNReal.ofReal M)} (fun _ => (1 : ℝ≥0∞)) ω ∂P
      ≤ c * P {ω | (T ω m).Nonempty ∧
          ∑ i ∈ Finset.Icc (m + 2) (2 * m - 1), ((T ω i).encard : ℝ≥0∞) ≤ ENNReal.ofReal M}

/-- The moment bound of order `q` for the two-point function `P(x ∈ T_n)`; for `q = 6`, at the
critical parameter in dimension `d > 4`, this is the bound conjectured in the paper. -/
def TwoPoint {d : ℕ} (P : Measure (Config d)) (q : ℝ) : Prop :=
  ∃ c : ℝ≥0, ∀ n : ℕ, ∑' x : Site d, ENNReal.ofReal (nrm x ^ q) * P {ω | x ∈ T ω n}
    ≤ c * ENNReal.ofReal ((max (n : ℝ) 1) ^ (q / 2))

/-- The conclusion of Theorem 1' of the paper: a uniform modulus of continuity for all ancestral
lines of the rescaled model (time divided by `n`, space by the square root of `n`), first for times
on the grid of mesh `1 / n`, then for all real times. -/
def UniformModulus {d : ℕ} (P : Measure (Config d)) (m : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → ∃ δ : Config d → ℝ, Measurable δ ∧
    (∀ ω, 0 < δ ω ∧ δ ω ≤ 1) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → m n * P.real {ω | δ ω ≤ ρ} ≤ C * ρ ^ β) ∧
    (∀ᵐ ω ∂P, ∀ (k₁ k₂ : ℕ) (y₁ y₂ : Site d), Anc ω k₁ y₁ k₂ y₂ →
      ((k₂ : ℝ) - k₁) / n ≤ δ ω → nrm (y₂ - y₁) / √n ≤ C * (((k₂ : ℝ) - k₁) / n) ^ α) ∧
    (∀ᵐ ω ∂P, ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ - s₁ ≤ δ ω → ∀ y₁ y₂ : Site d,
      Anc ω ⌊n * s₁⌋₊ y₁ ⌊n * s₂⌋₊ y₂ →
        nrm (y₂ - y₁) / √n ≤ C * ((s₂ - s₁) ^ α + n ^ (-α)))

theorem main : ∀ (d L : ℕ) (p : ℝ) (P : Measure (Config d)), IsOrientedPercolation P L p →
    AncestralSystem P ∧
    ∀ m : ℝ → ℝ, Cond1 P m → Cond2 P →
      Cond3 P m ∧ (∀ κ : ℝ, 4 < κ → Cond5 P κ) ∧ Cond7 P ∧
      (∀ q : ℝ, 0 < q → (Cond4 P q ↔ TwoPoint P q)) ∧
      (∀ q : ℝ, 4 < q → TwoPoint P q → ∀ α β : ℝ, 0 < α → α < 1 / 2 → 0 < β → β ≤ 1 →
        4 / q ≤ (1 - 2 * α) / (1 + β) → UniformModulus P m α β) := by sorry

end OMA.S_arxiv_1806_08497_c2
