import FormalConjectures.GreensOpenProblems.«97»
import Mathlib

/-! Toroidal queens: localization, the sharp count and its exponential rate. -/

-- Adapted to Lean 4.33.1 from the formal proof accompanying
-- A sharp asymptotic for the toroidal n-queens problem, communicated by James Leng,
-- https://hexagonmath.org/2612.11800 and https://github.com/jamesleng100/Toroidal-N-Queens
-- (lean/ToroidalQueens, tested revision 3d638abc3aa824a2f1d4c99e500731d86e52402a).
-- Basic
noncomputable section
open Function
open scoped Classical

namespace ToroidalQueens

variable {G : Type*} [AddCommGroup G]

/-- Each row, column and diagonal label occurs exactly once. -/
def IsBoard (f : G → G) : Prop :=
  Bijective f ∧ Bijective (fun x => f x + x) ∧ Bijective (fun x => f x - x)

abbrev Board (G : Type*) [AddCommGroup G] := {f : G → G // IsBoard f}

/-- The count is for positive orders. This includes the trivial group at n = 1. -/
def T (n : ℕ) [NeZero n] : ℕ := Fintype.card (Board (ZMod n))

/-- The positions are ordered. The difference here is row minus column. -/
def GoodPair (a b : G → G) : Prop :=
  Bijective a ∧ Bijective b ∧ Bijective (a + b) ∧ Bijective (a - b)

abbrev Listing (G : Type*) [AddCommGroup G] :=
  {p : (G → G) × (G → G) // GoodPair p.1 p.2}

private theorem swap_difference {a b : G → G} (h : Bijective (a - b)) :
    Bijective (b - a) := by
  have hneg : Bijective (fun x : G => -x) :=
    (show Involutive (fun x : G => -x) from neg_neg).bijective
  simpa only [Function.comp_def, Pi.sub_apply, neg_sub] using! hneg.comp h

/-- List the cells in the order given by a permutation of rows. -/
def listBoard (a : Equiv.Perm G) (f : Board G) : Listing G := by
  refine ⟨(a, f.val ∘ a), a.bijective, f.property.1.comp a.bijective, ?_, ?_⟩
  · change Bijective (fun x => a x + f.val (a x))
    simpa only [Function.comp_def, add_comm] using f.property.2.1.comp a.bijective
  · apply swap_difference
    exact f.property.2.2.comp a.bijective

def rowOrder (p : Listing G) : Equiv.Perm G :=
  Equiv.ofBijective p.val.1 p.property.1

/-- Re-index the second vector by the inverse of the first. -/
def readBoard (p : Listing G) : Board G := by
  let a := rowOrder p
  have ha : ∀ x, p.val.1 (a.symm x) = x := fun x => a.apply_symm_apply x
  refine ⟨p.val.2 ∘ a.symm, p.property.2.1.comp a.symm.bijective, ?_, ?_⟩
  · simpa only [Function.comp_def, Pi.add_apply, ha, add_comm] using
      p.property.2.2.1.comp a.symm.bijective
  · simpa only [Function.comp_def, Pi.sub_apply, ha] using
      (swap_difference p.property.2.2.2).comp a.symm.bijective

/-- A bijection of actual configurations, before taking cardinalities. -/
def listingEquiv (G : Type*) [AddCommGroup G] :
    Listing G ≃ Equiv.Perm G × Board G where
  toFun p := (rowOrder p, readBoard p)
  invFun q := listBoard q.1 q.2
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext x
    exact congrArg p.val.2 ((rowOrder p).symm_apply_apply x)
  right_inv := by
    rintro ⟨a, f⟩
    refine Prod.ext (Equiv.ext fun _ => rfl) ?_
    apply Subtype.ext
    funext x
    exact congrArg f.val ((rowOrder (listBoard a f)).apply_symm_apply x)

/-- The unnormalized permutation indicator. -/
def permIndicator (v : G → G) : ℕ := if Bijective v then 1 else 0

theorem indicator_product (a b : G → G) :
    permIndicator a * permIndicator b * permIndicator (a + b) * permIndicator (a - b) =
      if GoodPair a b then 1 else 0 := by
  unfold permIndicator GoodPair
  split_ifs <;> simp_all

theorem listing_sum (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (∑ a : G → G, ∑ b : G → G,
      permIndicator a * permIndicator b * permIndicator (a + b) * permIndicator (a - b)) =
      Fintype.card (Listing G) := by
  unfold Listing
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => indicator_product a b

theorem listing_card (n : ℕ) [NeZero n] :
    Fintype.card (Listing (ZMod n)) = n.factorial * T n := by
  unfold T
  rw [Fintype.card_congr (listingEquiv (ZMod n)), Fintype.card_prod,
    Fintype.card_perm, ZMod.card]

/-- The symmetric formulation of the toroidal queens problem. -/
theorem symmetric_count (n : ℕ) [NeZero n] :
    n.factorial * T n =
      ∑ a : ZMod n → ZMod n, ∑ b : ZMod n → ZMod n,
        permIndicator a * permIndicator b * permIndicator (a + b) * permIndicator (a - b) := by
  exact (listing_card n).symm.trans (listing_sum (ZMod n)).symm

end ToroidalQueens
end

-- Coefficient
noncomputable section
open Function Finset MvPolynomial
open scoped Classical

namespace ToroidalQueens

abbrev Label (G : Type*) := Fin 4 × G

variable {G : Type*} [AddCommGroup G]

def directions (a b : G → G) : Fin 4 → (G → G) := ![a, b, a + b, a - b]

def cellExponent (x y : G) : Label G →₀ ℕ :=
  Finsupp.single (0, x) 1 + Finsupp.single (1, y) 1 +
    Finsupp.single (2, x+y) 1 + Finsupp.single (3, x-y) 1

variable [Fintype G] [DecidableEq G]

def occupancy (a b : G → G) : Label G →₀ ℕ :=
  ∑ i, cellExponent (a i) (b i)

def squarefree (G : Type*) [Fintype G] : Label G →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem occupancy_apply (a b : G → G) (d : Fin 4) (y : G) :
    occupancy a b (d, y) = ∑ i, if directions a b d i = y then 1 else 0 := by
  rw [occupancy, Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro i _
  fin_cases d <;> simp [cellExponent, Finsupp.single_apply, directions]

omit [AddCommGroup G] in
private theorem multiplicities (v : G → G) :
    (∀ y, (∑ i, if v i = y then (1 : ℕ) else 0) = 1) ↔ Bijective v := by
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro y
    by_contra hy
    have hn : ∀ i, v i ≠ y := fun i hi => hy ⟨i, hi⟩
    simpa [hn] using h y
  · intro h y
    rw [h.sum_comp (fun t => if t = y then (1 : ℕ) else 0)]
    simp

theorem occupancy_eq_iff (a b : G → G) :
    occupancy a b = squarefree G ↔ GoodPair a b := by
  have aux : occupancy a b = squarefree G ↔ ∀ d, Bijective (directions a b d) := by
    constructor
    · intro h d
      apply (multiplicities _).mp
      intro y
      rw [← occupancy_apply, h]
      rfl
    · intro h
      ext ⟨d, y⟩
      rw [occupancy_apply, (multiplicities _).mpr (h d) y]
      rfl
  rw [aux]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨ha, hb, hp, hm⟩ d
    fin_cases d
    · exact ha
    · exact hb
    · exact hp
    · exact hm

variable (R : Type*) [CommSemiring R]

def cellMonomial (x y : G) : MvPolynomial (Label G) R :=
  X (0, x) * X (1, y) * X (2, x+y) * X (3, x-y)

def boardPolynomial (G : Type*) [AddCommGroup G] [Fintype G] :
    MvPolynomial (Label G) R := ∑ x : G, ∑ y : G, cellMonomial R x y

omit [Fintype G] in
theorem cell_product (s : Finset G) (a b : G → G) :
    (∏ i ∈ s, cellMonomial R (a i) (b i)) =
      monomial (∑ i ∈ s, cellExponent (a i) (b i)) (1 : R) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    simp only [cellMonomial, X, cellExponent, monomial_mul, one_mul]

/-- Ordered selection of one cell per factor, with multiplicity. -/
theorem polynomial_expansion :
    boardPolynomial R G ^ Fintype.card G =
      ∑ a : G → G, ∑ b : G → G, monomial (occupancy a b) (1 : R) := by
  calc
    _ = ∏ _i : G, ∑ x : G, ∑ y : G, cellMonomial R x y := by
      simp [boardPolynomial]
    _ = ∑ a : G → G, ∏ i : G, ∑ y : G, cellMonomial R (a i) y :=
      Fintype.prod_sum (fun (_i x : G) => ∑ y : G, cellMonomial R x y)
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [Fintype.prod_sum (fun (i y : G) => cellMonomial R (a i) y)]
      exact sum_congr rfl fun b _ => cell_product R univ a b

theorem coeff_eq_listing :
    coeff (squarefree G) (boardPolynomial R G ^ Fintype.card G) =
      (Fintype.card (Listing G) : R) := by
  rw [polynomial_expansion, ← listing_sum G]
  simp only [coeff_sum, coeff_monomial, occupancy_eq_iff, indicator_product, Nat.cast_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : GoodPair a b <;> simp [h]

/-- Equation (1) of the paper before division by n^(2n), over any coefficient semiring. -/
theorem squarefree_coefficient (n : ℕ) [NeZero n] :
    coeff (squarefree (ZMod n)) (boardPolynomial R (ZMod n) ^ n) =
      (↑(n.factorial * T n) : R) := by
  simpa only [ZMod.card, listing_card] using coeff_eq_listing (G := ZMod n) R

end ToroidalQueens
end

-- Asymptotic
noncomputable section
open MvPolynomial

namespace ToroidalQueens

def density (n : ℕ) : ℝ := (n.factorial : ℝ) / (n : ℝ) ^ n

def mainTerm (n : ℕ) : ℝ :=
  Real.exp (-(3 : ℝ) / 2) * (n : ℝ)^3 * (n.factorial : ℝ)^3 / (n : ℝ)^(2*n)

def coefficientScale (n : ℕ) : ℝ :=
  Real.exp (-(3 : ℝ) / 2) * (n : ℝ)^3 * density n ^ 4

def normalizedCoefficient (n : ℕ) [NeZero n] : ℝ :=
  coeff (squarefree (ZMod n)) (boardPolynomial ℝ (ZMod n) ^ n) / (n : ℝ)^(2*n)

theorem mainTerm_pos (n : ℕ) [NeZero n] : 0 < mainTerm n := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hf := Nat.factorial_pos n
  unfold mainTerm
  positivity

theorem coefficientScale_pos (n : ℕ) [NeZero n] : 0 < coefficientScale n := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hf := Nat.factorial_pos n
  unfold coefficientScale density
  positivity

/-- The two relative errors coincide exactly, even at finite order. -/
theorem normalized_ratio (n : ℕ) [NeZero n] :
    normalizedCoefficient n / coefficientScale n = (T n : ℝ) / mainTerm n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have he := (Real.exp_pos (-(3 : ℝ) / 2)).ne'
  unfold normalizedCoefficient coefficientScale density mainTerm
  rw [squarefree_coefficient, Nat.cast_mul, Nat.mul_comm 2 n, pow_mul]
  field_simp

/-- The target of the research prompt, with a single threshold for all admissible n. -/
def RelativeAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
    |(T n : ℝ) / mainTerm n - 1| < ε

/-- The stronger assertion in the draft, written with an explicit O-constant. -/
def FirstCorrection : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
    |(T n : ℝ) / mainTerm n - (1 + 2 / (n : ℝ))| ≤ C / (n : ℝ)^2

/-- The corresponding analytic estimate on the normalized squarefree coefficient. -/
def CoefficientEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
    |normalizedCoefficient n / coefficientScale n - (1 + 2 / (n : ℝ))| ≤ C / (n : ℝ)^2

theorem coefficient_iff_firstCorrection : CoefficientEstimate ↔ FirstCorrection := by
  simp only [CoefficientEstimate, FirstCorrection, normalized_ratio]

theorem relative_of_firstCorrection (h : FirstCorrection) : RelativeAsymptotic := by
  obtain ⟨C, hC, N, hN⟩ := h
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((C + 2) / ε)
  refine ⟨max N M, ?_⟩
  intro n inst hn hc
  have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hone : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from Nat.pos_of_ne_zero (NeZero.ne n))
  have hlarge : (C + 2) / ε < n :=
    hM.trans_le (by exact_mod_cast (le_trans (le_max_right N M) hn))
  have bound : (C + 2) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ hε).mp hlarge
  calc
    _ ≤ |(T n : ℝ) / mainTerm n - (1 + 2 / (n : ℝ))| +
        |(1 + 2 / (n : ℝ)) - 1| := abs_sub_le _ _ _
    _ ≤ C / (n : ℝ)^2 + 2 / (n : ℝ) := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < 2 / (n : ℝ))]
      exact add_le_add (hN n (le_trans (le_max_left N M) hn) hc) le_rfl
    _ ≤ C / (n : ℝ) + 2 / (n : ℝ) :=
      add_le_add (div_le_div_of_nonneg_left hC hpos (by nlinarith)) le_rfl
    _ < ε := by rw [← add_div]; exact bound

theorem relative_of_coefficient (h : CoefficientEstimate) : RelativeAsymptotic :=
  relative_of_firstCorrection (coefficient_iff_firstCorrection.mp h)

end ToroidalQueens
end

-- Admissible
noncomputable section
open Filter Topology Asymptotics

namespace ToroidalQueens

/-- Count as a real-valued sequence, extended by zero to the unused index 0. -/
def boardCount (n : ℕ) : ℝ := if h : n = 0 then 0 else @T n ⟨h⟩

theorem boardCount_eq (n : ℕ) [NeZero n] : boardCount n = (T n : ℝ) := by
  simp [boardCount, NeZero.ne n]

def admissible : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | n.Coprime 6}

instance admissible_neBot : NeBot admissible := by
  apply frequently_iff_neBot.mp
  rw [frequently_atTop]
  intro N
  exact ⟨1 + 6*N, by omega, (Nat.coprime_add_mul_left_left 1 6 N).mpr (by decide)⟩

theorem eventually_admissible : ∀ᶠ n in admissible, n.Coprime 6 :=
  (show ∀ᶠ n : ℕ in 𝓟 {i : ℕ | i.Coprime 6}, n.Coprime 6 from
    eventually_principal.mpr fun _ h => h).filter_mono inf_le_right

theorem eventually_large (N : ℕ) : ∀ᶠ n in admissible, N ≤ n :=
  (eventually_ge_atTop N).filter_mono inf_le_left

theorem ratio_tendsto_of_relative (h : RelativeAsymptotic) :
    Tendsto (fun n => boardCount n / mainTerm n) admissible (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  filter_upwards [eventually_admissible, eventually_large 1, eventually_large N] with n hc hn hk
  have : NeZero n := ⟨by omega⟩
  rw [boardCount_eq, Real.dist_eq]
  exact hN n hk hc

theorem equivalent_of_relative (h : RelativeAsymptotic) :
    boardCount ~[admissible] mainTerm := by
  have hp : ∀ᶠ n in admissible, mainTerm n ≠ 0 := by
    filter_upwards [eventually_large 1] with n hn
    have : NeZero n := ⟨by omega⟩
    exact (mainTerm_pos n).ne'
  exact (isEquivalent_iff_tendsto_one hp).mpr (ratio_tendsto_of_relative h)

end ToroidalQueens
end

-- HeatJets
noncomputable section
open Finset Filter Topology

namespace ToroidalQueens.Heat

variable {K : Type*} [RCLike K]

def J (f : ℝ → K) (u v : K) : Prop :=
  ∃ g : ℝ → K, (∀ t, HasDerivAt f (g t) t) ∧ g 0 = u ∧ HasDerivAt g v 0

namespace J

variable {f g : ℝ → K} {u v a b : K}

theorem const (c : K) : J (fun _ => c) 0 0 :=
  ⟨fun _ => 0, fun t => hasDerivAt_const t c, rfl, hasDerivAt_const 0 _⟩

theorem congr (h : J f u v) (hu : u = a) (hv : v = b) : J f a b :=
  hu ▸ hv ▸ h

theorem add (h : J f u v) (k : J g a b) : J (fun t => f t + g t) (u+a) (v+b) := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  obtain ⟨G, hG, rfl, he⟩ := k
  exact ⟨fun t => F t + G t, fun t => (hF t).add (hG t), rfl, hd.add he⟩

theorem sub (h : J f u v) (k : J g a b) : J (fun t => f t - g t) (u-a) (v-b) := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  obtain ⟨G, hG, rfl, he⟩ := k
  exact ⟨fun t => F t - G t, fun t => (hF t).sub (hG t), rfl, hd.sub he⟩

theorem mul (h : J f u v) (k : J g a b) :
    J (fun t => f t * g t) (u * g 0 + f 0 * a) (v * g 0 + 2*u*a + f 0 * b) := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  obtain ⟨G, hG, rfl, he⟩ := k
  exact ⟨fun t => F t * g t + f t * G t, fun t => (hF t).mul (hG t), rfl,
    ((hd.mul (hG 0)).add ((hF 0).mul he)).congr_deriv (by ring)⟩

theorem scale (c : K) (h : J f u v) : J (fun t => c * f t) (c*u) (c*v) := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  exact ⟨fun t => c * F t, fun t => (hF t).const_mul c, rfl, hd.const_mul c⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → K} {U V : ι → K}
    (h : ∀ i ∈ s, J (F i) (U i) (V i)) :
    J (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (0 : K))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem exp {f : ℝ → ℝ} {u v : ℝ} (h : J f u v) :
    J (fun t => Real.exp (f t)) (Real.exp (f 0) * u) (Real.exp (f 0) * (v + u^2)) := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  exact ⟨fun t => Real.exp (f t) * F t, fun t => (hF t).exp, rfl,
    (((hF 0).exp).mul hd).congr_deriv (by ring)⟩

theorem log {f : ℝ → ℝ} {u v : ℝ} (h : J f u v) (hf : ∀ t, f t ≠ 0) :
    J (fun t => Real.log (f t)) (u / f 0) (v / f 0 - (u / f 0)^2) := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  refine ⟨fun t => F t / f t, fun t => (hF t).log (hf t), rfl,
    (hd.div (hF 0) (hf 0)).congr_deriv ?_⟩
  have := hf 0
  field_simp

theorem affine (x d : ℂ) : J (fun t : ℝ => x + (t:ℂ)*d) d 0 := by
  refine ⟨fun _ => d, fun t => ?_, rfl, hasDerivAt_const _ _⟩
  simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const d).const_add x)

theorem re_deriv {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).re) v.re t := by
  simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem re {f : ℝ → ℂ} {u v : ℂ} (h : J f u v) :
    J (fun t => (f t).re) u.re v.re := by
  obtain ⟨F, hF, rfl, hd⟩ := h
  exact ⟨fun t => (F t).re, fun t => re_deriv (hF t), rfl, re_deriv hd⟩

end J
end ToroidalQueens.Heat
end

-- HeatFrame
noncomputable section

open Finset
namespace ToroidalQueens.Heat

variable {I A : Type} [Fintype A] [DecidableEq I]

structure Frame (I A : Type) [Fintype A] [DecidableEq I] where
  μ : A → ℝ
  nonneg : ∀ a, 0 ≤ μ a
  x : A → I → ℂ
  w : A → I → ℂ
  xx : ∀ i j, ∑ a, (μ a : ℂ) * x a i * x a j = 0
  ww : ∀ i j, ∑ a, (μ a : ℂ) * w a i * w a j = 0
  xw : ∀ i j, ∑ a, (μ a : ℂ) * x a i * w a j = if i = j then 2 else 0

def line (z d : I → ℂ) (h : ℝ) (i : I) := z i + (h:ℂ) * d i

omit [DecidableEq I] in
@[simp] theorem line_zero (z d : I → ℂ) : line z d 0 = z := by
  funext i
  simp [line]

theorem J.affine_pow (x : ℂ) (m : ℕ) :
    ∃ c : ℂ, ∀ d : ℂ, J (fun h : ℝ => (x + (h:ℂ) * d)^m)
      ((m:ℂ) * x^(m-1) * d) (c * d^2) := by
  induction m with
  | zero =>
    refine ⟨0, fun d => ?_⟩
    simpa using J.const (1 : ℂ)
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c * x + 2 * m * x^(m-1), fun d => ?_⟩
    simp only [pow_succ, Nat.succ_sub_one, Nat.cast_succ]
    apply ((hc d).mul (J.affine x d)).congr
    · cases m <;> simp [pow_succ]; ring
    · simp only [Complex.ofReal_zero, zero_mul, add_zero]
      ring

abbrev Family (I : Type) := ℝ → (I → ℂ) → (I → ℂ) → ℂ

namespace Frame
variable (D : Frame I A)

/-- The unused coordinates have zero covariance with the first derivative.
This invariant ensures that products of disjoint factors solve the equation. -/
def Solves (s : Finset I) (n t : ℝ) (z w : I → ℂ) (f : Family I) : Prop :=
  ∃ u : ℂ, HasDerivAt (fun r => f r z w) u t ∧
    ∃ p q : A → ℂ,
      (∀ a, J (fun h => f t (line z (D.x a) h) (line w (D.w a) h)) (p a) (q a)) ∧
      (∑ a, (D.μ a : ℂ) * q a) = 4 * (n:ℂ) * u ∧
      ∀ i ∉ s, (∑ a, (D.μ a : ℂ) * D.x a i * p a) = 0 ∧
        (∑ a, (D.μ a : ℂ) * D.w a i * p a) = 0

theorem wx (i j : I) :
    ∑ a, (D.μ a : ℂ) * D.w a i * D.x a j = if i = j then 2 else 0 := by
  calc
    _ = ∑ a, (D.μ a : ℂ) * D.x a j * D.w a i := sum_congr rfl fun a _ => by ring
    _ = _ := by simp only [D.xw, eq_comm (a:=j) (b:=i)]

variable {D} {s : Finset I} {n t : ℝ} {z w : I → ℂ} {f g : Family I}

theorem Solves.const (D : Frame I A) (s : Finset I) (n t : ℝ) (z w : I → ℂ) (c : ℂ) :
    D.Solves s n t z w (fun _ _ _ => c) := by
  exact ⟨0, hasDerivAt_const _ _, fun _ => 0, fun _ => 0, fun _ => J.const c,
    by simp, fun _ _ => by simp⟩

theorem Solves.add (hf : D.Solves s n t z w f) (hg : D.Solves s n t z w g) :
    D.Solves s n t z w (fun r x y => f r x y + g r x y) := by
  obtain ⟨u,hu,p,q,hj,he,ho⟩ := hf
  obtain ⟨v,hv,b,c,hk,hl,hm⟩ := hg
  refine ⟨u+v, hu.add hv, p+b, q+c, fun a => (hj a).add (hk a), ?_, ?_⟩
  · simp only [Pi.add_apply, mul_add, sum_add_distrib, he, hl]
  · intro i hi
    simp only [Pi.add_apply, mul_add, sum_add_distrib, (ho i hi).1, (ho i hi).2,
      (hm i hi).1, (hm i hi).2, add_zero, and_self]

end Frame
end ToroidalQueens.Heat
end

-- HeatKernel
noncomputable section
open Finset

namespace ToroidalQueens.Heat

variable {I A : Type} [Fintype A] [DecidableEq I]

def factor (n : ℝ) (m : ℕ) (t : ℝ) (z w : ℂ) : ℂ :=
  z^m * w + ((t:ℂ) / (n:ℂ) * m) * z^(m-1)

theorem factor_deriv (n : ℝ) (m : ℕ) (t : ℝ) (z w : ℂ) :
    HasDerivAt (fun r => factor n m r z w) ((m:ℂ) * z^(m-1) / (n:ℂ)) t := by
  unfold factor
  refine (((((hasDerivAt_id' t).ofReal_comp.div_const (n:ℂ)).mul_const (m:ℂ)).mul_const
    (z^(m-1))).const_add (z^m * w)).congr_deriv ?_
  rw [Complex.ofReal_one]
  ring

theorem factor_J (n : ℝ) (m : ℕ) (t : ℝ) (z w : ℂ) :
    ∃ a b c : ℂ, ∀ x v : ℂ,
      J (fun h : ℝ => factor n m t (z + (h:ℂ)*x) (w + (h:ℂ)*v))
        (a*x + b*v) (c*x*x + 2*((m:ℂ)*z^(m-1))*x*v) := by
  obtain ⟨s,hs⟩ := J.affine_pow z m
  obtain ⟨r,hr⟩ := J.affine_pow z (m-1)
  let k := (t:ℂ) / (n:ℂ) * m
  refine ⟨(m:ℂ) * z^(m-1) * w + k * ((↑(m-1):ℂ) * z^(m-1-1)), z^m,
    s*w + k*r, fun x v => ?_⟩
  apply (((hs x).mul (J.affine w v)).add ((hr x).scale k)).congr <;>
    simp only [Complex.ofReal_zero, zero_mul, add_zero] <;> ring

namespace Frame
variable {D : Frame I A} {s : Finset I} {n t : ℝ} {z w : I → ℂ} {f : Family I}

theorem Solves.scale (c : ℂ) (hf : D.Solves s n t z w f) :
    D.Solves s n t z w (fun r x y => c * f r x y) := by
  obtain ⟨u,hu,p,q,hj,he,ho⟩ := hf
  refine ⟨c*u, hu.const_mul c, fun a => c*p a, fun a => c*q a, fun a => (hj a).scale c,
    ?_, fun i hi => ?_⟩
  · simp_rw [mul_left_comm _ c, ← mul_sum, he]
  · simp_rw [mul_left_comm _ c, ← mul_sum, (ho i hi).1, (ho i hi).2]
    simp

theorem Solves.sum {B : Type} (b : Finset B) {g : B → Family I}
    (h : ∀ i ∈ b, D.Solves s n t z w (g i)) :
    D.Solves s n t z w (fun r x y => ∑ i ∈ b, g i r x y) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Solves.const D s n t z w 0
  | @insert i b hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Solves.step (hn : n ≠ 0) (i : I) (hi : i ∉ s) (m : ℕ)
    (hf : D.Solves s n t z w f) :
    D.Solves (insert i s) n t z w (fun r x y => factor n m r (x i) (y i) * f r x y) := by
  obtain ⟨u,hu,p,q,hj,he,ho⟩ := hf
  obtain ⟨a,b,c,hc⟩ := factor_J n m t (z i) (w i)
  let l := (m:ℂ) * (z i)^(m-1)
  let v := factor n m t (z i) (w i)
  let g := f t z w
  let F (j : A) := a * D.x j i + b * D.w j i
  let H (j : A) := c * D.x j i * D.x j i + 2*l*D.x j i*D.w j i
  refine ⟨l / n * g + v * u, (factor_deriv n m t (z i) (w i)).mul hu,
    fun j => F j * g + v * p j, fun j => H j * g + 2 * F j * p j + v * q j,
    fun j => ?_, ?_, fun k hk => ?_⟩
  · apply ((hc (D.x j i) (D.w j i)).mul (hj j)).congr <;>
      simp only [line_zero, Complex.ofReal_zero, zero_mul, add_zero, F, H, l, g, v]
  · calc
      _ = c*g * (∑ j, (D.μ j : ℂ) * D.x j i * D.x j i) +
          2*l*g * (∑ j, (D.μ j : ℂ) * D.x j i * D.w j i) +
          2*a * (∑ j, (D.μ j : ℂ) * D.x j i * p j) +
          2*b * (∑ j, (D.μ j : ℂ) * D.w j i * p j) +
          v * (∑ j, (D.μ j : ℂ) * q j) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by unfold F H; ring
      _ = _ := by
        rw [D.xx, D.xw, if_pos rfl, (ho i hi).1, (ho i hi).2, he]
        have hnc := Complex.ofReal_ne_zero.mpr hn
        field_simp
        ring
  · obtain ⟨hki,hks⟩ := not_or.mp (mt mem_insert.mpr hk)
    have aux (d : A → ℂ)
        (hx : ∑ j, (D.μ j : ℂ) * d j * D.x j i = 0)
        (hw : ∑ j, (D.μ j : ℂ) * d j * D.w j i = 0)
        (hp : ∑ j, (D.μ j : ℂ) * d j * p j = 0) :
        (∑ j, (D.μ j : ℂ) * d j * (F j * g + v * p j)) = 0 := by
      calc
        _ = a*g * (∑ j, (D.μ j : ℂ) * d j * D.x j i) +
            b*g * (∑ j, (D.μ j : ℂ) * d j * D.w j i) +
            v * (∑ j, (D.μ j : ℂ) * d j * p j) := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by unfold F; ring
        _ = 0 := by simp [hx,hw,hp]
    exact ⟨aux (fun j => D.x j k) (D.xx k i) (by rw [D.xw, if_neg hki]) (ho k hks).1,
      aux (fun j => D.w j k) (by rw [D.wx, if_neg hki]) (D.ww k i) (ho k hks).2⟩

theorem product (D : Frame I A) (s : Finset I) (m : I → ℕ) (hn : n ≠ 0) :
    D.Solves s n t z w (fun r x y => ∏ i ∈ s, factor n (m i) r (x i) (y i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Solves.const D ∅ n t z w 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact ih.step hn i hi (m i)

end Frame
end ToroidalQueens.Heat
end

-- Polya
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens

section Moments
variable {R : Type*} [CommRing R] [Fintype R] {f : R → R}

theorem IsBoard.sum_eq_zero (hf : IsBoard f) : ∑ x : R, x = 0 := by
  have h := hf.2.1.sum_comp (fun x => x)
  rw [sum_add_distrib, hf.1.sum_comp (fun x => x)] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem IsBoard.twice_sum_sq_eq_zero (hf : IsBoard f) :
    2 * (∑ x : R, x ^ 2) = 0 := by
  have h : (∑ x, ((f x + x) ^ 2 + (f x - x) ^ 2)) =
      ∑ x, ((f x) ^ 2 + (f x) ^ 2 + (x ^ 2 + x ^ 2)) := by
    apply sum_congr rfl
    intro x _
    ring
  simp only [sum_add_distrib, hf.2.1.sum_comp (fun x => x ^ 2),
    hf.2.2.sum_comp (fun x => x ^ 2), hf.1.sum_comp (fun x => x ^ 2)] at h
  rw [two_mul]
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end Moments

variable {n : ℕ} [NeZero n]

/-- Sum over the canonical representatives without any division in ZMod. -/
theorem sum_residues {A : Type*} [AddCommMonoid A] (g : ZMod n → A) :
    ∑ x, g x = ∑ i ∈ range n, g (i : ZMod n) := by
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
  · intro x _ y _ h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun i : ℕ => (i : ZMod n)) h
  · intro i hi
    exact ⟨(i : ZMod n), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

private theorem first_moment_nat (m : ℕ) :
    2 * (∑ i ∈ range m, i) + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    calc
      _ = (2 * (∑ i ∈ range m, i) + m) + (2 * m + 1) := by ring
      _ = _ := by rw [ih]; ring

private theorem second_moment_nat (m : ℕ) :
    6 * (∑ i ∈ range m, i ^ 2) + 3 * m ^ 2 = 2 * m ^ 3 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    calc
      _ = (6 * (∑ i ∈ range m, i ^ 2) + 3 * m ^ 2) + (6*m^2 + 6*m + 3) := by ring
      _ = _ := by rw [ih]; ring

theorem IsBoard.coprime_six {f : ZMod n → ZMod n} (hf : IsBoard f) :
    n.Coprime 6 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have d₁ : n ∣ ∑ i ∈ range n, i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    exact (sum_residues (fun x : ZMod n => x)).symm.trans hf.sum_eq_zero
  have d₂ : n ∣ 2 * (∑ i ∈ range n, i ^ 2) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_two, Nat.cast_sum]
    simp only [Nat.cast_pow]
    rw [← sum_residues (fun x : ZMod n => x ^ 2)]
    exact hf.twice_sum_sq_eq_zero
  obtain ⟨a, ha⟩ := d₁
  obtain ⟨b, hb⟩ := d₂
  have odd : 2 * a + 1 = n := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * (2 * a + 1) = 2 * (n * a) + n := by ring
      _ = n * n := by rw [← ha, first_moment_nat, pow_two]
  have modThree : 3 * b + 3 * n = 2 * n ^ 2 + 1 := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * (3 * b + 3 * n) = 3 * (n * b) + 3 * n ^ 2 := by ring
      _ = 6 * (∑ i ∈ range n, i ^ 2) + 3 * n ^ 2 := by rw [← hb]; ring
      _ = n * (2 * n ^ 2 + 1) := by rw [second_moment_nat]; ring
  apply Nat.Coprime.symm
  change (2 * 3 : ℕ).Coprime n
  rw [Nat.coprime_mul_iff_left, Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]
  constructor
  · omega
  · rintro ⟨k, rfl⟩
    have e : 2 * (3 * k) ^ 2 + 1 = 18 * k ^ 2 + 1 := by ring
    rw [e] at modThree
    omega

omit [NeZero n] in
theorem mul_bijective (k : ℕ) (hk : k.Coprime n) :
    Bijective (fun x : ZMod n => (k : ZMod n) * x) := by
  rw [← ZMod.coe_unitOfCoprime k hk]
  exact (ZMod.unitOfCoprime k hk).mulLeft_bijective

omit [NeZero n] in
theorem double_board (h : n.Coprime 6) : IsBoard (fun x : ZMod n => 2 * x) := by
  have hc : (2 * 3 : ℕ).Coprime n := h.symm
  obtain ⟨h₂, h₃⟩ := Nat.coprime_mul_iff_left.mp hc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.cast_two] using mul_bijective 2 h₂
  · have he : (fun x : ZMod n => 2*x + x) = (fun x : ZMod n => (↑(3 : ℕ)) * x) := by
      funext x
      push_cast
      ring
    rw [he]
    exact mul_bijective 3 h₃
  · simpa only [two_mul, add_sub_cancel_right] using! (bijective_id : Bijective (@id (ZMod n)))

/-- Pólya's existence criterion, including order one. -/
theorem polya (n : ℕ) [NeZero n] : 0 < T n ↔ n.Coprime 6 := by
  unfold T
  rw [Fintype.card_pos_iff]
  exact ⟨fun ⟨f⟩ => f.property.coprime_six, fun h => ⟨⟨_, double_board h⟩⟩⟩

theorem inadmissible (h : ¬n.Coprime 6) : T n = 0 :=
  Nat.eq_zero_of_not_pos (mt (polya n).mp h)

end ToroidalQueens
end

-- Phases
noncomputable section
open Function
open scoped Classical

namespace ToroidalQueens

variable {n : ℕ}

structure PhaseTuple (n : ℕ) (A : Type) where
  row : ZMod n → A
  col : ZMod n → A
  plus : ZMod n → A
  minus : ZMod n → A

theorem PhaseTuple.ext {A : Type} {x y : PhaseTuple n A} (a : x.row = y.row)
    (b : x.col = y.col) (c : x.plus = y.plus) (d : x.minus = y.minus) : x = y := by
  cases x; cases y; congr

abbrev Phase (n : ℕ) := PhaseTuple n (ZMod n)

def Compatible {A : Type} [AddCommGroup A] (p : PhaseTuple n A) : Prop :=
  p.row 0 = 0 ∧ p.col 0 = 0 ∧ p.plus 0 = 0 ∧ p.minus 0 = 0 ∧
  ∀ x y, p.row x + p.col y + p.plus (x+y) + p.minus (x-y) = 0

def quadratic (q r s : ZMod n) : Phase n where
  row x := -2*q*x^2 + (-r-s)*x
  col x := -2*q*x^2 + (-r+s)*x
  plus x := q*x^2 + r*x
  minus x := q*x^2 + s*x

theorem quadratic_compatible (q r s : ZMod n) : Compatible (quadratic q r s) := by
  simp [Compatible, quadratic]
  intro x y
  ring

private def second (f : ZMod n → ZMod n) (t : ZMod n) :=
  f (t + 1 + 1) - 2 * f (t + 1) + f t

/-- The alternating sum on a unit square eliminates both axis functions. -/
private theorem mixed_square {p : Phase n} (hp : Compatible p) (x y : ZMod n) :
    second p.plus (x+y) = second p.minus (x-y-1) := by
  have h := hp.2.2.2.2
  have h00 := h x y
  have h10 := h (x+1) y
  have h01 := h x (y+1)
  have h11 := h (x+1) (y+1)
  unfold second
  ring_nf at h00 h10 h01 h11 ⊢
  linear_combination h11 - h10 - h01 + h00

variable [NeZero n]

/-- On the cyclic group, two initial values and the constant second difference
determine the entire function, including for composite moduli. -/
private theorem recover_quadratic (f : ZMod n → ZMod n) (q : ZMod n)
    (h0 : f 0 = 0) (hd : ∀ t, second f t = 2*q) :
    ∀ t, f t = q*t^2 + (f 1 - q)*t := by
  let g (t : ZMod n) := q*t^2 + (f 1 - q)*t
  have step (k : ℕ) : f (k : ZMod n) = g k ∧ f (k + 1) = g (k + 1) := by
    induction k with
    | zero => simp [h0, g]
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2, ?_⟩
      have he := hd k
      unfold second at he
      rw [ih.2, ih.1] at he
      unfold g at he ⊢
      linear_combination he
  intro t
  simpa only [ZMod.natCast_zmod_val] using (step t.val).1

omit [NeZero n] in
theorem two_bijective (hc : n.Coprime 2) : Bijective (fun x : ZMod n => 2*x) := by
  simpa only [Nat.cast_two] using mul_bijective 2 hc.symm

/-- Vary the initial square so the two diagonal coordinates are prescribed
independently. This forces both second differences to be a common constant. -/
theorem classify_phase (hc : n.Coprime 2) {p : Phase n} (hp : Compatible p) :
    ∃ q r s, p = quadratic q r s := by
  have ht := two_bijective hc
  have cross (t u : ZMod n) : second p.plus t = second p.minus u := by
    obtain ⟨y, hy⟩ := ht.2 (t-u-1)
    have he := mixed_square hp (t-y) y
    have hu : t - y - y - 1 = u := by linear_combination -hy
    rwa [sub_add_cancel, hu] at he
  obtain ⟨q, hq⟩ := ht.2 (second p.minus 0)
  have hplus := recover_quadratic p.plus q hp.2.2.1 (fun t => (cross t 0).trans hq.symm)
  have hminus := recover_quadratic p.minus q hp.2.2.2.1
    (fun t => (cross 0 t).symm.trans ((cross 0 0).trans hq.symm))
  refine ⟨q, p.plus 1 - q, p.minus 1 - q, ?_⟩
  apply PhaseTuple.ext
  · funext x
    have he := hp.2.2.2.2 x 0
    rw [hp.2.1, add_zero, add_zero, sub_zero, hplus, hminus] at he
    dsimp [quadratic]
    linear_combination he
  · funext y
    have he := hp.2.2.2.2 0 y
    rw [hp.1, zero_add, zero_add, zero_sub, hplus, hminus] at he
    dsimp [quadratic]
    linear_combination he
  · exact funext hplus
  · exact funext hminus

def phasesFromParameters (v : ZMod n × ZMod n × ZMod n) :
    {p : Phase n // Compatible p} :=
  ⟨quadratic v.1 v.2.1 v.2.2, quadratic_compatible _ _ _⟩

/-- The parameters are unique even at composite odd orders. -/
theorem phases_bijective (hc : n.Coprime 2) :
    Bijective (phasesFromParameters (n := n)) := by
  constructor
  · rintro ⟨q,r,s⟩ ⟨q',r',s'⟩ he
    have h : quadratic q r s = quadratic q' r' s' := congrArg Subtype.val he
    have hu := congrArg (fun p : Phase n => p.plus 1) h
    have hv := congrArg (fun p : Phase n => p.plus (-1)) h
    have hw := congrArg (fun p : Phase n => p.minus 1) h
    dsimp [quadratic] at hu hv hw
    have hq : q = q' := by
      apply (two_bijective hc).1
      linear_combination hu + hv
    subst q'
    simp only [one_pow, mul_one, add_right_inj] at hu hw
    rw [hu, hw]
  · rintro ⟨p, hp⟩
    obtain ⟨q, r, s, he⟩ := classify_phase hc hp
    exact ⟨(q,r,s), Subtype.ext he.symm⟩

theorem phase_count (hc : n.Coprime 2) :
    Nat.card {p : Phase n // Compatible p} = n ^ 3 := by
  let e := Equiv.ofBijective _ (phases_bijective hc)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    ZMod.card]
  ring

end ToroidalQueens
end

-- Circle
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens

variable {n : ℕ} [NeZero n]
variable {A : Type} [AddCommGroup A]

/-- The phase of the full squarefree monomial vanishes. Sum the compatibility
equation over the cells (f x, x) of just one board. -/
theorem total_phase_zero (hc : n.Coprime 6) {p : PhaseTuple n A} (hp : Compatible p) :
    (∑ x, p.row x) + (∑ x, p.col x) + (∑ x, p.plus x) + (∑ x, p.minus x) = 0 := by
  let f (x : ZMod n) := 2*x
  have hf : IsBoard f := double_board hc
  have h : (∑ x, (p.row (f x) + p.col x + p.plus (f x+x) + p.minus (f x-x))) = 0 :=
    sum_eq_zero fun x _ => hp.2.2.2.2 (f x) x
  simpa only [sum_add_distrib, hf.1.sum_comp p.row, hf.2.1.sum_comp p.plus,
    hf.2.2.sum_comp p.minus] using h

private theorem fiber (u v w z : ZMod n → A) (h0 : u 0 = 0)
    (b c : ZMod n → ZMod n → ZMod n)
    (hb : ∀ t, Bijective (b t)) (hc : ∀ t, Bijective (c t))
    (h : ∀ t i, u t + v i + w (b t i) + z (c t i) = 0) :
    ∀ t, n • u t = 0 := by
  have aux (t : ZMod n) : n • u t + (∑ i, v i) + (∑ i, w i) + (∑ i, z i) = 0 := by
    have hs : (∑ i, (u t + v i + w (b t i) + z (c t i))) = 0 :=
      sum_eq_zero (fun i _ => h t i)
    simpa only [sum_add_distrib, sum_const, card_univ, ZMod.card,
      (hb t).sum_comp w, (hc t).sum_comp z] using hs
  intro t
  have he := (aux t).trans (aux 0).symm
  simpa only [h0, smul_zero] using add_right_cancel (add_right_cancel (add_right_cancel he))

theorem phase_torsion (hc : n.Coprime 2) {p : PhaseTuple n A} (hp : Compatible p) :
    (∀ t, n • p.row t = 0) ∧ (∀ t, n • p.col t = 0) ∧
    (∀ t, n • p.plus t = 0) ∧ (∀ t, n • p.minus t = 0) := by
  have eqn := hp.2.2.2.2
  have ht := two_bijective hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fiber p.row p.col p.plus p.minus hp.1 (fun t i => t+i) (fun t i => t-i)
      (fun t => (Equiv.addLeft t).bijective) (fun t => (Equiv.subLeft t).bijective) eqn
  · refine fiber p.col p.row p.plus p.minus hp.2.1 (fun t i => i+t) (fun t i => i-t)
      (fun t => (Equiv.addRight t).bijective) (fun t => (Equiv.subRight t).bijective) ?_
    intro t i
    rw [add_comm (p.col t), eqn]
  · refine fiber p.plus p.col p.row p.minus hp.2.2.1 (fun t i => t-i) (fun t i => t-2*i)
      (fun t => (Equiv.subLeft t).bijective)
      (fun t => (Equiv.subLeft t).bijective.comp ht) ?_
    intro t i
    have h := eqn (t-i) i
    rw [sub_add_cancel, show t-i-i = t-2*i by ring] at h
    exact (by ac_rfl : p.plus t + p.col i + p.row (t-i) + p.minus (t-2*i) =
      p.row (t-i) + p.col i + p.plus t + p.minus (t-2*i)).trans h
  · refine fiber p.minus p.col p.row p.plus hp.2.2.2.1 (fun t i => t+i) (fun t i => t+2*i)
      (fun t => (Equiv.addLeft t).bijective)
      (fun t => (Equiv.addLeft t).bijective.comp ht) ?_
    intro t i
    have h := eqn (t+i) i
    rw [add_sub_cancel_right, show t+i+i = t+2*i by ring] at h
    exact (by ac_rfl : p.minus t + p.col i + p.row (t+i) + p.plus (t+2*i) =
      p.row (t+i) + p.col i + p.plus (t+2*i) + p.minus t).trans h

private theorem lift_angle (a : UnitAddCircle) (ha : n • a = 0) :
    ∃ j : ZMod n, ZMod.toAddCircle j = a := by
  revert ha
  refine QuotientAddGroup.induction_on a ?_
  intro x hx
  change n • (↑(x : ℝ) : UnitAddCircle) = 0 at hx
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hdiv : (k : ℝ) / n = x := (div_eq_iff hn).mpr (hk.trans (mul_comm _ _))
  refine ⟨(k : ZMod n), ?_⟩

  rw [ZMod.toAddCircle_intCast, hdiv]

def angles (p : Phase n) : PhaseTuple n UnitAddCircle where
  row x := ZMod.toAddCircle (p.row x)
  col x := ZMod.toAddCircle (p.col x)
  plus x := ZMod.toAddCircle (p.plus x)
  minus x := ZMod.toAddCircle (p.minus x)

theorem angles_compatible_iff (p : Phase n) : Compatible (angles p) ↔ Compatible p := by
  simp only [Compatible, angles, ← map_add, ZMod.toAddCircle_eq_zero]

def liftPhases (p : {p : Phase n // Compatible p}) :
    {p : PhaseTuple n UnitAddCircle // Compatible p} :=
  ⟨angles p.val, (angles_compatible_iff p.val).mpr p.property⟩

theorem liftPhases_bijective (hc : n.Coprime 2) : Bijective (liftPhases (n := n)) := by
  constructor
  · intro p q h
    have he : angles p.val = angles q.val := congrArg Subtype.val h
    apply Subtype.ext
    apply PhaseTuple.ext
    · exact funext fun t => ZMod.toAddCircle_injective n (congrArg (fun a => a.row t) he)
    · exact funext fun t => ZMod.toAddCircle_injective n (congrArg (fun a => a.col t) he)
    · exact funext fun t => ZMod.toAddCircle_injective n (congrArg (fun a => a.plus t) he)
    · exact funext fun t => ZMod.toAddCircle_injective n (congrArg (fun a => a.minus t) he)
  · rintro ⟨p,hp⟩
    obtain ⟨hr,hc',hu,hv⟩ := phase_torsion hc hp
    choose r er using fun t => lift_angle _ (hr t)
    choose c ec using fun t => lift_angle _ (hc' t)
    choose u eu using fun t => lift_angle _ (hu t)
    choose v ev using fun t => lift_angle _ (hv t)
    let q : Phase n := ⟨r,c,u,v⟩
    have eqn : angles q = p := PhaseTuple.ext (funext er) (funext ec) (funext eu) (funext ev)
    have hq : Compatible q := (angles_compatible_iff q).mp (by rw [eqn]; exact hp)
    exact ⟨⟨q,hq⟩, Subtype.ext eqn⟩

/-- Explicit parametrization by a common quadratic coefficient and two linear ones. -/
def circlePhaseEquiv (hc : n.Coprime 2) :
    (ZMod n × ZMod n × ZMod n) ≃ {p : PhaseTuple n UnitAddCircle // Compatible p} :=
  (Equiv.ofBijective _ (phases_bijective hc)).trans
    (Equiv.ofBijective _ (liftPhases_bijective hc))

theorem circle_phase_count (hc : n.Coprime 2) :
    Nat.card {p : PhaseTuple n UnitAddCircle // Compatible p} = n ^ 3 :=
  (Nat.card_congr (Equiv.ofBijective _ (liftPhases_bijective hc))).symm.trans (phase_count hc)

end ToroidalQueens
end

-- Twist
noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace ToroidalQueens

section Twist
variable {R : Type*} [CommSemiring R] {σ : Type*}

/-- The diagonal change of variables X i ↦ w i * X i. -/
def twist (w : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ (fun i => C (w i) * X i)

theorem twist_monomial (w : σ → R) (m : σ →₀ ℕ) (a : R) :
    twist w (monomial m a) =
      C (∏ i ∈ m.support, w i ^ m i) * monomial m a := by
  rw [twist, bind₁_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, prod_mul_distrib, map_prod, map_pow]
  ring

theorem coeff_twist (w : σ → R) (m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    coeff m (twist w P) = (∏ i ∈ m.support, w i ^ m i) * coeff m P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [twist_monomial, coeff_C_mul, coeff_monomial]
    by_cases h : d = m <;> simp [h]
  | add P Q hP hQ =>
    rw [map_add, coeff_add, coeff_add, hP, hQ, mul_add]

variable {G : Type*} [AddCommGroup G] [Fintype G]

def CellCompatible (w : Label G → R) : Prop :=
  ∀ x y, w (0,x) * w (1,y) * w (2,x+y) * w (3,x-y) = 1

theorem twist_boardPolynomial {w : Label G → R} (hw : CellCompatible w) :
    twist w (boardPolynomial R G) = boardPolynomial R G := by
  unfold boardPolynomial
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_sum]
  apply sum_congr rfl
  intro y _
  unfold cellMonomial
  simp only [twist, map_mul, bind₁_X_right]
  calc
    _ = C (w (0,x) * w (1,y) * w (2,x+y) * w (3,x-y)) * cellMonomial R x y := by
      simp only [cellMonomial, map_mul]
      ring
    _ = _ := by simp only [hw x y, map_one, one_mul, cellMonomial]

/-- Multiply the cell identities along an actual board, in the order (f x, x). -/
theorem prod_labels {w : Label G → R} (hw : CellCompatible w) (f : Board G) :
    ∏ i, w i = 1 := by
  have h : ∏ x, (w (0,f.val x) * w (1,x) * w (2,f.val x+x) * w (3,f.val x-x)) = 1 :=
    prod_eq_one fun x _ => hw (f.val x) x
  rw [Fintype.prod_prod_type, Fin.prod_univ_four]
  simpa only [prod_mul_distrib, f.property.1.prod_comp (fun y => w (0,y)),
    f.property.2.1.prod_comp (fun y => w (2,y)), f.property.2.2.prod_comp (fun y => w (3,y))]
    using h

theorem squarefree_twist {w : Label G → R} (hw : CellCompatible w) (f : Board G)
    (P : MvPolynomial (Label G) R) :
    coeff (squarefree G) (twist w P) = coeff (squarefree G) P := by
  have hs : (squarefree G).support = univ := by
    ext i
    simp [squarefree]
  have hpow (i : Label G) : squarefree G i = 1 := rfl
  rw [coeff_twist, hs]
  simp only [hpow, pow_one, prod_labels hw f, one_mul]

end Twist

variable {n : ℕ} [NeZero n]

/-- Convert the four residue-valued phase exponents to complex multipliers. -/
def weights (p : Phase n) (i : Label (ZMod n)) : ℂ :=
  ZMod.stdAddChar (![p.row, p.col, p.plus, p.minus] i.1 i.2)

theorem weights_compatible {p : Phase n} (hp : Compatible p) : CellCompatible (weights p) := by
  intro x y
  change ZMod.stdAddChar (p.row x) * ZMod.stdAddChar (p.col y) *
    ZMod.stdAddChar (p.plus (x+y)) * ZMod.stdAddChar (p.minus (x-y)) = 1
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    hp.2.2.2.2, AddChar.map_zero_eq_one]

abbrev Parameters (n : ℕ) := ZMod n × ZMod n × ZMod n

/-- Sum all translates of a polynomial, indexed by the explicit phase parameters. -/
def phaseSum (P : MvPolynomial (Label (ZMod n)) ℂ) :=
  ∑ v : Parameters n, twist (weights (phasesFromParameters v).val) P

theorem coeff_phaseSum (hc : n.Coprime 6) (P : MvPolynomial (Label (ZMod n)) ℂ) :
    coeff (squarefree (ZMod n)) (phaseSum P) =
      (n : ℂ)^3 * coeff (squarefree (ZMod n)) P := by
  have h (v : Parameters n) :
      coeff (squarefree (ZMod n)) (twist (weights (phasesFromParameters v).val) P) =
        coeff (squarefree (ZMod n)) P :=
    squarefree_twist (weights_compatible (phasesFromParameters v).property)
      ⟨_, double_board hc⟩ P
  rw [phaseSum, coeff_sum]
  simp only [h, sum_const, card_univ, Parameters, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul, Nat.cast_mul]
  ring

end ToroidalQueens
end

-- Reduction
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens

abbrev Poly (n : ℕ) := MvPolynomial (Label (ZMod n)) ℂ

variable {n : ℕ} [NeZero n]

/-- The all-constant product in the four blocks. -/
def flat (n : ℕ) [NeZero n] : Poly n :=
  C (((n : ℂ) ^ 2)⁻¹) * ∏ d : Fin 4, ∑ x : ZMod n, X (d,x)

/-- The truncated expansion about the flat point. The intended m is ⌊δ n⌋. -/
def localPolynomial (n : ℕ) [NeZero n] (m : ℕ) : Poly n :=
  ∑ j ∈ range (m + 1), C (↑(n.choose j) : ℂ) * flat n ^ (n-j) *
    (boardPolynomial ℂ (ZMod n) - flat n) ^ j

def functional (P : Poly n) : ℂ :=
  coeff (squarefree (ZMod n)) P / (n : ℂ)^(2*n)

def residual (P : Poly n) : Poly n :=
  boardPolynomial ℂ (ZMod n) ^ n - phaseSum P

def localScale (n : ℕ) : ℝ := Real.exp (-(3 : ℝ) / 2) * density n ^ 4

theorem functional_board :
    functional (boardPolynomial ℂ (ZMod n) ^ n) = (normalizedCoefficient n : ℂ) := by
  simp only [functional, normalizedCoefficient, squarefree_coefficient, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast]

/-- The residual and a single phase give an exact finite identity. -/
theorem split_coefficient (hc : n.Coprime 6) (P : Poly n) :
    ((normalizedCoefficient n / coefficientScale n : ℝ) : ℂ) =
      functional (residual P) / (coefficientScale n : ℂ) +
      functional P / (localScale n : ℂ) := by
  have hr : functional (residual P) =
      (normalizedCoefficient n : ℂ) - (n : ℂ)^3 * functional P := by
    rw [← functional_board]
    unfold functional residual
    have hs (V W : Poly n) :
        coeff (squarefree (ZMod n)) (V - W) =
          coeff (squarefree (ZMod n)) V - coeff (squarefree (ZMod n)) W :=
      map_sub (coeffAddMonoidHom (squarefree (ZMod n))) V W
    rw [hs, coeff_phaseSum hc, sub_div, mul_div_assoc]
  have hs : (coefficientScale n : ℂ) = (n : ℂ)^3 * (localScale n : ℂ) := by
    unfold coefficientScale localScale
    push_cast
    ring
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [Complex.ofReal_div, hr, sub_div, hs, mul_div_mul_left _ _ (pow_ne_zero 3 hn),
    sub_add_cancel]

def localError (n : ℕ) [NeZero n] (m : ℕ) : ℂ :=
  functional (localPolynomial n m) / (localScale n : ℂ) -
    ((1 + 2 / (n : ℝ) : ℝ) : ℂ)

def residualError (n : ℕ) [NeZero n] (m : ℕ) : ℂ :=
  functional (residual (localPolynomial n m)) / (coefficientScale n : ℂ)

/-- Uniform, normalized error bound for a chosen cutoff function. -/
def ErrorBound (err : ∀ (n : ℕ) [NeZero n], ℕ → ℂ) (cut : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
    ‖err n (cut n)‖ ≤ C / (n : ℝ)^2

theorem coefficient_of_bounds {cut : ℕ → ℕ}
    (hr : ErrorBound residualError cut) (hl : ErrorBound localError cut) :
    CoefficientEstimate := by
  obtain ⟨R, hR, M, hM⟩ := hr
  obtain ⟨L, hL, N, hN⟩ := hl
  refine ⟨R + L, add_nonneg hR hL, max M N, ?_⟩
  intro n inst hn hc
  have he :
      ((normalizedCoefficient n / coefficientScale n - (1 + 2 / (n : ℝ)) : ℝ) : ℂ) =
        residualError n (cut n) + localError n (cut n) := by
    rw [Complex.ofReal_sub, split_coefficient hc (localPolynomial n (cut n)), add_sub_assoc]
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hM n (le_trans (le_max_left M N) hn) hc)
    (hN n (le_trans (le_max_right M N) hn) hc))

/-- Conditional endpoint of the formalization. Neither bound is postulated. -/
theorem relative_of_bounds {cut : ℕ → ℕ}
    (hr : ErrorBound residualError cut) (hl : ErrorBound localError cut) :
    RelativeAsymptotic :=
  relative_of_coefficient (coefficient_of_bounds hr hl)

end ToroidalQueens
end

-- HeatFlow
noncomputable section
open Finset MvPolynomial ComplexConjugate
namespace ToroidalQueens.Heat

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def flow (n : ℕ) (P : MvPolynomial I ℂ) : Family I :=
  fun t z w => (n:ℂ)^(2*n) * ∑ m ∈ P.support, coeff m P *
    ∏ i, factor n (m i) t (z i) (w i)

theorem flow_solves (D : Frame I A) (n : ℕ) [NeZero n] (P : MvPolynomial I ℂ)
    (t : ℝ) (z w : I → ℂ) : D.Solves univ n t z w (flow n P) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold flow
  apply Frame.Solves.scale
  apply Frame.Solves.sum
  intro m _
  exact (D.product univ (fun i => m i) hn).scale _

omit [DecidableEq I] in
theorem flow_initial (n : ℕ) (P : MvPolynomial I ℂ) (z w : I → ℂ) :
    flow n P 0 z w = (n:ℂ)^(2*n) * (eval z P * ∏ i, w i) := by
  have hv : eval z P = ∑ m ∈ P.support, coeff m P * ∏ i, z i ^ m i := by
    conv_lhs => rw [P.as_sum, map_sum]
    apply sum_congr rfl
    intro m _
    rw [eval_monomial, Finsupp.prod_fintype]
    intro i
    exact pow_zero _
  simp only [flow, factor, Complex.ofReal_zero, zero_div, zero_mul, add_zero,
    prod_mul_distrib, hv, sum_mul, mul_assoc]

abbrev Positions (n : ℕ) := Label (ZMod n)

theorem size (n : ℕ) [NeZero n] : Fintype.card (Positions n) = 4*n := by
  simp only [Positions, Label, Fintype.card_prod, Fintype.card_fin, ZMod.card]

theorem flow_initial_norm (n : ℕ) [NeZero n] (P : Poly n) (z w : Positions n → ℂ) :
    ‖flow n P 0 z (fun i => conj (w i))‖ =
      ‖eval z P‖ * ∏ i, Real.sqrt (n:ℝ) * ‖w i‖ := by
  have he : (Real.sqrt (n:ℝ))^(4*n) = (n:ℝ)^(2*n) := by
    rw [show 4*n = 2*(2*n) by omega, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [flow_initial, norm_mul, norm_pow, Complex.norm_natCast, norm_mul, norm_prod,
    prod_mul_distrib, prod_const, card_univ, size, he]
  simp only [Complex.norm_conj]
  ring

private theorem factor_vanish (n : ℕ) {m : ℕ} (hm : m ≠ 1) :
    factor n m 1 0 0 = 0 := by
  cases m with
  | zero => simp [factor]
  | succ k =>
    have h : k ≠ 0 := by omega
    simp [factor, zero_pow h]

theorem flow_final (n : ℕ) [NeZero n] (P : Poly n) :
    flow n P 1 0 0 = functional P := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let e := squarefree (ZMod n)
  unfold flow
  rw [sum_eq_single e]
  · have hev (i : Positions n) : e i = 1 := rfl
    have hdim : Fintype.card (Label (ZMod n)) = 4*n := size n
    simp only [Pi.zero_apply, hev, factor, pow_one, mul_zero, Complex.ofReal_one,
      Complex.ofReal_natCast, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, zero_add, prod_const, card_univ,
      hdim, functional]
    change _ = coeff e P / _
    rw [show 4*n = 2*n + 2*n by omega, pow_add, one_div, inv_pow]
    field_simp

  · intro m _ hne
    have he : ∃ i, m i ≠ 1 := by
      classical
      by_contra! hall
      apply hne
      ext i
      exact hall i
    obtain ⟨i,hi⟩ := he
    rw [prod_eq_zero (mem_univ i) (factor_vanish n hi), mul_zero]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

end ToroidalQueens.Heat
end

-- HeatGrowth
noncomputable section
open Finset Set ComplexConjugate
namespace ToroidalQueens.Heat

variable {I : Type} [Fintype I]

def energy (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem energy_nn (x : I → ℂ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem coord_sq (x : I → ℂ) (i : I) : ‖x i‖^2 ≤ energy x :=
  single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem sup_norm (x : I → ℂ) : ‖x‖ ≤ 1 + energy x := by
  apply (pi_norm_le_iff_of_nonneg (by linarith [energy_nn x])).2
  intro i
  nlinarith [coord_sq x i, sq_nonneg (‖x i‖ - 1)]

def radius (y r : I → ℂ) := 2 + energy y + energy r

theorem radius_one (y r : I → ℂ) : 1 ≤ radius y r := by
  unfold radius
  linarith [energy_nn y, energy_nn r]

/-- The second variable of the polynomial is treated as independent in
the heat equation. Only on the comparison domain is conjugacy imposed. -/
def arg (ε : ℝ) (y r : I → ℂ) (i : I) : ℂ := y i + (ε:ℂ) * r i

def argStar (ε : ℝ) (y r : I → ℂ) (i : I) : ℂ := conj (arg ε y r i)

def Grow (f : Family I) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (t : ℝ), t ∈ Icc (0:ℝ) 1 → ∀ y r : I → ℂ,
    ‖f t y r‖ ≤ C * (radius y r)^k

namespace Grow
variable {f g : Family I}

theorem const (c : ℂ) : Grow (I := I) (fun _ _ _ => c) :=
  ⟨‖c‖, norm_nonneg _, 0, fun _ _ _ _ => by simp⟩

theorem time : Grow (I := I) (fun t _ _ => t) := by
  refine ⟨1, zero_le_one, 0, fun t ht y r => ?_⟩
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2

theorem add (hf : Grow f) (hg : Grow g) : Grow (fun t y r => f t y r + g t y r) := by
  obtain ⟨C,hC,k,hk⟩ := hf
  obtain ⟨D,hD,l,hl⟩ := hg
  refine ⟨C+D, add_nonneg hC hD, max k l, fun t ht y r => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hk t ht y r).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radius_one y r) (le_max_left ..)) hC))
    ((hl t ht y r).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radius_one y r) (le_max_right ..)) hD)))

theorem mul (hf : Grow f) (hg : Grow g) : Grow (fun t y r => f t y r * g t y r) := by
  obtain ⟨C,hC,k,hk⟩ := hf
  obtain ⟨D,hD,l,hl⟩ := hg
  refine ⟨C*D, mul_nonneg hC hD, k+l, fun t ht y r => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hk t ht y r) (hl t ht y r) (norm_nonneg _) ((norm_nonneg _).trans (hk t ht y r))

theorem pow (k : ℕ) (hf : Grow f) : Grow (fun t y r => (f t y r)^k) := by
  induction k with
  | zero => simpa using const (I := I) 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {B : Type} (b : Finset B) {g : B → Family I}
    (h : ∀ i ∈ b, Grow (g i)) : Grow (fun t y r => ∑ i ∈ b, g i t y r) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa using const (I := I) 0
  | @insert i b hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {B : Type} (b : Finset B) {g : B → Family I}
    (h : ∀ i ∈ b, Grow (g i)) : Grow (fun t y r => ∏ i ∈ b, g i t y r) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa using const (I := I) 1
  | @insert i b hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem coord₁ (i : I) : Grow (fun _ y _ => y i) := by
  refine ⟨1,zero_le_one,1,fun t ht y r => ?_⟩
  rw [pow_one, one_mul]
  exact (norm_le_pi_norm y i).trans ((sup_norm y).trans (by unfold radius; linarith [energy_nn r]))

theorem coord₂ (i : I) : Grow (fun _ _ r => r i) := by
  refine ⟨1,zero_le_one,1,fun t ht y r => ?_⟩
  rw [pow_one, one_mul]
  exact (norm_le_pi_norm r i).trans ((sup_norm r).trans (by unfold radius; linarith [energy_nn y]))

theorem conj_of (hf : Grow f) : Grow (fun t y r => conj (f t y r)) := by
  simpa only [Grow, Complex.norm_conj] using hf

end Grow

theorem flow_grow [DecidableEq I] (n : ℕ) (P : MvPolynomial I ℂ) (ε : ℝ) :
    Grow (fun t y r => flow n P t (y+r) (argStar ε y r)) := by
  unfold flow
  apply Grow.mul (Grow.const _)
  apply Grow.sum
  intro m _
  apply Grow.mul (Grow.const _)
  apply Grow.prod
  intro i _
  have hu := (Grow.coord₁ i).add (Grow.coord₂ i)
  have hv := ((Grow.coord₁ i).add ((Grow.const (ε:ℂ)).mul (Grow.coord₂ i))).conj_of
  unfold factor
  simp only [div_eq_mul_inv]
  exact ((hu.pow _).mul hv).add
    (((Grow.time.mul (Grow.const _)).mul (Grow.const _)).mul (hu.pow _))

end ToroidalQueens.Heat
end

-- HeatProjection
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.Heat

variable {ι : Type} [Fintype ι]

def dot (x y : ι → ℂ) : ℂ := ∑ i, x i * conj (y i)

theorem cast_energy (x : ι → ℂ) :
    (energy x : ℂ) = ∑ i, x i * conj (x i) := by
  simp only [energy, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

theorem dot_self (x : ι → ℂ) : dot x x = (energy x : ℂ) := (cast_energy x).symm

theorem dot_sub (x y z : ι → ℂ) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem energy_zero_imp {v : ι → ℂ} (h : energy v = 0) (j : ι) : v j = 0 := by
  apply norm_eq_zero.mp
  nlinarith [coord_sq v j]

variable [DecidableEq ι]

def axis (j i : ι) : ℂ := if j = i then 1 else 0
def proj (v : ι → ℂ) (j i : ι) : ℂ := v i * conj (v j) / (energy v : ℂ)
def comp (v : ι → ℂ) (j : ι) : ι → ℂ := axis j - proj v j

theorem dot_axis (j : ι) (x : ι → ℂ) : dot (axis j) x = conj (x j) := by
  simp [dot, axis]

theorem dot_comp (v : ι → ℂ) (j : ι) : dot (comp v j) v = 0 := by
  rw [comp, dot_sub, dot_axis, sub_eq_zero]
  by_cases h : energy v = 0
  · simp [dot, energy_zero_imp h]
  have hv := Complex.ofReal_ne_zero.mpr h
  calc
    _ = conj (v j) / (energy v : ℂ) * (∑ i, v i * conj (v i)) := by
      rw [← cast_energy, div_mul_cancel₀ _ hv]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by unfold proj; ring

omit [DecidableEq ι] in
theorem proj_star (v : ι → ℂ) (j k : ι) : conj (proj v j k) = proj v k j := by
  simp [proj, mul_comm]

omit [DecidableEq ι] in
theorem proj_sq (v : ι → ℂ) (i k : ι) :
    ∑ j, proj v j i * conj (proj v j k) = proj v k i := by
  by_cases h : energy v = 0
  · simp [proj, h]
  have hv := Complex.ofReal_ne_zero.mpr h
  calc
    _ = proj v k i / (energy v : ℂ) * (∑ j, v j * conj (v j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [proj_star]
      unfold proj
      ring
    _ = _ := by rw [← cast_energy, div_mul_cancel₀ _ hv]

theorem covariance (v : ι → ℂ) (i k : ι) :
    (∑ j, proj v j i * conj (proj v j k)) +
    (∑ j, comp v j i * conj (comp v j k)) = if i = k then 1 else 0 := by
  simp only [comp, Pi.sub_apply, map_sub, sub_mul, mul_sub, sum_sub_distrib, proj_sq]
  simp [axis, proj_star, eq_comm (a:=k) (b:=i)]

omit [DecidableEq ι] in
theorem proj_trace (v : ι → ℂ) : ∑ j, energy (proj v j) ≤ 1 := by
  by_cases h : energy v = 0
  · simp [energy, proj, show (∑ i, ‖v i‖^2) = 0 from h]
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [cast_energy (proj v _)]
  rw [sum_comm]
  simp_rw [proj_sq]
  unfold proj
  rw [← sum_div, ← cast_energy, div_self (Complex.ofReal_ne_zero.mpr h)]

theorem trace_sum (v : ι → ℂ) :
    (∑ j, energy (proj v j)) + (∑ j, energy (comp v j)) = Fintype.card ι := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [cast_energy]
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun j i => comp v j i * conj (comp v j i)), ← sum_add_distrib]
  simp [covariance]

theorem comp_trace (v : ι → ℂ) :
    ∑ j, energy (comp v j) ≤ Fintype.card ι := by
  rw [← trace_sum v]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => energy_nn _)

omit [DecidableEq ι] in
private theorem dot_expand (P : ι → ι → ℂ) (x : ι → ℂ) :
    ((∑ j, ‖dot (P j) x‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ k, (∑ j, P j i * conj (P j k)) * (conj (x i) * x k) := by
  change (energy (fun j => dot (P j) x) : ℂ) = _
  rw [cast_energy]
  simp only [dot, map_sum, map_mul, starRingEnd_self_apply, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem projection_bound (v x : ι → ℂ) :
    (∑ j, ‖dot (proj v j) x‖^2) + (∑ j, ‖dot (comp v j) x‖^2) = energy x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, dot_expand, dot_expand, ← sum_add_distrib, cast_energy]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  simp only [← add_mul, covariance]
  simp [ite_mul, mul_comm]

theorem proj_bound (v x : ι → ℂ) : ∑ j, ‖dot (proj v j) x‖^2 ≤ energy x :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (projection_bound v x)

theorem comp_bound (v x : ι → ℂ) : ∑ j, ‖dot (comp v j) x‖^2 ≤ energy x :=
  (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (projection_bound v x)

end ToroidalQueens.Heat
end

-- HeatDirections
noncomputable section
open Finset ComplexConjugate
namespace ToroidalQueens.Heat

variable {ι : Type}

abbrev Pair (ι : Type) := ι ⊕ ι
abbrev Idx (ι : Type) := Pair ι ⊕ Pair ι

def rot (x : ι → ℂ) (i : ι) : ℂ := Complex.I * x i

def pairs (P : ι → ι → ℂ) : Pair ι → ι → ℂ := Sum.elim P (fun j => rot (P j))

def mass (ε : ℝ) : Idx ι → ℝ := Sum.elim (fun _ => 1) (fun _ => ε⁻¹)

variable [Fintype ι] [DecidableEq ι]

def mainDir (v : ι → ℂ) : Idx ι → ι → ℂ :=
  Sum.elim (pairs (proj v)) (fun _ => 0)

def restDir (v : ι → ℂ) : Idx ι → ι → ℂ :=
  Sum.elim (fun _ => 0) (pairs (comp v))

def xDir (v : ι → ℂ) (a : Idx ι) := mainDir v a + restDir v a
def wDir (v : ι → ℂ) (ε : ℝ) (a : Idx ι) := argStar ε (mainDir v a) (restDir v a)

private theorem cancel (x y : ℂ) : x*y + Complex.I*x*(Complex.I*y) = 0 := by
  calc
    _ = (1 + Complex.I^2) * x*y := by ring
    _ = 0 := by simp

private theorem contract (x y : ℂ) :
    x*conj y + Complex.I*x*conj (Complex.I*y) = 2 * (x*conj y) := by
  simp only [map_mul, Complex.conj_I]
  linear_combination -x * conj y * Complex.I_sq

theorem xx_sum (v : ι → ℂ) (ε : ℝ) (i k : ι) :
    ∑ j, (mass ε j : ℂ) * xDir v j i * xDir v j k = 0 := by
  simp only [Fintype.sum_sum_type, mass, xDir, mainDir, restDir, pairs, rot, Sum.elim_inl,
    Sum.elim_inr, add_zero, zero_add, Complex.ofReal_one, one_mul, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  rw [cancel, zero_add, mul_assoc, mul_assoc, ← mul_add, cancel, mul_zero]

theorem ww_sum (v : ι → ℂ) (ε : ℝ) (i k : ι) :
    ∑ j, (mass ε j : ℂ) * wDir v ε j i * wDir v ε j k = 0 := by
  simp only [Fintype.sum_sum_type, mass, wDir, mainDir, restDir, pairs, rot, Sum.elim_inl,
    Sum.elim_inr, argStar, arg, Pi.zero_apply, mul_zero, add_zero, zero_add,
    Complex.ofReal_one, one_mul, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  have h (x y : ℂ) :
      conj x * conj y + conj (Complex.I * x) * conj (Complex.I * y) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, cancel, map_zero]
  rw [h, zero_add, mul_assoc, mul_assoc, ← mul_add]
  rw [mul_left_comm (ε:ℂ) Complex.I, mul_left_comm (ε:ℂ) Complex.I, h, mul_zero]

theorem xw_sum (v : ι → ℂ) (ε : ℝ) (hε : 0 < ε) (i k : ι) :
    ∑ j, (mass ε j : ℂ) * xDir v j i * wDir v ε j k = if i=k then 2 else 0 := by
  simp only [Fintype.sum_sum_type, mass, wDir, xDir, mainDir, restDir, pairs, rot,
    Sum.elim_inl, Sum.elim_inr, add_zero, zero_add, argStar, arg, Pi.zero_apply, mul_zero,
    Complex.ofReal_one, one_mul, ← sum_add_distrib]
  have hc := Complex.ofReal_ne_zero.mpr hε.ne'
  have h (x y : ℂ) : ((ε⁻¹ : ℝ):ℂ) * x * conj ((ε:ℂ)*y) = x * conj y := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv]
    field_simp

  simp_rw [h, contract, ← mul_add, ← mul_sum, sum_add_distrib, covariance]
  split <;> norm_num

def tangent (v : ι → ℂ) (ε : ℝ) (hε : 0 < ε) : Frame ι (Idx ι) where
  μ := mass ε
  nonneg := by rintro (a|a) <;> simp [mass, hε.le]
  x := xDir v
  w := wDir v ε
  xx := xx_sum v ε
  ww := ww_sum v ε
  xw := xw_sum v ε hε

omit [Fintype ι] [DecidableEq ι] in
theorem line_add (y r Y R : ι → ℂ) (t : ℝ) :
    line y Y t + line r R t = line (y+r) (Y+R) t := by
  funext i
  simp only [line, Pi.add_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem line_arg (ε : ℝ) (y r Y R : ι → ℂ) (t : ℝ) :
    argStar ε (line y Y t) (line r R t) = line (argStar ε y r) (argStar ε Y R) t := by
  funext i
  simp only [line, argStar, arg, map_add, map_mul, Complex.conj_ofReal]
  ring

end ToroidalQueens.Heat
end

-- HeatEnergy
noncomputable section
open Finset ComplexConjugate
namespace ToroidalQueens.Heat
variable {ι : Type} [Fintype ι]

def innerR (x y : ι → ℂ) : ℝ := (dot x y).re

theorem dot_line (x d y : ι → ℂ) (h : ℝ) :
    dot (line x d h) y = dot x y + (h:ℂ) * dot d y := by
  simp only [dot, line, add_mul, sum_add_distrib, mul_assoc, mul_sum]

theorem innerR_line (x d y : ι → ℂ) (h : ℝ) :
    innerR (line x d h) y = innerR x y + h * innerR d y := by
  simp [innerR, dot_line, Complex.mul_re]

theorem dot_rot (x y : ι → ℂ) : dot (rot x) y = Complex.I * dot x y := by
  simp only [rot, dot, mul_assoc, mul_sum]

@[simp] theorem dot_zero (y : ι → ℂ) : dot 0 y = 0 := by simp [dot]
@[simp] theorem innerR_zero (y : ι → ℂ) : innerR 0 y = 0 := by simp [innerR]
@[simp] theorem energy_zero : energy (0 : ι → ℂ) = 0 := by simp [energy]
@[simp] theorem energy_rot (x : ι → ℂ) : energy (rot x) = energy x := by
  simp [energy, rot]

theorem innerR_pair (x y : ι → ℂ) :
    innerR x y ^ 2 + innerR (rot x) y ^ 2 = ‖dot x y‖^2 := by
  rw [innerR, innerR, dot_rot, Complex.I_mul_re, neg_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq]

theorem J.conj_of {f : ℝ → ℂ} {u v : ℂ} (h : J f u v) :
    J (fun t => conj (f t)) (conj u) (conj v) := by
  obtain ⟨F,hF,rfl,hd⟩ := h
  exact ⟨fun t => conj (F t), fun t => (hF t).star, rfl, hd.star⟩

theorem J.inner (x d y : ι → ℂ) :
    J (fun h => innerR (line x d h) y) (innerR d y) 0 := by
  simp only [innerR, dot_line]
  exact (J.affine _ _).re

private theorem J.square (x d : ℂ) :
    J (fun h : ℝ => ‖x+(h:ℂ)*d‖^2) (2*(d*conj x).re) (2*‖d‖^2) := by
  have H := ((J.affine x d).mul (J.affine x d).conj_of).re
  have h (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [h, Complex.ofReal_zero, zero_mul, add_zero, mul_assoc,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] at H
  apply H.congr
  · simp [Complex.mul_re]; ring
  · simp [Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]

theorem J.energy_line (x d : ι → ℂ) :
    J (fun h => energy (line x d h)) (2 * innerR d x) (2 * energy d) := by
  simp only [energy, innerR, dot, Complex.re_sum, mul_sum]
  apply J.sum
  exact fun i _ => J.square (x i) (d i)

theorem sum_pair_energy (P : ι → ι → ℂ) :
    ∑ j, energy (pairs P j) = 2 * ∑ j, energy (P j) := by
  simp [Fintype.sum_sum_type, pairs, two_mul]

theorem sum_pair_inner (P : ι → ι → ℂ) (x : ι → ℂ) :
    ∑ j, innerR (pairs P j) x ^ 2 = ∑ j, ‖dot (P j) x‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, pairs, Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib,
    innerR_pair]

variable [DecidableEq ι]

theorem comp_orthogonal (v : ι → ℂ) (j : Pair ι) : innerR (pairs (comp v) j) v = 0 := by
  rcases j with j|j <;> simp [innerR, pairs, dot_rot, dot_comp]

end ToroidalQueens.Heat
end

-- HeatPartition
noncomputable section
open Finset ComplexConjugate
namespace ToroidalQueens.Heat

variable {ι : Type} [Fintype ι]

def weight (L : ℝ) (r s : ι → ℂ) : ℝ := Real.exp (L * innerR r s)

def partition (S : Finset (ι → ℂ)) (L : ℝ) (r : ι → ℂ) := ∑ s ∈ S, weight L r s

def avg (S : Finset (ι → ℂ)) (L : ℝ) (r s : ι → ℂ) : ℝ :=
  weight L r s / partition S L r

def grad (S : Finset (ι → ℂ)) (b A L : ℝ) (r : ι → ℂ) (i : ι) : ℂ :=
  ((2*b:ℝ):ℂ) * r i + ((A*L:ℝ):ℂ) * ∑ s ∈ S, (avg S L r s : ℂ) * s i

def moment (S : Finset (ι → ℂ)) (L : ℝ) (r d : ι → ℂ) :=
  ∑ s ∈ S, avg S L r s * innerR d s

def spread (S : Finset (ι → ℂ)) (L : ℝ) (r d : ι → ℂ) :=
  ∑ s ∈ S, avg S L r s * (innerR d s)^2

variable {S : Finset (ι → ℂ)} {L : ℝ}

theorem partition_pos (hs : S.Nonempty) (L : ℝ) (r : ι → ℂ) : 0 < partition S L r :=
  sum_pos (fun _ _ => Real.exp_pos _) hs

theorem avg_nn (hs : S.Nonempty) (L : ℝ) (r s : ι → ℂ) : 0 ≤ avg S L r s :=
  div_nonneg (Real.exp_pos _).le (partition_pos hs L r).le

theorem avg_sum (hs : S.Nonempty) (L : ℝ) (r : ι → ℂ) : ∑ s ∈ S, avg S L r s = 1 := by
  unfold avg
  rw [← sum_div]
  exact div_self (partition_pos hs L r).ne'

theorem partition_zero (S : Finset (ι → ℂ)) (L : ℝ) :
    partition S L 0 = (S.card:ℝ) := by
  simp [partition, weight]

theorem log_lower {s : ι → ℂ} (hs : s ∈ S) (L : ℝ) (r : ι → ℂ) :
    L * innerR r s ≤ Real.log (partition S L r) := by
  rw [← Real.exp_le_exp, Real.exp_log (partition_pos ⟨s,hs⟩ _ r)]
  exact single_le_sum (f := weight L r) (fun _ _ => (Real.exp_pos _).le) hs

theorem log_nn (hs : 0 ∈ S) (L : ℝ) (r : ι → ℂ) : 0 ≤ Real.log (partition S L r) := by
  simpa [innerR, dot] using log_lower hs L r

theorem grad_inner (S : Finset (ι → ℂ)) (b A L : ℝ) (r d : ι → ℂ) :
    innerR d (grad S b A L r) =
      2*b * innerR d r + A*L * moment S L r d := by
  have h : dot d (grad S b A L r) =
      ((2*b:ℝ):ℂ) * dot d r + ((A*L:ℝ):ℂ) *
        ∑ s ∈ S, (avg S L r s : ℂ) * dot d s := by
    simp only [grad, dot, map_add, map_mul, map_sum, Complex.conj_ofReal, mul_add,
      sum_add_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold innerR moment
  rw [h]
  simp [innerR, Complex.re_sum, Complex.mul_re]

theorem J.weight_line (L : ℝ) (r d s : ι → ℂ) :
    J (fun h => weight L (line r d h) s)
      (weight L r s * (L * innerR d s))
      (weight L r s * (L * innerR d s)^2) := by
  apply ((J.inner r d s).scale L).exp.congr <;> simp [weight]

theorem J.partition_log (hs : S.Nonempty) (L : ℝ) (r d : ι → ℂ) :
    J (fun h => Real.log (partition S L (line r d h)))
      (L * moment S L r d)
      (L^2 * spread S L r d - (L * moment S L r d)^2) := by
  have hj := J.sum (F := fun s h => weight L (line r d h) s)
    (U := fun s => weight L r s * (L * innerR d s))
    (V := fun s => weight L r s * (L * innerR d s)^2)
    S (fun s _ => J.weight_line L r d s)
  have h1 : (∑ s ∈ S, weight L r s * (L * innerR d s)) / partition S L r =
      L * moment S L r d := by
    unfold moment avg
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h2 : (∑ s ∈ S, weight L r s * (L * innerR d s)^2) / partition S L r =
      L^2 * spread S L r d := by
    unfold spread avg
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  apply (hj.log (fun h => (partition_pos hs L (line r d h)).ne')).congr
  · simp only [line_zero]; exact h1
  · simp only [line_zero]
    exact congrArg₂ (· - ·) h2 (congrArg (· ^ 2) h1)

@[simp] theorem spread_zero (S : Finset (ι → ℂ)) (L : ℝ) (r : ι → ℂ) :
    spread S L r 0 = 0 := by simp [spread]

theorem spread_sum [DecidableEq ι] (hs : S.Nonempty) (hu : ∀ s ∈ S, energy s ≤ 1)
    (L : ℝ) (r v : ι → ℂ) : ∑ j, spread S L r (pairs (comp v) j) ≤ 1 := by
  unfold spread
  rw [sum_comm]
  apply le_trans _ (avg_sum hs L r).le
  refine sum_le_sum fun s h => ?_
  rw [← mul_sum, sum_pair_inner]
  exact mul_le_of_le_one_right (avg_nn hs L r s) ((comp_bound v s).trans (hu s h))

end ToroidalQueens.Heat
end

-- HeatMax
noncomputable section
open Set Filter Topology

namespace ToroidalQueens.Heat

theorem second_nonpos {f : ℝ → ℝ} {u v : ℝ} (h : J f u v)
    (hm : ∀ t, f t ≤ f 0) : v ≤ 0 := by
  obtain ⟨g, hg, _, hd⟩ := h
  have hmax : IsLocalMax f 0 := Filter.Eventually.of_forall hm
  have hz := hmax.hasDerivAt_eq_zero (hg 0)
  by_contra! hv
  have he := hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hv)
  obtain ⟨d, hd', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨x, hx, hgx⟩ := exists_hasDerivAt_eq_slope f g hd'
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have hp : 0 < x⁻¹ • (g (0+x) - g 0) := hsub hx
  rw [zero_add, hz, sub_zero, smul_eq_mul, hgx] at hp
  exact not_le_of_gt hp (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm d)) (sub_nonneg.mpr hd'.le)))

theorem time_nonneg {f : ℝ → ℝ} {u t : ℝ} (ht : 0 < t)
    (h : HasDerivAt f u t) (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ u := by
  apply ge_of_tendsto h.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (neg_neg_of_pos ht))] with r hr hrt
  change r < 0 at hr
  change -t < r at hrt
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hr.le)
    (sub_nonpos.mpr (hm _ ⟨by linarith, by linarith⟩))

end ToroidalQueens.Heat
end

-- HeatCompact
noncomputable section
open Filter Set Topology
namespace ToroidalQueens.Heat

theorem polynomial_tail (k : ℕ) (a b C u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ x → C * x^k * Real.exp (b-a*x) ≤ u := by
  have ht : Tendsto (fun x : ℝ => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul
    (C * Real.exp b / a^k)
  rw [mul_zero] at h
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.eventually (Iio_mem_nhds hu))
  refine ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx => ?_⟩
  have hu' : C * Real.exp b / a^k * ((a*x)^k * Real.exp (-(a*x))) < u :=
    hR x ((le_max_right ..).trans hx)
  rw [sub_eq_add_neg, Real.exp_add]
  apply le_trans _ hu'.le
  apply le_of_eq
  rw [mul_pow]
  field_simp

variable {I : Type} [Fintype I]

abbrev Barrier (I : Type) := ℝ → (I → ℂ) → (I → ℂ) → ℝ
abbrev Space (I : Type) := ℝ × (I → ℂ) × (I → ℂ)
def slab (I : Type) : Set (Space I) := {p | p.1 ∈ Icc 0 1}

def score (f : Family I) (B : Barrier I) (p : Space I) : ℝ :=
  ‖f p.1 p.2.1 p.2.2‖ * Real.exp (- B p.1 p.2.1 p.2.2)

def Coercive (B : Barrier I) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ y r,
    a * radius y r - b ≤ B t y r

theorem max_score {f : Family I} {B : Barrier I} (hf : Grow f) (hb : Coercive B)
    (hc : ContinuousOn (score f B) (slab I)) (hpos : 0 < score f B (1,0,0)) :
    ∃ p ∈ slab I, IsMaxOn (score f B) (slab I) p := by
  obtain ⟨a,ha,b,hb⟩ := hb
  obtain ⟨C,hC,k,hk⟩ := hf
  obtain ⟨R,hR,hbig⟩ := polynomial_tail k a b C _ ha hpos
  let D := Metric.closedBall (0 : I → ℂ) R
  let S := (Icc 0 1 : Set ℝ) ×ˢ D ×ˢ D
  have hD : IsCompact D := isCompact_closedBall _ _
  have hS : IsCompact S := isCompact_Icc.prod (hD.prod hD)
  have h0 : (1,0,0) ∈ S := by simp [S, D, hR.le]
  have hsub : S ⊆ slab I := fun p hp => hp.1
  obtain ⟨p,hp,hm⟩ := hS.exists_isMaxOn ⟨_,h0⟩ (hc.mono hsub)
  refine ⟨p,hsub hp,?_⟩
  rintro ⟨t,y,r⟩ (ht : t ∈ Icc (0:ℝ) 1)
  by_cases h : R ≤ radius y r
  · change score f B (t,y,r) ≤ score f B p
    have hm0 : score f B (1,0,0) ≤ score f B p := hm h0
    apply le_trans _ (le_trans (hbig _ h) hm0)
    change ‖f t y r‖ * Real.exp (-B t y r) ≤ _
    exact mul_le_mul (hk t ht y r) (Real.exp_le_exp.mpr (by linarith [hb t ht y r]))
      (Real.exp_pos _).le ((norm_nonneg _).trans (hk t ht y r))
  · apply hm

    refine ⟨ht, ?_, ?_⟩ <;> simp only [D, Metric.mem_closedBall, dist_zero_right]
    · unfold radius at h
      linarith [sup_norm y, energy_nn r]
    · unfold radius at h
      linarith [sup_norm r, energy_nn y]

end ToroidalQueens.Heat
end

-- HeatPrinciple
noncomputable section
open Finset Set ComplexConjugate
namespace ToroidalQueens.Heat

variable {I A : Type} [Fintype A]

def Step (A : Type) [Fintype A] (f : Family I) (B : Barrier I)
    (t : ℝ) (y r : I → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ μ : A → ℝ, (∀ j, 0 ≤ μ j) ∧
  ∃ Y R : A → I → ℂ, ∃ u : ℂ, ∃ v : ℝ,
    HasDerivAt (fun s => f s y r) u t ∧
    HasDerivAt (fun s => Real.exp (B s y r)) v t ∧
    ∃ p q : A → ℂ, ∃ a b : A → ℝ,
    (∀ j, J (fun h => f t (line y (Y j) h) (line r (R j) h)) (p j) (q j)) ∧
    (∀ j, J (fun h => Real.exp (B t (line y (Y j) h) (line r (R j) h))) (a j) (b j)) ∧
    (∑ j, (μ j : ℂ) * q j) = (c:ℂ)*u ∧ (∑ j, μ j*b j) < c*v

private theorem trace_contradiction {c M : ℝ} {μ b : A → ℝ} {q : A → ℂ}
    {α u : ℂ} {v : ℝ} (hc : 0 < c) (hm : ∀ j, 0 ≤ μ j) (hM : 0 < M)
    (ht : 0 ≤ (α*u).re - M*v) (hs : ∀ j, (α*q j).re - M*b j ≤ 0)
    (he : (∑ j, (μ j : ℂ) * q j) = (c:ℂ)*u) (hi : (∑ j, μ j*b j) < c*v) :
    False := by
  have hf : (∑ j, μ j * (α*q j).re) = c * (α*u).re := by
    calc
      _ = (α * (∑ j, (μ j : ℂ) * q j)).re := by
        rw [mul_sum, Complex.re_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_left_comm]
        simp [Complex.mul_re]
      _ = _ := by rw [he, mul_left_comm]; simp [Complex.mul_re]
  have hle : (∑ j, μ j * (α*q j).re) ≤ M * (∑ j, μ j*b j) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left
      (sub_nonpos.mp (hs j)) (hm j)).trans_eq (mul_left_comm _ _ _)
  rw [hf] at hle
  exact not_le_of_gt (hle.trans_lt (mul_lt_mul_of_pos_left hi hM))
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) hc.le))

theorem no_max {f : Family I} {B : Barrier I} {t : ℝ} {y r : I → ℂ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hs : Step A f B t y r)
    (hpos : 0 < score f B (t,y,r)) (hmax : IsMaxOn (score f B) (slab I) (t,y,r)) :
    False := by
  obtain ⟨c,hc,μ,hμ,Y,R,u,v,hu,hv,p,q,a,b,hp,hb,he,hi⟩ := hs
  let α := conj (f t y r)
  let M := ‖α‖ * score f B (t,y,r)
  have hM : 0 < M := by
    have hα : 0 < ‖α‖ := by
      unfold α
      rw [Complex.norm_conj]
      exact pos_of_mul_pos_left hpos (Real.exp_pos _).le
    exact mul_pos hα hpos
  let H (s : ℝ) (x d : I → ℂ) := (α * f s x d).re - M * Real.exp (B s x d)
  have hz : H t y r = 0 := by
    unfold H
    rw [sub_eq_zero]
    dsimp only [M, score, α]
    rw [mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.norm_conj, Real.exp_neg, sq]
    field_simp
  have hle (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x d : I → ℂ) : H s x d ≤ H t y r := by
    rw [hz]
    apply sub_nonpos.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    have h := hmax (show (s,x,d) ∈ slab I from hs)
    change ‖f s x d‖ * Real.exp (- B s x d) ≤ score f B (t,y,r) at h
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mp h) (norm_nonneg α)).trans_eq
      (mul_assoc _ _ _).symm
  apply trace_contradiction (α := α) hc hμ hM _ _ he hi
  · exact time_nonneg ht.1 ((J.re_deriv (hu.const_mul α)).sub (hv.const_mul M))
      (fun s hs => hle s ⟨hs.1,hs.2.trans ht.2⟩ y r)
  · intro j
    apply second_nonpos (((hp j).scale α).re.sub ((hb j).scale M))
    intro h
    simp only [line_zero]
    exact hle t ⟨ht.1.le,ht.2⟩ _ _

theorem comparison [Fintype I] {f : Family I} {B : Barrier I}
    (hg : Grow f) (hB : Coercive B)
    (hcont : ContinuousOn (score f B) (slab I))
    (hs : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y r, Step A f B t y r)
    {m : ℝ} (hm : 0 ≤ m) (h0 : ∀ y r, score f B (0,y,r) ≤ m) :
    score f B (1,0,0) ≤ m := by
  by_contra! h
  obtain ⟨⟨t,y,r⟩,ht,hmax⟩ := max_score hg hB hcont (hm.trans_lt h)
  have hp := h.trans_le (hmax (show (1,0,0) ∈ slab I from ⟨zero_le_one, le_rfl⟩))
  change t ∈ Icc (0:ℝ) 1 at ht
  rcases ht.1.eq_or_lt with he | he
  · subst t
    exact not_le_of_gt hp (h0 _ _)
  · have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨he,ht.2⟩
    exact no_max ht' (hs _ ht' y r) (hm.trans_lt hp) hmax

end ToroidalQueens.Heat
end

-- HeatBarrier
noncomputable section
open Finset Set

namespace ToroidalQueens.Heat

structure Params where
  n : ℝ
  c : ℝ
  b : ℝ
  A : ℝ
  L : ℝ
  σ : ℝ
  ε : ℝ

namespace Params
variable (p : Params) {ι : Type} [Fintype ι]

def rate (t : ℝ) := p.n / (1 + p.σ - t)

def guard (S : Finset (ι → ℂ)) : Barrier ι :=
  fun t y r => p.c*t + p.rate t * energy y + p.b * energy r +
    p.A * Real.log (partition S p.L r)

structure Valid (d : ℕ) : Prop where
  hn : 0 < p.n
  hc : 0 ≤ p.c
  hb : 0 < p.b
  hA : 0 ≤ p.A
  hσ : 0 < p.σ
  hε : 0 < p.ε
  budget : 4 * (p.n / p.σ) + p.ε⁻¹ * (4*p.b*d + p.A*p.L^2) < 4*p.n*p.c

variable {p} {S : Finset (ι → ℂ)} {t : ℝ} {d : ℕ}

theorem Valid.denom (h : p.Valid d) (ht : t ≤ 1) : 0 < 1 + p.σ - t := by
  linarith [h.hσ]

theorem Valid.rate_pos (h : p.Valid d) (ht : t ≤ 1) : 0 < p.rate t :=
  div_pos h.hn (h.denom ht)

theorem Valid.rate_ub (h : p.Valid d) (ht : t ≤ 1) : p.rate t ≤ p.n / p.σ :=
  div_le_div_of_nonneg_left h.hn.le h.hσ (by linarith)

theorem Valid.rate_lb (h : p.Valid d) (ht : t ∈ Icc (0:ℝ) 1) :
    p.n / (1+p.σ) ≤ p.rate t :=
  div_le_div_of_nonneg_left h.hn.le (h.denom ht.2) (by linarith [ht.1])

theorem Valid.guard_coercive (h : p.Valid d) (hs : 0 ∈ S) : Coercive (p.guard S) := by
  let a := min (p.n / (1+p.σ)) p.b
  have ha : 0 < a := lt_min (div_pos h.hn (by linarith [h.hσ])) h.hb
  refine ⟨a,ha,2*a,fun t ht y r => ?_⟩
  have h1 : a ≤ p.rate t := (min_le_left ..).trans (h.rate_lb ht)
  have h2 : a ≤ p.b := min_le_right ..
  unfold radius guard
  linarith [mul_le_mul_of_nonneg_right h1 (energy_nn y),
    mul_le_mul_of_nonneg_right h2 (energy_nn r), mul_nonneg h.hc ht.1,
    mul_nonneg h.hA (log_nn hs p.L r)]

theorem Valid.time_deriv (h : p.Valid d) (ht : t ≤ 1) (S : Finset (ι → ℂ)) (y r : ι → ℂ) :
    HasDerivAt (fun s => p.guard S s y r) (p.c + p.rate t ^ 2 / p.n * energy y) t := by
  have hD := h.denom ht
  have hN := h.hn
  have hx : HasDerivAt p.rate (p.rate t ^ 2 / p.n) t := by
    refine ((hasDerivAt_const t p.n).div ((hasDerivAt_id' t).const_sub (1+p.σ))
      hD.ne').congr_deriv ?_
    unfold rate
    field_simp
    ring
  refine (((((hasDerivAt_id' t).const_mul p.c).add (hx.mul_const (energy y))).add_const
    (p.b * energy r)).add_const (p.A * Real.log (partition S p.L r))).congr_deriv ?_
  ring

def slope (p : Params) (S : Finset (ι → ℂ)) (t : ℝ) (y r Y R : ι → ℂ) :=
  2 * p.rate t * innerR Y y + innerR R (grad S p.b p.A p.L r)

def bend (p : Params) (S : Finset (ι → ℂ)) (t : ℝ) (r Y R : ι → ℂ) :=
  2 * p.rate t * energy Y + 2 * p.b * energy R +
    p.A * (p.L^2 * spread S p.L r R - (p.L * moment S p.L r R)^2)

theorem spatial (p : Params) (hs : S.Nonempty) (t : ℝ) (y r Y R : ι → ℂ) :
    J (fun h => p.guard S t (line y Y h) (line r R h))
      (p.slope S t y r Y R) (p.bend S t r Y R) := by
  apply ((((J.const (p.c*t)).add ((J.energy_line y Y).scale (p.rate t))).add
    ((J.energy_line r R).scale p.b)).add ((J.partition_log hs p.L r R).scale p.A)).congr
  · rw [slope, grad_inner]
    ring
  · unfold bend
    ring

def traceTerm (p : Params) (S : Finset (ι → ℂ)) (t : ℝ) (y r Y R : ι → ℂ) :=
  p.bend S t r Y R + (p.slope S t y r Y R)^2

theorem spatial_exp (p : Params) (hs : S.Nonempty) (t : ℝ) (y r Y R : ι → ℂ) :
    J (fun h => Real.exp (p.guard S t (line y Y h) (line r R h)))
      (Real.exp (p.guard S t y r) * p.slope S t y r Y R)
      (Real.exp (p.guard S t y r) * p.traceTerm S t y r Y R) := by
  simpa only [line_zero, traceTerm] using (p.spatial hs t y r Y R).exp

end Params
end ToroidalQueens.Heat
end

-- HeatTrace
noncomputable section
open Finset Set
namespace ToroidalQueens.Heat.Params

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Params} {S : Finset (ι → ℂ)} {t : ℝ}

theorem Valid.main_trace (hp : p.Valid (Fintype.card ι)) (ht : t ≤ 1)
    (S : Finset (ι → ℂ)) (y r v : ι → ℂ) :
    (∑ j, p.traceTerm S t y r (pairs (proj v) j) 0) ≤
      4 * (p.n / p.σ) + 4 * p.rate t ^ 2 * energy y := by
  have h := hp.rate_pos ht
  have he : ∑ j, energy (pairs (proj v) j) ≤ 2 := by
    rw [sum_pair_energy]
    linarith [proj_trace v]
  have hu : ∑ j, innerR (pairs (proj v) j) y ^ 2 ≤ energy y := by
    rw [sum_pair_inner]
    exact proj_bound _ _
  simp only [traceTerm, bend, slope, energy_zero, spread_zero, moment, innerR_zero,
    mul_zero, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, add_zero, mul_pow, sum_add_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left he h.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg (p.rate t)), hp.rate_ub ht]

theorem Valid.rest_trace (hp : p.Valid (Fintype.card ι)) (hs : S.Nonempty)
    (hu : ∀ s ∈ S, energy s ≤ 1) (t : ℝ) (y r : ι → ℂ) :
    (∑ j, p.traceTerm S t y r 0 (pairs (comp (grad S p.b p.A p.L r)) j)) ≤
      4*p.b*(Fintype.card ι) + p.A*p.L^2 := by
  let v := grad S p.b p.A p.L r
  let R := pairs (comp v)
  have h1 : ∑ j, energy (R j) ≤ 2 * (Fintype.card ι) := by
    unfold R
    rw [sum_pair_energy]
    exact mul_le_mul_of_nonneg_left (comp_trace v) (by norm_num)
  have h2 : ∑ j, spread S p.L r (R j) ≤ 1 := spread_sum hs hu p.L r v
  calc
    _ ≤ ∑ j, (2*p.b * energy (R j) + (p.A*p.L^2) * spread S p.L r (R j)) := by
      apply sum_le_sum
      intro j _
      have h0 : innerR (R j) v = 0 := comp_orthogonal v j
      change p.traceTerm S t y r 0 (R j) ≤ _
      rw [traceTerm, slope, innerR_zero, mul_zero, zero_add, h0, bend, energy_zero]
      linarith [mul_nonneg hp.hA (sq_nonneg (p.L * moment S p.L r (R j)))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [mul_le_mul_of_nonneg_left h1 hp.hb.le,
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hp.hA (sq_nonneg p.L))]

theorem Valid.trace (hp : p.Valid (Fintype.card ι)) (hs : S.Nonempty)
    (hu : ∀ s ∈ S, energy s ≤ 1) (ht : t ≤ 1) (y r : ι → ℂ) :
    let v := grad S p.b p.A p.L r
    (∑ j, mass p.ε j * p.traceTerm S t y r (mainDir v j) (restDir v j)) <
      4*p.n * (p.c + p.rate t ^ 2 / p.n * energy y) := by
  intro v
  rw [Fintype.sum_sum_type]
  simp only [mainDir, restDir, mass, Sum.elim_inl, Sum.elim_inr, one_mul, ← mul_sum]
  have h := add_le_add (hp.main_trace ht S y r v)
    (mul_le_mul_of_nonneg_left (hp.rest_trace hs hu t y r) (inv_nonneg.mpr hp.hε.le))
  have he : 4*p.n * (p.c + p.rate t ^ 2 / p.n * energy y) =
      4*p.n*p.c + 4*p.rate t ^ 2 * energy y := by
    have := hp.hn
    field_simp

  rw [he]
  apply h.trans_lt
  linarith [hp.budget]

theorem Valid.exp_trace (hp : p.Valid (Fintype.card ι)) (hs : S.Nonempty)
    (hu : ∀ s ∈ S, energy s ≤ 1) (ht : t ≤ 1) (y r : ι → ℂ) :
    let v := grad S p.b p.A p.L r
    (∑ j, mass p.ε j * (Real.exp (p.guard S t y r) *
      p.traceTerm S t y r (mainDir v j) (restDir v j))) <
      4*p.n * (Real.exp (p.guard S t y r) * (p.c + p.rate t ^ 2 / p.n * energy y)) := by
  intro v
  simp_rw [mul_left_comm _ (Real.exp _), ← mul_sum]
  exact mul_lt_mul_of_pos_left (hp.trace hs hu ht y r) (Real.exp_pos _)

end ToroidalQueens.Heat.Params
end

-- HeatCompare
noncomputable section
open Finset Set MvPolynomial
namespace ToroidalQueens.Heat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def evolution (n : ℕ) (P : MvPolynomial ι ℂ) (ε : ℝ) : Family ι :=
  fun t y r => flow n P t (y+r) (argStar ε y r)

variable {p : Params} {S : Finset (ι → ℂ)} {n : ℕ} [NeZero n]

theorem Params.Valid.step (hp : p.Valid (Fintype.card ι)) (hn : p.n = n)
    (hs : S.Nonempty) (hu : ∀ s ∈ S, energy s ≤ 1)
    (P : MvPolynomial ι ℂ) (t : ℝ) (ht : t ≤ 1) (y r : ι → ℂ) :
    Step (Idx ι) (evolution n P p.ε) (p.guard S) t y r := by
  let v := grad S p.b p.A p.L r
  let D := tangent v p.ε hp.hε
  obtain ⟨u,hu',q,w,hj,he,_⟩ := flow_solves D n P t (y+r) (argStar p.ε y r)
  refine ⟨4*p.n, mul_pos (by norm_num) hp.hn, D.μ, D.nonneg, mainDir v, restDir v,
    u, _, hu', (hp.time_deriv ht S y r).exp, q, w,
    fun j => Real.exp (p.guard S t y r) * p.slope S t y r (mainDir v j) (restDir v j),
    fun j => Real.exp (p.guard S t y r) * p.traceTerm S t y r (mainDir v j) (restDir v j),
    ?_, ?_, ?_, hp.exp_trace hs hu ht y r⟩
  · intro j
    simp only [evolution, line_add, line_arg]
    exact hj j
  · intro j
    exact p.spatial_exp hs t y r (mainDir v j) (restDir v j)
  · rw [he, hn, Complex.ofReal_mul, Complex.ofReal_ofNat]

omit [DecidableEq ι] in
theorem continuous_evolution (n : ℕ) (P : MvPolynomial ι ℂ) (ε : ℝ) :
    Continuous (fun x : Space ι => evolution n P ε x.1 x.2.1 x.2.2) := by
  unfold evolution flow
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  simp only [factor, Pi.add_apply, argStar, arg, div_eq_mul_inv]
  apply Continuous.add
  · apply Continuous.mul
    · fun_prop
    · exact Complex.continuous_conj.comp (show Continuous (fun x : Space ι =>
        x.2.1 i + (ε:ℂ) * x.2.2 i) from by fun_prop)
  · fun_prop

omit [DecidableEq ι] in
theorem continuous_partition (S : Finset (ι → ℂ)) (L : ℝ) :
    Continuous (partition S L) := by
  unfold partition
  apply continuous_finsetSum
  intro s _
  unfold weight innerR dot
  fun_prop

omit [DecidableEq ι] in
theorem Params.Valid.continuous_guard (hp : p.Valid (Fintype.card ι))
    (hs : S.Nonempty) : ContinuousOn (fun x : Space ι => p.guard S x.1 x.2.1 x.2.2) (slab ι) := by
  have hr : ContinuousOn (fun x : Space ι => p.rate x.1) (slab ι) :=
    continuousOn_const.div ((continuous_const.sub continuous_fst).continuousOn)
      (fun x hx => (hp.denom hx.2).ne')
  have he : Continuous (energy (I := ι)) := by unfold energy; fun_prop
  have hl : Continuous (fun x : Space ι => Real.log (partition S p.L x.2.2)) :=
    ((continuous_partition S p.L).comp continuous_snd.snd).log
      (fun x => (partition_pos hs _ _).ne')
  exact (((continuous_const.mul continuous_fst).continuousOn.add
    (hr.mul (he.comp continuous_snd.fst).continuousOn)).add
    (continuous_const.mul (he.comp continuous_snd.snd)).continuousOn).add
    (continuous_const.mul hl).continuousOn

theorem Params.Valid.compare (hp : p.Valid (Fintype.card ι)) (hn : p.n = n)
    (hs : 0 ∈ S) (hu : ∀ s ∈ S, energy s ≤ 1)
    (P : MvPolynomial ι ℂ) {m : ℝ} (hm : 0 ≤ m)
    (h0 : ∀ y r, ‖evolution n P p.ε 0 y r‖ * Real.exp (- p.guard S 0 y r) ≤ m) :
    ‖flow n P 1 0 0‖ ≤ m * Real.exp (p.c + p.A * Real.log S.card) := by
  have hc : ContinuousOn (score (evolution n P p.ε) (p.guard S)) (slab ι) :=
    (continuous_evolution n P p.ε).norm.continuousOn.mul
      ((hp.continuous_guard ⟨_,hs⟩).neg.rexp)
  have h := comparison (flow_grow n P p.ε) (hp.guard_coercive hs) hc
    (fun t ht y r => hp.step hn ⟨_,hs⟩ hu P t ht.2 y r) hm h0
  have ha : argStar p.ε (0 : ι → ℂ) 0 = 0 := by funext i; simp [argStar, arg]
  change ‖flow n P 1 (0+0) (argStar p.ε 0 0)‖ * Real.exp (-p.guard S 1 0 0) ≤ m at h
  rw [add_zero, ha, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  simpa only [guard, energy_zero, mul_one, mul_zero, add_zero, partition_zero] using h

end ToroidalQueens.Heat
end

-- HeatRadius
noncomputable section
namespace ToroidalQueens.Heat

theorem exp_power13 (x : ℝ) (hx : 0 ≤ x) : (x/13)^13 ≤ Real.exp x := by
  have h : x/13 ≤ Real.exp (x/13) := by linarith [Real.add_one_le_exp (x/13)]
  calc
    _ ≤ Real.exp (x/13)^13 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf

theorem exp_power_nat (x : ℝ) (n : ℕ) : (Real.exp x)^n = Real.exp (x*n) := by
  rw [← Real.exp_nat_mul, mul_comm]

/-- Choose the spatial radius after the desired savings C and accuracy γ
are fixed. The choice is independent of the order of the board. -/
structure Radius (C γ : ℝ) where
  R : ℝ
  ε : ℝ
  β : ℝ
  hR : 0 < R
  hε : 0 < ε
  hβ : 0 < β
  small : ε ≤ 1
  near : ε*R ≤ γ
  floor : β ≤ 1/2
  budget : 16*β = C*ε
  far : ∀ D : ℝ, R^2 ≤ D → 384 * D^4 * Real.exp (4+4*C) ≤ Real.exp (β*D)

theorem radius_exists {C γ : ℝ} (hC : 0 < C) (hC1 : C ≤ 1) (hγ : 0 < γ) :
    Nonempty (Radius C γ) := by
  let B := C/16
  have hb : 0 < B := by unfold B; positivity
  let V := 384 * Real.exp (4+4*C)
  obtain ⟨T,hT⟩ := exists_gt (max 1 (max (1/γ) (V / (B/13)^13)))
  have h1 : 1 < T := (le_max_left ..).trans_lt hT
  have h2 := (le_max_right ..).trans_lt hT
  have h3 := (le_max_left ..).trans_lt h2
  have h4 := (le_max_right ..).trans_lt h2
  have htp : 0 < T := zero_lt_one.trans h1
  have ht4 : 1 ≤ T^4 := one_le_pow₀ h1.le
  refine ⟨⟨T^3, 1/T^4, B/T^4, by positivity, by positivity, by positivity,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (div_le_one (by positivity : 0 < T^4)).mpr ht4
  · rw [show 1/T^4 * T^3 = 1/T by field_simp]
    rw [div_le_iff₀ htp, mul_comm]
    exact ((div_lt_iff₀ hγ).mp h3).le
  · rw [div_le_iff₀ (by positivity : 0 < T^4)]
    unfold B
    linarith
  · unfold B
    ring
  · intro D hD
    have hd : 0 ≤ D := (sq_nonneg _).trans hD
    have hv : V ≤ (B/13)^13 * T^2 := by
      have ha := (div_lt_iff₀ (by positivity : 0 < (B/13)^13)).mp h4
      calc
        _ ≤ T * (B/13)^13 := ha.le
        _ ≤ T^2 * (B/13)^13 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := mul_comm _ _
    have h9 := pow_le_pow_left₀ (sq_nonneg _) hD 9
    have h52 : T^2 ≤ D^9 / T^52 := by
      apply (le_div_iff₀ (by positivity : 0 < T^52)).mpr
      exact le_trans (le_of_eq (by ring)) h9
    calc
      _ = D^4 * V := by unfold V; ring
      _ ≤ D^4 * ((B/13)^13 * (D^9 / T^52)) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left h52 (by positivity)))
          (by positivity)
      _ = (B/T^4 * D/13)^13 := by ring
      _ ≤ Real.exp (B/T^4 * D) := exp_power13 _ (by positivity)

end ToroidalQueens.Heat
end

-- HeatUniform
noncomputable section
namespace ToroidalQueens.Heat

variable {C γ τ : ℝ}

structure Smooth (D : Radius C γ) (τ : ℝ) where
  σ : ℝ
  A : ℝ
  L : ℝ
  ν : ℝ
  hσ : 0 < σ
  hA : 0 < A
  hL : 0 < L
  hν : 0 < ν
  upper : σ ≤ 1
  accuracy : σ * D.R^2 ≤ C
  curvature : A * L^2 = D.ε * C
  entropy : A * ν = C
  penalty : 384 * (2 * D.R^2)^4 * Real.exp (4+4*C) ≤ Real.exp (A*L*τ)

theorem smooth_exists (hC : 0 < C) (D : Radius C γ) (ht : 0 < τ) :
    Nonempty (Smooth D τ) := by
  let V := 384 * (2*D.R^2)^4 * Real.exp (4+4*C)
  let K := V/τ
  let L := D.ε*C/K
  let A := K/L
  have hr := D.hR
  have he := D.hε
  have hk : 0 < K := by unfold K V; positivity
  have hl : 0 < L := by unfold L; positivity
  have ha : 0 < A := div_pos hk hl
  have hak : A * L = K := div_mul_cancel₀ _ hl.ne'
  refine ⟨⟨min 1 (C / D.R^2), A, L, C/A,
    lt_min zero_lt_one (by positivity), ha, hl, div_pos hC ha, min_le_left ..,
    ?_, ?_, ?_, ?_⟩⟩
  · exact (le_div_iff₀ (by positivity : 0 < D.R^2)).mp (min_le_right ..)
  · rw [sq, ← mul_assoc, hak, show L = D.ε*C/K from rfl, mul_div_cancel₀ _ hk.ne']
  · rw [mul_div_cancel₀ _ ha.ne']
  · rw [hak, show K = V/τ from rfl, div_mul_cancel₀ _ ht.ne']
    change V ≤ Real.exp V
    linarith [Real.add_one_le_exp V]

theorem Smooth.valid_budget {D : Radius C γ} (J : Smooth D τ)
    (hC : 0 < C) {n : ℕ} (hn : 4 / (J.σ*C) < n) :
    4 * ((n:ℝ) / J.σ) + D.ε⁻¹ * (4*(D.β*n)*(↑(4*n):ℝ) + J.A*(J.L*n)^2) <
      4*n*(C*(n:ℝ)) := by
  have he := D.hε
  have hs := J.hσ
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have h1 : 4 * ((n:ℝ)/J.σ) < C*n^2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < J.σ*C)).mp hn
    rw [← mul_div_assoc, div_lt_iff₀ hs]
    linarith [mul_lt_mul_of_pos_right h hn']
  have h2 : 4*(D.β*n)*(↑(4*n):ℝ) + J.A*(J.L*n)^2 = D.ε * (2*C*n^2) := by
    push_cast
    linear_combination (n:ℝ)^2 * D.budget + (n:ℝ)^2 * J.curvature
  rw [h2, inv_mul_cancel_left₀ he.ne']
  linarith [show 0 < C*(n:ℝ)^2 by positivity]

theorem count_power (n : ℕ) : 1 + (n:ℝ)^3 ≤ 8^n := by
  have h : (n:ℝ) + 1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ ((n:ℝ)+1)^3 := by nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
    _ ≤ ((2:ℝ)^n)^3 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num

end ToroidalQueens.Heat
end

-- Tensor
noncomputable section
open Function Finset MvPolynomial

namespace ToroidalQueens

variable {n : ℕ} [NeZero n]

def diagonals (p : ZMod n × ZMod n) := (p.1+p.2, p.1-p.2)

/-- The two diagonal labels determine the cell at every odd order. -/
theorem diagonals_bijective (hc : n.Coprime 2) : Bijective (diagonals (n := n)) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have h₁ : x+y = u+v := congrArg Prod.fst h
  have h₂ : x-y = u-v := congrArg Prod.snd h
  apply Prod.ext
  · change x = u
    apply (two_bijective hc).1
    linear_combination h₁ + h₂
  · change y = v
    apply (two_bijective hc).1
    linear_combination h₁ - h₂

/-- Counting measure, without division by the group order. -/
def energy (f : ZMod n → ℂ) : ℝ := ∑ x, ‖f x‖^2

private theorem product_energy (f g : ZMod n → ℂ) :
    (∑ p : ZMod n × ZMod n, ‖f p.1 * g p.2‖^2) = energy f * energy g := by
  rw [Fintype.sum_prod_type]
  simp only [norm_mul, mul_pow, ← mul_sum, ← sum_mul, energy]

/-- Squared Cauchy–Schwarz bound for the polynomial used in coefficient extraction. -/
theorem tensor_bound (hc : n.Coprime 2) (z : Label (ZMod n) → ℂ) :
    ‖MvPolynomial.eval z (boardPolynomial ℂ (ZMod n))‖^2 ≤
      (energy (fun x => z (0,x)) * energy (fun x => z (1,x))) *
      (energy (fun x => z (2,x)) * energy (fun x => z (3,x))) := by
  let u (p : ZMod n × ZMod n) := z (0,p.1) * z (1,p.2)
  let v (p : ZMod n × ZMod n) := z (2,p.1) * z (3,p.2)
  have hx : MvPolynomial.eval z (boardPolynomial ℂ (ZMod n)) =
      ∑ p, u p * v (diagonals p) := by
    rw [Fintype.sum_prod_type]
    simp only [boardPolynomial, cellMonomial, map_sum, map_mul, eval_X, u, v,
      diagonals, mul_assoc]
  rw [hx]
  calc
    _ ≤ (∑ p, ‖u p‖ * ‖v (diagonals p)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le univ (fun p => u p * v (diagonals p))
    _ ≤ (∑ p, ‖u p‖ ^ 2) * ∑ p, ‖v (diagonals p)‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq univ (fun p => ‖u p‖) (fun p => ‖v (diagonals p)‖)
    _ = _ := by
      rw [(diagonals_bijective hc).sum_comp (fun p => ‖v p‖ ^ 2)]
      exact congrArg₂ (· * ·) (product_energy (fun x => z (0,x)) (fun x => z (1,x)))
        (product_energy (fun x => z (2,x)) (fun x => z (3,x)))

end ToroidalQueens
end

-- PointwiseDefs
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens

/-- Exponential savings with a common cutoff for all points of the contour. -/
def PointwiseEstimate : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
    ∃ b : ℝ, 0 < b ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n],
      N ≤ n → n.Coprime 6 → ∀ z W y : Label (ZMod n) → ℂ,
      (∀ i, energy (fun x => W (i,x) - y (i,x)) ≤ γ^2) →
      ‖eval z (boardPolynomial ℂ (ZMod n)) - eval y (boardPolynomial ℂ (ZMod n))‖ ≤ γ^5 →
      (∀ v : Parameters n,
        ‖eval z (twist (weights (phasesFromParameters v).val) (flat n)) -
         eval y (twist (weights (phasesFromParameters v).val) (flat n))‖ ≤ γ^5) →
      ‖eval z (residual (localPolynomial n ⌊δ * (n:ℝ)⌋₊))‖ *
        (∏ i, Real.sqrt (n:ℝ) * ‖W i‖) * Real.exp (-(n:ℝ) * (∑ i, ‖y i‖^2)) ≤
        Real.exp (-(4+b) * (n:ℝ))

end ToroidalQueens
end

-- PointwiseBinomial
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens.Pointwise

def initial (n m : ℕ) : Finset ℕ := range (n+1) ∩ range (m+1)

def part (n : ℕ) (a x : ℂ) (s : Finset ℕ) : ℂ :=
  ∑ j ∈ s, (x-a)^j * a^(n-j) * (n.choose j : ℂ)

theorem part_compl (n m : ℕ) (a x : ℂ) :
    x^n - part n a x (initial n m) = part n a x (range (n+1) \ initial n m) := by
  have he : part n a x (range (n+1)) = x^n := by
    unfold part
    rw [← add_pow, sub_add_cancel]
  have hs : initial n m ⊆ range (n+1) := inter_subset_left
  rw [← he]
  exact (sum_sdiff_eq_sub hs).symm

theorem part_le {n : ℕ} (a x : ℂ) {s : Finset ℕ} (hs : s ⊆ range (n+1)) (q δ : ℝ)
    (hq : ∀ j ∈ s, 0 ≤ q * ((j:ℝ) - δ * n)) :
    ‖part n a x s‖ ≤ (Real.exp q * ‖x-a‖ + ‖a‖)^n * Real.exp (-q * δ * n) := by
  let g (j : ℕ) := (Real.exp q * ‖x-a‖)^j * ‖a‖^(n-j) * (n.choose j : ℝ)
  calc
    _ ≤ ∑ j ∈ s, ‖(x-a)^j * a^(n-j) * (n.choose j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, g j * Real.exp (-q * δ * n) := by
      refine sum_le_sum fun j hj => ?_
      simp only [g, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
      rw [← Real.exp_nat_mul]
      have h : 1 ≤ Real.exp ((j:ℝ) * q) * Real.exp (-q * δ * n) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith only [hq j hj]
      calc
        _ ≤ (‖x-a‖^j * ‖a‖^(n-j) * (n.choose j : ℝ)) *
            (Real.exp ((j:ℝ) * q) * Real.exp (-q * δ * n)) :=
          le_mul_of_one_le_right (by positivity) h
        _ = _ := by ring
    _ ≤ ∑ j ∈ range (n+1), g j * Real.exp (-q * δ * n) := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro j _ _
      unfold g
      positivity
    _ = _ := by rw [← sum_mul, add_pow]

variable {n : ℕ} [NeZero n]

def A (z : Label (ZMod n) → ℂ) (v : Parameters n) :=
  eval z (twist (weights (phasesFromParameters v).val) (flat n))

def B (z : Label (ZMod n) → ℂ) := eval z (boardPolynomial ℂ (ZMod n))

theorem eval_local (m : ℕ) (z : Label (ZMod n) → ℂ) (v : Parameters n) :
    eval z (twist (weights (phasesFromParameters v).val) (localPolynomial n m)) =
      part n (A z v) (B z) (initial n m) := by
  have ht : ∀ x : ℂ, twist (weights (phasesFromParameters v).val) (C x) = C x :=
    bind₁_C_right _
  simp only [localPolynomial, map_sum, map_mul, map_pow, map_sub, ht, eval_C,
    twist_boardPolynomial (weights_compatible (phasesFromParameters v).property)]
  let g (j : ℕ) := (B z-A z v)^j * A z v^(n-j) * (n.choose j : ℂ)
  calc
    _ = ∑ j ∈ range (m+1), g j := by
      refine sum_congr rfl fun j _ => ?_
      unfold g A B
      ring
    _ = _ := by
      symm
      apply sum_subset (show initial n m ⊆ range (m+1) from inter_subset_right)
      intro j hj h
      have hl : n < j := by
        simp only [initial, mem_inter, hj, and_true, mem_range, not_lt] at h
        omega
      simp only [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, mul_zero]

theorem eval_residual (m : ℕ) (z : Label (ZMod n) → ℂ) :
    eval z (residual (localPolynomial n m)) =
      B z ^ n - ∑ v : Parameters n, part n (A z v) (B z) (initial n m) := by
  simp only [residual, phaseSum, map_sub, map_pow, map_sum, eval_local, B]

end ToroidalQueens.Pointwise
end

-- StabilityDefs
noncomputable section

namespace ToroidalQueens

variable {n : ℕ} [NeZero n]

/-- Complex overlap with the conjugate of the normalised phase in block `d`. -/
def overlap (v : Parameters n) (z : Label (ZMod n) → ℂ) (d : Fin 4) : ℂ :=
  (∑ x, weights (phasesFromParameters v).val (d,x) * z (d,x)) / Real.sqrt (n : ℝ)

/-- All four input blocks have Euclidean norm one. -/
def UnitBlocks (z : Label (ZMod n) → ℂ) : Prop :=
  ∀ d, energy (fun x => z (d,x)) = 1

/-- Every block has modulus close to constant in Euclidean norm. -/
def IsFlat (κ : ℝ) (z : Label (ZMod n) → ℂ) : Prop :=
  ∀ d, (∑ x, (‖z (d,x)‖ - (Real.sqrt (n : ℝ))⁻¹)^2) < κ

/-- Each block has a small squared projection error. -/
def IsNear (η : ℝ) (v : Parameters n) (z : Label (ZMod n) → ℂ) : Prop :=
  ∀ d, 1 - η^2 < ‖overlap v z d‖^2

end ToroidalQueens
end

-- PointwiseOverlap
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n]

def block (z : Label (ZMod n) → ℂ) (v : Parameters n) (d : Fin 4) (x : ZMod n) :=
  weights (phasesFromParameters v).val (d,x) * z (d,x)

def avg (f : ZMod n → ℂ) : ℂ := (∑ x, f x) / (n : ℂ)

def constantPart (f : ZMod n → ℂ) (_ : ZMod n) := avg f

def centered (f : ZMod n → ℂ) (x : ZMod n) := f x - avg f

theorem centered_sum (f : ZMod n → ℂ) : ∑ x, centered f x = 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [centered, avg, sum_sub_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self]

theorem energy_nonneg (f : ZMod n → ℂ) : 0 ≤ energy f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_split (f : ZMod n → ℂ) :
    energy (centered f) + energy (constantPart f) = energy f := by
  have h (x : ZMod n) : ‖f x‖^2 = ‖centered f x‖^2 + ‖avg f‖^2 +
      2 * (centered f x * starRingEnd ℂ (avg f)).re := by
    have he : f x = centered f x + avg f := (sub_add_cancel _ _).symm
    simp only [Complex.sq_norm, ← Complex.normSq_add]
    exact congrArg Complex.normSq he
  unfold energy
  simp only [h, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← sum_mul,
    centered_sum, zero_mul, Complex.zero_re, mul_zero, add_zero, constantPart]

theorem block_energy (z : Label (ZMod n) → ℂ) (v : Parameters n) (d : Fin 4) :
    energy (block z v d) = energy (fun x => z (d,x)) := by
  simp only [energy, block, norm_mul, weights, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

theorem overlap_sq (z : Label (ZMod n) → ℂ) (v : Parameters n) (d : Fin 4) :
    ‖overlap v z d‖^2 = energy (constantPart (block z v d)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  change ‖(∑ x, block z v d x) / (Real.sqrt (n:ℝ) : ℂ)‖^2 = _
  simp only [energy, constantPart, avg, norm_div, div_pow, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

theorem overlap_le (z : Label (ZMod n) → ℂ) (v : Parameters n) (d : Fin 4) :
    ‖overlap v z d‖^2 ≤ energy (fun x => z (d,x)) := by
  rw [overlap_sq, ← block_energy z v d, ← energy_split (block z v d)]
  exact le_add_of_nonneg_left (energy_nonneg _)

theorem A_eq (z : Label (ZMod n) → ℂ) (v : Parameters n) :
    A z v = ∏ d, overlap v z d := by
  have hs : (Real.sqrt (n : ℝ) : ℂ)^2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  simp only [A, twist, flat, overlap, map_mul, map_prod, map_sum, bind₁_C_right,
    bind₁_X_right, eval_C, eval_X, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [show (Real.sqrt (n : ℝ) : ℂ)^4 = (n : ℂ)^2 by rw [← hs]; ring]
  ring

theorem B_sq_le (hc : n.Coprime 2) (z : Label (ZMod n) → ℂ) :
    ‖B z‖^2 ≤ ∏ d : Fin 4, energy (fun x => z (d,x)) := by
  rw [Fin.prod_univ_four]
  simpa only [mul_assoc] using! tensor_bound hc z

theorem A_sq_le (z : Label (ZMod n) → ℂ) (v : Parameters n) :
    ‖A z v‖^2 ≤ ∏ d : Fin 4, energy (fun x => z (d,x)) := by
  rw [A_eq, norm_prod, ← prod_pow]
  exact prod_le_prod (fun _ _ => sq_nonneg _) (fun d _ => overlap_le z v d)

end ToroidalQueens.Pointwise
end

-- PointwiseProduct
noncomputable section
open Finset

namespace ToroidalQueens

variable {n : ℕ} [NeZero n]

/-- A crude estimate in terms of the total squared norm on all four blocks. -/
theorem prod_sqrt_norm_le (z : Label (ZMod n) → ℂ) :
    (∏ i, Real.sqrt (n:ℝ) * ‖z i‖) ≤ (∑ i, ‖z i‖^2)^(2*n) := by
  let T := ∑ i, ‖z i‖^2
  have hT : 0 ≤ T := by unfold T; positivity
  by_cases hp : 0 < T
  · have hc : Fintype.card (Label (ZMod n)) = 4*n := by
      simp [Label, Fintype.card_prod, ZMod.card]
    let f (i : Label (ZMod n)) := (n:ℝ) * ‖z i‖^2 / T - 1
    have hf (i : Label (ZMod n)) :
        (Real.sqrt (n:ℝ) * ‖z i‖)^2 ≤ Real.exp (f i) * T := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← div_le_iff₀ hp]
      exact (sub_add_cancel ((n:ℝ) * ‖z i‖^2 / T) 1).symm.le.trans (Real.add_one_le_exp _)
    have he : Real.exp (∑ i, f i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      unfold f
      rw [sum_sub_distrib, ← sum_div, ← mul_sum, mul_div_cancel_right₀ _ hp.ne',
        sum_const, card_univ, hc, nsmul_eq_mul]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply (sq_le_sq₀ (a := ∏ i, Real.sqrt (n:ℝ) * ‖z i‖)
      (b := T^(2*n)) (by positivity) (by positivity)).mp
    rw [← prod_pow]
    calc
      _ ≤ ∏ i, (Real.exp (f i) * T) :=
        prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => hf i)
      _ = Real.exp (∑ i, f i) * T^(4*n) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, hc]
      _ ≤ T^(4*n) := mul_le_of_le_one_left (by positivity) he
      _ = (T^(2*n))^2 := by rw [← pow_mul]; ring_nf
  · have h : T = 0 := le_antisymm (le_of_not_gt hp) hT
    have hi : ‖z (0,0)‖^2 ≤ T :=
      single_le_sum (f := fun i => ‖z i‖^2) (fun i _ => sq_nonneg _) (mem_univ _)
    have hz : ‖z (0,0)‖ = 0 := by nlinarith
    rw [prod_eq_zero (f := fun i => Real.sqrt (n:ℝ) * ‖z i‖)
      (mem_univ (0,0)) (by simp only [hz, mul_zero])]
    positivity

end ToroidalQueens
end

-- PointwiseLarge
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens

variable {n : ℕ} [NeZero n]

namespace Pointwise

theorem phase_sub_le {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) {x : ℂ}
    (hx : ‖x‖ * K ≤ C) {s : Finset (Parameters n)} {f : Parameters n → ℂ}
    (hf : ∀ v ∈ s, ‖f v‖ * K ≤ C) :
    ‖x - ∑ v ∈ s, f v‖ * K ≤ (1 + (n:ℝ)^3) * C := by
  have hc : (s.card : ℝ) ≤ (n:ℝ)^3 := by
    have hn : Fintype.card (Parameters n) = n^3 := by
      simp only [Parameters, Fintype.card_prod, ZMod.card]
      ring
    exact_mod_cast s.card_le_univ.trans_eq hn
  calc
    _ ≤ (‖x‖ + ∑ v ∈ s, ‖f v‖) * K :=
      mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le s f))) hK
    _ = ‖x‖ * K + ∑ v ∈ s, ‖f v‖ * K := by rw [add_mul, sum_mul]
    _ ≤ C + ∑ _v ∈ s, C := add_le_add hx (sum_le_sum hf)
    _ = C + (s.card : ℝ) * C := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C + (n:ℝ)^3 * C := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hC)
    _ = _ := by ring

theorem energy_prod_le (z : Label (ZMod n) → ℂ) :
    (∏ d : Fin 4, energy (fun x => z (d,x))) ≤ (∑ i, ‖z i‖^2)^4 := by
  have h (d : Fin 4) : energy (fun x => z (d,x)) ≤ ∑ i, ‖z i‖^2 := by
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun j => ∑ x, ‖z (j,x)‖^2)
      (fun j _ => sum_nonneg fun x _ => sq_nonneg _) (mem_univ d)
  calc
    _ ≤ ∏ _ : Fin 4, (∑ i, ‖z i‖^2) :=
      prod_le_prod (fun _ _ => energy_nonneg _) (fun d _ => h d)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

end Pointwise

open ToroidalQueens.Pointwise

/-- This bound holds for every cutoff and every odd order. -/
theorem residual_le (hc : n.Coprime 2) (m : ℕ) (z : Label (ZMod n) → ℂ) :
    ‖eval z (residual (localPolynomial n m))‖ ≤
      (1 + (n:ℝ)^3) * (3 * (∑ i, ‖z i‖^2)^2)^n := by
  let T := (∑ i, ‖z i‖^2)^2
  have ht : 0 ≤ T := sq_nonneg _
  have aux (x : ℂ) (hx : ‖x‖^2 ≤ ∏ d : Fin 4, energy (fun t => z (d,t))) : ‖x‖ ≤ T := by
    apply (sq_le_sq₀ (norm_nonneg x) ht).mp
    exact (hx.trans (energy_prod_le z)).trans_eq (show _ = T^2 by unfold T; ring)
  have hb := aux _ (B_sq_le hc z)
  have ha (v) := aux _ (A_sq_le z v)
  rw [eval_residual, ← mul_one ‖_‖]
  refine phase_sub_le zero_le_one (by positivity) ?_ ?_
  · rw [mul_one, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖B z‖ ≤ 3*T by linarith) _
  · intro v _
    rw [mul_one]
    have h := part_le (A z v) (B z)
      (show initial n m ⊆ range (n+1) from inter_subset_left) 0 0
      (fun _ _ => by simp)
    simp only [Real.exp_zero, one_mul, neg_zero, zero_mul, mul_one] at h
    apply h.trans
    exact pow_le_pow_left₀ (by positivity)
      (show ‖B z-A z v‖ + ‖A z v‖ ≤ 3*T by linarith [norm_sub_le (B z) (A z v), ha v]) _

end ToroidalQueens
end

-- HeatInitial
noncomputable section
open Finset MvPolynomial
namespace ToroidalQueens.Heat

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

theorem energy_arg {ε : ℝ} (h : 0 ≤ ε) (h' : ε ≤ 1) (y r : ι → ℂ) :
    energy (arg ε y r) ≤ 2 * (energy y + energy r) := by
  simp only [energy, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : ‖(ε:ℂ)*r i‖ ≤ ‖r i‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
    exact mul_le_of_le_one_left (norm_nonneg _) h'
  unfold arg
  have hb := (norm_add_le (y i) _).trans (add_le_add le_rfl he)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by nlinarith [sq_nonneg (‖y i‖ - ‖r i‖)])

theorem energy_arg_diff (ε : ℝ) (y r : Positions n → ℂ) (d : Fin 4) :
    ToroidalQueens.energy (fun x => arg ε y r (d,x) - y (d,x)) ≤ ε^2 * energy r := by
  simp only [arg, add_sub_cancel_left, ToroidalQueens.energy, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← mul_sum]
  unfold energy
  rw [Fintype.sum_prod_type]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => ∑ x, ‖r (j,x)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ d)) (sq_nonneg _)

theorem coarse_bound (hc : n.Coprime 6) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (y r : Positions n → ℂ) :
    ‖evolution n (residual (localPolynomial n m)) ε 0 y r‖ ≤
      (384 * (energy y + energy r)^4)^n := by
  have hc2 : n.Coprime 2 := hc.of_dvd_right (by decide)
  let D := energy y + energy r
  have hz : energy (y+r) ≤ 2*D := by
    have h : arg 1 y r = y + r := by funext i; simp [arg]
    rw [← h]
    exact energy_arg zero_le_one le_rfl y r
  have hw : energy (arg ε y r) ≤ 2*D := energy_arg hε.le hε' y r
  have hD : 0 ≤ D := add_nonneg (energy_nn y) (energy_nn r)
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (energy_nn _) hz 2) (by norm_num : (0:ℝ) ≤ 3)
  have h1 := (residual_le hc2 m (y+r)).trans
    (mul_le_mul (count_power n) (pow_le_pow_left₀ (by positivity) ht n)
      (by positivity) (by positivity))
  have h2 := (prod_sqrt_norm_le (arg ε y r)).trans
    (pow_le_pow_left₀ (energy_nn _) hw (2*n))
  unfold evolution argStar
  rw [flow_initial_norm]
  refine (mul_le_mul h1 h2 (prod_nonneg fun _ _ => by positivity)
    ((norm_nonneg _).trans h1)).trans_eq ?_
  rw [← mul_pow, pow_mul, ← mul_pow]
  congr 1
  unfold D
  ring

variable {C γ τ : ℝ} {D : Radius C γ}

def Smooth.settings (J : Smooth D τ) (n : ℕ) : Params :=
  ⟨n,C*n,D.β*n,J.A,J.L*n,J.σ,D.ε⟩

theorem Smooth.valid (J : Smooth D τ) (hC : 0 < C) (hn : 4 / (J.σ*C) < n) :
    (J.settings n).Valid (Fintype.card (Positions n)) := by
  rw [size]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨hn', mul_nonneg hC.le hn'.le, mul_pos D.hβ hn', J.hA.le, J.hσ, D.hε,
    J.valid_budget hC hn⟩

theorem Smooth.spread_le (J : Smooth D τ) {y r : Positions n → ℂ}
    (hy : energy y ≤ D.R^2) (hr : energy r ≤ D.R^2) :
    384 * (energy y + energy r)^4 * Real.exp (4+4*C) ≤ Real.exp (J.A*J.L*τ) := by
  apply le_trans _ J.penalty
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (energy_nn _) (energy_nn _)) (by linarith) 4)
    (by norm_num)) (Real.exp_pos _).le

end ToroidalQueens.Heat
end

-- HeatGuard
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens.Heat

variable {C γ τ : ℝ} {D : Radius C γ}
variable {n : ℕ} [NeZero n] {S : Finset (Positions n → ℂ)}

theorem compare_power {F t B W x : ℝ} (n : ℕ) (hW : 0 ≤ W)
    (hx : x ≤ W^n) (h : W * Real.exp F ≤ Real.exp t) (hb : t*n ≤ B) :
    x * Real.exp (-B) ≤ Real.exp (-F*n) := by
  have hv : W ≤ Real.exp (t-F) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact h
  calc
    _ ≤ (Real.exp (t-F))^n * Real.exp (-B) :=
      mul_le_mul_of_nonneg_right (hx.trans (pow_le_pow_left₀ hW hv n)) (Real.exp_pos _).le
    _ ≤ _ := by rw [exp_power_nat, ← Real.exp_add, Real.exp_le_exp]; linarith

theorem compare_near {F t B x : ℝ} (n : ℕ)
    (h : x * Real.exp (-(n:ℝ)*t) ≤ Real.exp (-(F+C)*n))
    (hb : n*t - C*n ≤ B) : x * Real.exp (-B) ≤ Real.exp (-F*n) := by
  calc
    _ = x * Real.exp (-(n:ℝ)*t) * Real.exp (n*t-B) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(F+C)*n) * Real.exp (n*t-B) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

namespace Smooth
variable (J : Smooth D τ)

theorem guard_bound (hS : 0 ∈ S) (y r : Positions n → ℂ) :
    D.β * (energy y + energy r) * (n:ℝ) ≤ (J.settings n).guard S 0 y r := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hb : D.β * n ≤ (n:ℝ) / (1+J.σ) := by
    rw [le_div_iff₀ (by linarith [J.hσ] : 0 < 1+J.σ)]
    have h : D.β * (1+J.σ) ≤ 1 := by
      linarith [D.floor, mul_le_mul_of_nonneg_left J.upper D.hβ.le]
    linarith [mul_le_mul_of_nonneg_right h hn]
  simp only [Params.guard, settings, Params.rate, sub_zero, mul_zero, zero_add]
  linarith [mul_le_mul_of_nonneg_right hb (energy_nn y),
    mul_nonneg J.hA.le (log_nn hS (J.L*n) r)]

theorem guard_net {s : Positions n → ℂ} (hs : s ∈ S) (y r : Positions n → ℂ)
    (h : τ ≤ innerR r s) :
    J.A*J.L*τ*(n:ℝ) ≤ (J.settings n).guard S 0 y r := by
  have hl := log_lower hs (J.L*n) r
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg J.hL.le (Nat.cast_nonneg n))
  have hle := mul_le_mul_of_nonneg_left (hh.trans hl) J.hA.le
  have hr : 0 ≤ (n:ℝ)/(1+J.σ) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith [J.hσ])
  simp only [Params.guard, settings, Params.rate, sub_zero, mul_zero, zero_add]
  linarith [mul_nonneg hr (energy_nn y),
    mul_nonneg (mul_nonneg D.hβ.le (Nat.cast_nonneg n)) (energy_nn r)]

theorem guard_near (hS : 0 ∈ S) (y r : Positions n → ℂ) (hy : energy y ≤ D.R^2) :
    (n:ℝ)*energy y - C*n ≤ (J.settings n).guard S 0 y r := by
  have hl : J.σ * energy y ≤ C :=
    (mul_le_mul_of_nonneg_left hy J.hσ.le).trans J.accuracy
  have hs : 0 < 1+J.σ := by linarith [J.hσ]
  have hb : (n:ℝ)*(1-J.σ) ≤ (n:ℝ)/(1+J.σ) := by
    rw [le_div_iff₀ hs]
    linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg J.σ)]
  simp only [Params.guard, settings, Params.rate, sub_zero, mul_zero, zero_add]
  linarith [mul_nonneg J.hA.le (log_nn hS (J.L*n) r),
    mul_nonneg (mul_nonneg D.hβ.le (Nat.cast_nonneg n)) (energy_nn r),
    mul_le_mul_of_nonneg_right hb (energy_nn y),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Smooth
end ToroidalQueens.Heat
end

-- LocalDefs
noncomputable section

namespace ToroidalQueens

def LocalLimit : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
      ‖functional (localPolynomial n ⌊δ * (n : ℝ)⌋₊) / (localScale n : ℂ) - 1‖ < ε

end ToroidalQueens
end

-- SharpReduction
noncomputable section
namespace ToroidalQueens

def Localization : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
      ‖functional (residual (localPolynomial n ⌊δ*(n:ℝ)⌋₊))‖ ≤ Real.exp (-(4+c)*n)

theorem density_lower (n : ℕ) [NeZero n] : Real.exp (-(n:ℝ)) ≤ density n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (n:ℝ) hn.le n)
  rw [density, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul, mul_comm (n.factorial:ℝ)]
  exact h

theorem scale_lower (n : ℕ) [NeZero n] :
    Real.exp (-(3:ℝ)/2 - 4*n) ≤ coefficientScale n := by
  have hn : (1:ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from Nat.pos_of_ne_zero (NeZero.ne n))
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (density_lower n) 4
  rw [coefficientScale, sub_eq_add_neg, Real.exp_add]
  refine mul_le_mul (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hn))
    (le_trans (le_of_eq ?_) h) (Real.exp_pos _).le (by positivity)
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem relative_residual {n : ℕ} [NeZero n] {m : ℕ} {c ε : ℝ}
    (hε : 0 < ε) (hn : (3:ℝ)/2 - Real.log ε < c*n)
    (h : ‖functional (residual (localPolynomial n m))‖ ≤ Real.exp (-(4+c)*n)) :
    ‖residualError n m‖ < ε := by
  rw [residualError, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (coefficientScale_pos n), div_lt_iff₀ (coefficientScale_pos n)]
  apply h.trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (scale_lower n) hε.le)
  conv_rhs => lhs; rw [← Real.exp_log hε]
  rw [← Real.exp_add, Real.exp_lt_exp]
  linarith

theorem relative_of_limits (hr : Localization) (hl : LocalLimit) : RelativeAsymptotic := by
  obtain ⟨d,hd,hr⟩ := hr
  obtain ⟨e,he,hl⟩ := hl
  let δ := min d e
  have hδ : 0 < δ := lt_min hd he
  obtain ⟨c,hc,M,hr⟩ := hr δ hδ (min_le_left ..)
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  obtain ⟨N,hl⟩ := hl δ hδ (min_le_right ..) (ε/2) hp
  obtain ⟨K,hK⟩ := exists_nat_gt (((3:ℝ)/2 - Real.log (ε/2))/c)
  refine ⟨max (max M N) K, ?_⟩
  intro n inst hn ha
  obtain ⟨hMN,hKn⟩ := max_le_iff.mp hn
  obtain ⟨hM,hN⟩ := max_le_iff.mp hMN
  let m := ⌊δ*(n:ℝ)⌋₊
  have hlarge : (3:ℝ)/2 - Real.log (ε/2) < c*n := by
    rw [mul_comm, ← div_lt_iff₀ hc]
    exact hK.trans_le (by exact_mod_cast hKn)
  have h1 := relative_residual hp hlarge (hr n hM ha)
  have h2 := hl n hN ha
  have heq : (((T n : ℝ) / mainTerm n - 1 : ℝ) : ℂ) =
      residualError n m + (functional (localPolynomial n m) / (localScale n : ℂ) - 1) := by
    rw [← normalized_ratio, Complex.ofReal_sub, Complex.ofReal_one,
      split_coefficient ha (localPolynomial n m), add_sub_assoc]
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

end ToroidalQueens
end

-- PointwiseNetDefs
noncomputable section
open Finset MvPolynomial ComplexConjugate

namespace ToroidalQueens

/-- All correlations are one-sided real inequalities.  The same net
controls the board tensor and every twisted constant term. -/
def PointwiseNet : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ rate : ℝ, 0 < rate → ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
      ∃ S : Finset (Label (ZMod n) → ℂ), 0 ∈ S ∧
        (∀ s ∈ S, (∑ i, ‖s i‖^2) ≤ 1) ∧ (S.card : ℝ) ≤ Real.exp (rate * n) ∧
        ∀ y r : Label (ZMod n) → ℂ, (∑ i, ‖y i‖^2) ≤ R^2 → (∑ i, ‖r i‖^2) ≤ R^2 →
        (∀ s ∈ S, (∑ i, r i * conj (s i)).re ≤ τ) →
        ‖eval (y+r) (boardPolynomial ℂ (ZMod n)) - eval y (boardPolynomial ℂ (ZMod n))‖ ≤ ε ∧
        ∀ v : Parameters n,
          ‖eval (y+r) (twist (weights (phasesFromParameters v).val) (flat n)) -
           eval y (twist (weights (phasesFromParameters v).val) (flat n))‖ ≤ ε

end ToroidalQueens
end

-- HeatLocalization
noncomputable section
open Finset MvPolynomial
namespace ToroidalQueens.Heat

variable {C γ τ : ℝ} {D : Radius C γ}
variable {n : ℕ} [NeZero n] {S : Finset (Positions n → ℂ)}

theorem Smooth.initial (J : Smooth D τ) (m : ℕ) (hc : n.Coprime 6) (hz : 0 ∈ S)
    (hgood : ∀ y r, energy y ≤ D.R^2 → energy r ≤ D.R^2 →
      (∀ s ∈ S, innerR r s ≤ τ) →
      ‖evolution n (residual (localPolynomial n m)) D.ε 0 y r‖ *
        Real.exp (-(n:ℝ) * energy y) ≤ Real.exp (-(4+4*C+C)*n)) (y r : Positions n → ℂ) :
    ‖evolution n (residual (localPolynomial n m)) D.ε 0 y r‖ *
      Real.exp (-(J.settings n).guard S 0 y r) ≤ Real.exp (-(4+4*C)*n) := by
  have h := coarse_bound hc m D.hε D.small y r
  have hp : 0 ≤ 384 * (energy y + energy r)^4 := by positivity
  by_cases hbig : D.R^2 ≤ energy y + energy r
  · exact compare_power n hp h (D.far _ hbig) (J.guard_bound hz y r)
  have hy : energy y ≤ D.R^2 := by linarith [energy_nn r]
  have hr : energy r ≤ D.R^2 := by linarith [energy_nn y]
  by_cases hsmall : ∀ s ∈ S, innerR r s ≤ τ
  · exact compare_near n (hgood y r hy hr hsmall) (J.guard_near hz y r hy)
  · push Not at hsmall
    obtain ⟨s,hs,hτ⟩ := hsmall
    exact compare_power n hp h (J.spread_le hy hr) (J.guard_net hs y r hτ.le)

theorem Smooth.extract (J : Smooth D τ) (hC : 0 < C) (hlarge : 4 / (J.σ*C) < n)
    (hz : 0 ∈ S) (hu : ∀ s ∈ S, energy s ≤ 1) (hsize : S.card ≤ Real.exp (J.ν*n))
    (P : Poly n) (hi : ∀ y r, ‖evolution n P D.ε 0 y r‖ *
      Real.exp (-(J.settings n).guard S 0 y r) ≤ Real.exp (-(4+4*C)*n)) :
    ‖functional P‖ ≤ Real.exp (-(4+2*C)*n) := by
  have hh := (J.valid hC hlarge).compare (n:=n) rfl hz hu P (Real.exp_pos _).le hi
  rw [flow_final] at hh
  have hcard : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_,hz⟩)
  have hb := mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hcard).mpr hsize) J.hA.le
  rw [← mul_assoc, J.entropy] at hb
  apply hh.trans
  simp only [settings, ← Real.exp_add, Real.exp_le_exp]
  linarith

theorem Radius.block_error (D : Radius C γ) {y r : Positions n → ℂ}
    (hr : energy r ≤ D.R^2) (d : Fin 4) :
    ToroidalQueens.energy (fun x => arg D.ε y r (d,x) - y (d,x)) ≤ γ^2 := by
  calc
    _ ≤ D.ε^2 * energy r := energy_arg_diff _ y r d
    _ ≤ D.ε^2 * D.R^2 := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ ≤ γ^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg D.hε.le D.hR.le) D.near 2

end ToroidalQueens.Heat

namespace ToroidalQueens

open Heat

theorem localization_of_pointwise (hp : PointwiseEstimate) (ht : PointwiseNet) :
    Localization := by
  obtain ⟨d,hd,hp⟩ := hp
  refine ⟨d,hd,fun δ hδ hδ' => ?_⟩
  obtain ⟨b,hb,γ,hγ,N,hp⟩ := hp δ hδ hδ'
  let C := min 1 (b/5)
  have hC : 0 < C := lt_min zero_lt_one (by positivity)
  have hb' : 4+4*C+C ≤ 4+b := by linarith [show C ≤ b/5 from min_le_right ..]
  obtain ⟨D⟩ := radius_exists hC (min_le_left ..) hγ
  obtain ⟨τ,hτ,hnet⟩ := ht D.R (γ^5) D.hR (by positivity)
  obtain ⟨J⟩ := smooth_exists hC D hτ
  obtain ⟨M,hM⟩ := hnet J.ν J.hν
  obtain ⟨K,hK⟩ := exists_nat_gt (4 / (J.σ*C))
  refine ⟨2*C, by positivity, max (max N M) K, ?_⟩
  intro n inst hn hc
  obtain ⟨hNM,hKn⟩ := max_le_iff.mp hn
  obtain ⟨hN,hMn⟩ := max_le_iff.mp hNM
  obtain ⟨S,hz,hu,hs,hS⟩ := hM n hMn hc
  have hk : 4 / (J.σ*C) < n := hK.trans_le (by exact_mod_cast hKn)
  apply J.extract hC hk hz hu hs
  apply J.initial _ hc hz
  intro y r hy hr hsmall
  obtain ⟨h1,h2⟩ := hS y r hy hr hsmall
  have hw := hp n hN hc (y+r) (arg D.ε y r) y (D.block_error hr) h1 h2
  unfold evolution argStar
  rw [flow_initial_norm]
  exact hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb')
    (Nat.cast_nonneg n)))

end ToroidalQueens
end

-- LocalGeometry
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

abbrev Dir := Fin 4
abbrev Mask := Option Dir
abbrev Cell (n : ℕ) := ZMod n × ZMod n

variable {n : ℕ} [NeZero n]

def lab (d : Dir) (x : Cell n) : ZMod n :=
  ![x.1, x.2, x.1+x.2, x.1-x.2] d

theorem cell_card (n : ℕ) [NeZero n] : Fintype.card (Cell n) = n^2 := by
  simp [Cell, ZMod.card, sq]

theorem mask_card : Fintype.card Mask = 5 := by simp [Mask, Dir]

omit [NeZero n] in
theorem coprime_two (hc : n.Coprime 6) : n.Coprime 2 :=
  (Nat.coprime_mul_iff_right.mp (show n.Coprime (2 * 3) from hc)).1

set_option maxHeartbeats 1000000 in
theorem lab_bijective (hc : n.Coprime 2) {d e : Dir} (he : d ≠ e) :
    Bijective fun p : Cell n => (lab d p, lab e p) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases d <;> fin_cases e <;> try exact (he rfl).elim
  all_goals
    simp [lab] at h₁ h₂
    apply Prod.ext
    · change x = u
      first
      | exact h₁
      | exact h₂
      | linear_combination h₁ + h₂
      | linear_combination h₁ - h₂
      | linear_combination h₂ - h₁
      | apply (two_bijective hc).1; linear_combination h₁ + h₂
    · change y = v
      first
      | exact h₁
      | exact h₂
      | linear_combination h₁ - h₂
      | linear_combination h₂ - h₁
      | apply (two_bijective hc).1; linear_combination h₁ - h₂
      | apply (two_bijective hc).1; linear_combination h₂ - h₁

theorem lab_sum (hc : n.Coprime 2) (d : Dir) {R : Type*} [AddCommMonoid R]
    (f : ZMod n → R) :
    (∑ x : Cell n, f (lab d x)) = n • ∑ t : ZMod n, f t := by
  obtain ⟨e,he⟩ := exists_ne d
  have h := (lab_bijective hc he.symm).sum_comp (fun p : Cell n => f p.1)
  simpa [Fintype.sum_prod_type, ZMod.card, smul_sum] using h

/-- The labels of two colors are independent. -/
theorem lab_sum₂ (hc : n.Coprime 2) {d e : Dir} (he : d ≠ e)
    {R : Type*} [CommSemiring R] (f g : ZMod n → R) :
    (∑ x : Cell n, f (lab d x) * g (lab e x)) = (∑ t, f t) * (∑ u, g u) := by
  have h := (lab_bijective hc he).sum_comp (fun p : Cell n => f p.1 * g p.2)
  rw [sum_mul]
  simpa only [Fintype.sum_prod_type, mul_sum] using h

abbrev Pick (n : ℕ) := Cell n × Mask

theorem pick_card (n : ℕ) [NeZero n] : Fintype.card (Pick n) = n^2 * 5 := by
  unfold Pick
  rw [Fintype.card_prod, cell_card, mask_card]

def atom (x y : ZMod n) : ℝ := (if x = y then (n : ℝ) else 0) - 1

variable {I : Type} [DecidableEq I]

/-- The row embedding specifies the ordered sample. -/
def moment (e : I ↪ ZMod n) (s : Finset I) (f : I → ZMod n) : ℝ :=
  (∑ π : Equiv.Perm (ZMod n), ∏ i ∈ s, atom (π (e i)) (f i)) / (n.factorial : ℝ)

def singles (s : Finset I) (f : I → ZMod n) : Finset I :=
  s.filter fun i => ∀ j ∈ s, i ≠ j → f i ≠ f j

omit [NeZero n] in
theorem mem_singles {s : Finset I} {f : I → ZMod n} {i : I} :
    i ∈ singles s f ↔ i ∈ s ∧ (∀ j ∈ s, i ≠ j → f i ≠ f j) := mem_filter

def active (u : I → Pick n) (s : Finset I) (d : Dir) : Finset I :=
  s.filter fun i => (u i).2 ≠ some d

def labels (u : I → Pick n) (d : Dir) (i : I) := lab d (u i).1

def value [Fintype I] (e : I ↪ ZMod n) (u : I → Pick n) : ℝ :=
  ∏ d, moment e (active u univ d) (labels u d)

end ToroidalQueens.Local
end

-- LocalCap
noncomputable section

namespace ToroidalQueens.Local

def base : ℝ := 4^4 * 220

def cap (m : ℕ) : ℝ := (base * m)^m

theorem cap_nonneg (m : ℕ) : 0 ≤ cap m := by unfold cap base; positivity

end ToroidalQueens.Local
end

-- LocalExposure
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ}

abbrev Order (m : ℕ) := Equiv.Perm (Fin m)
abbrev Sample (m n : ℕ) := Fin m → Pick n

def hits (x y : Pick n) : Prop := ∃ d, lab d x.1 = lab d y.1

theorem hits_symm {x y : Pick n} (h : hits x y) : hits y x :=
  h.imp fun _ he => he.symm

theorem hits_self (x : Pick n) : hits x x := ⟨0,rfl⟩

/-- Every row belongs to a pair of identical picks, and different pairs
    have disjoint direction labels. -/
def Paired (s : Finset (Fin m)) (u : Sample m n) : Prop :=
  ∀ i ∈ s, ∃ j ∈ s, j ≠ i ∧ u j = u i ∧
    ∀ k ∈ s, k ≠ i → hits (u i) (u k) → k = j

def lone (u : Sample m n) (i : Fin m) : Finset Dir :=
  univ.filter fun d => i ∈ singles (active u univ d) (labels u d)

def visible (u : Sample m n) (s : Finset (Fin m)) (x : Cell n) : Finset Dir :=
  univ.filter fun d => ∃ j ∈ s, lab d x = labels u d j

def seen (u : Sample m n) (s : Finset (Fin m)) (x : Cell n) : ℕ :=
  min 2 (visible u s x).card

def duplicate (u : Sample m n) (s : Finset (Fin m)) (x : Cell n) : ℕ :=
  if ∃ j ∈ s, x = (u j).1 then 1 else 0

def past (p : Order m) (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j => p j < p i

theorem mem_past {p : Order m} {i j : Fin m} : j ∈ past p i ↔ p j < p i := by
  simp [past]

def coin (q : ℝ) (u : Sample m n) (s : Finset (Fin m)) (x : Cell n) : ℝ :=
  q^(2 * seen u s x) * (m : ℝ) ^ duplicate u s x

def bill (q : ℝ) (u : Sample m n) (p : Order m) : ℝ :=
  ∏ i, coin q u (past p i) (u i).1

theorem coin_nonneg {q : ℝ} (hq : 0 ≤ q)
    (u : Sample m n) (s : Finset (Fin m)) (x : Cell n) :
    0 ≤ coin q u s x := by unfold coin; positivity

theorem bill_nonneg {q : ℝ} (hq : 0 ≤ q) (u : Sample m n) (p : Order m) :
    0 ≤ bill q u p := prod_nonneg fun _ _ => coin_nonneg hq _ _ _

end ToroidalQueens.Local
end

-- LocalCoin
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

def touched (u : Sample m n) (s : Finset (Fin m)) : Finset (Cell n) :=
  univ.filter fun x => (visible u s x).Nonempty

theorem touched_card (hc : n.Coprime 2) (u : Sample m n) (s : Finset (Fin m)) :
    (touched u s).card ≤ m * 4 * n := by
  let A (p : Fin m × Dir) : Finset (Cell n) :=
    univ.filter fun x => lab p.2 x = labels u p.2 p.1
  have hA (p : Fin m × Dir) : (A p).card = n := by
    have h := lab_sum hc p.2 (fun t => if t = labels u p.2 p.1 then (1 : ℕ) else 0)
    rw [← card_filter] at h
    simpa [A] using h
  have hs : touched u s ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨d,hd⟩ := (mem_filter.mp hx).2
    obtain ⟨j,_,he⟩ := (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨(j,d), mem_univ _, mem_filter.mpr ⟨mem_univ _,he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simp [hA, Dir]

private def twice (u : Sample m n) (s : Finset (Fin m)) : Finset (Cell n) :=
  univ.filter fun x => 1 < (visible u s x).card

private theorem twice_card (hc : n.Coprime 2) (u : Sample m n) (s : Finset (Fin m)) :
    (twice u s).card ≤ (m * 4)^2 := by
  let A (p : (Fin m × Dir) × (Fin m × Dir)) : Finset (Cell n) :=
    univ.filter fun x => p.1.2 ≠ p.2.2 ∧ lab p.1.2 x = labels u p.1.2 p.1.1 ∧
      lab p.2.2 x = labels u p.2.2 p.2.1
  have hA (p) : (A p).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hne,hx₁,hx₂⟩ := (mem_filter.mp hx).2
    obtain ⟨_,hy₁,hy₂⟩ := (mem_filter.mp hy).2
    exact (lab_bijective hc hne).1 (Prod.ext (hx₁.trans hy₁.symm) (hx₂.trans hy₂.symm))
  have hs : twice u s ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨d,hd,e,he,hne⟩ := one_lt_card.mp (mem_filter.mp hx).2
    obtain ⟨j,_,hj⟩ := (mem_filter.mp hd).2
    obtain ⟨k,_,hk⟩ := (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨((j,d),(k,e)), mem_univ _,
      mem_filter.mpr ⟨mem_univ _,hne,hj,hk⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum fun p _ => hA p).trans ?_))
  simp [Dir, sq]

private theorem coin_majorant {q : ℝ} (hq : 1 ≤ q)
    (u : Sample m n) (s : Finset (Fin m)) (x : Cell n) :
    coin q u s x ≤ 1 + (if x ∈ touched u s then q^2 else 0) +
      (if x ∈ twice u s then q^4 else 0) +
      (if x ∈ s.image (fun i => (u i).1) then q^4 * (m : ℝ) else 0) := by
  have hq' : 0 ≤ q := by linarith
  unfold coin duplicate
  by_cases he : ∃ j ∈ s, x = (u j).1
  · have hx : x ∈ s.image (fun i => (u i).1) := by
      obtain ⟨j,hj,h⟩ := he
      exact mem_image.mpr ⟨j,hj,h.symm⟩
    rw [if_pos he, if_pos hx, pow_one]
    refine le_trans ?_ (le_add_of_nonneg_left (by split_ifs <;> positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by unfold seen; omega))
      (Nat.cast_nonneg _)
  rw [if_neg he, pow_zero, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_right (by split_ifs <;> positivity))
  by_cases ht : 1 < (visible u s x).card
  · have hx : x ∈ twice u s := mem_filter.mpr ⟨mem_univ _,ht⟩
    have h : seen u s x = 2 := by unfold seen; omega
    rw [if_pos hx, h]
    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  refine le_trans ?_ (le_add_of_nonneg_right (by split_ifs <;> positivity))
  by_cases ht' : 0 < (visible u s x).card
  · have hx : x ∈ touched u s := mem_filter.mpr ⟨mem_univ _,card_pos.mp ht'⟩
    have h : seen u s x = 1 := by unfold seen; omega
    rw [if_pos hx, h]
    exact le_add_of_nonneg_left zero_le_one
  have h : seen u s x = 0 := by unfold seen; omega
  rw [h, mul_zero, pow_zero]
  exact le_add_of_nonneg_right (by split_ifs <;> positivity)

private theorem sum_flag (A : Finset (Cell n)) (w : ℝ) :
    (∑ x, if x ∈ A then w else 0) = (A.card : ℝ)*w := by
  rw [← sum_filter]
  simp [nsmul_eq_mul]

theorem sum_coin {q : ℝ} (hq : 1 ≤ q) (hm : (m : ℝ)*q^2 ≤ n)
    (hc : n.Coprime 2) (u : Sample m n) (s : Finset (Fin m)) :
    (∑ x : Cell n, coin q u s x) ≤ 22*(n : ℝ)^2 := by
  have hq' : 0 ≤ q := by linarith
  refine (sum_le_sum fun x _ => coin_majorant hq u s x).trans ?_
  simp only [sum_add_distrib, sum_flag, sum_const, card_univ, cell_card,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  have h₁ : ((touched u s).card : ℝ) ≤ (m : ℝ)*4*n := by
    exact_mod_cast touched_card hc u s
  have h₂ : ((twice u s).card : ℝ) ≤ ((m : ℝ)*4)^2 := by
    exact_mod_cast twice_card hc u s
  have h₃ : ((s.image (fun i => (u i).1)).card : ℝ) ≤ m := by
    exact_mod_cast card_image_le.trans (show s.card ≤ m by simpa using card_le_univ s)
  calc
    _ ≤ (n : ℝ)^2 + m*4*n*q^2 + (m*4)^2*q^4 + m*(q^4 * (m : ℝ)) := by gcongr
    _ = (n : ℝ)^2 + 4*n*(m*q^2) + 17*(m*q^2)^2 := by ring
    _ ≤ (n : ℝ)^2 + 4*n*n + 17*n^2 := by gcongr
    _ = _ := by ring

end ToroidalQueens.Local
end

-- LocalResample
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

theorem sum_update {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (f : (I → J) → ℝ) (i : I) :
    (∑ u, ∑ x, f (update u i x)) = (Fintype.card J : ℝ) * ∑ u, f u := by
  let T : ((I → J) × J) → ((I → J) × J) := fun p => (update p.1 i p.2,p.1 i)
  have h : Involutive T := by
    rintro ⟨u,x⟩
    simp [T]
  have he := h.bijective.sum_comp (fun p => f p.1)
  simpa [T,Fintype.sum_prod_type,nsmul_eq_mul,← mul_sum] using he

theorem sum_update_two {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (f : (I → J) → ℝ) (i j : I) :
    (∑ u, ∑ x, ∑ y, f (update (update u i x) j y)) =
      (Fintype.card J : ℝ)^2 * ∑ u, f u := by
  rw [sum_update (fun v => ∑ y, f (update v j y)) i, sum_update, sq, mul_assoc]

end ToroidalQueens.Local
end

-- LocalBudget
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem coin_update (q : ℝ) (u : Sample m n) (s : Finset (Fin m))
    {i : Fin m} (hi : i ∉ s) (v : Pick n) (x : Cell n) :
    coin q (update u i v) s x = coin q u s x := by
  have h (j : Fin m) (hj : j ∈ s) : update u i v j = u j :=
    update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  have hvis : visible (update u i v) s x = visible u s x := by
    unfold visible
    refine Finset.filter_congr fun d _ => ?_
    unfold labels
    exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj]
  have hdup : duplicate (update u i v) s x = duplicate u s x := by
    have he : (∃ j ∈ s, x = (update u i v j).1) ↔ ∃ j ∈ s, x = (u j).1 :=
      exists_congr fun j => and_congr_right fun hj => by rw [h j hj]
    simp only [duplicate,he]
  rw [coin, coin, hdup, seen, seen, hvis]

private def partBill (q : ℝ) (p : Order m) (s : Finset (Fin m)) (u : Sample m n) : ℝ :=
  ∏ i ∈ s, coin q u (past p i) (u i).1

omit [NeZero n] in
private theorem part_update (q : ℝ) (p : Order m) (s : Finset (Fin m))
    (u : Sample m n) {i : Fin m} (hi : i ∈ s) (hmax : ∀ j ∈ s, p j ≤ p i) (v : Pick n) :
    partBill q p s (update u i v) = coin q u (past p i) v.1 * partBill q p (s.erase i) u := by
  have hmi : i ∉ past p i := by simp [mem_past]
  rw [partBill, ← mul_prod_erase _ _ hi, coin_update _ _ _ hmi, update_self, partBill]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have hmj : i ∉ past p j := fun h => (not_lt_of_ge (hmax j hj)) (mem_past.mp h)
  rw [coin_update _ _ _ hmj, update_of_ne hne]

theorem pick_card_real (n : ℕ) [NeZero n] :
    (Fintype.card (Pick n) : ℝ) = (n : ℝ)^2 * 5 := by rw [pick_card]; push_cast; rfl

theorem sample_card_real (m n : ℕ) [NeZero n] :
    (Fintype.card (Sample m n) : ℝ) = ((n : ℝ)^2 * 5)^m := by
  unfold Sample
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pick_card_real]

private theorem sum_coin_pick {q : ℝ} (hq : 1 ≤ q) (hm : (m : ℝ)*q^2 ≤ n)
    (hc : n.Coprime 2) (u : Sample m n) (s : Finset (Fin m)) :
    (∑ v : Pick n, coin q u s v.1) ≤ (Fintype.card (Pick n) : ℝ)*22 := by
  rw [Fintype.sum_prod_type, pick_card_real]
  simp only [sum_const, card_univ, mask_card, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  linarith [sum_coin hq hm hc u s]

private theorem sum_part {q : ℝ} (hq : 1 ≤ q) (hm : (m : ℝ)*q^2 ≤ n)
    (hc : n.Coprime 2) (p : Order m) (s : Finset (Fin m)) :
    (∑ u : Sample m n, partBill q p s u) ≤ 22^s.card * Fintype.card (Sample m n) := by
  have hq' : 0 ≤ q := by linarith
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with h | h
    · simp [h, partBill]
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image p h
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    have hpick : (0 : ℝ) < Fintype.card (Pick n) := by rw [pick_card_real]; positivity
    apply le_of_mul_le_mul_left _ hpick
    rw [← sum_update _ i]
    calc
      _ ≤ ∑ u : Sample m n, (Fintype.card (Pick n) : ℝ) * 22 *
            partBill q p (s.erase i) u := by
        refine sum_le_sum fun u _ => ?_
        simp_rw [part_update q p s u hi hmax]
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_coin_pick hq hm hc u _)
          (prod_nonneg fun _ _ => coin_nonneg hq' _ _ _)
      _ ≤ (Fintype.card (Pick n) : ℝ)*22 *
          (22^(s.erase i).card * Fintype.card (Sample m n)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hi)) (by positivity)
      _ = _ := by
        rw [← card_erase_add_one hi, pow_succ]
        ring

theorem sum_bill {q : ℝ} (hq : 1 ≤ q) (hm : (m : ℝ)*q^2 ≤ n)
    (hc : n.Coprime 2) (p : Order m) :
    (∑ u : Sample m n, bill q u p) ≤ (110*(n : ℝ)^2)^m := by
  have h := sum_part hq hm hc p univ
  rw [card_univ, Fintype.card_fin, sample_card_real, ← mul_pow] at h
  refine h.trans_eq ?_
  congr 1
  ring

end ToroidalQueens.Local
end

-- LocalNeighbors
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

def Wide (u : Sample m n) (i : Fin m) : Prop :=
  (lone u i).Nonempty ∨ ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ hits (u i) (u j) ∧ hits (u i) (u k)

def colors (t : Mask) : Finset Dir := univ.filter fun d => t ≠ some d

theorem colors_card (t : Mask) : 3 ≤ (colors t).card := by revert t; decide

theorem mem_colors {d : Dir} {t : Mask} : d ∈ colors t ↔ t ≠ some d := by simp [colors]

omit [NeZero n] in
theorem shared_of_not_lone {u : Sample m n} {i : Fin m} {d : Dir}
    (hd : d ∈ colors (u i).2) (h : d ∉ lone u i) :
    ∃ j, j ≠ i ∧ (u j).2 ≠ some d ∧ labels u d i = labels u d j := by
  have ha : i ∈ active u univ d := mem_filter.mpr ⟨mem_univ _,mem_colors.mp hd⟩
  have hs : ¬ ∀ j ∈ active u univ d, i ≠ j → labels u d i ≠ labels u d j :=
    fun hu => h (mem_filter.mpr ⟨mem_univ _,mem_singles.mpr ⟨ha,hu⟩⟩)
  push Not at hs
  obtain ⟨j,hj,hij,he⟩ := hs
  exact ⟨j,hij.symm,(mem_filter.mp hj).2,he⟩

theorem neighbor_of_narrow (hc : n.Coprime 2) (u : Sample m n) (i : Fin m)
    (h : ¬ Wide u i) :
    ∃ j, j ≠ i ∧ (u j).1 = (u i).1 ∧ colors (u i).2 ⊆ colors (u j).2 ∧
      ∀ k, k ≠ i → hits (u i) (u k) → k = j := by
  have hu (d : Dir) (hd : d ∈ colors (u i).2) :=
    shared_of_not_lone (i := i) (u := u) hd (fun hl => h (.inl ⟨d,hl⟩))
  obtain ⟨d,hd,e,he,hde⟩ := one_lt_card.mp
    (show 1 < (colors (u i).2).card from lt_of_lt_of_le (by decide) (colors_card _))
  obtain ⟨j,hj,_,hj'⟩ := hu d hd
  have huniq (k : Fin m) (hk : k ≠ i) (hh : hits (u i) (u k)) : k = j := by
    by_contra hne
    exact h (.inr ⟨k,j,hk,hj,hne,hh,⟨d,hj'⟩⟩)
  have heq (a : Dir) (ha : a ∈ colors (u i).2) :
      a ∈ colors (u j).2 ∧ labels u a i = labels u a j := by
    obtain ⟨k,hk,hm,heq⟩ := hu a ha
    rw [huniq k hk ⟨a,heq⟩] at hm heq
    exact ⟨mem_colors.mpr hm,heq⟩
  refine ⟨j,hj,?_,fun a ha => (heq a ha).1,huniq⟩
  exact (lab_bijective hc hde).1 (Prod.ext hj'.symm (heq e he).2.symm)

theorem wide_of_not_paired (hc : n.Coprime 2) (u : Sample m n)
    (h : ¬Paired univ u) : ∃ i, Wide u i := by
  by_contra! hne
  apply h
  intro i _
  obtain ⟨j,hj,he,hij,huniq⟩ := neighbor_of_narrow hc u i (hne i)
  obtain ⟨k,_,_,hjk,huniq'⟩ := neighbor_of_narrow hc u j (hne j)
  have hk : i = k := huniq' i hj.symm ⟨0, by rw [he]⟩
  rw [← hk] at hjk
  have hinj : Injective colors := by
    intro a b
    exact (show ∀ a b, colors a = colors b → a = b by decide) a b
  exact ⟨j,mem_univ _,hj,Prod.ext he (hinj (Subset.antisymm hjk hij)),
    fun k _ => huniq k⟩

end ToroidalQueens.Local
end

-- LocalOrder
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

def revp (p : Order m) : Order m := Fin.revPerm * p

private theorem sum_revp (f : Order m → ℕ) : (∑ p, f (revp p)) = ∑ p, f p :=
  (Equiv.mulLeft (Fin.revPerm : Order m)).bijective.sum_comp f

theorem mem_rev {p : Order m} {i j : Fin m} : j ∈ past (revp p) i ↔ p i < p j := by
  rw [mem_past]
  exact Fin.rev_lt_rev

theorem past_or_rev (p : Order m) {i j : Fin m} (h : j ≠ i) :
    j ∈ past p i ∨ j ∈ past (revp p) i := by
  rw [mem_past, mem_rev]
  exact lt_or_gt_of_ne (p.injective.ne h)

private def splitAt (i j k : Fin m) (p : Order m) : ℕ :=
  if (p j < p i ∧ p i < p k) ∨ (p k < p i ∧ p i < p j) then 1 else 0

private theorem straddle_sum {i j k : Fin m} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    Fintype.card (Order m) ≤ 3 * ∑ p, splitAt i j k p := by
  have h (p : Order m) : 1 ≤ splitAt i j k p + splitAt i j k (p * Equiv.swap i j) +
      splitAt i j k (p * Equiv.swap i k) := by
    have hj' := p.injective.ne hj
    have hk' := p.injective.ne hk
    have hjk' := p.injective.ne hjk
    simp only [splitAt, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hk hjk.symm,
      Equiv.swap_apply_of_ne_of_ne hj hjk]
    split_ifs <;> omega
  have hs := sum_le_sum (s := univ) fun p _ => h p
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, sum_add_distrib] at hs
  have hr (τ : Order m) : (∑ p, splitAt i j k (p * τ)) = ∑ p, splitAt i j k p :=
    (Equiv.mulRight τ).bijective.sum_comp (splitAt i j k)
  rw [hr,hr] at hs
  omega

omit [NeZero n] in
private theorem three_labels (u : Sample m n) (p : Order m) (i : Fin m) :
    3 ≤ (lone u i).card + (visible u (past p i) (u i).1).card +
      (visible u (past (revp p) i) (u i).1).card := by
  have hs : colors (u i).2 ⊆
      (lone u i ∪ visible u (past p i) (u i).1) ∪ visible u (past (revp p) i) (u i).1 := by
    intro d hd
    rw [mem_union, mem_union]
    by_cases h : d ∈ lone u i
    · exact .inl (.inl h)
    obtain ⟨j,hj,_,he⟩ := shared_of_not_lone hd h
    rcases past_or_rev p hj with h' | h'
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,j,h',he⟩))
    · exact .inr (mem_filter.mpr ⟨mem_univ _,j,h',he⟩)
  exact (colors_card _).trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))

def gain (u : Sample m n) (i : Fin m) (p : Order m) : ℕ :=
  (lone u i).card + 2 * seen u (past p i) (u i).1

def rep (u : Sample m n) (i : Fin m) (p : Order m) : ℕ :=
  duplicate u (past p i) (u i).1

omit [NeZero n] in
private theorem visible_pos (u : Sample m n) {i j : Fin m} {p : Order m}
    (h : hits (u i) (u j)) (hj : j ∈ past p i) :
    0 < (visible u (past p i) (u i).1).card := by
  obtain ⟨d,hd⟩ := h
  exact card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,j,hj,hd⟩⟩

omit [NeZero n] in
theorem gain_sum (u : Sample m n) (i : Fin m) :
    2 * Fintype.card (Order m) ≤ ∑ p, gain u i p := by
  have h (p : Order m) : 4 ≤ gain u i p + gain u i (revp p) := by
    have ht := three_labels u p i
    unfold gain seen
    omega
  have hs := sum_le_sum (s := univ) fun p _ => h p
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_revp] at hs
  omega

omit [NeZero n] in
theorem gain_sum_wide (u : Sample m n) {i : Fin m} (hw : Wide u i) :
    7 * Fintype.card (Order m) ≤ 3 * ∑ p, gain u i p := by
  rcases hw with hl | ⟨j,k,hj,hk,hjk,h₁,h₂⟩
  · have h (p : Order m) : 6 ≤ gain u i p + gain u i (revp p) := by
      have ht := three_labels u p i
      have hs := card_pos.mpr hl
      unfold gain seen
      omega
    have hs := sum_le_sum (s := univ) fun p _ => h p
    rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_revp] at hs
    omega
  · have h (p : Order m) :
        4 + 2 * splitAt i j k p ≤ gain u i p + gain u i (revp p) := by
      have ht := three_labels u p i
      unfold gain seen splitAt
      split
      · rename_i h
        rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · have ha' := visible_pos u h₁ (mem_past.mpr ha)
          have hb' := visible_pos u h₂ (mem_rev.mpr hb)
          omega
        · have ha' := visible_pos u h₂ (mem_past.mpr ha)
          have hb' := visible_pos u h₁ (mem_rev.mpr hb)
          omega
      · omega
    have hs := sum_le_sum (s := univ) fun p _ => h p
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
      sum_add_distrib, sum_revp] at hs
    have ht := straddle_sum hj hk hjk
    omega

theorem gain_sum_rep (hc : n.Coprime 2) (u : Sample m n) (i : Fin m) :
    7 * Fintype.card (Order m) ≤ 3 * (∑ p, gain u i p) + 2 * ∑ p, rep u i p := by
  by_cases hw : Wide u i
  · exact (gain_sum_wide u hw).trans (Nat.le_add_right _ _)
  obtain ⟨j,hj,he,_,_⟩ := neighbor_of_narrow hc u i hw
  have hr (p : Order m) (hp : j ∈ past p i) : rep u i p = 1 := by
    unfold rep duplicate
    rw [if_pos ⟨j,hp,he.symm⟩]
  have h (p : Order m) : 1 ≤ rep u i p + rep u i (revp p) := by
    rcases past_or_rev p hj with h | h
    · rw [hr p h]; omega
    · rw [hr _ h]; omega
  have hs := sum_le_sum (s := univ) fun p _ => h p
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, sum_revp] at hs
  have ht := gain_sum u i
  omega

def gains (u : Sample m n) (p : Order m) := ∑ i, gain u i p
def reps (u : Sample m n) (p : Order m) := ∑ i, rep u i p
def solos (u : Sample m n) := ∑ i, (lone u i).card

omit [NeZero n] in
theorem gains_sum (u : Sample m n) :
    2 * m * Fintype.card (Order m) ≤ ∑ p, gains u p := by
  unfold gains
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun i _ => gain_sum u i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact le_trans (le_of_eq (by ring)) h

theorem gains_sum_bad (hc : n.Coprime 2) (u : Sample m n) (hb : ¬Paired univ u) :
    (6 * m + 1) * Fintype.card (Order m) ≤ 3 * ∑ p, gains u p := by
  obtain ⟨j,hj⟩ := wide_of_not_paired hc u hb
  have h (i : Fin m) :
      6 * Fintype.card (Order m) + (if i = j then Fintype.card (Order m) else 0) ≤
        3 * ∑ p, gain u i p := by
    by_cases he : i = j
    · subst i
      rw [if_pos rfl]
      have h := gain_sum_wide u hj
      omega
    rw [if_neg he]
    have h := gain_sum u i
    omega
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_ite_eq', if_pos (mem_univ _), ← mul_sum, sum_comm] at hs
  refine le_trans ?_ hs
  exact le_of_eq (by ring)

theorem gains_sum_rep (hc : n.Coprime 2) (u : Sample m n) :
    7 * m * Fintype.card (Order m) ≤
      3 * (∑ p, gains u p) + 2 * ∑ p, reps u p := by
  have hs := sum_le_sum (s := univ) fun i _ => gain_sum_rep hc u i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    ← mul_sum, ← mul_sum] at hs
  unfold gains reps
  rw [sum_comm, sum_comm (f := fun p i => rep u i p)]
  refine le_trans ?_ hs
  exact le_of_eq (by ring)

end ToroidalQueens.Local
end

-- LocalJensen
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

private theorem exp_sum_le {I : Type} [Fintype I] (a : I → ℝ) (b : ℝ)
    (h : (Fintype.card I : ℝ)*b ≤ ∑ i, a i) :
    (Fintype.card I : ℝ) * Real.exp b ≤ ∑ i, Real.exp (a i) := by
  calc
    _ ≤ Real.exp b * ∑ i, (a i - b + 1) := by
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
        nsmul_eq_mul, mul_one, mul_comm (Fintype.card I : ℝ)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sub_nonneg.mpr h))
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a i - b))
        (Real.exp_pos b).le).trans_eq ?_
      rw [← Real.exp_add, show b + (a i - b) = a i by ring]

variable {m n : ℕ}

theorem bill_eq (q : ℝ) (u : Sample m n) (p : Order m) :
    q^solos u * bill q u p = q^gains u p * (m : ℝ)^reps u p := by
  simp only [bill, coin, prod_mul_distrib, prod_pow_eq_pow_sum, gains, gain, reps, rep,
    sum_add_distrib, solos, pow_add, mul_assoc]

theorem sum_bill_lower {r q : ℝ} {e k : ℕ}
    (hr : 1 ≤ r) (hq : r^3 ≤ q) (hm : r^e ≤ (m : ℝ))
    (u : Sample m n) (h :
      (6*m+k) * Fintype.card (Order m) ≤
        3 * (∑ p, gains u p) + e * ∑ p, reps u p) :
    (Fintype.card (Order m) : ℝ) * (q^(2*m) * r^k) ≤
      ∑ p, q^solos u * bill q u p := by
  have hr' : 0 < r := by linarith
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hlogq := Real.log_le_log (by positivity) hq
  have hlogm := Real.log_le_log (by positivity) hm
  rw [Real.log_pow, Nat.cast_ofNat] at hlogq
  rw [Real.log_pow] at hlogm
  let a (p : Order m) := (gains u p : ℝ)*Real.log q + (reps u p : ℝ)*Real.log m
  let b := ((2*m : ℕ) : ℝ)*Real.log q + (k : ℝ)*Real.log r
  have hs : (Fintype.card (Order m) : ℝ)*b ≤ ∑ p, a p := by
    have h₁ : 2 * (m : ℝ) * Fintype.card (Order m) ≤ ∑ p, (gains u p : ℝ) := by
      exact_mod_cast gains_sum u
    have h₂ : (6*(m : ℝ)+k) * Fintype.card (Order m) ≤
        3 * (∑ p, (gains u p : ℝ)) + e * ∑ p, (reps u p : ℝ) := by
      exact_mod_cast h
    unfold a b
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h₃ : 0 ≤ ∑ p, (reps u p : ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hlogq),
      mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg hr), mul_le_mul_of_nonneg_left hlogm h₃]
  simpa only [a, b, Real.exp_add, Real.exp_nat_mul, Real.exp_log hq', Real.exp_log hr',
    Real.exp_log hm', bill_eq] using exp_sum_le a b hs

end ToroidalQueens.Local
end

-- LocalMoment
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {I : Type} [DecidableEq I] {n : ℕ} [NeZero n]

theorem atom_sum (x : ZMod n) : ∑ y, atom x y = 0 := by
  simp [atom, sum_sub_distrib, ZMod.card]

variable (e : I ↪ ZMod n) (s : Finset I) (f : I → ZMod n)

omit [DecidableEq I] in
@[simp] theorem moment_empty : moment e ∅ f = 1 := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [moment, Fintype.card_perm, ZMod.card, hn]

omit [DecidableEq I] in
theorem moment_congr {g : I → ZMod n} (h : ∀ i ∈ s, f i = g i) :
    moment e s f = moment e s g := by
  unfold moment
  congr 1
  exact sum_congr rfl fun π _ => prod_congr rfl fun i hi => by rw [h i hi]

omit [DecidableEq I] in
theorem moment_relabel (τ : Equiv.Perm (ZMod n)) :
    moment e s f = moment e s (τ ∘ f) := by
  unfold moment
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun π => ?_
  apply prod_congr rfl
  intro i _
  change atom (π (e i)) (f i) = atom (τ (π (e i))) (τ (f i))
  simp [atom]

theorem moment_duplicate {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) (hf : f i = f j) :
    moment e s f = -(moment e (s.erase i) f + moment e (s.erase j) f +
      moment e ((s.erase i).erase j) f) := by
  have hj' := mem_erase.mpr ⟨hij.symm, hj⟩
  have hi' := mem_erase.mpr ⟨hij, hi⟩
  unfold moment
  rw [← add_div, ← add_div, ← neg_div, ← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro π _
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hj',
    ← mul_prod_erase _ _ hi', erase_right_comm (s := s) (a := j) (b := i)]
  have hp : π (e i) ≠ π (e j) := fun h => hij (e.injective (π.injective h))
  rw [hf]
  by_cases h : π (e i) = f j
  · have h' : π (e j) ≠ f j := fun h'' => hp (h.trans h''.symm)
    simp only [atom, if_pos h, if_neg h']
    ring
  · simp only [atom, if_neg h]
    ring

theorem moment_average {i : I} (hi : i ∈ s) :
    (∑ y, moment e s (update f i y)) = 0 := by
  unfold moment
  rw [← sum_div, sum_comm]
  suffices h : ∀ π : Equiv.Perm (ZMod n),
      (∑ y, ∏ j ∈ s, atom (π (e j)) (update f i y j)) = 0 by
    simp [h]
  intro π
  calc
    _ = ∑ y, atom (π (e i)) y * ∏ j ∈ s.erase i, atom (π (e j)) (f j) := by
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_prod_erase _ _ hi, update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    _ = 0 := by rw [← sum_mul, atom_sum, zero_mul]

theorem moment_center {i : I} (hi : i ∈ s)
    (hu : ∀ j ∈ s, i ≠ j → f i ≠ f j) :
    (n : ℝ) * moment e s f =
      ∑ y ∈ (s.erase i).image f, (moment e s f - moment e s (update f i y)) := by
  calc
    _ = ∑ y, (moment e s f - moment e s (update f i y)) := by
      rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
        moment_average e s f hi, sub_zero]
    _ = _ := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      rw [sub_eq_zero]
      refine (moment_relabel e s f (Equiv.swap (f i) y)).trans
        (moment_congr _ _ _ ?_)
      intro j hj
      by_cases h : j = i
      · subst j; simp
      · have hy' : f j ≠ y := fun h' => hy (mem_image.mpr ⟨j,mem_erase.mpr ⟨h,hj⟩,h'⟩)
        rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (hu j hj (Ne.symm h)).symm hy',
          update_of_ne h]

end ToroidalQueens.Local
end

-- LocalSingleton
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {I : Type} [DecidableEq I] {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem singles_update (s : Finset I) (f : I → ZMod n) (i : I) {j : I} (hj : j ∈ s) :
    (singles s f).card ≤ (singles s (update f i (f j))).card + 2 := by
  have hs : ((singles s f).erase i).erase j ⊆ singles s (update f i (f j)) := by
    intro k hk
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    obtain ⟨hk,hu⟩ := mem_singles.mp hk
    refine mem_singles.mpr ⟨hk, fun l hl hkl => ?_⟩
    rw [update_of_ne hki]
    by_cases he : l = i
    · rw [he, update_self]
      exact hu j hj hkj
    · rw [update_of_ne he]
      exact hu l hl hkl
  have h := card_le_card hs
  rw [card_erase_eq_ite, card_erase_eq_ite] at h
  split_ifs at h <;> omega

omit [NeZero n] in
private theorem singles_erase {s : Finset I} {f : I → ZMod n} {i j : I}
    (hj : j ∈ s) (hij : i ≠ j) (hf : f i = f j) :
    singles s f ⊆ s.erase i := by
  intro k hk
  obtain ⟨hk,hu⟩ := mem_singles.mp hk
  refine mem_erase.mpr ⟨?_,hk⟩
  rintro rfl
  exact hu j hj hij hf

variable (e : I ↪ ZMod n) (s : Finset I) (f : I → ZMod n) {q : ℝ}

private theorem duplicate_bound (hq : 1 ≤ q)
    (ih : ∀ t ⊂ s, ∀ g, |moment e t g| * q ^ (singles t g).card ≤ 4 ^ t.card)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hf : f i = f j) :
    |moment e s f| * q ^ (singles s f).card ≤ 4 ^ s.card := by
  have hq' : 0 ≤ q := by linarith
  have h (t : Finset I) (ht : t ⊂ s) (hu : singles s f ⊆ t) :
      |moment e t f| * q ^ (singles s f).card ≤ 4 ^ (s.card - 1) := by
    have hs : singles s f ⊆ singles t f := by
      intro k hk
      exact mem_singles.mpr ⟨hu hk,fun l hl => (mem_singles.mp hk).2 l (ht.1 hl)⟩
    have hlt := card_lt_card ht
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (card_le_card hs))
      (abs_nonneg _)).trans ((ih t ht f).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hi' := singles_erase hj hij hf
  have hj' := singles_erase hi hij.symm hf.symm
  have ha := h _ (erase_ssubset hi) hi'
  have hb := h _ (erase_ssubset hj) hj'
  have hc := h ((s.erase i).erase j)
    (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi))
    (subset_erase.mpr ⟨hi',(subset_erase.mp hj').2⟩)
  have hs := card_pos.mpr ⟨i,hi⟩
  have hpow : (4 : ℝ) ^ s.card = 4 ^ (s.card - 1) * 4 := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [moment_duplicate e s f hi hj hij hf, abs_neg, hpow]
  apply le_trans (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) (by positivity))
  linarith [show (0 : ℝ) ≤ 4 ^ (s.card - 1) by positivity]

private theorem absorb_singleton {m n q X Y : ℝ}
    (hq : 1 ≤ q) (hm : 0 ≤ m) (hn : 0 < n) (hs : 2*m*q^2 ≤ n)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : n*X ≤ m*(X + q^2*Y)) : X ≤ Y := by
  have hm' : 2*m ≤ n := by
    have hh : 1 ≤ q^2 := one_le_pow₀ hq
    nlinarith
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_right hm' hX, mul_le_mul_of_nonneg_right hs hY]

theorem moment_bound (hq : 1 ≤ q) (hs : 2*(s.card : ℝ)*q^2 ≤ n) :
    |moment e s f| * q ^ (singles s f).card ≤ 4 ^ s.card := by
  have hq' : 0 ≤ q := by linarith
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    have ih' (t : Finset I) (ht : t ⊂ s) (g) :
        |moment e t g| * q ^ (singles t g).card ≤ 4 ^ t.card := by
      have hcard : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card ht.1
      exact ih t ht g (le_trans (by gcongr) hs)
    rcases eq_empty_or_nonempty s with h | ⟨i,hi⟩
    · simp [h, singles]
    by_cases hu : ∀ j ∈ s, i ≠ j → f i ≠ f j
    · have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      apply absorb_singleton hq (Nat.cast_nonneg _) hn hs (by positivity) (by positivity)
      let b := (s.erase i).image f
      calc
        _ = |(n : ℝ) * moment e s f| * q ^ (singles s f).card := by
            rw [abs_mul, abs_of_pos hn, mul_assoc]
        _ ≤ ∑ y ∈ b, |moment e s f - moment e s (update f i y)| *
            q ^ (singles s f).card := by
          rw [moment_center e s f hi hu, ← sum_mul]
          exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ∑ _y ∈ b, (|moment e s f| * q ^ (singles s f).card + q^2*4^s.card) := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
          obtain ⟨hji,hj⟩ := mem_erase.mp hj
          let g := update f i (f j)
          have hg : g i = g j := by simp [g,hji]
          have hb := duplicate_bound e s g hq ih' hi hj hji.symm hg
          refine le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)) ?_
          rw [add_mul]
          apply add_le_add le_rfl
          calc
            _ ≤ |moment e s g| * q ^ ((singles s g).card + 2) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hq (singles_update s f i hj)) (abs_nonneg _)
            _ = q^2 * (|moment e s g| * q ^ (singles s g).card) := by rw [pow_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          have hb : (b.card : ℝ) ≤ s.card := by
            exact_mod_cast card_image_le.trans (card_le_card (erase_subset i s))
          exact mul_le_mul_of_nonneg_right hb (by positivity)
    · push Not at hu
      obtain ⟨j,hj,hij,hf⟩ := hu
      exact duplicate_bound e s f hq ih' hi hj hij hf

end ToroidalQueens.Local
end

-- LocalAggregate
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n] {q r : ℝ}

omit [NeZero n] in
theorem solos_eq (u : Sample m n) :
    solos u = ∑ d, (singles (active u univ d) (labels u d)).card := by
  simp only [solos, lone, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← card_filter]
  simp

theorem value_bound (e : Fin m ↪ ZMod n) (u : Sample m n)
    (hq : 1 ≤ q) (hm : 2 * (m : ℝ) * q^2 ≤ n) :
    |value e u| * q ^ solos u ≤ (4^4 : ℝ)^m := by
  have hq' : 0 ≤ q := by linarith
  have h (d : Dir) : (active u univ d).card ≤ m := by
    simpa using card_le_univ (active u univ d)
  rw [value, abs_prod, solos_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  calc
    _ ≤ ∏ _d : Dir, (4 : ℝ)^m := by
      refine prod_le_prod (fun _ _ => by positivity) fun d _ => ?_
      refine (moment_bound e _ _ hq ?_).trans (pow_le_pow_right₀ (by norm_num) (h d))
      refine le_trans ?_ hm
      have hd : ((active u univ d).card : ℝ) ≤ m := by exact_mod_cast h d
      gcongr
    _ = _ := by rw [prod_const, card_univ, ← pow_mul, Nat.mul_comm, pow_mul]; simp [Dir]

theorem aggregate_aux {e k : ℕ} (hc : n.Coprime 2)
    (hr : 1 ≤ r) (hq : r^3 ≤ q) (hm : r^e ≤ (m : ℝ)) (hb : (m : ℝ)*q^2 ≤ n)
    (A : Finset (Sample m n))
    (hA : ∀ u ∈ A, (6*m+k) * Fintype.card (Order m) ≤
      3 * (∑ p, gains u p) + e * ∑ p, reps u p)
    (w : Sample m n → ℝ) {c : ℝ} (hpos : 0 ≤ c)
    (hw : ∀ u ∈ A, |w u| * q ^ solos u ≤ c) :
    q^(2*m) * r^k * (∑ u ∈ A, |w u|) ≤ c * (110*(n : ℝ)^2)^m := by
  have hq₁ : 1 ≤ q := (one_le_pow₀ hr).trans hq
  have hq₀ : 0 ≤ q := by linarith
  have hcard : (0 : ℝ) < Fintype.card (Order m) := by positivity
  apply le_of_mul_le_mul_left _ hcard
  rw [mul_sum, mul_sum]
  calc
    _ ≤ ∑ u ∈ A, ∑ p, c * bill q u p := by
      refine sum_le_sum fun u hu => ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right
        (sum_bill_lower hr hq hm u (hA u hu)) (abs_nonneg _)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun p _ => ?_
      rw [mul_comm _ |w u|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw u hu) (bill_nonneg hq₀ u p)
    _ = c * ∑ p, ∑ u ∈ A, bill q u p := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ c * ∑ _p : Order m, (110*(n : ℝ)^2)^m := by
      apply mul_le_mul_of_nonneg_left _ hpos
      refine sum_le_sum fun p _ => le_trans ?_ (sum_bill hq₁ hb hc p)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => bill_nonneg hq₀ u p)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem aggregate {e k : ℕ} (hc : n.Coprime 2)
    (hr : 1 ≤ r) (hq : r^3 ≤ q) (hm : r^e ≤ (m : ℝ)) (hb : 2*(m : ℝ)*q^2 = n)
    (A : Finset (Sample m n))
    (hA : ∀ u ∈ A, (6*m+k) * Fintype.card (Order m) ≤
      3 * (∑ p, gains u p) + e * ∑ p, reps u p)
    (w : Sample m n → ℝ) {c : ℝ} (hpos : 0 ≤ c)
    (hw : ∀ u ∈ A, |w u| * q ^ solos u ≤ c) :
    r^k * (∑ u ∈ A, |w u|) ≤ c * (220 * (m : ℝ) * n)^m := by
  have hq₁ : 1 ≤ q := (one_le_pow₀ hr).trans hq
  have hq₀ : 0 < q := by linarith
  have hb' : (m : ℝ)*q^2 ≤ n := by linarith [show (0 : ℝ) ≤ n by positivity]
  apply le_of_mul_le_mul_left _ (pow_pos hq₀ (2*m))
  rw [← mul_assoc]
  refine (aggregate_aux hc hr hq hm hb' A hA w hpos hw).trans_eq ?_
  rw [pow_mul, mul_left_comm _ c, ← mul_pow]
  congr 2
  rw [← hb]
  ring

end ToroidalQueens.Local
end

-- LocalPairs
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ}

def Couples (s : Finset (Fin m)) (f : Fin m → ZMod n) : Prop :=
  ∀ i ∈ s, ∃ j ∈ s, j ≠ i ∧ f j = f i ∧ ∀ k ∈ s, k ≠ i → f k = f i → k = j

def pairFactor (k : ℕ) : ℝ := (-1 : ℝ)^(k/2)

theorem pairFactor_add_two (k : ℕ) : pairFactor (k+2) = -pairFactor k := by
  simp [pairFactor, show (k+2)/2 = k/2+1 by omega, pow_succ]

theorem abs_pairFactor (k : ℕ) : |pairFactor k| = 1 := by simp [pairFactor, abs_pow]

def sign (s : Finset (Fin m)) (u : Sample m n) : ℝ :=
  ∏ d, pairFactor (active u s d).card

def wick (s : Finset (Fin m)) (u : Sample m n) : ℝ :=
  if Paired s u then sign s u else 0

def pairMain : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => (-3) * (k+1 : ℝ) * pairMain k

-- Share the equation proofs between the recurrence and the series.
theorem pairMain_zero : pairMain 0 = 1 := rfl

theorem pairMain_one : pairMain 1 = 0 := rfl

theorem pairMain_add_two (k : ℕ) :
    pairMain (k+2) = (-3) * (k+1 : ℝ) * pairMain k := by
  rw [pairMain]

theorem paired_couples {s : Finset (Fin m)} {u : Sample m n}
    (h : Paired s u) (d : Dir) : Couples (active u s d) (labels u d) := by
  intro i hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  obtain ⟨j,hj,hji,he,hu⟩ := h i hi
  refine ⟨j,mem_filter.mpr ⟨hj,by rw [he]; exact ha⟩,hji,?_,?_⟩
  · simp [labels, he]
  · exact fun k hk hki hk' => hu k (mem_filter.mp hk).1 hki ⟨d,hk'.symm⟩

theorem couples_empty_singles {s : Finset (Fin m)} {f : Fin m → ZMod n}
    (h : Couples s f) : singles s f = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨hi,hu⟩ := mem_singles.mp hi
  obtain ⟨j,hj,hji,he,_⟩ := h i hi
  exact hu j hj hji.symm he.symm

end ToroidalQueens.Local
end

-- LocalPairMoment
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n] {s : Finset (Fin m)} {f : Fin m → ZMod n} {i j : Fin m}

omit [NeZero n] in
private theorem couples_erase (h : Couples s f) (he : f j = f i)
    (hu : ∀ k ∈ s, k ≠ i → f k = f i → k = j) :
    Couples ((s.erase i).erase j) f := by
  intro k hk
  obtain ⟨hkj,hk⟩ := mem_erase.mp hk
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  obtain ⟨l,hl,hlk,hl',hl''⟩ := h k hk
  have hne : f k ≠ f i := fun h' => hkj (hu k hk hki h')
  have hli : l ≠ i := fun h' => hne (hl'.symm.trans (congrArg f h'))
  have hlj : l ≠ j := fun h' => hne (hl'.symm.trans ((congrArg f h').trans he))
  exact ⟨l,mem_erase.mpr ⟨hlj,mem_erase.mpr ⟨hli,hl⟩⟩,hlk,hl',
    fun a ha => hl'' a (mem_erase.mp (mem_erase.mp ha).2).2⟩

omit [NeZero n] in
private theorem singleton_partner (hi : i ∈ s) (hj : j ∈ s)
    (hji : j ≠ i) (he : f j = f i)
    (hu : ∀ k ∈ s, k ≠ i → f k = f i → k = j) :
    j ∈ singles (s.erase i) f ∧ i ∈ singles (s.erase j) f := by
  constructor
  · refine mem_singles.mpr ⟨mem_erase.mpr ⟨hji,hj⟩, fun k hk hjk he' => ?_⟩
    exact hjk.symm (hu k (mem_erase.mp hk).2 (mem_erase.mp hk).1 (he'.symm.trans he))
  · refine mem_singles.mpr ⟨mem_erase.mpr ⟨hji.symm,hi⟩, fun k hk hik he' => ?_⟩
    exact (mem_erase.mp hk).1 (hu k (mem_erase.mp hk).2 hik.symm he'.symm)

variable (e : Fin m ↪ ZMod n) {q : ℝ}

private theorem singleton_moment (hq : 1 ≤ q) (hm : 2 * (m : ℝ) * q^2 ≤ n)
    (hs : (singles s f).Nonempty) :
    |moment e s f| * q ≤ 4 ^ s.card := by
  have h : (s.card : ℝ) ≤ m := by
    exact_mod_cast (show s.card ≤ m by simpa using card_le_univ s)
  have h' : 2*(s.card : ℝ)*q^2 ≤ n := le_trans (by gcongr) hm
  have hq' : q ≤ q^(singles s f).card := by
    simpa only [pow_one] using pow_le_pow_right₀ hq
      (show 1 ≤ (singles s f).card from card_pos.mpr hs)
  exact (mul_le_mul_of_nonneg_left hq' (abs_nonneg _)).trans (moment_bound e _ _ hq h')

theorem couples_moment (hq : 1 ≤ q) (hm : 2 * (m : ℝ) * q^2 ≤ n)
    (h : Couples s f) :
    |moment e s f - pairFactor s.card| * q ≤ 4 ^ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with h0 | ⟨i,hi⟩
    · simp [h0, pairFactor]
    obtain ⟨j,hj,hji,he,hu⟩ := h i hi
    obtain ⟨hs,ht⟩ := singleton_partner hi hj hji he hu
    have ha := singleton_moment e hq hm ⟨j,hs⟩
    have hb := singleton_moment e hq hm ⟨i,ht⟩
    have hc := ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi))
      (couples_erase h he hu)
    let t := (s.erase i).erase j
    have hct : t.card + 1 = (s.erase i).card :=
      card_erase_add_one (mem_erase.mpr ⟨hji,hj⟩)
    have hci := card_erase_add_one hi
    have hcj := card_erase_add_one hj
    have hs' : s.card = t.card + 2 := by omega
    rw [← hct] at ha
    rw [show (s.erase j).card = t.card + 1 by omega] at hb
    rw [hs', pairFactor_add_two, moment_duplicate e s f hi hj hji.symm he.symm]
    change |-(moment e (s.erase i) f + moment e (s.erase j) f + moment e t f) -
      -pairFactor t.card| * q ≤ 4^(t.card+2)
    rw [show ∀ a b c d : ℝ, -(a+b+c) - -d = -(a+b+(c-d)) from
      fun a b c d => by ring, abs_neg]
    have hq' : 0 ≤ q := by linarith
    have hh (a b c : ℝ) : |a+b+c| *q ≤ |a| *q + |b| *q + |c| *q := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hq'
    refine (hh _ _ _).trans ((add_le_add (add_le_add ha hb) hc).trans ?_)
    change (4 : ℝ)^(t.card+1) + 4^(t.card+1) + 4^t.card ≤ 4^(t.card+2)
    rw [pow_add, pow_add]
    linarith [show (0 : ℝ) ≤ 4 ^ t.card by positivity]

private theorem prod_error {I : Type} (s : Finset I) (x y : I → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hq : 1 ≤ q)
    (hx : ∀ i, |x i| ≤ K) (hy : ∀ i, |y i| = 1)
    (hxy : ∀ i, |x i-y i| *q ≤ K) :
    |(∏ i ∈ s, x i) - (∏ i ∈ s, y i)| * q ≤ (s.card : ℝ)*K^s.card := by
  have hq' : 0 ≤ q := by linarith
  have hK' : 0 ≤ K := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have h : x i * (∏ j ∈ s, x j) - y i * (∏ j ∈ s, y j) =
        x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) + (x i-y i) * ∏ j ∈ s, y j := by ring
    rw [h]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hq').trans ?_
    have hY : |∏ j ∈ s, y j| = 1 := by rw [abs_prod]; simp [hy]
    rw [add_mul, abs_mul, abs_mul, hY, mul_one, mul_assoc, pow_succ]
    refine (add_le_add (mul_le_mul (hx i) ih (by positivity) hK') (hxy i)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := s.card) hK) hK']

theorem value_paired (hq : 1 ≤ q) (hm : 2 * (m : ℝ) * q^2 ≤ n)
    {u : Sample m n} (h : Paired univ u) :
    |value e u - wick univ u| * q ≤ 4 * (4^4 : ℝ)^m := by
  have hd (d : Dir) : (active u univ d).card ≤ m := by
    simpa using card_le_univ (active u univ d)
  have hx (d : Dir) :
      |moment e (active u univ d) (labels u d)| ≤ 4^m := by
    have hs : ((active u univ d).card : ℝ) ≤ m := by exact_mod_cast hd d
    have hb := moment_bound e (active u univ d) (labels u d) hq (le_trans (by gcongr) hm)
    rw [couples_empty_singles (paired_couples h d), card_empty, pow_zero, mul_one] at hb
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (hd d))
  rw [value, wick, if_pos h, sign]
  refine (prod_error _ _ _ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) hq hx
    (fun d => abs_pairFactor _) (fun d => ?_)).trans_eq ?_
  · exact (couples_moment e hq hm (paired_couples h d)).trans
      (pow_le_pow_right₀ (by norm_num) (hd d))
  · rw [card_univ, Fintype.card_fin, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm, pow_mul]

end ToroidalQueens.Local
end

-- LocalEdge
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

def rest (s : Finset (Fin m)) (i j : Fin m) := (s.erase i).erase j

theorem mem_rest {s : Finset (Fin m)} {i j k : Fin m} :
    k ∈ rest s i j ↔ k ∈ s ∧ k ≠ i ∧ k ≠ j := by
  simp [rest, and_left_comm, and_comm, and_assoc]

theorem mem_touched {s : Finset (Fin m)} {u : Sample m n} {v : Pick n} :
    v.1 ∈ touched u s ↔ ∃ k ∈ s, hits v (u k) := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := (mem_filter.mp h).2
    obtain ⟨k,hk,he⟩ := (mem_filter.mp hd).2
    exact ⟨k,hk,d,he⟩
  · rintro ⟨k,hk,d,he⟩
    exact mem_filter.mpr ⟨mem_univ _,d,mem_filter.mpr ⟨mem_univ _,k,hk,he⟩⟩

def Edge (s : Finset (Fin m)) (u : Sample m n) (i j : Fin m) : Prop :=
  u i = u j ∧ (u i).1 ∉ touched u (rest s i j)

variable {s : Finset (Fin m)} {u : Sample m n} {i j : Fin m}

theorem edge_iff :
    Edge s u i j ↔ u j = u i ∧ ∀ k ∈ s, k ≠ i → hits (u i) (u k) → k = j := by
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he.symm,fun k hk hki hh => ?_⟩
    by_contra hkj
    exact h (mem_touched.mpr ⟨k,mem_rest.mpr ⟨hk,hki,hkj⟩,hh⟩)
  · rintro ⟨he,h⟩
    refine ⟨he.symm,fun hh => ?_⟩
    obtain ⟨k,hk,ht⟩ := mem_touched.mp hh
    obtain ⟨hk,hki,hkj⟩ := mem_rest.mp hk
    exact hkj (h k hk hki ht)

theorem edge_rest (hi : i ∈ s) (hj : j ∈ s) (hji : j ≠ i) (h : Edge s u i j) :
    Paired s u ↔ Paired (rest s i j) u := by
  have hmiss (k : Fin m) (hk : k ∈ rest s i j) (l : Fin m) (hl : l ∈ s)
      (hh : hits (u k) (u l)) : l ∈ rest s i j := by
    have h₀ : ¬hits (u k) (u i) := fun ht =>
      h.2 (mem_touched.mpr ⟨k,hk,hits_symm ht⟩)
    refine mem_rest.mpr ⟨hl,?_,?_⟩
    · exact fun he => h₀ (he ▸ hh)
    · intro he
      rw [he, ← h.1] at hh
      exact h₀ hh
  constructor
  · intro hp k hk
    obtain ⟨l,hl,hlk,he,hu⟩ := hp k (mem_rest.mp hk).1
    exact ⟨l,hmiss k hk l hl (by rw [he]; exact hits_self _), hlk,he,
      fun a ha => hu a (mem_rest.mp ha).1⟩
  intro hp k hk
  obtain ⟨he,hu⟩ := edge_iff.mp h
  by_cases hki : k = i
  · subst k
    exact ⟨j,hj,hji,he,hu⟩
  by_cases hkj : k = j
  · subst k
    refine ⟨i,hi,hji.symm,h.1,fun l hl hlj hh => ?_⟩
    by_contra hli
    rw [he] at hh
    exact hlj (hu l hl hli hh)
  have hk' := mem_rest.mpr ⟨hk,hki,hkj⟩
  obtain ⟨l,hl,hlk,hel,hul⟩ := hp k hk'
  exact ⟨l,(mem_rest.mp hl).1,hlk,hel, fun a ha hak hh =>
    hul a (hmiss k hk' a ha hh) hak hh⟩

def maskSign : Mask → ℝ
  | none => 1
  | some _ => -1

theorem maskSign_none : maskSign none = 1 := rfl

theorem maskSign_some (d : Dir) : maskSign (some d) = -1 := rfl

private theorem sign_product (t : Mask) :
    (∏ d, if t = some d then (1 : ℝ) else -1) = maskSign t := by
  cases t with
  | none => simp [maskSign]; norm_num
  | some d => fin_cases d <;> norm_num [maskSign, Fin.prod_univ_four, Fin.ext_iff]

omit [NeZero n] in
private theorem active_rest (d : Dir) :
    active u (rest s i j) d = ((active u s d).erase i).erase j := by
  ext k
  simp [active,rest,and_assoc,and_left_comm]

omit [NeZero n] in
private theorem sign_rest (hi : i ∈ s) (hj : j ∈ s) (hji : j ≠ i) (he : u i = u j) :
    sign s u = maskSign (u i).2 * sign (rest s i j) u := by
  rw [sign, sign, ← sign_product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro d _
  rw [active_rest]
  by_cases h : (u i).2 = some d
  · have hi' : i ∉ active u s d := by simp [active,h]
    have hj' : j ∉ active u s d := by simp [active,← he,h]
    rw [if_pos h, one_mul, erase_eq_of_notMem hi', erase_eq_of_notMem hj']
  have hi' : i ∈ active u s d := mem_filter.mpr ⟨hi,h⟩
  have hj' : j ∈ (active u s d).erase i :=
    mem_erase.mpr ⟨hji, mem_filter.mpr ⟨hj,by rw [← he]; exact h⟩⟩
  have hc : (active u s d).card = (((active u s d).erase i).erase j).card + 2 := by
    have h₁ := card_erase_add_one hi'
    have h₂ := card_erase_add_one hj'
    omega
  rw [if_neg h, hc, pairFactor_add_two, neg_one_mul]

theorem wick_rest (hi : i ∈ s) (hj : j ∈ s) (hji : j ≠ i) (h : Edge s u i j) :
    wick s u = maskSign (u i).2 * wick (rest s i j) u := by
  by_cases hp : Paired s u
  · rw [wick, wick, if_pos hp, if_pos ((edge_rest hi hj hji h).mp hp)]
    exact sign_rest hi hj hji h.1
  · rw [wick, wick, if_neg hp, if_neg (mt (edge_rest hi hj hji h).mpr hp), mul_zero]

end ToroidalQueens.Local
end

-- LocalWick
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]
variable {s : Finset (Fin m)} {i j : Fin m} {u v : Sample m n}

omit [NeZero n] in
private theorem wick_congr (h : ∀ k ∈ s, u k = v k) : wick s u = wick s v := by
  have hp : Paired s u ↔ Paired s v := by
    simp +contextual [Paired,h]
    exact forall_congr' fun i => forall_congr' fun _ =>
      exists_congr fun j => and_congr_right fun hj => by rw [h j hj]
  have ha (d : Dir) : active u s d = active v s d := by
    ext k
    simp +contextual [active,h]
  simp only [wick,hp,sign,ha]

private theorem touched_congr (h : ∀ k ∈ s, u k = v k) : touched u s = touched v s := by
  have hv (x : Cell n) : visible u s x = visible v s x := by
    unfold visible
    refine Finset.filter_congr fun d _ => ?_
    unfold labels
    exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj]
  simp only [touched,hv]

private def part (F : ℝ → ℝ) (s : Finset (Fin m)) (i j : Fin m) (u : Sample m n) : ℝ :=
  if Edge s u i j then F (wick s u) else 0

private theorem wick_parts (F : ℝ → ℝ) (hF : F 0 = 0) (hi : i ∈ s) (u : Sample m n) :
    F (wick s u) = ∑ j ∈ s.erase i, part F s i j u := by
  by_cases h : Paired s u
  · obtain ⟨j,hj,hji,he,hu⟩ := h i hi
    rw [sum_eq_single j]
    · exact (if_pos (edge_iff.mpr ⟨he,hu⟩)).symm
    · intro k hk hkj
      apply if_neg
      intro he'
      obtain ⟨hki,hk⟩ := mem_erase.mp hk
      exact hkj (hu k hk hki (by rw [he'.1]; exact hits_self _))
    · exact fun hn => (hn (mem_erase.mpr ⟨hji,hj⟩)).elim
  simp [part,wick,h,hF]

private theorem wick_part_update (F : ℝ → ℝ) (hi : i ∈ s) (hj : j ∈ s) (hji : j ≠ i)
    (u : Sample m n) (x y : Pick n) :
    part F s i j (update (update u i x) j y) =
      if x = y then
        if x.1 ∈ touched u (rest s i j) then 0
        else F (maskSign x.2 * wick (rest s i j) u)
      else 0 := by
  let v := update (update u i x) j y
  have hu (k : Fin m) (hk : k ∈ rest s i j) : v k = u k := by
    obtain ⟨_,hki,hkj⟩ := mem_rest.mp hk
    simp [v,hki,hkj]
  have he : part F s i j v =
      if Edge s v i j then F (maskSign (v i).2 * wick (rest s i j) v) else 0 := by
    by_cases h : Edge s v i j
    · rw [part, if_pos h, if_pos h, wick_rest hi hj hji h]
    · rw [part, if_neg h, if_neg h]
  have hv : v i = x := by simp [v,hji.symm]
  have hw : v j = y := by simp [v]
  change part F s i j v = _
  rw [he]
  simp only [Edge,hv,hw,touched_congr hu,wick_congr hu]
  split_ifs <;> simp_all

private theorem mask_sum (F : ℝ → ℝ) (a : ℝ) :
    (∑ t : Mask, F (maskSign t * a)) = F a + 4 * F (-a) := by
  simp [Fintype.sum_option, maskSign_none, maskSign_some, Dir, nsmul_eq_mul]

private theorem sum_compl (A : Finset (Cell n)) (z : ℝ) :
    (∑ x : Cell n, if x ∈ A then (0 : ℝ) else z) =
      ((n : ℝ)^2 - A.card) * z := by
  have h : (∑ x, if x ∈ A then z else (0 : ℝ)) = A.card * z := by
    rw [← sum_filter]
    simp [nsmul_eq_mul]
  have he : ∑ x : Cell n, (if x ∈ A then (0 : ℝ) else z) =
      ∑ x, (z - if x ∈ A then z else 0) := by
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [he, sum_sub_distrib, h, sum_const, card_univ, cell_card, nsmul_eq_mul,
    Nat.cast_pow, sub_mul]

private theorem part_average (F : ℝ → ℝ) (hi : i ∈ s) (hj : j ∈ s) (hji : j ≠ i)
    (u : Sample m n) :
    (∑ x : Pick n, ∑ y : Pick n, part F s i j (update (update u i x) j y)) =
      ((n : ℝ)^2 - (touched u (rest s i j)).card) *
        (F (wick (rest s i j) u) + 4*F (-wick (rest s i j) u)) := by
  simp only [wick_part_update F hi hj hji, sum_ite_eq, mem_univ, if_true]
  rw [Fintype.sum_prod_type, ← sum_compl]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ touched u (rest s i j)
  · simp [h]
  · simp only [if_neg h]
    exact mask_sum _ _

theorem wick_recurrence (n : ℕ) [NeZero n] (F : ℝ → ℝ) (hF : F 0 = 0) (hi : i ∈ s) :
    (Fintype.card (Pick n) : ℝ)^2 * (∑ u : Sample m n, F (wick s u)) =
      ∑ j ∈ s.erase i, ∑ u : Sample m n,
        ((n : ℝ)^2 - (touched u (rest s i j)).card) *
          (F (wick (rest s i j) u) + 4*F (-wick (rest s i j) u)) := by
  have h (u : Sample m n) := wick_parts F hF hi u
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_update_two (part F s i j) i j]
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  exact sum_congr rfl fun u _ => part_average F hi hj hji u

end ToroidalQueens.Local
end

-- LocalPairBound
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

private theorem obstruction_sum {I : Type} [Fintype I] {x d : I → ℝ} {B M : ℝ}
    (hB : 0 ≤ B) (hD : ∀ i, 0 ≤ d i ∧ d i ≤ B)
    (hX : (∑ i, |x i|) ≤ M) :
    |∑ i, d i * x i| ≤ B*M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hX hB)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hD i).1]
  exact mul_le_mul_of_nonneg_right (hD i).2 (abs_nonneg _)

theorem wick_step {I : Type} [Fintype I] (m n : ℝ) (x d : I → ℝ) (Y M : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (hD : ∀ i, 0 ≤ d i ∧ d i ≤ m*4*n)
    (hX : (∑ i, |x i|) ≤ M) (hY : |(∑ i, x i) - Y| * n ≤ M) :
    (∑ i, (n^2 - d i) * (|x i| + 4 * |-x i|)) ≤ (8+12*m)*M*n^2 ∧
    |(∑ i, (n^2 - d i) * (x i + 4 * (-x i))) - (-3)*Y*n^2| * n ≤
      (8+12*m)*M*n^2 := by
  constructor
  · calc
      _ ≤ ∑ i, 5*n^2*|x i| := by
        apply sum_le_sum
        intro i _
        rw [abs_neg]
        linarith [mul_nonneg (hD i).1 (abs_nonneg (x i))]
      _ = 5*n^2*(∑ i, |x i|) := (mul_sum _ _ _).symm
      _ ≤ 5*n^2*M := by gcongr
      _ ≤ _ := by linarith [mul_nonneg hM (sq_nonneg n), show 0 ≤ m*M*n^2 by positivity]
  · have hδ := obstruction_sum (B := m*4*n) (d := d) (by positivity)
      hD hX
    have he :
        (∑ i, (n^2 - d i) * (x i + 4 * (-x i))) - (-3)*Y*n^2 =
          (-3*n^2)*((∑ i, x i)-Y) + 3*∑ i, d i*x i := by
      have h (i : I) : (n^2 - d i) * (x i + 4 * (-x i)) =
          (-3*n^2)*x i + 3*(d i*x i) := by ring
      simp only [h, sum_add_distrib, ← mul_sum]
      ring
    rw [he]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hn).trans ?_
    rw [abs_mul, abs_mul (3 : ℝ), abs_of_nonpos (show -3*n^2 ≤ 0 by nlinarith),
      abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hY (sq_nonneg n),
      mul_le_mul_of_nonneg_right hδ hn, mul_nonneg hM (sq_nonneg n)]

theorem wick_fold {I : Type} (s : Finset I) (f g : I → ℝ) (n B Y : ℝ) (hn : 0 ≤ n)
    (h : ∀ i ∈ s, f i ≤ B ∧ |g i - Y| *n ≤ B) :
    (∑ i ∈ s, f i) ≤ s.card*B ∧ |(∑ i ∈ s, g i) - s.card*Y| *n ≤ s.card*B := by
  have hc (b : ℝ) : (s.card : ℝ)*b = ∑ _i ∈ s, b := by simp [nsmul_eq_mul]
  rw [hc, hc Y]
  constructor
  · exact sum_le_sum fun i hi => (h i hi).1
  · rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hn).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i hi => (h i hi).2

/-- A convenient common bound on the two induction constants. -/
def allowance (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => ((k : ℝ)+1)*(8+12*(m : ℝ))*allowance m k

theorem allowance_nonneg (m k : ℕ) : 0 ≤ allowance m k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [allowance]
  | one => simp [allowance]
  | more k ih _ => rw [allowance]; positivity

theorem pairMain_step {l : ℕ} (hl : 0 < l) :
    ((l-1 : ℕ) : ℝ)*(-3)*pairMain (l-2) = pairMain l := by
  match l with
  | 0 => omega
  | 1 => norm_num [pairMain_zero, pairMain_one]
  | k+2 =>
    rw [pairMain_add_two k, show k+2-1 = k+1 by omega, show k+2-2 = k by omega]
    push_cast
    ring

theorem allowance_step (m : ℕ) {l : ℕ} (hl : 0 < l) :
    ((l-1 : ℕ) : ℝ)*(8+12*(m : ℝ))*allowance m (l-2) ≤ allowance m l := by
  match l with
  | 0 => omega
  | 1 => norm_num [allowance]
  | k+2 =>
    rw [show k+2-1 = k+1 by omega, show k+2-2 = k by omega, allowance]
    push_cast
    exact le_rfl

end ToroidalQueens.Local
end

-- LocalWickEstimate
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

private def pairScale (n : ℕ) [NeZero n] (s : Finset (Fin m)) : ℝ :=
  (Fintype.card (Pick n) : ℝ)^(m-s.card) * (n : ℝ)^s.card

private theorem rest_card {s : Finset (Fin m)} {i j : Fin m} (hi : i ∈ s)
    (hj : j ∈ s.erase i) : (rest s i j).card + 2 = s.card := by
  unfold rest
  have h₁ := card_erase_add_one hj
  have h₂ := card_erase_add_one hi
  omega

private theorem rest_scale (n : ℕ) [NeZero n] {s : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ s) (hj : j ∈ s.erase i) :
    pairScale n (rest s i j)*(n : ℝ)^2 =
      (Fintype.card (Pick n) : ℝ)^2 * pairScale n s := by
  have hcard : s.card ≤ m := by simpa using card_le_univ s
  have h := rest_card hi hj
  unfold pairScale
  rw [show m-(rest s i j).card = 2+(m-s.card) by omega, pow_add, mul_assoc,
    mul_assoc, ← pow_add, h]

private def branch (n : ℕ) [NeZero n] (t : Finset (Fin m)) (F : ℝ → ℝ) : ℝ :=
  ∑ u : Sample m n,
    ((n : ℝ)^2 - (touched u t).card) * (F (wick t u) + 4 * F (-wick t u))

private def WickEstimate (n : ℕ) [NeZero n] (s : Finset (Fin m)) : Prop :=
  (∑ u : Sample m n, |wick s u|) ≤ allowance m s.card * pairScale n s ∧
  |(∑ u : Sample m n, wick s u) - pairMain s.card * pairScale n s| * n ≤
    allowance m s.card * pairScale n s

private theorem branch_estimate (hc : n.Coprime 2) {s : Finset (Fin m)} {i j : Fin m}
    (hi : i ∈ s) (hj : j ∈ s.erase i) (ht : WickEstimate n (rest s i j)) :
    let S := (Fintype.card (Pick n) : ℝ)^2 * pairScale n s
    let B := (8+12*(m : ℝ)) * allowance m (s.card-2) * S
    let Y := (-3) * pairMain (s.card-2) * S
    branch n (rest s i j) abs ≤ B ∧
    |branch n (rest s i j) id - Y| * n ≤ B := by
  let t := rest s i j
  have hcard : s.card-2 = t.card := by
    have h := rest_card hi hj
    change s.card-2 = (rest s i j).card
    omega
  have hd (u : Sample m n) :
      (0 : ℝ) ≤ (touched u t).card ∧ ((touched u t).card : ℝ) ≤ (m : ℝ)*4*n := by
    exact ⟨by positivity,by exact_mod_cast touched_card hc u t⟩
  have ha : 0 ≤ allowance m t.card * pairScale n t := by
    exact mul_nonneg (allowance_nonneg _ _) (by unfold pairScale; positivity)
  have h := wick_step (m : ℝ) (n : ℝ) (fun u : Sample m n => wick t u)
    (fun u => (touched u t).card) (pairMain t.card * pairScale n t)
    (allowance m t.card * pairScale n t) (by positivity) (by positivity) ha hd ht.1 ht.2
  dsimp only
  rw [hcard, ← rest_scale n hi hj]
  simpa only [branch, id_eq, t, mul_assoc] using h

private theorem estimate_empty (m n : ℕ) [NeZero n] :
    WickEstimate n (∅ : Finset (Fin m)) := by
  have hp (u : Sample m n) : Paired ∅ u := by simp [Paired]
  have hw (u : Sample m n) : wick ∅ u = 1 := by
    simp [wick,hp,sign,active,pairFactor]
  simp [WickEstimate, hw, pairScale, pairMain_zero, allowance, Sample]
  positivity

private theorem estimate_all (hc : n.Coprime 2) (s : Finset (Fin m)) : WickEstimate n s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with h | ⟨i,hi⟩
    · rw [h]
      exact estimate_empty _ _
    have hcard := card_pos.mpr ⟨i,hi⟩
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    have hp : 0 < (Fintype.card (Pick n) : ℝ)^2 := by rw [pick_card]; positivity
    let S := (Fintype.card (Pick n) : ℝ)^2 * pairScale n s
    let B := (8+12*(m : ℝ)) * allowance m (s.card-2) * S
    let Y := (-3) * pairMain (s.card-2) * S
    have hS : 0 ≤ S := by unfold S pairScale; positivity
    have hB : ((s.erase i).card : ℝ) * B ≤
        (Fintype.card (Pick n) : ℝ)^2 * (allowance m s.card * pairScale n s) := by
      rw [card_erase_of_mem hi]
      calc
        _ = ((s.card-1 : ℕ) : ℝ)*(8+12*(m : ℝ))*allowance m (s.card-2)*S := by
          unfold B
          ring
        _ ≤ allowance m s.card * S := mul_le_mul_of_nonneg_right (allowance_step m hcard) hS
        _ = _ := by unfold S; ring
    have hY : ((s.erase i).card : ℝ) * Y =
        (Fintype.card (Pick n) : ℝ)^2 * (pairMain s.card * pairScale n s) := by
      unfold Y
      rw [card_erase_of_mem hi, ← pairMain_step hcard]
      unfold S
      ring
    have ht := wick_fold (s.erase i) (fun j => branch n (rest s i j) abs)
      (fun j => branch n (rest s i j) id) (n : ℝ) B Y (by positivity) fun j hj =>
      branch_estimate hc hi hj (ih _ (Finset.ssubset_of_subset_of_ssubset
        (erase_subset j (s.erase i)) (erase_ssubset hi)))
    constructor
    · apply le_of_mul_le_mul_left _ hp
      rw [wick_recurrence n abs abs_zero hi]
      exact ht.1.trans hB
    · apply le_of_mul_le_mul_left _ hp
      have hmul (a : ℝ) :
          (Fintype.card (Pick n) : ℝ)^2 * |a| = |(Fintype.card (Pick n) : ℝ)^2 * a| := by
        rw [abs_mul, abs_of_pos hp]
      have hr := wick_recurrence n id rfl hi
      simp only [id_eq] at hr
      rw [← mul_assoc, hmul, mul_sub, hr, ← hY]
      exact ht.2.trans hB

theorem wick_estimate (hc : n.Coprime 2) (m : ℕ) :
    |(∑ u : Sample m n, wick univ u) - pairMain m * (n : ℝ)^m| * n ≤
      allowance m m * (n : ℝ)^m := by
  simpa [pairScale] using (estimate_all hc (univ : Finset (Fin m))).2

end ToroidalQueens.Local
end

-- LocalEstimates
noncomputable section
open Function Finset
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n] {r : ℝ}

theorem cap_eq (m n : ℕ) :
    (4^4 : ℝ)^m * (220 * (m : ℝ) * n)^m = cap m * (n : ℝ)^m := by
  unfold cap base
  rw [← mul_pow, ← mul_pow]
  congr 1
  ring

omit [NeZero n] in
theorem scale_choice (hm : 0 < m) (hn : 2 * (m : ℝ) * r^6 ≤ n) :
    ∃ q : ℝ, r^3 ≤ q ∧ 2*(m : ℝ)*q^2 = n := by
  have hp : 0 < 2*(m : ℝ) := by positivity
  let q := Real.sqrt ((n : ℝ)/(2*m))
  have hs : q^2 = (n : ℝ)/(2*m) := Real.sq_sqrt (by positivity)
  have hs' : (r^3)^2 ≤ q^2 := by
    rw [hs, ← pow_mul, le_div_iff₀ hp, mul_comm]
    exact hn
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨q,le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hq hs',?_⟩
  rw [hs, mul_div_cancel₀ _ hp.ne']

theorem sample_tail (hc : n.Coprime 2) (e : Fin m ↪ ZMod n) (hm : 0 < m)
    (hr : 1 ≤ r) (hrm : r^2 ≤ (m : ℝ)) (hn : 2 * (m : ℝ) * r^6 ≤ n) :
    r^m * |∑ u : Sample m n, value e u| ≤ cap m * (n : ℝ)^m := by
  obtain ⟨q,hq,hb⟩ := scale_choice hm hn
  have hq₁ : 1 ≤ q := (one_le_pow₀ hr).trans hq
  have hr₀ : 0 ≤ r := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [← cap_eq]
  refine aggregate (e := 2) hc hr hq hrm hb univ ?_ (value e) (by positivity)
    (fun u _ => value_bound e u hq₁ hb.le)
  intro u _
  rw [show 6*m+m = 7*m by omega]
  exact gains_sum_rep hc u

private theorem paired_error (hc : n.Coprime 2) (e : Fin m ↪ ZMod n)
    (hm : 0 < m) (hr : 1 ≤ r) {q : ℝ} (hq : r^3 ≤ q) (hb : 2*(m : ℝ)*q^2 = n) :
    r * (∑ u : Sample m n with Paired univ u, |value e u - wick univ u|) ≤
      4 * (cap m * (n : ℝ)^m) := by
  have hr₀ : 0 ≤ r := by linarith
  have hrm : r^0 ≤ (m : ℝ) := by rw [pow_zero]; exact_mod_cast (show 1 ≤ m from hm)
  have hrq : r ≤ q := by
    exact le_trans (by simpa only [pow_one] using
      (pow_le_pow_right₀ hr (show 1 ≤ 3 by decide))) hq
  have hsolos (u : Sample m n) (hu : Paired univ u) : solos u = 0 := by
    rw [solos_eq]
    exact sum_eq_zero fun d _ => by rw [couples_empty_singles (paired_couples hu d),card_empty]
  let A := univ.filter (fun u : Sample m n => Paired univ u)
  have hA (u) (_ : u ∈ A) :
      (6*m+0)*Fintype.card (Order m) ≤ 3*(∑ p, gains u p) + 0 * ∑ p, reps u p := by
    have h := gains_sum u
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    nlinarith
  let w := fun u : Sample m n => r * (value e u - wick univ u)
  have hw (u) (hu : u ∈ A) : |w u| * q^solos u ≤ 4*(4^4 : ℝ)^m := by
    have hp := (mem_filter.mp hu).2
    unfold w
    rw [hsolos u hp, pow_zero, mul_one, abs_mul, abs_of_nonneg hr₀, mul_comm]
    exact (mul_le_mul_of_nonneg_left hrq (abs_nonneg _)).trans
      (value_paired e (hr.trans hrq) hb.le hp)
  have h := aggregate (k := 0) hc hr hq hrm hb A hA w (by positivity) hw
  rw [pow_zero, one_mul, mul_assoc, cap_eq] at h
  simpa only [A, w, abs_mul, abs_of_nonneg hr₀, ← mul_sum] using h

private theorem unpaired_error (hc : n.Coprime 2) (e : Fin m ↪ ZMod n)
    (hm : 0 < m) (hr : 1 ≤ r) {q : ℝ} (hq : r^3 ≤ q) (hb : 2*(m : ℝ)*q^2 = n) :
    r * (∑ u : Sample m n with ¬Paired univ u, |value e u - wick univ u|) ≤
      cap m * (n : ℝ)^m := by
  have hq₁ : 1 ≤ q := (one_le_pow₀ hr).trans hq
  have hrm : r^0 ≤ (m : ℝ) := by rw [pow_zero]; exact_mod_cast (show 1 ≤ m from hm)
  let A := univ.filter (fun u : Sample m n => ¬Paired univ u)
  have hA (u) (hu : u ∈ A) :
      (6*m+1)*Fintype.card (Order m) ≤ 3*(∑ p, gains u p) + 0 * ∑ p, reps u p := by
    rw [zero_mul, add_zero]
    exact gains_sum_bad hc u (mem_filter.mp hu).2
  have hw (u) (hu : u ∈ A) :
      |value e u - wick univ u| * q ^ solos u ≤ (4^4 : ℝ)^m := by
    rw [wick, if_neg (mem_filter.mp hu).2, sub_zero]
    exact value_bound e u hq₁ hb.le
  have h := aggregate (k := 1) hc hr hq hrm hb A hA
    (fun u => value e u - wick univ u) (by positivity) hw
  rw [pow_one, cap_eq] at h
  exact h

def errConst (m : ℕ) : ℝ := 5 * cap m + allowance m m

theorem errConst_nonneg (m : ℕ) : 0 ≤ errConst m :=
  add_nonneg (mul_nonneg (by norm_num) (cap_nonneg m)) (allowance_nonneg _ _)

theorem sample_error (hc : n.Coprime 2) (e : Fin m ↪ ZMod n)
    (hm : 0 < m) (hr : 1 ≤ r) (hn : 2 * (m : ℝ) * r^6 ≤ n) :
    r * |(∑ u : Sample m n, value e u) - pairMain m * (n : ℝ)^m| ≤
      errConst m * (n : ℝ)^m := by
  have hr₀ : 0 ≤ r := by linarith
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hrn : r ≤ (n : ℝ) := by
    have h : r ≤ r^6 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hr (show 1 ≤ 6 by decide))
    nlinarith [mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ r^6 by positivity)]
  obtain ⟨q,hq,hb⟩ := scale_choice hm hn
  have hp := paired_error hc e hm hr hq hb
  have hu := unpaired_error hc e hm hr hq hb
  have h := add_le_add hp hu
  rw [← mul_add, sum_filter_add_sum_filter_not] at h
  have hw := wick_estimate hc m
  have hw' := (mul_le_mul_of_nonneg_right hrn (abs_nonneg
    ((∑ u : Sample m n, wick univ u) - pairMain m * (n : ℝ)^m)))
  rw [mul_comm (n : ℝ)] at hw'
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (∑ u : Sample m n, wick univ u) _) hr₀).trans ?_
  rw [mul_add, ← sum_sub_distrib]
  refine (add_le_add ((mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs _ _) hr₀).trans h) (hw'.trans hw)).trans_eq ?_
  unfold errConst
  ring

end ToroidalQueens.Local
end

-- LocalCenterAlgebra
noncomputable section
open Finset

namespace ToroidalQueens.Local

variable {R : Type} [CommRing R]

private theorem four_factors (Y M : Fin 4 → R) :
    (Y 0 + M 0) * (Y 1 + M 1) * (Y 2 + M 2) * (Y 3 + M 3) =
      (∏ d, M d) +
      (∑ t : Option (Fin 4), ∏ d, if t = some d then M d else Y d) +
      Y 0 * (M 1 * M 2 * M 3) + Y 1 * (M 0 * M 2 * M 3) +
      Y 2 * (M 0 * M 1 * M 3) + Y 3 * (M 0 * M 1 * M 2) +
      Y 0 * Y 1 * (M 2 * M 3) + Y 0 * Y 2 * (M 1 * M 3) +
      Y 0 * Y 3 * (M 1 * M 2) + Y 1 * Y 2 * (M 0 * M 3) +
      Y 1 * Y 3 * (M 0 * M 2) + Y 2 * Y 3 * (M 0 * M 1) := by
  simp [Fintype.sum_option, Fin.sum_univ_four, Fin.prod_univ_four, Fin.reduceEq]

  ring

theorem centered_product_sum {A : Type} [Fintype A] (Y : A → Fin 4 → R) (M : Fin 4 → R)
    (hs : ∀ d, (∑ p, Y p d) = 0) (hp : ∀ d e, d ≠ e → (∑ p, Y p d * Y p e) = 0) :
    (∑ p, (Y p 0 + M 0) * (Y p 1 + M 1) * (Y p 2 + M 2) * (Y p 3 + M 3)) -
      (Fintype.card A : R) * (∏ d, M d) =
      ∑ p, ∑ t : Option (Fin 4), ∏ d, if t = some d then M d else Y p d := by
  simp only [four_factors, sum_add_distrib, ← sum_mul, hs,
    hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide),
    hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide),
    sum_const, card_univ, nsmul_eq_mul, zero_mul, add_zero, add_sub_cancel_left]

end ToroidalQueens.Local
end

-- LocalExtraction
noncomputable section
open Function Finset MvPolynomial
open scoped Classical

namespace ToroidalQueens.Local

variable {n : ℕ} [NeZero n]

/-- A linear form with the counting measure divided by n. -/
def lin (d : Dir) (w : ZMod n → ℝ) : Poly n :=
  ∑ y, monomial (Finsupp.single (d,y) 1) ((w y : ℂ) / n)

def plane (d : Dir) (w : ZMod n → ZMod n → ℝ) : Poly n :=
  ∏ i, lin d (w i)

private def exponent (d : Dir) (v : ZMod n → ZMod n) : Label (ZMod n) →₀ ℕ :=
  ∑ i, Finsupp.single (d,v i) 1

omit [NeZero n] in
private theorem prod_monomial' {I : Type} (s : Finset I)
    (u : I → (Label (ZMod n) →₀ ℕ)) (a : I → ℂ) :
    (∏ i ∈ s, monomial (u i) (a i)) = monomial (∑ i ∈ s, u i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, ih, sum_insert hi, prod_insert hi, monomial_mul]

private theorem plane_sum (d : Dir) (w : ZMod n → ZMod n → ℝ) :
    plane d w = ∑ v : ZMod n → ZMod n,
      monomial (exponent d v) (↑((∏ i, w i (v i)) / (n : ℝ)^n) : ℂ) := by
  unfold plane lin
  rw [Fintype.prod_sum (fun (i y : ZMod n) =>
    monomial (Finsupp.single (d,y) 1) ((w i y : ℂ) / n))]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_monomial']
  simp only [exponent, prod_div_distrib, prod_const, card_univ, ZMod.card]
  push_cast
  rfl

private theorem exponent_iff (v : Dir → ZMod n → ZMod n) :
    (∑ d, exponent d (v d)) = squarefree (ZMod n) ↔ ∀ d, Bijective (v d) := by
  have h (d : Dir) (y : ZMod n) :
      (∑ e, exponent e (v e)) (d,y) = ∑ i, if v d i = y then 1 else 0 := by
    rw [Finsupp.finsetSum_apply, sum_eq_single d]
    · simp [exponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
    · intro e _ he
      simp [exponent, Finsupp.finsetSum_apply, he]
    · simp
  constructor
  · intro he d
    apply Finite.surjective_iff_bijective.mp
    intro y
    by_contra hy
    have hv : ∀ i, v d i ≠ y := fun i hi => hy ⟨i,hi⟩
    have hz : (∑ e, exponent e (v e)) (d,y) = 0 := by simp [h, hv]
    rw [he] at hz
    exact one_ne_zero hz
  · intro hv
    ext ⟨d,y⟩
    rw [h, (hv d).sum_comp (fun x => if x = y then (1 : ℕ) else 0)]
    simp [squarefree]

private theorem sum_bijections (g : (ZMod n → ZMod n) → ℂ) :
    (∑ v, if Bijective v then g v else 0) = ∑ π : Equiv.Perm (ZMod n), g π := by
  rw [← sum_filter]
  refine sum_bij (fun v hv => Equiv.ofBijective v (mem_filter.mp hv).2) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => funext fun i => congrArg (fun e : Equiv.Perm (ZMod n) => e i) h
  · intro π _
    exact ⟨π,mem_filter.mpr ⟨mem_univ _,π.bijective⟩,Equiv.ext fun _ => rfl⟩
  · exact fun _ _ => rfl

theorem coeff_planes (w : Dir → ZMod n → ZMod n → ℝ) :
    coeff (squarefree (ZMod n)) (∏ d, plane d (w d)) =
      ∏ d, (↑((∑ π : Equiv.Perm (ZMod n), ∏ i, w d i (π i)) / (n : ℝ)^n) : ℂ) := by
  let a (d : Dir) (v : ZMod n → ZMod n) : ℂ :=
    ↑((∏ i, w d i (v i)) / (n : ℝ)^n)
  have h (d : Dir) : (↑((∑ π : Equiv.Perm (ZMod n), ∏ i, w d i (π i)) / (n : ℝ)^n) : ℂ) =
      ∑ v, if Bijective v then a d v else 0 := by
    rw [sum_bijections, sum_div, Complex.ofReal_sum]
  simp_rw [plane_sum, h]
  rw [Fintype.prod_sum (fun d v => monomial (exponent d v) (a d v)),
    Fintype.prod_sum (fun d v => if Bijective v then a d v else 0), coeff_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_monomial', coeff_monomial]
  simp only [exponent_iff]
  split_ifs with hv
  · exact prod_congr rfl fun d _ => (if_pos (hv d)).symm
  · push Not at hv
    obtain ⟨d,hd⟩ := hv
    exact (prod_eq_zero (mem_univ d) (if_neg hd)).symm

end ToroidalQueens.Local
end

-- LocalCenter
noncomputable section
open Function Finset MvPolynomial
open scoped Classical

namespace ToroidalQueens.Local

variable {n : ℕ} [NeZero n]

def mean (n : ℕ) [NeZero n] (d : Dir) : Poly n := lin d (fun _ => 1)

def centered (d : Dir) (x : ZMod n) : Poly n := lin d (fun y => atom y x)

theorem mean_eq (n : ℕ) [NeZero n] (d : Dir) :
    mean n d = C ((n : ℂ)⁻¹) * ∑ x : ZMod n, X (d,x) := by
  simp only [mean, lin, Complex.ofReal_one, one_div, mul_sum, C_mul_X_eq_monomial]

theorem centered_eq (d : Dir) (x : ZMod n) :
    centered d x = X (d,x) - mean n d := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h (y : ZMod n) :
      (atom y x : ℂ) / n = (if y = x then 1 else 0) - ((1 : ℝ) : ℂ) / (n : ℂ) := by
    by_cases h : y = x <;> simp [atom, h, sub_div, hn, neg_div]
  simp only [centered, mean, lin, h, map_sub, sum_sub_distrib]
  congr 1
  rw [sum_eq_single x]
  · simp [X]
  · exact fun y _ hy => by simp [hy]
  · simp

theorem centered_sum (n : ℕ) [NeZero n] (d : Dir) :
    (∑ x : ZMod n, centered d x) = 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [centered_eq, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mean_eq, ← mul_assoc]
  rw [← map_natCast (C : ℂ →+* Poly n), ← map_mul, mul_inv_cancel₀ hn,
    map_one, one_mul, sub_self]

theorem flat_eq (n : ℕ) [NeZero n] :
    flat n = C ((n : ℂ)^2) * ∏ d, mean n d := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [flat, mean_eq, prod_mul_distrib, prod_const, card_univ, Dir, Fintype.card_fin,
    ← map_pow, ← mul_assoc, ← map_mul]
  have h : ((n : ℂ)^2)⁻¹ = (n : ℂ)^2 * (n : ℂ)⁻¹^4 := by
    field_simp

  rw [h]

def activity (u : Pick n) (d : Dir) (y : ZMod n) : ℝ :=
  if u.2 = some d then 1 else atom y (lab d u.1)

def piece (u : Pick n) : Poly n := ∏ d, lin d (activity u d)

private theorem lin_activity (u : Pick n) (d : Dir) :
    lin d (activity u d) =
      if u.2 = some d then mean n d else centered d (lab d u.1) := by
  by_cases h : u.2 = some d
  · rw [if_pos h, mean]
    apply congrArg (lin d)
    funext y
    rw [activity, if_pos h]
  · rw [if_neg h, centered]
    apply congrArg (lin d)
    funext y
    rw [activity, if_neg h]

theorem board_sub_flat (hc : n.Coprime 2) :
    boardPolynomial ℂ (ZMod n) - flat n = ∑ u : Pick n, piece u := by
  let Y (p : Cell n) (d : Dir) := centered d (lab d p)
  have hS (d : Dir) : (∑ p : Cell n, Y p d) = 0 := by
    unfold Y
    rw [lab_sum hc d (centered d), centered_sum, smul_zero]
  have hP (d e : Dir) (hne : d ≠ e) : (∑ p : Cell n, Y p d * Y p e) = 0 := by
    unfold Y
    rw [lab_sum₂ hc hne (centered d) (centered e), centered_sum, zero_mul]
  have hB : boardPolynomial ℂ (ZMod n) = ∑ p : Cell n,
      (Y p 0 + mean n 0) * (Y p 1 + mean n 1) * (Y p 2 + mean n 2) *
        (Y p 3 + mean n 3) := by
    simp only [Y, centered_eq, sub_add_cancel]
    exact (Fintype.sum_prod_type (fun p : Cell n => cellMonomial ℂ p.1 p.2)).symm
  have hcard : (Fintype.card (Cell n) : Poly n) = C ((n : ℂ)^2) := by
    rw [cell_card, ← map_natCast (C : ℂ →+* Poly n), Nat.cast_pow]
  rw [hB, Fintype.sum_prod_type (fun u : Pick n => piece u), flat_eq, ← hcard]
  simp only [piece, lin_activity]
  exact centered_product_sum Y (mean n) hS hP

end ToroidalQueens.Local
end

-- LocalExpansion
noncomputable section
open Function Finset MvPolynomial
open scoped Classical

namespace ToroidalQueens.Local

variable {m n : ℕ} [NeZero n]

def decomp (h : m ≤ n) : Fin m ⊕ Fin (n-m) ≃ ZMod n :=
  Fintype.equivOfCardEq (by simp [ZMod.card, Nat.add_sub_of_le h])

def rows (h : m ≤ n) : Fin m ↪ ZMod n :=
  ⟨fun i => decomp h (Sum.inl i), (decomp h).injective.comp Sum.inl_injective⟩

def term (n m : ℕ) [NeZero n] : ℝ :=
  if h : m ≤ n then (n.choose m : ℝ) *
    (∑ u : Fin m → Pick n, value (rows h) u) / (n : ℝ)^(2*m) else 0

private def padded (h : m ≤ n) (u : Fin m → Pick n) (d : Dir)
    (i : ZMod n) : ZMod n → ℝ :=
  Sum.elim (fun k => activity (u k) d) (fun _ _ => 1) ((decomp h).symm i)

private theorem padded_product (h : m ≤ n) (u : Fin m → Pick n) :
    (∏ d, plane d (padded h u d)) =
      (∏ d, mean n d) ^ (n-m) * ∏ i, piece (u i) := by
  have hl (d : Dir) :
      plane d (padded h u d) = mean n d ^ (n-m) * ∏ i, lin d (activity (u i) d) := by
    rw [plane, ← (decomp h).prod_comp, Fintype.prod_sum_type, mul_comm]
    simp [padded, mean]
  simp only [hl, prod_mul_distrib, ← prod_pow, piece]
  congr 1
  exact prod_comm

private theorem padded_average (h : m ≤ n) (u : Fin m → Pick n) (d : Dir) :
    (∑ π : Equiv.Perm (ZMod n), ∏ i, padded h u d i (π i)) / (n : ℝ)^n =
      density n * moment (rows h) (active u univ d) (labels u d) := by
  have hp (π : Equiv.Perm (ZMod n)) :
      (∏ i, padded h u d i (π i)) =
        ∏ i ∈ active u univ d, atom (π (rows h i)) (labels u d i) := by
    rw [← (decomp h).prod_comp, Fintype.prod_sum_type]
    simp [padded, active, prod_filter, activity, rows, labels]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [hp, density, moment]
  field_simp

private theorem coeff_padded (h : m ≤ n) (u : Fin m → Pick n) :
    coeff (squarefree (ZMod n)) ((∏ d, mean n d) ^ (n-m) * ∏ i, piece (u i)) =
      ↑(density n ^ 4 * value (rows h) u) := by
  rw [← padded_product h u, coeff_planes]
  simp only [padded_average, value, Complex.ofReal_mul, prod_mul_distrib, prod_const,
    card_univ, Dir, Fintype.card_fin, Complex.ofReal_pow, Complex.ofReal_prod]

private theorem expansion (hc : n.Coprime 2) (m : ℕ) :
    C (↑(n.choose m) : ℂ) * flat n ^ (n-m) *
        (boardPolynomial ℂ (ZMod n) - flat n) ^ m =
      C ((n.choose m : ℂ) * (n : ℂ)^(2*(n-m))) *
        ∑ u : Fin m → Pick n, ((∏ d, mean n d) ^ (n-m) * ∏ i, piece (u i)) := by
  have he : (boardPolynomial ℂ (ZMod n) - flat n) ^ m =
      ∑ u : Fin m → Pick n, ∏ i, piece (u i) := by
    rw [board_sub_flat hc, ← Fintype.prod_sum (fun (_ : Fin m) (u : Pick n) => piece u)]
    simp
  rw [he, flat_eq, mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul, mul_assoc,
    ← mul_sum]

theorem term_eq (hc : n.Coprime 2) (h : m ≤ n) :
    functional (C (↑(n.choose m) : ℂ) * flat n ^ (n-m) *
      (boardPolynomial ℂ (ZMod n) - flat n) ^ m) = ↑(density n ^ 4 * term n m) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hp : (n : ℂ)^(2*n) = (n : ℂ)^(2*(n-m)) * (n : ℂ)^(2*m) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel h]
  rw [expansion hc, functional, coeff_C_mul, coeff_sum, term, dif_pos h, hp]
  simp only [coeff_padded h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum, ← mul_sum]
  field_simp

theorem local_identity (hc : n.Coprime 2) (h : m ≤ n) :
    functional (localPolynomial n m) / (localScale n : ℂ) =
      ↑((∑ k ∈ range (m+1), term n k) / Real.exp (-(3 : ℝ) / 2)) := by
  have hs (k : ℕ) (hk : k ∈ range (m+1)) :=
    term_eq hc ((Nat.le_of_lt_succ (mem_range.mp hk)).trans h)
  simp only [functional] at hs
  rw [functional, localPolynomial, coeff_sum, sum_div, sum_congr rfl hs]
  have hd : density n ≠ 0 :=
    div_ne_zero (by exact_mod_cast (Nat.factorial_pos n).ne')
      (pow_ne_zero _ (by exact_mod_cast NeZero.ne n))
  rw [← Complex.ofReal_sum, ← mul_sum, ← Complex.ofReal_div, localScale,
    mul_comm (Real.exp (-(3 : ℝ) / 2)), mul_div_mul_left _ _ (pow_ne_zero 4 hd)]

end ToroidalQueens.Local
end

-- LocalSeries
noncomputable section
open Function Finset Filter
open scoped Classical Topology

namespace ToroidalQueens.Local

def coefficient (m : ℕ) : ℝ := pairMain m / (m.factorial : ℝ)

theorem coefficient_even (k : ℕ) :
    coefficient (2*k) = (-(3 : ℝ)/2)^k / (k.factorial : ℝ) := by
  induction k with
  | zero => norm_num [coefficient,pairMain_zero]
  | succ k ih =>
    have h (k : ℕ) :
        coefficient (2*k+2) = (-(3 : ℝ)/2) * coefficient (2*k) / ((k : ℝ)+1) := by
      have hf : ((2*k).factorial : ℝ) ≠ 0 := by positivity
      unfold coefficient
      rw [pairMain_add_two (2*k), Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k)]
      push_cast
      field_simp
      ring
    rw [Nat.mul_succ, h, ih, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp

theorem coefficient_odd (k : ℕ) : coefficient (2*k+1) = 0 := by
  have h (k : ℕ) : pairMain (2*k+1) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pairMain_add_two (2*k+1), ih, mul_zero]
  simp [coefficient,h]

theorem coefficient_sum : (∑' m, coefficient m) = Real.exp (-(3 : ℝ) / 2) := by
  have he : HasSum (fun k => coefficient (2*k)) (Real.exp (-(3 : ℝ) / 2)) := by
    simp only [coefficient_even, Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ho : HasSum (fun k => coefficient (2*k+1)) 0 := by
    simp only [coefficient_odd]
    exact hasSum_zero
  simpa only [add_zero] using (HasSum.even_add_odd (f := coefficient) he ho).tsum_eq

end ToroidalQueens.Local
end

-- LocalChoose
noncomputable section
open Function Finset Filter
open scoped Classical Topology

namespace ToroidalQueens.Local

abbrev OddOrder := {n : ℕ // 0 < n ∧ n.Coprime 2}

instance (N : OddOrder) : NeZero N.val := ⟨N.property.1.ne'⟩

def growing : Filter OddOrder := Filter.comap Subtype.val atTop

theorem grows : Tendsto (fun N : OddOrder => N.val) growing atTop := tendsto_comap

theorem eventually_real (b : ℝ) : ∀ᶠ N in growing, b ≤ (N.val : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [grows.eventually (eventually_ge_atTop k)] with N hN
  exact hk.le.trans (by exact_mod_cast hN)

def chooseRatio (n m : ℕ) : ℝ := (n.choose m : ℝ) / (n : ℝ)^m

theorem chooseRatio_nonneg (n m : ℕ) : 0 ≤ chooseRatio n m := by
  unfold chooseRatio
  positivity

theorem chooseRatio_le {n : ℕ} (hn : 0 < n) (m : ℕ) :
    chooseRatio n m ≤ 1 / (m.factorial : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold chooseRatio
  calc
    _ ≤ ((n : ℝ)^m / m.factorial) / (n : ℝ)^m :=
      div_le_div_of_nonneg_right (Nat.choose_le_pow_div m n) (by positivity)
    _ = _ := by rw [div_right_comm, div_self (pow_ne_zero _ hn')]

theorem chooseRatio_limit (m : ℕ) :
    Tendsto (fun n => chooseRatio n m) atTop (𝓝 (1 / (m.factorial : ℝ))) := by
  let f : ℕ → ℝ := fun n => 1 + (1-(m : ℝ)) / n
  have hf : Tendsto f atTop (𝓝 1) := by
    have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [add_zero] using h₁.add (tendsto_const_div_atTop_nhds_zero_nat (1-(m : ℝ)))
  have ht : Tendsto (fun n => f n ^ m / (m.factorial : ℝ)) atTop
      (𝓝 (1 / (m.factorial : ℝ))) := by
    simpa only [one_pow] using (hf.pow m).div_const (m.factorial : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (m+1)] with n hn
    have hp : 0 < n := by omega
    have h : f n = ((↑(n+1-m : ℕ) : ℝ) / n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      unfold f
      field_simp
      ring
    rw [h, div_pow, div_right_comm, chooseRatio]
    exact div_le_div_of_nonneg_right (Nat.pow_le_choose m n) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact chooseRatio_le hn m

end ToroidalQueens.Local
end

-- LocalSummation
noncomputable section
open Function Finset Filter
open scoped Classical Topology

namespace ToroidalQueens.Local

def cut (δ : ℝ) (N : OddOrder) : ℕ := ⌊δ * (N.val : ℝ)⌋₊

theorem eventually_cut {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ N in growing, m ≤ cut δ N := by
  filter_upwards [eventually_real (m / δ)] with N h
  exact Nat.le_floor ((div_le_iff₀' hδ).mp h)

theorem summed_limit {δ C : ℝ} (R : ℕ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (f : OddOrder → ℕ → ℝ)
    (hlim : ∀ m, Tendsto (fun N => f N m) growing (𝓝 (coefficient m)))
    (hbasic : ∀ N m, m ≤ cut δ N → |f N m| ≤ C^m)
    (hgeo : ∀ N m, m ≤ cut δ N → R ≤ m → |f N m| ≤ (1/2 : ℝ)^m) :
    Tendsto (fun N => ∑ m ∈ range (cut δ N + 1), f N m) growing
      (𝓝 (Real.exp (-(3 : ℝ)/2))) := by
  let g := fun N m => if m ≤ cut δ N then f N m else 0
  let b := fun m : ℕ => (if m < R then C^m else 0) + (1/2 : ℝ)^m
  have hb : Summable b := by
    have h₁ : Summable (fun m : ℕ => if m < R then C^m else 0) := by
      apply summable_of_ne_finset_zero (s := range R)
      exact fun m hm => if_neg (mt mem_range.mpr hm)
    exact h₁.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hg (m : ℕ) : Tendsto (fun N => g N m) growing (𝓝 (coefficient m)) := by
    refine (hlim m).congr' ?_
    filter_upwards [eventually_cut hδ m] with N hN
    exact (if_pos hN).symm
  have hbound (N : OddOrder) (m : ℕ) : ‖g N m‖ ≤ b m := by
    rw [Real.norm_eq_abs]
    unfold g b
    by_cases hm : m ≤ cut δ N
    · rw [if_pos hm]
      by_cases hl : m < R
      · rw [if_pos hl]
        exact (hbasic N m hm).trans (le_add_of_nonneg_right (by positivity))
      · rw [if_neg hl, zero_add]
        exact hgeo N m hm (le_of_not_gt hl)
    · rw [if_neg hm,abs_zero]
      split_ifs <;> positivity
  have ht := tendsto_tsum_of_dominated_convergence (f := g) (g := coefficient)
    hb hg (Eventually.of_forall hbound)
  rw [coefficient_sum] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  have hs : (∑' m, g N m) = ∑ m ∈ range (cut δ N + 1), g N m := by
    apply tsum_eq_sum
    intro m hm
    exact if_neg (fun h => hm (mem_range.mpr (Nat.lt_succ_of_le h)))
  refine hs.trans (sum_congr rfl fun m hm => ?_)
  exact if_pos (Nat.le_of_lt_succ (mem_range.mp hm))

end ToroidalQueens.Local
end

-- LocalRatios
noncomputable section
open Function Finset Filter
open scoped Classical Topology

namespace ToroidalQueens.Local

def envelope : ℝ := base * Real.exp 1

def slope : ℝ := 2 * envelope

def width : ℝ := 1 / (2 * slope^6)

theorem envelope_nonneg : 0 ≤ envelope := by unfold envelope base; positivity

theorem slope_ge : 1 ≤ slope := by
  unfold slope envelope base
  linarith [Real.add_one_le_exp 1]

theorem width_pos : 0 < width := by
  have hs : 0 < slope := lt_of_lt_of_le zero_lt_one slope_ge
  unfold width
  positivity

theorem cap_bound (m : ℕ) :
    cap m / (m.factorial : ℝ) ≤ envelope^m := by
  have he : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  unfold cap envelope
  rw [mul_pow, mul_pow, mul_div_assoc, ← he]
  exact mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m) (by unfold base; positivity)

variable {m n : ℕ} {r δ : ℝ}

theorem normalized_bound (hn : 0 < n) (hr : 0 < r) (x : ℝ)
    (h : r^m * |x| ≤ cap m * (n : ℝ)^m) :
    |chooseRatio n m * (x/(n : ℝ)^m)| ≤ (envelope/r)^m := by
  have hn' : 0 < (n : ℝ)^m := by positivity
  have hr' : 0 < r^m := pow_pos hr m
  have hw : |x| / (n : ℝ)^m ≤ cap m / r^m := by
    rw [div_le_div_iff₀ hn' hr', mul_comm]
    exact h
  rw [abs_mul, abs_of_nonneg (chooseRatio_nonneg _ _), abs_div, abs_of_pos hn', div_pow]
  calc
    _ ≤ 1 / (m.factorial : ℝ) * (cap m / r^m) :=
      mul_le_mul (chooseRatio_le hn m) hw (by positivity) (by positivity)
    _ = cap m / (m.factorial : ℝ) / r^m := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (cap_bound m) hr'.le

theorem cut_size (hδ : 0 < δ) (hd : δ ≤ width) (N : OddOrder) (hm : m ≤ cut δ N) :
    2 * (m : ℝ) * slope^6 ≤ (N.val : ℝ) := by
  have hs : 0 < slope := lt_of_lt_of_le zero_lt_one slope_ge
  have hm' : (m : ℝ) ≤ (N.val : ℝ) / (2 * slope^6) := by
    calc
      _ ≤ (↑⌊δ * (N.val : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
      _ ≤ δ * (N.val : ℝ) := Nat.floor_le (by positivity)
      _ ≤ width * (N.val : ℝ) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by unfold width; ring
  rw [le_div_iff₀ (by positivity)] at hm'
  linarith

theorem cut_small (hδ : 0 < δ) (hd : δ ≤ width) (N : OddOrder) (hm : m ≤ cut δ N) :
    2 * (m : ℝ) * (1 : ℝ)^6 ≤ (N.val : ℝ) := by
  refine le_trans ?_ (cut_size hδ hd N hm)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ zero_le_one slope_ge _) (by positivity)

theorem cut_le (hδ : 0 < δ) (hd : δ ≤ width) (N : OddOrder) (hm : m ≤ cut δ N) :
    m ≤ N.val := by
  have h := cut_small hδ hd N hm
  have h' : (m : ℝ) ≤ (N.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast h'

theorem envelope_div : envelope/slope = 1/2 := by
  have h : envelope ≠ 0 := by unfold envelope base; positivity
  unfold slope
  field_simp

end ToroidalQueens.Local
end

-- LocalLimit
noncomputable section
open Function Finset Filter
open scoped Classical Topology

namespace ToroidalQueens.Local

def scaledRows (N : OddOrder) (m : ℕ) : ℝ :=
  if h : m ≤ N.val then
    (∑ u : Sample m N.val, value (rows h) u) / (N.val : ℝ)^m else 0

theorem term_factor (N : OddOrder) (m : ℕ) :
    term N.val m = chooseRatio N.val m * scaledRows N m := by
  by_cases h : m ≤ N.val
  · rw [term, chooseRatio, scaledRows, dif_pos h, dif_pos h,
      Nat.mul_comm 2 m, pow_mul, sq, div_mul_div_comm]
  · simp [term, scaledRows, h]

theorem scaledRows_zero (N : OddOrder) : scaledRows N 0 = 1 := by
  have h0 : 0 ≤ N.val := Nat.zero_le _
  have h (u : Sample 0 N.val) : value (rows h0) u = 1 := by
    have ha (d : Dir) : active u univ d = ∅ := by
      exact eq_empty_of_forall_notMem fun i => Fin.elim0 i
    unfold value
    exact prod_eq_one fun d _ => by rw [ha, moment_empty]
  rw [scaledRows, dif_pos h0]
  simp [h, Sample]

private theorem scaled_error {m : ℕ} {r : ℝ} (hm : 0 < m) (hr : 1 ≤ r) (N : OddOrder)
    (h : m ≤ N.val) (hn : 2 * (m : ℝ) * r^6 ≤ (N.val : ℝ)) :
    r * |scaledRows N m - pairMain m| ≤ errConst m := by
  have hp : 0 < (N.val : ℝ)^m := pow_pos (by exact_mod_cast N.property.1) _
  have he (x : ℝ) :
      x/(N.val : ℝ)^m - pairMain m = (x - pairMain m*(N.val : ℝ)^m)/(N.val : ℝ)^m := by
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
  rw [scaledRows, dif_pos h, he, abs_div, abs_of_pos hp, ← mul_div_assoc, div_le_iff₀ hp]
  exact sample_error N.property.2 (rows h) hm hr hn

theorem scaledRows_limit (m : ℕ) :
    Tendsto (fun N => scaledRows N m) growing (𝓝 (pairMain m)) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · simp only [h,scaledRows_zero,pairMain_zero]
    exact tendsto_const_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (errConst m / ε)
  let r := (k : ℝ)+1
  have hr : 1 ≤ r := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : errConst m < r*ε := (div_lt_iff₀ hε).mp (by unfold r; linarith)
  filter_upwards [grows.eventually (eventually_ge_atTop m),
    eventually_real (2 * (m : ℝ) * r^6)] with N hN hN'
  rw [Real.dist_eq]
  have hb := (scaled_error hm hr N hN hN').trans_lt he
  exact lt_of_mul_lt_mul_left hb (by linarith)

theorem term_limit (m : ℕ) :
    Tendsto (fun N : OddOrder => term N.val m) growing (𝓝 (coefficient m)) := by
  have ht := ((chooseRatio_limit m).comp grows).mul (scaledRows_limit m)
  simp only [term_factor, coefficient, comp_def, one_div, inv_mul_eq_div] at ht ⊢
  exact ht

private theorem term_bound {m : ℕ} {r : ℝ} (N : OddOrder)
    (hm : 0 < m) (hr : 1 ≤ r) (h : m ≤ N.val)
    (hrm : r^2 ≤ (m : ℝ)) (hn : 2*(m : ℝ)*r^6 ≤ (N.val : ℝ)) :
    |term N.val m| ≤ (envelope/r)^m := by
  rw [term_factor, scaledRows, dif_pos h]
  exact normalized_bound N.property.1 (by linarith) _
    (sample_tail N.property.2 (rows h) hm hr hrm hn)

theorem term_sum {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ width) :
    Tendsto (fun N : OddOrder => ∑ m ∈ range (cut δ N + 1), term N.val m) growing
      (𝓝 (Real.exp (-(3 : ℝ)/2))) := by
  obtain ⟨R,hR⟩ := exists_nat_gt (slope^2)
  refine summed_limit R hδ envelope_nonneg (fun N k => term N.val k) term_limit ?_ ?_
  · intro N m h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [term_factor, scaledRows_zero, chooseRatio]
    have hr : (1 : ℝ)^2 ≤ m := by rw [one_pow]; exact_mod_cast (show 1 ≤ m from hm)
    simpa only [div_one] using term_bound N hm le_rfl
      (cut_le hδ hd N h) hr (cut_small hδ hd N h)
  · intro N m h hm
    have hr : slope^2 ≤ (m : ℝ) := hR.le.trans (by exact_mod_cast hm)
    have hm' : 0 < m := by
      have h₁ := (one_le_pow₀ slope_ge).trans hr
      exact (show 1 ≤ m by exact_mod_cast h₁)
    simpa only [envelope_div] using term_bound N hm' slope_ge
      (cut_le hδ hd N h) hr (cut_size hδ hd N h)

theorem scaled_limit {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ width) :
    Tendsto (fun N : OddOrder =>
      (∑ m ∈ range (cut δ N + 1), term N.val m) / Real.exp (-(3 : ℝ)/2))
      growing (𝓝 1) := by
  have h := (term_sum hδ hd).div_const (Real.exp (-(3 : ℝ)/2))
  rw [div_self (Real.exp_pos _).ne'] at h
  exact h

end ToroidalQueens.Local

namespace ToroidalQueens

open Local

/-- The local polynomial contributes one copy of the local scale, with
    relative error tending to zero at each sufficiently small fixed cutoff. -/
theorem local_limit : LocalLimit := by
  refine ⟨width,width_pos,fun δ hδ hd ε hε => ?_⟩
  have he := Metric.tendsto_nhds.mp (scaled_limit hδ hd) ε hε
  rw [growing, eventually_comap] at he
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  refine ⟨M,?_⟩
  intro n inst hn hc
  let N : OddOrder := ⟨n,Nat.pos_of_ne_zero (NeZero.ne n),coprime_two hc⟩
  have hk : ⌊δ * (n : ℝ)⌋₊ ≤ n := cut_le hδ hd N le_rfl
  have h := hM n hn N rfl
  rw [Real.dist_eq] at h
  rw [local_identity (coprime_two hc) hk, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact h

end ToroidalQueens
end

-- PointwiseSlot
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n]

def mass (f : ZMod n → ℂ) : ℝ := (Real.sqrt (n:ℝ))⁻¹ * ∑ x, ‖f x‖

def distFlat (f : ZMod n → ℂ) : ℝ := ∑ x, (‖f x‖ - (Real.sqrt (n:ℝ))⁻¹)^2

theorem distFlat_nonneg (f : ZMod n → ℂ) : 0 ≤ distFlat f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem mass_unit (f : ZMod n → ℂ) (hf : energy f = 1) :
    mass f = 1 - distFlat f / 2 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht : (n:ℝ) * (Real.sqrt (n:ℝ))⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_inv_cancel₀ hn]
  have he : distFlat f = energy f - 2 * mass f + (n:ℝ) * (Real.sqrt (n:ℝ))⁻¹ ^ 2 := by
    simp only [distFlat, energy, mass, sub_sq, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  linarith only [he, ht, hf]

theorem mass_le {γ : ℝ} (hγ : 0 ≤ γ) {f : ZMod n → ℂ} (hf : energy f ≤ γ^2) :
    mass f ≤ γ := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h : (∑ x, ‖f x‖)^2 ≤ (n:ℝ) * energy f := by
    simpa only [one_mul, one_pow, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, energy] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun x => ‖f x‖)
  apply (sq_le_sq₀ (a := mass f) (by unfold mass; positivity) hγ).mp
  rw [mass, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul] at he
  exact he.trans hf

theorem mass_diff {γ : ℝ} (hγ : 0 ≤ γ) {f g : ZMod n → ℂ}
    (hf : energy (fun x => f x - g x) ≤ γ^2) : mass f ≤ mass g + γ := by
  calc
    _ ≤ mass g + mass (fun x => f x - g x) := by
      simp only [mass, ← mul_add, ← sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun x _ => ?_
      simpa only [show g x + (f x - g x) = f x by abel] using
        norm_add_le (g x) (f x - g x)
    _ ≤ _ := add_le_add le_rfl (mass_le hγ hf)

theorem prod_mass_le (f : ZMod n → ℂ) :
    (∏ x, Real.sqrt (n:ℝ) * ‖f x‖) ≤ Real.exp ((mass f - 1) * n) := by
  have hs : 0 < Real.sqrt (n:ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
  have he : (Real.sqrt (n:ℝ))⁻¹ * n = Real.sqrt (n:ℝ) := by
    calc
      _ = (Real.sqrt (n:ℝ))⁻¹ * Real.sqrt (n:ℝ)^2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = _ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  calc
    _ ≤ ∏ x, Real.exp (Real.sqrt (n:ℝ) * ‖f x‖ - 1) :=
      prod_le_prod (fun _ _ => by positivity) fun x _ =>
        (sub_add_cancel _ (1:ℝ)).symm.le.trans (Real.add_one_le_exp _)
    _ = _ := by
      rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        ZMod.card, nsmul_eq_mul, mass]
      congr 1
      linear_combination -(∑ x, ‖f x‖) * he

end ToroidalQueens.Pointwise
end

-- PointwisePolar
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n]

/-- The direction of a zero block may be chosen arbitrarily. -/
structure Polar (y : Label (ZMod n) → ℂ) where
  r : Fin 4 → ℝ
  u : Label (ZMod n) → ℂ
  nn : ∀ d, 0 ≤ r d
  unit : UnitBlocks u
  fac : ∀ d x, y (d,x) = (r d : ℂ) * u (d,x)

private theorem polar_block (f : ZMod n → ℂ) :
    ∃ r : ℝ, ∃ u : ZMod n → ℂ,
      0 ≤ r ∧ energy u = 1 ∧ ∀ x, f x = (r : ℂ) * u x := by
  by_cases h : 0 < energy f
  · let r := Real.sqrt (energy f)
    have hr : 0 < r := Real.sqrt_pos.mpr h
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨r, fun x => f x / (r : ℂ), hr.le, ?_, fun x => (mul_div_cancel₀ _ hn).symm⟩
    simp only [energy, norm_div, div_pow, Complex.norm_of_nonneg hr.le, ← sum_div]
    rw [show r^2 = energy f from Real.sq_sqrt h.le]
    exact div_self h.ne'
  · refine ⟨0, fun x => if x = 0 then 1 else 0, le_rfl, ?_, ?_⟩
    · have he (x : ZMod n) : ‖if x = 0 then (1:ℂ) else 0‖^2 =
          if x = 0 then (1:ℝ) else 0 := by
        by_cases hx : x = 0 <;> simp [hx]
      simp [energy, he]
    · intro x
      have ht : ‖f x‖^2 ≤ energy f :=
        single_le_sum (f := fun t => ‖f t‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
      have hf : ‖f x‖ = 0 := by nlinarith
      rw [norm_eq_zero.mp hf, Complex.ofReal_zero, zero_mul]

theorem polar (y : Label (ZMod n) → ℂ) : Nonempty (Polar y) := by
  choose r u h using fun d => polar_block (fun x => y (d,x))
  exact ⟨⟨r, fun i => u i.1 i.2, fun d => (h d).1, fun d => (h d).2.1, fun d => (h d).2.2⟩⟩

namespace Polar

variable {y : Label (ZMod n) → ℂ} (p : Polar y)

def V (γ : ℝ) := ∏ d, (p.r d + γ)

theorem V_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ p.V γ :=
  prod_nonneg (fun d _ => add_nonneg (p.nn d) hγ)

theorem prod_le_V {γ : ℝ} (hγ : 0 ≤ γ) : (∏ d, p.r d) ≤ p.V γ :=
  prod_le_prod (fun d _ => p.nn d) (fun _ _ => le_add_of_nonneg_right hγ)

theorem error_le {γ : ℝ} (hγ : 0 ≤ γ) : γ^5 ≤ γ * p.V γ := by
  have h : (∏ _ : Fin 4, γ) ≤ p.V γ :=
    prod_le_prod (fun _ _ => hγ) (fun d _ => le_add_of_nonneg_left (p.nn d))
  rw [prod_const, card_univ, Fintype.card_fin] at h
  exact (show γ^5 = γ * γ^4 by ring).le.trans (mul_le_mul_of_nonneg_left h hγ)

theorem norm_fac (d : Fin 4) (x : ZMod n) : ‖y (d,x)‖ = p.r d * ‖p.u (d,x)‖ := by
  rw [p.fac, norm_mul, Complex.norm_of_nonneg (p.nn d)]

theorem energy_eq (d : Fin 4) : energy (fun x => y (d,x)) = p.r d ^ 2 := by
  calc
    _ = p.r d^2 * energy (fun x => p.u (d,x)) := by
      simp only [energy, p.norm_fac, mul_pow, mul_sum]
    _ = _ := by rw [p.unit d, mul_one]

theorem total_eq : (∑ i, ‖y i‖^2) = ∑ d, p.r d^2 := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun d _ => p.energy_eq d)

theorem B_fac : B y = ((∏ d, p.r d : ℝ) : ℂ) * B p.u := by
  simp only [B, boardPolynomial, cellMonomial, map_sum, map_mul, eval_X,
    Fin.prod_univ_four, Complex.ofReal_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  simp only [p.fac]
  ring

theorem A_fac (v : Parameters n) : A y v = ((∏ d, p.r d : ℝ) : ℂ) * A p.u v := by
  have he (d : Fin 4) : overlap v y d = (p.r d : ℂ) * overlap v p.u d := by
    unfold overlap
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [p.fac]
    ring
  rw [A_eq, A_eq]
  simp only [he, prod_mul_distrib, Complex.ofReal_prod]

theorem norm_B : ‖B y‖ = (∏ d, p.r d) * ‖B p.u‖ := by
  rw [p.B_fac, norm_mul, Complex.norm_of_nonneg (prod_nonneg fun d _ => p.nn d)]

theorem norm_A (v : Parameters n) : ‖A y v‖ = (∏ d, p.r d) * ‖A p.u v‖ := by
  rw [p.A_fac v, norm_mul, Complex.norm_of_nonneg (prod_nonneg fun d _ => p.nn d)]

theorem norm_sub (v : Parameters n) :
    ‖B y - A y v‖ = (∏ d, p.r d) * ‖B p.u - A p.u v‖ := by
  rw [p.B_fac, p.A_fac, ← mul_sub, norm_mul,
    Complex.norm_of_nonneg (prod_nonneg fun d _ => p.nn d)]

end Polar

end ToroidalQueens.Pointwise
end

-- PointwiseGap
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n] {y W : Label (ZMod n) → ℂ}

/-- The absolute weight of the coefficient integrand. -/
def factor (W y : Label (ZMod n) → ℂ) : ℝ :=
  (∏ i, Real.sqrt (n:ℝ) * ‖W i‖) * Real.exp (-(n:ℝ) * (∑ i, ‖y i‖^2))

theorem factor_nonneg (W y : Label (ZMod n) → ℂ) : 0 ≤ factor W y := by
  unfold factor
  positivity

private theorem product_le (W : Label (ZMod n) → ℂ) :
    (∏ i, Real.sqrt (n:ℝ) * ‖W i‖) ≤
      Real.exp ((∑ d, (mass (fun x => W (d,x)) - 1)) * n) := by
  rw [Fintype.prod_prod_type, sum_mul, Real.exp_sum]
  exact prod_le_prod (fun _ _ => by positivity)
    (fun d _ => prod_mass_le (fun x => W (d,x)))

namespace Polar

variable (p : Polar y)

def loss (d : Fin 4) : ℝ :=
  (p.r d - 1)^2 + p.r d * distFlat (fun x => p.u (d,x)) / 2

def deficit : ℝ := ∑ d, p.loss d

theorem loss_nonneg (d : Fin 4) : 0 ≤ p.loss d :=
  add_nonneg (sq_nonneg _) (div_nonneg
    (mul_nonneg (p.nn d) (distFlat_nonneg _)) (by norm_num))

theorem deficit_nonneg : 0 ≤ p.deficit := sum_nonneg (fun d _ => p.loss_nonneg d)

theorem flat_of_deficit {L κ : ℝ} (hs : L ≤ 1) (hk : L ≤ κ)
    (hl : p.deficit < L/4) : IsFlat κ p.u := by
  intro d
  have hd : p.loss d < L/4 :=
    lt_of_le_of_lt (single_le_sum (f := p.loss) (fun i _ => p.loss_nonneg i) (mem_univ d)) hl
  let D := distFlat (fun x => p.u (d,x))
  have hD : 0 ≤ D := distFlat_nonneg _
  change (p.r d - 1)^2 + p.r d * D / 2 < L/4 at hd
  have hr : 1/2 ≤ p.r d := by
    nlinarith only [hd, hs, mul_nonneg (p.nn d) hD]
  change D < κ
  linarith only [hd, hk, sq_nonneg (p.r d - 1), mul_le_mul_of_nonneg_right hr hD]

private theorem power_le {γ : ℝ} (hγ : 0 ≤ γ) :
    p.V γ ^ n ≤ Real.exp ((∑ d, (p.r d + γ - 1)) * n) := by
  have h : p.V γ ≤ Real.exp (∑ d, (p.r d + γ - 1)) := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun d _ => add_nonneg (p.nn d) hγ)
      (fun d _ => (sub_add_cancel (p.r d + γ) 1).symm.le.trans (Real.add_one_le_exp _))
  rw [mul_comm _ (n:ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (p.V_nonneg hγ) h _

private theorem mass_fac (d : Fin 4) :
    mass (fun x => y (d,x)) = p.r d * (1 - distFlat (fun x => p.u (d,x)) / 2) := by
  rw [← mass_unit _ (p.unit d)]
  simp only [mass, p.norm_fac, ← mul_sum]
  ring

theorem gap {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ d, energy (fun x => W (d,x) - y (d,x)) ≤ γ^2) :
    p.V γ ^ n * factor W y ≤ Real.exp ((-4 + 8*γ - p.deficit) * n) := by
  have hs :
      (∑ d, (p.r d + γ - 1)) + (∑ d, (mass (fun x => W (d,x)) - 1)) -
      (∑ d, p.r d^2) ≤ -4 + 8*γ - p.deficit := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    calc
      _ ≤ ∑ d : Fin 4, (-1 + 2*γ - p.loss d) := by
        apply sum_le_sum
        intro d _
        have h := mass_diff (f := fun x => W (d,x)) (g := fun x => y (d,x)) hγ (hw d)
        rw [p.mass_fac] at h
        unfold loss
        linarith only [h]
      _ = _ := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, deficit]
        push_cast
        ring
  unfold factor
  rw [← mul_assoc, p.total_eq]
  calc
    _ ≤ (Real.exp ((∑ d, (p.r d + γ - 1)) * n) *
        Real.exp ((∑ d, (mass (fun x => W (d,x)) - 1)) * n)) *
        Real.exp (-(n:ℝ) * (∑ d, p.r d^2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (p.power_le hγ) (product_le W) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

end Polar

end ToroidalQueens.Pointwise
end

-- PointwiseForm
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n]

def form (f g h k : ZMod n → ℂ) : ℂ :=
  ∑ x, ∑ y, f x * g y * h (x+y) * k (x-y)

theorem form_le (hc : n.Coprime 2) (f g h k : ZMod n → ℂ)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c) (hd : 0 ≤ d)
    (hf : energy f ≤ a^2) (hg : energy g ≤ b^2)
    (hh : energy h ≤ c^2) (hk : energy k ≤ d^2) :
    ‖form f g h k‖ ≤ a*b*c*d := by
  let z (i : Label (ZMod n)) := ![f,g,h,k] i.1 i.2
  have he : B z = form f g h k := by
    simp only [B, boardPolynomial, cellMonomial, map_sum, map_mul, eval_X]
    rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc') hd)).mp
  rw [← he]
  have ht : ‖B z‖^2 ≤ energy f * energy g * (energy h * energy k) := tensor_bound hc z
  calc
    _ ≤ energy f * energy g * (energy h * energy k) := ht
    _ ≤ a^2 * b^2 * (c^2 * d^2) :=
      mul_le_mul (mul_le_mul hf hg (energy_nonneg _) (sq_nonneg _))
        (mul_le_mul hh hk (energy_nonneg _) (sq_nonneg _))
        (mul_nonneg (energy_nonneg _) (energy_nonneg _)) (by positivity)
    _ = _ := by ring

theorem form_block (z : Label (ZMod n) → ℂ) (v : Parameters n) :
    form (block z v 0) (block z v 1) (block z v 2) (block z v 3) = B z := by
  simp only [form, B, boardPolynomial, cellMonomial, map_sum, map_mul, eval_X]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  let w := weights (phasesFromParameters v).val
  have he : w (0,x) * w (1,y) * w (2,x+y) * w (3,x-y) = 1 :=
    weights_compatible (phasesFromParameters v).property x y
  calc
    _ = (w (0,x) * w (1,y) * w (2,x+y) * w (3,x-y)) *
        (z (0,x) * z (1,y) * z (2,x+y) * z (3,x-y)) := by unfold block w; ring
    _ = _ := by rw [he, one_mul]

private theorem constant_form (hc : n.Coprime 2) (f g h k : ZMod n → ℂ) :
    form (constantPart f) (constantPart g) h k =
      ((n : ℂ)^2)⁻¹ * ((∑ x, f x) * (∑ x, g x) * (∑ x, h x) * (∑ x, k x)) := by
  calc
    _ = ∑ p : ZMod n × ZMod n,
        avg f * avg g * h (diagonals p).1 * k (diagonals p).2 := by
      simp only [Fintype.sum_prod_type, form, constantPart, diagonals]
    _ = ∑ p : ZMod n × ZMod n, avg f * avg g * h p.1 * k p.2 :=
      (diagonals_bijective hc).sum_comp (fun p => avg f * avg g * h p.1 * k p.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, ← sum_mul, avg, div_eq_mul_inv, ← inv_pow]
      ring

private theorem form_vanish (f g h k : ZMod n → ℂ) :
    form (centered f) (centered g) (constantPart h) (constantPart k) = 0 ∧
    form (centered f) (constantPart g) (centered h) (constantPart k) = 0 ∧
    form (centered f) (constantPart g) (constantPart h) k = 0 ∧
    form (constantPart f) (centered g) (centered h) (constantPart k) = 0 ∧
    form (constantPart f) (centered g) (constantPart h) k = 0 := by
  have hp (x : ZMod n) : ∑ y, centered h (x+y) = 0 :=
    ((Equiv.addLeft x).bijective.sum_comp (centered h)).trans (centered_sum h)
  have hm (x : ZMod n) : ∑ y, k (x-y) = ∑ t, k t :=
    (Equiv.subLeft x).bijective.sum_comp k
  have hp' (y : ZMod n) : ∑ x, centered h (x+y) = 0 :=
    ((Equiv.addRight y).bijective.sum_comp (centered h)).trans (centered_sum h)
  have hm' (y : ZMod n) : ∑ x, k (x-y) = ∑ t, k t :=
    (Equiv.subRight y).bijective.sum_comp k
  unfold form constantPart
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [← sum_mul, ← mul_sum, centered_sum, mul_zero, zero_mul, sum_const_zero]
  · simp only [← sum_mul, ← mul_sum, hp, mul_zero, zero_mul, sum_const_zero]
  · simp only [← mul_sum, hm, ← sum_mul, centered_sum, zero_mul]
  · rw [sum_comm]
    simp only [← sum_mul, ← mul_sum, hp', mul_zero, zero_mul, sum_const_zero]
  · rw [sum_comm]
    simp only [← mul_sum, hm', ← sum_mul, centered_sum, mul_zero, zero_mul]

/-- Exact splitting into four terms with at least three centered slots. -/
theorem form_split (f g h k : ZMod n → ℂ) :
    form f g h k - form (constantPart f) (constantPart g) h k =
      form (centered f) (centered g) (centered h) k +
      form (centered f) (centered g) (constantPart h) (centered k) +
      form (centered f) (constantPart g) (centered h) (centered k) +
      form (constantPart f) (centered g) (centered h) (centered k) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := form_vanish f g h k
  have he : form f g h k =
      form (centered f) (centered g) (centered h) k +
      form (centered f) (centered g) (constantPart h) (centered k) +
      form (centered f) (constantPart g) (centered h) (centered k) +
      form (constantPart f) (centered g) (centered h) (centered k) +
      form (centered f) (centered g) (constantPart h) (constantPart k) +
      form (centered f) (constantPart g) (centered h) (constantPart k) +
      form (centered f) (constantPart g) (constantPart h) k +
      form (constantPart f) (centered g) (centered h) (constantPart k) +
      form (constantPart f) (centered g) (constantPart h) k +
      form (constantPart f) (constantPart g) h k := by
    simp only [form, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold centered constantPart
    ring
  rw [he, h₀, h₁, h₂, h₃, h₄]
  abel

theorem B_sub_A (hc : n.Coprime 2) (z : Label (ZMod n) → ℂ) (v : Parameters n) :
    B z - A z v =
      form (block z v 0) (block z v 1) (block z v 2) (block z v 3) -
      form (constantPart (block z v 0)) (constantPart (block z v 1))
        (block z v 2) (block z v 3) := by
  rw [form_block, constant_form hc]
  simp only [A, twist, flat, map_mul, map_sum, bind₁_C_right,
    bind₁_X_right, eval_C, eval_X, Fin.prod_univ_four, block]

end ToroidalQueens.Pointwise
end

-- PointwiseNear
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n] {z : Label (ZMod n) → ℂ}

theorem B_unit (hc : n.Coprime 2) (hu : UnitBlocks z) : ‖B z‖ ≤ 1 := by
  have h := B_sq_le hc z
  unfold UnitBlocks at hu
  simp only [hu, prod_const_one] at h
  nlinarith

theorem A_unit (hu : UnitBlocks z) (v : Parameters n) : ‖A z v‖ ≤ 1 := by
  have h := A_sq_le z v
  unfold UnitBlocks at hu
  simp only [hu, prod_const_one] at h
  nlinarith

/-- A missed block directly supplies a quadratic loss in the flat term. -/
theorem A_far {η : ℝ} {v : Parameters n} (hu : UnitBlocks z) (hv : ¬ IsNear η v z) :
    ‖A z v‖ ≤ 1 - η^2/2 := by
  unfold IsNear at hv
  push Not at hv
  obtain ⟨d, hd⟩ := hv
  rw [A_eq, norm_prod, ← prod_erase_mul _ (fun i => ‖overlap v z i‖) (mem_univ d)]
  have he : (∏ i ∈ univ.erase d, ‖overlap v z i‖) ≤ 1 := by
    apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
    intro i _
    have hi := (overlap_le z v i).trans_eq (hu i)
    nlinarith
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
    (show ‖overlap v z d‖ ≤ 1 - η^2/2 by nlinarith [sq_nonneg (‖overlap v z d‖ - 1)])

/-- Cubic loss in the difference, uniformly over all phases and all odd orders. -/
theorem B_sub_A_near (hc : n.Coprime 2) {η : ℝ} (hη : 0 ≤ η) {v : Parameters n}
    (hu : UnitBlocks z) (hv : IsNear η v z) :
    ‖B z - A z v‖ ≤ 4 * η^3 := by
  have h₀ (i : Fin 4) : energy (block z v i) ≤ 1^2 := by
    rw [block_energy, hu i, one_pow]
  have h₁ (i : Fin 4) : energy (constantPart (block z v i)) ≤ 1^2 := by
    rw [← overlap_sq, one_pow]
    exact (overlap_le z v i).trans_eq (hu i)
  have h₂ (i : Fin 4) : energy (centered (block z v i)) ≤ η^2 := by
    have he := energy_split (block z v i)
    rw [block_energy, hu i, ← overlap_sq] at he
    linarith only [he, hv i]
  have H₀ := form_le hc _ _ _ _ hη hη hη zero_le_one (h₂ 0) (h₂ 1) (h₂ 2) (h₀ 3)
  have H₁ := form_le hc _ _ _ _ hη hη zero_le_one hη (h₂ 0) (h₂ 1) (h₁ 2) (h₂ 3)
  have H₂ := form_le hc _ _ _ _ hη zero_le_one hη hη (h₂ 0) (h₁ 1) (h₂ 2) (h₂ 3)
  have H₃ := form_le hc _ _ _ _ zero_le_one hη hη hη (h₁ 0) (h₂ 1) (h₂ 2) (h₂ 3)
  have add {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add hx hy)
  rw [B_sub_A hc, form_split]
  exact (add (add (add H₀ H₁) H₂) H₃).trans_eq (by ring)

end ToroidalQueens.Pointwise
end

-- PointwiseWindow
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise

structure Window (δ η q : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  near_pos : 0 < η
  near_small : η ≤ 1/10
  neg : q ≤ 0
  tilt : Real.exp q = δ
  cubic : 8 * η^3 ≤ δ/8
  quadratic : -q * δ + 6 * δ ≤ η^2/2

theorem windows : ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
    ∃ η q : ℝ, Window δ η q := by
  refine ⟨(1/100000)^5, by positivity, ?_⟩
  intro δ hδ hs
  let t := Real.exp (Real.log δ / 5)
  have ht : 0 < t := Real.exp_pos _
  have htδ : t^5 = δ := by
    unfold t
    rw [← Real.exp_nat_mul, show (↑(5 : ℕ) : ℝ) * (Real.log δ / 5) = Real.log δ by
      push_cast; ring, Real.exp_log hδ]
  have ht' : t ≤ 1/100000 :=
    le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity) (htδ.le.trans hs)
  have hl : δ ≤ 1 := hs.trans (by norm_num)
  refine ⟨10 * t^2, Real.log δ, hδ, hl, by positivity, ?_, Real.log_nonpos hδ.le hl,
    Real.exp_log hδ, ?_, ?_⟩
  · linarith only [pow_le_pow_left₀ ht.le ht' 2]
  · rw [← htδ]
    linarith only [mul_le_mul_of_nonneg_right ht' (pow_nonneg ht.le 5),
      pow_nonneg ht.le 5]
  · have h : -Real.log t ≤ t⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht)).trans (sub_le_self _ zero_le_one)
    have he : -Real.log t * t^5 ≤ t^4 := by
      exact (mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 5)).trans_eq
        (show t⁻¹ * t^5 = t^4 by field_simp)
    rw [← htδ, Real.log_pow]
    push_cast
    linarith only [he, mul_le_mul_of_nonneg_right ht' (pow_nonneg ht.le 4),
      pow_nonneg ht.le 4]

theorem part_exp_le {n : ℕ} {a x : ℂ} {s : Finset ℕ} (hs : s ⊆ range (n+1))
    {V q δ L : ℝ} (hV : 0 ≤ V) (hq : ∀ j ∈ s, 0 ≤ q * ((j:ℝ) - δ * n))
    (h : Real.exp q * ‖x-a‖ + ‖a‖ ≤ (1 + L + q * δ) * V) :
    ‖part n a x s‖ ≤ V^n * Real.exp (L * n) := by
  have ht : Real.exp q * ‖x-a‖ + ‖a‖ ≤ V * Real.exp (L + q*δ) := by
    rw [mul_comm V]
    exact h.trans (mul_le_mul_of_nonneg_right
      ((show 1 + L + q*δ = L + q*δ + 1 by ring).le.trans (Real.add_one_le_exp _)) hV)
  calc
    _ ≤ _ := part_le a x hs q δ hq
    _ ≤ (V * Real.exp (L + q*δ))^n * Real.exp (-q * δ * n) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht n) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

end ToroidalQueens.Pointwise
end

-- PointwiseTails
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise

variable {n : ℕ} {a x : ℂ} {V γ δ η q : ℝ}

theorem low_bound (w : Window δ η q) (hV : 0 ≤ V) (hγ : γ ≤ δ/128)
    (ha : ‖a‖ ≤ (1 - η^2 / 2 + γ) * V) (hx : ‖x - a‖ ≤ 4 * V) :
    ‖part n a x (initial n ⌊δ * (n:ℝ)⌋₊)‖ ≤ V^n * Real.exp ((-δ/4)*n) := by
  apply part_exp_le (q := q) (δ := δ) inter_subset_left hV
  · intro j hj
    have hj' : j ≤ ⌊δ * (n:ℝ)⌋₊ :=
      Nat.lt_succ_iff.mp (mem_range.mp (mem_inter.mp hj).2)
    exact mul_nonneg_of_nonpos_of_nonpos w.neg
      (sub_nonpos.mpr ((Nat.cast_le.mpr hj').trans
        (Nat.floor_le (mul_nonneg w.pos.le (Nat.cast_nonneg _)))))
  · rw [w.tilt]
    calc
      _ ≤ δ * (4 * V) + (1 - η^2 / 2 + γ) * V :=
        add_le_add (mul_le_mul_of_nonneg_left hx w.pos.le) ha
      _ = (δ * 4 + (1 - η^2 / 2 + γ)) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [w.quadratic, w.pos, hγ]) hV

theorem high_bound (w : Window δ η q) (hV : 0 ≤ V) (hγ : γ ≤ δ/128)
    (ha : ‖a‖ ≤ (1 + γ) * V) (hx : ‖x - a‖ ≤ (4 * η^3 + 2 * γ) * V) :
    ‖x^n - part n a x (initial n ⌊δ * (n:ℝ)⌋₊)‖ ≤ V^n * Real.exp ((-δ/4)*n) := by
  have hlog : 1/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h
  rw [part_compl]
  apply part_exp_le (q := Real.log 2) (δ := δ) sdiff_subset hV
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
    have hj' : ⌊δ * (n:ℝ)⌋₊ < j := by
      simp only [initial, mem_inter, hj₁, true_and, mem_range, not_lt] at hj₂
      omega
    exact mul_nonneg (by linarith only [hlog])
      (sub_nonneg.mpr (Nat.lt_of_floor_lt hj').le)
  · rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2 * ((4 * η^3 + 2 * γ) * V) + (1 + γ) * V :=
        add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) ha
      _ = (2 * (4 * η^3 + 2 * γ) + (1 + γ)) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right hlog w.pos.le, w.cubic, w.pos, hγ]) hV

/-- The phase count is polynomial, so half of the remaining exponential
gain absorbs it uniformly in the order. -/
theorem absorb {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 + (n:ℝ)^3) * Real.exp (-(4+2*b)*n) ≤ Real.exp (-(4+b)*n) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (48 / b^4)
  refine ⟨max M 1, ?_⟩
  intro n hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right M 1) hn)
  have h₂ : (48:ℝ) ≤ (n:ℝ) * b^4 := by
    exact (div_le_iff₀ (pow_pos hb _)).mp
      (hM.le.trans (by exact_mod_cast (le_trans (le_max_left M 1) hn)))
  have h : 1 + (n:ℝ)^3 ≤ Real.exp (b*n) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (b*n) (by positivity) 4)
    norm_num [Nat.factorial]
    linarith only [pow_le_pow_left₀ zero_le_one h₁ 3,
      mul_le_mul_of_nonneg_right h₂ (pow_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) 3)]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end ToroidalQueens.Pointwise
end

-- PointwisePerturb
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise.Polar

variable {n : ℕ} [NeZero n] {z y : Label (ZMod n) → ℂ} (p : Polar y)
variable {γ δ η q : ℝ}

private theorem perturb {x y' t : ℂ} {α ε : ℝ} (hγ : 0 ≤ γ)
    (he : ‖y'‖ = (∏ d, p.r d) * ‖t‖) (ht : ‖t‖ ≤ α) (hx : ‖x - y'‖ ≤ ε * p.V γ) :
    ‖x‖ ≤ (α + ε) * p.V γ := by
  have h : ‖x‖ ≤ ‖y'‖ + ‖x - y'‖ := by
    simpa only [show y' + (x-y') = x by abel] using norm_add_le y' (x-y')
  rw [he, mul_comm] at h
  rw [add_mul]
  exact h.trans (add_le_add
    (mul_le_mul ht (p.prod_le_V hγ) (prod_nonneg fun d _ => p.nn d)
      ((norm_nonneg t).trans ht)) hx)

theorem B_perturb (hγ : 0 ≤ γ) (hb : ‖B z - B y‖ ≤ γ^5) :
    ‖B z‖ ≤ (‖B p.u‖ + γ) * p.V γ :=
  p.perturb hγ p.norm_B le_rfl (hb.trans (p.error_le hγ))

theorem A_perturb (hγ : 0 ≤ γ) {v : Parameters n} (ha : ‖A z v - A y v‖ ≤ γ^5) :
    ‖A z v‖ ≤ (1 + γ) * p.V γ :=
  p.perturb hγ (p.norm_A v) (A_unit p.unit v) (ha.trans (p.error_le hγ))

theorem B_power (hγ : 0 ≤ γ) (hb : ‖B z - B y‖ ≤ γ^5) :
    ‖B z ^ n‖ ≤ p.V γ ^ n * Real.exp ((‖B p.u‖ - 1 + γ) * n) := by
  rw [norm_pow, mul_comm _ (n:ℝ), Real.exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [mul_comm (p.V γ)]
  exact (p.B_perturb hγ hb).trans (mul_le_mul_of_nonneg_right
    ((show ‖B p.u‖ + γ = ‖B p.u‖ - 1 + γ + 1 by ring).le.trans
      (Real.add_one_le_exp _)) (p.V_nonneg hγ))

theorem far_bound (hc : n.Coprime 2) (w : Window δ η q)
    (hγ : 0 ≤ γ) (hs : γ ≤ δ/128) (hb : ‖B z - B y‖ ≤ γ^5)
    {v : Parameters n} (ha : ‖A z v - A y v‖ ≤ γ^5) (hv : ¬ IsNear η v p.u) :
    ‖part n (A z v) (B z) (initial n ⌊δ * (n:ℝ)⌋₊)‖ ≤
      p.V γ ^ n * Real.exp ((-δ/4)*n) := by
  apply low_bound w (p.V_nonneg hγ) hs
  · exact p.perturb hγ (p.norm_A v) (A_far p.unit hv) (ha.trans (p.error_le hγ))
  · calc
      _ ≤ ‖B z‖ + ‖A z v‖ := norm_sub_le _ _
      _ ≤ (‖B p.u‖ + γ) * p.V γ + (1 + γ) * p.V γ :=
        add_le_add (p.B_perturb hγ hb) (p.A_perturb hγ ha)
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [B_unit hc p.unit, hs, w.small]) (p.V_nonneg hγ)

theorem near_bound (hc : n.Coprime 2) (w : Window δ η q)
    (hγ : 0 ≤ γ) (hs : γ ≤ δ/128) (hb : ‖B z - B y‖ ≤ γ^5)
    {v : Parameters n} (ha : ‖A z v - A y v‖ ≤ γ^5) (hv : IsNear η v p.u) :
    ‖B z^n - part n (A z v) (B z) (initial n ⌊δ * (n:ℝ)⌋₊)‖ ≤
      p.V γ ^ n * Real.exp ((-δ/4)*n) := by
  apply high_bound w (p.V_nonneg hγ) hs (p.A_perturb hγ ha)
  apply p.perturb hγ (p.norm_sub v) (B_sub_A_near hc w.near_pos.le p.unit hv)
  rw [show B z - A z v - (B y - A y v) = B z - B y - (A z v - A y v) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hb ha).trans (by linarith only [p.error_le hγ]))

end ToroidalQueens.Pointwise.Polar
end

-- PointwiseWeighted
noncomputable section
open Finset

namespace ToroidalQueens.Pointwise.Polar

variable {n : ℕ} [NeZero n] {z W y : Label (ZMod n) → ℂ} (p : Polar y)
variable {γ δ η q κ : ℝ}

theorem weighted {t : ℂ} {L : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ d, energy (fun x => W (d,x) - y (d,x)) ≤ γ^2)
    (ht : ‖t‖ ≤ p.V γ ^ n * Real.exp (L*n)) (hl : L + 10*γ ≤ p.deficit) :
    ‖t‖ * factor W y ≤ Real.exp (-(4+2*γ)*n) := by
  calc
    _ ≤ p.V γ ^ n * Real.exp (L*n) * factor W y :=
      mul_le_mul_of_nonneg_right ht (factor_nonneg _ _)
    _ = p.V γ ^ n * factor W y * Real.exp (L*n) := by ring
    _ ≤ Real.exp ((-4 + 8*γ - p.deficit) * n) * Real.exp (L*n) :=
      mul_le_mul_of_nonneg_right (p.gap hγ hw) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (Nat.cast_nonneg _)

theorem weighted_tail {t : ℂ} (hγ : 0 ≤ γ) (hs : γ ≤ δ/128)
    (hw : ∀ d, energy (fun x => W (d,x) - y (d,x)) ≤ γ^2)
    (ht : ‖t‖ ≤ p.V γ ^ n * Real.exp ((-δ/4)*n)) :
    ‖t‖ * factor W y ≤ Real.exp (-(4+2*γ)*n) :=
  p.weighted hγ hw ht (by linarith only [hs, hγ, p.deficit_nonneg])

/-- With no phase nearby, either the modulus gap or the tensor gap pays
for the full board power. Stability is needed only in this case. -/
theorem weighted_power (hc : n.Coprime 2) (w : Window δ η q)
    (hγ : 0 ≤ γ) (hs : γ ≤ δ/128) (hk : γ ≤ κ/128)
    (hw : ∀ d, energy (fun x => W (d,x) - y (d,x)) ≤ γ^2)
    (hb : ‖B z - B y‖ ≤ γ^5)
    (hstab : ∀ u : Label (ZMod n) → ℂ, UnitBlocks u →
      1-κ ≤ ‖B u‖ → IsFlat κ u → ∃ v, IsNear η v u)
    (hf : ¬ ∃ v, IsNear η v p.u) :
    ‖B z^n‖ * factor W y ≤ Real.exp (-(4+2*γ)*n) := by
  apply p.weighted hγ hw (p.B_power hγ hb)
  by_cases hl : p.deficit < (128 * γ) / 4
  · have hf' : ‖B p.u‖ < 1 - κ := by
      apply lt_of_not_ge
      intro he
      exact hf (hstab p.u p.unit he
        (p.flat_of_deficit (by linarith only [hs, w.small]) (by linarith only [hk]) hl))
    linarith only [hf', hγ, hk, p.deficit_nonneg]
  · linarith only [hl, hγ, B_unit hc p.unit]

end ToroidalQueens.Pointwise.Polar
end

-- PointwiseAssembly
noncomputable section
open Finset MvPolynomial

namespace ToroidalQueens.Pointwise

variable {n : ℕ} [NeZero n] {γ δ η q κ : ℝ}

/-- Erase the unique near phase if it exists and estimate its omitted
tail. When none is near, estimate the full board power separately. -/
theorem assemble (hc : n.Coprime 2) (w : Window δ η q)
    (hγ : 0 ≤ γ) (hs : γ ≤ δ/128) (hk : γ ≤ κ/128)
    (hstab : ∀ u : Label (ZMod n) → ℂ, UnitBlocks u →
      1-κ ≤ ‖B u‖ → IsFlat κ u → ∃ v, IsNear η v u)
    (huniq : ∀ {u : Label (ZMod n) → ℂ}, UnitBlocks u →
      ∀ {v t}, IsNear η v u → IsNear η t u → v = t)
    (z W y : Label (ZMod n) → ℂ)
    (hw : ∀ d, energy (fun x => W (d,x) - y (d,x)) ≤ γ^2)
    (hb : ‖B z - B y‖ ≤ γ^5)
    (ha : ∀ v, ‖A z v - A y v‖ ≤ γ^5) :
    ‖eval z (residual (localPolynomial n ⌊δ * (n:ℝ)⌋₊))‖ * factor W y ≤
      (1 + (n:ℝ)^3) * Real.exp (-(4+2*γ)*n) := by
  obtain ⟨p⟩ := polar y
  let F (v : Parameters n) := part n (A z v) (B z) (initial n ⌊δ * (n:ℝ)⌋₊)
  have far (v : Parameters n) (hv : ¬ IsNear η v p.u) :
      ‖F v‖ * factor W y ≤ Real.exp (-(4+2*γ)*n) :=
    p.weighted_tail hγ hs hw (p.far_bound hc w hγ hs hb (ha v) hv)
  rw [eval_residual]
  change ‖B z ^ n - ∑ v, F v‖ * factor W y ≤ _
  by_cases h : ∃ v, IsNear η v p.u
  · obtain ⟨v,hv⟩ := h
    have he : B z ^ n - ∑ t, F t =
        B z ^ n - F v - ∑ t ∈ univ.erase v, F t := by
      rw [← sum_erase_add univ F (mem_univ v)]
      abel
    rw [he]
    apply phase_sub_le (factor_nonneg _ _) (Real.exp_pos _).le
      (p.weighted_tail hγ hs hw (p.near_bound hc w hγ hs hb (ha v) hv))
    exact fun t ht => far t (fun ht' => (mem_erase.mp ht).1 (huniq p.unit ht' hv))
  · apply phase_sub_le (factor_nonneg _ _) (Real.exp_pos _).le
      (p.weighted_power hc w hγ hs hk hw hb hstab h)
    exact fun v _ => far v (fun hv => h ⟨v,hv⟩)

end ToroidalQueens.Pointwise
end

-- StabilityMean
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.Stability

variable {A B K : Type} [Fintype A] [Fintype B] [Field K]

def av (f : A → K) : K := (∑ x, f x) / (Fintype.card A : K)

lemma av_congr {f g : A → K} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)

lemma av_const [Nonempty A] [CharZero K] (c : K) : av (fun _ : A => c) = c := by
  have hn : (Fintype.card A : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [av, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]

lemma av_add (f g : A → K) :
    av (fun x => f x + g x) = av f + av g := by
  rw [av, av, av, sum_add_distrib, add_div]

lemma av_sub (f g : A → K) :
    av (fun x => f x - g x) = av f - av g := by
  rw [av, av, av, sum_sub_distrib, sub_div]

lemma av_mul (f : A → K) (c : K) :
    av (fun x => f x * c) = av f * c := by
  rw [av, av, ← sum_mul, div_mul_eq_mul_div]

lemma mul_av (c : K) (f : A → K) :
    av (fun x => c * f x) = c * av f := by
  rw [av, av, ← mul_sum, mul_div_assoc]

lemma av_comm (f : A → B → K) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  simp only [av, ← sum_div]
  rw [sum_comm, div_div, div_div, mul_comm (Fintype.card B : K)]

lemma av_bij {e : A → B} (he : Function.Bijective e) (f : B → K) :
    av (fun x => f (e x)) = av f := by
  rw [av, av, he.sum_comp f, Fintype.card_congr (Equiv.ofBijective _ he)]

lemma av_right [AddGroup A] (a : A) (f : A → K) :
    av (fun x => f (x+a)) = av f :=
  av_bij (Equiv.addRight a).bijective f

lemma av_left [AddGroup A] (a : A) (f : A → K) :
    av (fun x => f (a+x)) = av f :=
  av_bij (Equiv.addLeft a).bijective f

lemma av_prod (f : A × B → K) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  simp only [av, Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm (Fintype.card B : K)]

lemma av_le {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma av_lower [Nonempty A] {c : ℝ} {f : A → ℝ} (h : ∀ x, c ≤ f x) : c ≤ av f := by
  have he := av_le (f := fun _ => c) h
  rwa [av_const] at he

lemma av_re (f : A → ℂ) : av (fun x => (f x).re) = (av f).re := by
  rw [av, av, Complex.div_natCast_re]
  rw [Complex.re_sum]

lemma av_conj (f : A → ℂ) : av (fun x => conj (f x)) = conj (av f) := by
  rw [av, av, map_div₀, map_sum, map_natCast]

/-- Pointwise unit modulus. -/
def Uni {I : Type} (f : I → ℂ) : Prop := ∀ x, ‖f x‖ = 1

section Pointwise

variable {I : Type} {f g : I → ℂ}

lemma Uni.mul (hf : Uni f) (hg : Uni g) : Uni (fun x => f x * g x) := by
  intro x
  rw [norm_mul, hf x, hg x, one_mul]

lemma Uni.cj (hf : Uni f) : Uni (fun x => conj (f x)) := by
  intro x
  rw [Complex.norm_conj, hf x]

lemma uni_const {c : ℂ} (hc : ‖c‖ = 1) : Uni (fun _ : I => c) := fun _ => hc

lemma uni_one : Uni (fun _ : I => (1 : ℂ)) := uni_const (norm_one : ‖(1:ℂ)‖ = 1)

lemma mul_cj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

lemma cj_mul {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm, mul_cj hz]

end Pointwise

/-- Squared distance for normalized counting measure. -/
def err (f g : A → ℂ) : ℝ := av (fun x => ‖f x - g x‖^2)

lemma err_nonneg (f g : A → ℂ) : 0 ≤ err f g := by
  unfold err av
  positivity

lemma err_symm (f g : A → ℂ) : err f g = err g f := by
  unfold err
  exact av_congr (fun x => by rw [norm_sub_rev])

lemma err_tri (f g h : A → ℂ) : err f h ≤ 2 * (err f g + err g h) := by
  unfold err
  rw [← av_add, ← mul_av]
  apply av_le
  intro x
  have h₁ := norm_add_le (f x - g x) (g x - h x)
  rw [sub_add_sub_cancel] at h₁
  apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
  nlinarith only [sq_nonneg (‖f x - g x‖ - ‖g x - h x‖)]

lemma err_mul_left {u : A → ℂ} (hu : Uni u) (f g : A → ℂ) :
    err (fun x => u x * f x) (fun x => u x * g x) = err f g := by
  apply av_congr
  intro x
  rw [← mul_sub, norm_mul, hu x, one_mul]

lemma err_mul_right {u : A → ℂ} (hu : Uni u) (f g : A → ℂ) :
    err (fun x => f x * u x) (fun x => g x * u x) = err f g := by
  apply av_congr
  intro x
  rw [← sub_mul, norm_mul, hu x, mul_one]

lemma err_conj (f g : A → ℂ) :
    err (fun x => conj (f x)) (fun x => conj (g x)) = err f g := by
  apply av_congr
  intro x
  rw [← map_sub, Complex.norm_conj]

lemma err_mul {f g u v : A → ℂ} (hf : Uni f) (hv : Uni v) :
    err (fun x => f x * u x) (fun x => g x * v x) ≤
    2 * (err f g + err u v) := by
  have ht := err_tri (fun x => f x * u x) (fun x => f x * v x) (fun x => g x * v x)
  rw [err_mul_left hf, err_mul_right hv, add_comm] at ht
  exact ht

lemma err_expand (f g : A → ℂ) :
    err f g = av (fun x => ‖f x‖^2) + av (fun x => ‖g x‖^2) -
      2 * (av (fun x => f x * conj (g x))).re := by
  unfold err
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  rw [av_sub, av_add, mul_av, av_re]

lemma Uni.av_sq [Nonempty A] {f : A → ℂ} (hf : Uni f) :
    av (fun x => ‖f x‖^2) = 1 := by
  simp only [hf _, one_pow, av_const]

variable [Nonempty A]

lemma err_const {f : A → ℂ} (hf : av (fun x => ‖f x‖^2) = 1)
    {c : ℂ} (hc : ‖c‖ = 1) :
    err f (fun _ => c) = 2 - 2 * (av f * conj c).re := by
  rw [err_expand, hf, (uni_const hc).av_sq, av_mul, one_add_one_eq_two]

lemma err_one {f : A → ℂ} (hf : Uni f) :
    err f (fun _ => 1) = 2 - 2 * (av f).re := by
  rw [err_const hf.av_sq (norm_one : ‖(1 : ℂ)‖ = 1), map_one, mul_one]

lemma err_choose_const {f : A → ℂ} (hf : av (fun x => ‖f x‖^2) = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ err f (fun _ => c) = 2 - 2 * ‖av f‖ := by
  obtain ⟨c,hc,h⟩ := Complex.exists_norm_mul_eq_self (av f)
  refine ⟨c,hc,?_⟩
  have hm : av f * conj c = (‖av f‖ : ℂ) := by
    calc
      _ = c * (‖av f‖ : ℂ) * conj c := congrArg (fun z => z * conj c) h.symm
      _ = _ := by rw [mul_comm c, mul_assoc, mul_cj hc, mul_one]
  rw [err_const hf hc, hm, Complex.ofReal_re]

lemma av_sq_lower {f : A → ℂ} (hf : av (fun x => ‖f x‖^2) = 1)
    {c : ℂ} (hc : ‖c‖ = 1) :
    1 - err f (fun _ => c) ≤ ‖av f‖^2 := by
  have h := Complex.re_le_norm (av f * conj c)
  rw [norm_mul, Complex.norm_conj, hc, mul_one] at h
  rw [err_const hf hc]
  nlinarith only [h, sq_nonneg (1 - ‖av f‖)]

lemma err_of_av_sq {f : A → ℂ} (hf : av (fun x => ‖f x‖^2) = 1)
    {t : ℝ} (h : 1 - t ≤ ‖av f‖^2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ err f (fun _ => c) ≤ 2*t := by
  obtain ⟨c,hc,he⟩ := err_choose_const hf
  have hp : ‖av f‖ ≤ 1 := by linarith [err_nonneg f (fun _ => c)]
  refine ⟨c,hc,?_⟩
  nlinarith only [he,h,hp,norm_nonneg (av f)]

end ToroidalQueens.Stability
end

-- StabilityDifference
noncomputable section
open ComplexConjugate

namespace ToroidalQueens.Stability

variable {A : Type} [AddCommGroup A]

/-- Multiplicative difference. -/
def dlt (a : A) (f : A → ℂ) (x : A) : ℂ := f (x+a) * conj (f x)

lemma Uni.dlt {f : A → ℂ} (hf : Uni f) (a : A) : Uni (dlt a f) := by
  intro x
  rw [Stability.dlt, norm_mul, Complex.norm_conj, hf _, hf _, one_mul]

lemma dlt_const {c : ℂ} (hc : ‖c‖ = 1) (a : A) :
    dlt a (fun _ => c) = (fun _ => 1) :=
  funext (fun _ => mul_cj hc)

lemma dlt_mul (a : A) (f g : A → ℂ) :
    dlt a (fun x => f x * g x) = (fun x => dlt a f x * dlt a g x) := by
  funext x
  simp only [dlt, map_mul]
  ring

lemma dlt_add {f : A → ℂ} (hf : Uni f) (a b : A) :
    dlt (a+b) f = (fun x => dlt a f (x+b) * dlt b f x) := by
  funext x
  unfold dlt
  rw [show x+(a+b) = x+b+a by abel]
  calc
    _ = f (x+b+a) * (conj (f (x+b)) * f (x+b)) * conj (f x) := by
      rw [cj_mul (hf _), mul_one]
    _ = _ := by ring

lemma dlt_comm (f : A → ℂ) (a b : A) :
    dlt a (dlt b f) = dlt b (dlt a f) := by
  funext x
  simp only [dlt, map_mul, starRingEnd_self_apply]
  rw [show x+a+b = x+b+a by abel]
  ring

variable [Fintype A]

lemma err_right (a : A) (f g : A → ℂ) :
    err (fun x => f (x+a)) (fun x => g (x+a)) = err f g :=
  av_right a (fun x => ‖f x - g x‖^2)

lemma err_dlt {f g : A → ℂ} (hf : Uni f) (hg : Uni g) (a : A) :
    err (dlt a f) (dlt a g) ≤ 4 * err f g := by
  have h := err_mul (f := fun x => f (x+a)) (g := fun x => g (x+a))
    (u := fun x => conj (f x)) (fun x => hf (x+a)) hg.cj
  rw [err_right, err_conj] at h
  unfold dlt
  linarith only [h]

lemma err_dlt_const {f : A → ℂ} (hf : Uni f) {c : ℂ} (hc : ‖c‖ = 1) (a : A) :
    err (dlt a f) (fun _ => 1) ≤ 4 * err f (fun _ => c) := by
  simpa only [dlt_const hc] using err_dlt hf (uni_const hc) a

lemma av_ne_zero_of_err {f : A → ℂ} (hf : Uni f) {c : ℂ} (hc : ‖c‖ = 1)
    (he : err f (fun _ => c) < 2) : av f ≠ 0 := by
  intro hz
  rw [err_const hf.av_sq hc, hz, zero_mul, Complex.zero_re] at he
  linarith

lemma constant_of_av_ne_zero {f : A → ℂ} (hf : Uni f) (hne : av f ≠ 0)
    (hd : ∀ a : A, ∃ c, dlt a f = (fun _ => c)) :
    ∀ x, f x = f 0 := by
  intro a
  obtain ⟨c, hc⟩ := hd a
  have hshift (x : A) : f (x+a) = c * f x := by
    have he : f (x+a) * conj (f x) = c := congrFun hc x
    rw [← he, mul_assoc, cj_mul (hf x), mul_one]
  have ha : av f = c * av f := by
    calc
      _ = av (fun x => f (x+a)) := (av_right a f).symm
      _ = av (fun x => c * f x) := av_congr hshift
      _ = _ := mul_av c f
  have hc1 : c = 1 := mul_right_cancel₀ hne (ha.symm.trans (one_mul _).symm)
  simpa only [zero_add, hc1, one_mul] using hshift 0

/-- Separation from the constants, using second differences only. -/
lemma quadratic_rigid {f : A → ℂ} (hf : Uni f)
    (hd : ∀ a b : A, ∃ c, dlt b (dlt a f) = (fun _ => c))
    {c : ℂ} (hc : ‖c‖ = 1) (he : err f (fun _ => c) < 1/2) :
    ∀ x, f x = f 0 := by
  apply constant_of_av_ne_zero hf (av_ne_zero_of_err hf hc (by linarith only [he]))
  intro a
  have hs : err (dlt a f) (fun _ => 1) < 2 := by
    linarith only [he, err_dlt_const hf hc a]
  have hn := av_ne_zero_of_err (hf.dlt a) (norm_one : ‖(1 : ℂ)‖ = 1) hs
  exact ⟨_, funext (constant_of_av_ne_zero (hf.dlt a) hn (hd a))⟩

end ToroidalQueens.Stability
end

-- StabilityScale
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.Stability

variable {n : ℕ} [NeZero n]

lemma cast_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

lemma cast_ne : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n

lemma root_sq (n : ℕ) : (Real.sqrt (n : ℝ) : ℂ)^2 = (n : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

lemma root_ne : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 cast_pos).ne'

/-- Normalize a counting-measure vector to an input for the mean. -/
def scale (f : ZMod n → ℂ) (x : ZMod n) : ℂ := (Real.sqrt (n : ℝ) : ℂ) * f x

lemma scale_energy (f : ZMod n → ℂ) :
    av (fun x => ‖scale f x‖^2) = energy f := by
  simp only [av, scale, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_sum, ZMod.card, energy]
  exact mul_div_cancel_left₀ _ cast_pos.ne'

lemma err_scale (f g : ZMod n → ℂ) :
    err (scale f) (scale g) = energy (fun x => f x - g x) := by
  rw [← scale_energy]
  simp only [err, scale, mul_sub]

lemma scale_weighted {w : ZMod n → ℂ} (hw : Uni w)
    {f : ZMod n → ℂ} (hf : energy f = 1) :
    av (fun x => ‖w x * scale f x‖^2) = 1 := by
  simp only [norm_mul, hw _, one_mul, scale_energy, hf]

lemma av_weighted (w f : ZMod n → ℂ) :
    av (fun x => w x * scale f x) = (∑ x, w x * f x) / (Real.sqrt (n : ℝ) : ℂ) := by
  have h (x : ZMod n) : w x * scale f x = (Real.sqrt (n : ℝ) : ℂ) * (w x * f x) := by
    unfold scale
    ring
  simp only [av, h, ← mul_sum, ZMod.card]
  rw [div_eq_div_iff cast_ne root_ne]
  linear_combination (∑ x, w x * f x) * root_sq n

lemma weighted_err {w : ZMod n → ℂ} (hw : Uni w) (f : ZMod n → ℂ) (c : ℂ) :
    err (fun x => w x * scale f x) (fun _ => c) =
      err (scale f) (fun x => c * conj (w x)) := by
  have he (x : ZMod n) : w x * (c * conj (w x)) = c := by
    rw [mul_left_comm, mul_cj (hw x), mul_one]
  rw [← err_mul_left hw (scale f)]
  simp only [he]

lemma weighted_align {w : ZMod n → ℂ} (hw : Uni w)
    {f : ZMod n → ℂ} (hf : energy f = 1)
    {t : ℝ} (h : 1-t ≤ ‖(∑ x, w x * f x) / (Real.sqrt (n : ℝ) : ℂ)‖^2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ err (scale f) (fun x => c * conj (w x)) ≤ 2*t := by
  rw [← av_weighted] at h
  obtain ⟨c,hc,he⟩ := err_of_av_sq (scale_weighted hw hf) h
  exact ⟨c,hc,(weighted_err hw f c).symm.trans_le he⟩

lemma weighted_lower {w : ZMod n → ℂ} (hw : Uni w)
    {f : ZMod n → ℂ} (hf : energy f = 1) {c : ℂ} (hc : ‖c‖ = 1) :
    1 - err (scale f) (fun x => c * conj (w x)) ≤
      ‖(∑ x, w x * f x) / (Real.sqrt (n : ℝ) : ℂ)‖^2 := by
  rw [← av_weighted, ← weighted_err hw]
  exact av_sq_lower (scale_weighted hw hf) hc

end ToroidalQueens.Stability
end

-- StabilityPair
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.Stability

variable {A B : Type} [Fintype A] [Fintype B]

def pair (f : A → ℂ) (g : B → ℂ) (p : A × B) : ℂ := f p.1 * g p.2

omit [Fintype A] [Fintype B] in
lemma Uni.pair {f : A → ℂ} {g : B → ℂ} (hf : Uni f) (hg : Uni g) :
    Uni (pair f g) := by
  intro p
  rw [Stability.pair, norm_mul, hf _, hg _, one_mul]

lemma pair_energy (f : A → ℂ) (g : B → ℂ) :
    av (fun p => ‖pair f g p‖^2) =
      av (fun x => ‖f x‖^2) * av (fun y => ‖g y‖^2) := by
  rw [av_prod]
  simp only [pair, norm_mul, mul_pow, mul_av, av_mul]

lemma pair_err {f f' : A → ℂ} {g g' : B → ℂ}
    (hf : av (fun x => ‖f x‖^2) = 1) (hg : av (fun y => ‖g' y‖^2) = 1) :
    err (pair f g) (pair f' g') ≤ 2 * (err f f' + err g g') := by
  have h₁ : err (pair f g) (pair f g') = err g g' := by
    unfold err pair
    simp only [← mul_sub]
    exact (pair_energy f (fun y => g y - g' y)).trans (by rw [hf, one_mul])
  have h₂ : err (pair f g') (pair f' g') = err f f' := by
    unfold err pair
    simp only [← sub_mul]
    exact (pair_energy (fun x => f x - f' x) g').trans (by rw [hg, mul_one])
  have he := err_tri (pair f g) (pair f g') (pair f' g')
  rw [h₁, h₂, add_comm] at he
  exact he

lemma aligned {f g : A → ℂ} (hf : av (fun x => ‖f x‖^2) = 1)
    (hg : av (fun x => ‖g x‖^2) = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      err f (fun x => c * conj (g x)) = 2 - 2 * ‖av (fun x => f x * g x)‖ := by
  let m := av (fun x => f x * g x)
  obtain ⟨c,hc,h⟩ := Complex.exists_norm_mul_eq_self m
  have h₁ : av (fun x => ‖c * conj (g x)‖^2) = 1 := by
    simp only [norm_mul, hc, Complex.norm_conj, one_mul, hg]
  have h₂ : av (fun x => f x * conj (c * conj (g x))) = (‖m‖ : ℂ) := by
    calc
      _ = av (fun x => f x * g x * conj c) := by
        apply av_congr
        intro x
        rw [map_mul, starRingEnd_self_apply]
        ring
      _ = m * conj c := av_mul _ _
      _ = c * (‖m‖ : ℂ) * conj c := congrArg (fun z => z * conj c) h.symm
      _ = _ := by rw [mul_comm c, mul_assoc, mul_cj hc, mul_one]
  refine ⟨c,hc,?_⟩
  rw [err_expand, h₁, hf, h₂, Complex.ofReal_re, one_add_one_eq_two]

end ToroidalQueens.Stability
end

-- StabilityBoard
noncomputable section
open Finset ComplexConjugate
open ToroidalQueens.Local (Cell lab lab_bijective)

namespace ToroidalQueens.Stability

abbrev Inputs (n : ℕ) := Fin 4 → ZMod n → ℂ

variable {n : ℕ} [NeZero n]

def cell (V : Inputs n) (p : Cell n) : ℂ := ∏ i, V i (lab i p)

def axes (V : Inputs n) : Cell n → ℂ := pair (V 0) (V 1)

def diag (V : Inputs n) (p : Cell n) : ℂ := pair (V 2) (V 3) (diagonals p)

omit [NeZero n] in
lemma cell_eq (V : Inputs n) : cell V = fun p => axes V p * diag V p := by
  funext p
  rw [cell, Fin.prod_univ_four]
  exact mul_assoc (V 0 (lab 0 p) * V 1 (lab 1 p)) (V 2 (lab 2 p)) (V 3 (lab 3 p))

omit [NeZero n] in
lemma axes_uni {V : Inputs n} (h : ∀ i, Uni (V i)) : Uni (axes V) :=
  (h 0).pair (h 1)

omit [NeZero n] in
lemma diag_uni {V : Inputs n} (h : ∀ i, Uni (V i)) : Uni (diag V) :=
  fun p => (h 2).pair (h 3) (diagonals p)

omit [NeZero n] in
lemma cell_uni {V : Inputs n} (h : ∀ i, Uni (V i)) : Uni (cell V) := by
  rw [cell_eq]
  exact (axes_uni h).mul (diag_uni h)

lemma diag_err (hc : n.Coprime 2) (V W : Inputs n) :
    err (diag V) (diag W) = err (pair (V 2) (V 3)) (pair (W 2) (W 3)) :=
  av_bij (diagonals_bijective hc)
    (fun p => ‖pair (V 2) (V 3) p - pair (W 2) (W 3) p‖^2)

lemma cell_err (hc : n.Coprime 2) {V W : Inputs n} (hV : ∀ i, Uni (V i))
    (hW : ∀ i, Uni (W i)) {t : ℝ} (he : ∀ i, err (V i) (W i) ≤ t) :
    err (cell V) (cell W) ≤ 16*t := by
  rw [cell_eq, cell_eq]
  apply le_trans (err_mul (axes_uni hV) (diag_uni hW))
  rw [diag_err hc]
  unfold axes
  have h₁ := pair_err (f' := W 0) (g := V 1) (hV 0).av_sq (hW 1).av_sq
  have h₂ := pair_err (f' := W 2) (g := V 3) (hV 2).av_sq (hW 3).av_sq
  linarith only [h₁,h₂,he 0,he 1,he 2,he 3]

omit [NeZero n] in
lemma lab_add (i : Fin 4) (p q : Cell n) : lab i (p+q) = lab i p + lab i q := by
  fin_cases i <;> simp [lab] <;> abel

lemma av_lab (hc : n.Coprime 2) (i : Fin 4) (f : ZMod n → ℝ) :
    av (fun p => f (lab i p)) = av f := by
  obtain ⟨j,hj⟩ := exists_ne i
  have he := av_bij (lab_bijective hc hj.symm) (fun p : Cell n => f p.1)
  rw [av_prod (fun p : Cell n => f p.1)] at he
  simpa only [av_const] using he

/-- Difference on inputs induced by one board translation. -/
def step (p : Cell n) (V : Inputs n) (i : Fin 4) := dlt (lab i p) (V i)

omit [NeZero n] in
lemma dlt_cell (V : Inputs n) (p : Cell n) : dlt p (cell V) = cell (step p V) := by
  funext x
  simp only [cell, step, dlt, lab_add, map_prod, prod_mul_distrib]

omit [NeZero n] in
lemma dlt_zero {f : ZMod n → ℂ} (hf : Uni f) : dlt 0 f = fun _ => 1 := by
  funext x
  rw [dlt, add_zero, mul_cj (hf x)]

private lemma other_dirs (i : Fin 4) :
    ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by
  fin_cases i
  · exact ⟨1,2,3,by decide⟩
  · exact ⟨0,2,3,by decide⟩
  · exact ⟨0,1,3,by decide⟩
  · exact ⟨0,1,2,by decide⟩

private lemma kernel_step (hc : n.Coprime 2) {i j : Fin 4} (hij : i ≠ j) (a : ZMod n) :
    ∃ p : Cell n, lab i p = a ∧ lab j p = 0 := by
  obtain ⟨p,hp⟩ := (lab_bijective hc hij).2 (a,0)
  exact ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

lemma isolate (hc : n.Coprime 2) {V : Inputs n} (hV : ∀ i, Uni (V i))
    (i : Fin 4) (a b c : ZMod n) :
    ∃ p q r : Cell n, dlt r (dlt q (dlt p (cell V))) =
      fun x => dlt c (dlt b (dlt a (V i))) (lab i x) := by
  obtain ⟨j,k,l,hj,hk,hl,hm⟩ := other_dirs i
  obtain ⟨p,ha,hp⟩ := kernel_step hc hj a
  obtain ⟨q,hb,hq⟩ := kernel_step hc hk b
  obtain ⟨r,hc',hr⟩ := kernel_step hc hl c
  refine ⟨p,q,r,?_⟩
  rw [dlt_cell, dlt_cell, dlt_cell]
  funext x
  rw [cell, prod_eq_single i]
  · simp only [step, ha, hb, hc']
  · intro m _ hne
    unfold step
    rcases hm m with hi | hj' | hk' | hl'
    · exact (hne hi).elim
    · subst m
      rw [hp, dlt_zero (hV j), dlt_const norm_one, dlt_const norm_one]
    · subst m
      rw [hq, dlt_zero ((hV k).dlt _), dlt_const norm_one]
    · subst m
      rw [hr, dlt_zero (((hV l).dlt _).dlt _)]
  · simp

lemma third_differences (hc : n.Coprime 2) {V : Inputs n} (hV : ∀ i, Uni (V i))
    {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (he : err (cell V) (fun _ => u) ≤ t)
    (i : Fin 4) (a b c : ZMod n) :
    err (dlt c (dlt b (dlt a (V i)))) (fun _ => 1) ≤ 64*t := by
  obtain ⟨p,q,r,hs⟩ := isolate hc hV i a b c
  have hU := cell_uni hV
  have h₁ := err_dlt_const hU hu p
  have h₂ := err_dlt_const (hU.dlt p) (norm_one : ‖(1 : ℂ)‖ = 1) q
  have h₃ := err_dlt_const ((hU.dlt p).dlt q) (norm_one : ‖(1 : ℂ)‖ = 1) r
  have h : err (dlt r (dlt q (dlt p (cell V)))) (fun _ => 1) ≤ 64*t := by
    linarith only [he,h₁,h₂,h₃]
  rw [hs] at h
  exact (av_lab hc i (fun x => ‖dlt c (dlt b (dlt a (V i))) x - 1‖^2)).symm.trans_le h

end ToroidalQueens.Stability
end

-- StabilityCharacter
noncomputable section
open ComplexConjugate

namespace ToroidalQueens.Stability

variable {n : ℕ} [NeZero n]

/-- The canonical complex character. -/
abbrev wave (r : ZMod n) : ℂ := ZMod.stdAddChar r

lemma wave_unit (r : ZMod n) : ‖wave r‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle r)

lemma wave_zero : wave (0 : ZMod n) = 1 := AddChar.map_zero_eq_one _

lemma wave_add (a b : ZMod n) : wave (a+b) = wave a * wave b :=
  AddChar.map_add_eq_mul _ _ _

lemma wave_neg (a : ZMod n) : wave (-a) = conj (wave a) := by
  rw [wave, AddChar.map_neg_eq_inv, Complex.inv_eq_conj (wave_unit _)]

lemma wave_sub (a b : ZMod n) : wave (a-b) = wave a * conj (wave b) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

lemma wave_inj {a b : ZMod n} : wave a = wave b ↔ a = b :=
  ZMod.injective_stdAddChar.eq_iff

/-- The frequency `r`, with positive exponent convention. -/
def lin (r x : ZMod n) : ℂ := wave (r*x)

lemma lin_uni (r : ZMod n) : Uni (lin r) := fun _ => wave_unit _

lemma lin_plus (r a x : ZMod n) : lin r (x+a) = lin r x * lin r a := by
  unfold lin
  rw [mul_add, wave_add]

lemma lin_add (r s x : ZMod n) : lin (r+s) x = lin r x * lin s x := by
  unfold lin
  rw [add_mul, wave_add]

/-- A quadratic exponential with the constant phase removed. -/
def chirp (q r x : ZMod n) : ℂ := wave (q*x^2+r*x)

lemma chirp_uni (q r : ZMod n) : Uni (chirp q r) := fun _ => wave_unit _

lemma chirp_zero (q r : ZMod n) : chirp q r 0 = 1 := by
  simp [chirp]

lemma chirp_dlt (q r a : ZMod n) :
    dlt a (chirp q r) = (fun x => chirp q r a * lin (2*q*a) x) := by
  funext x
  unfold dlt chirp lin
  rw [← wave_sub, ← wave_add]
  congr 1
  ring

section Rigidity

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma wave_rigid (p : A → ZMod n) (h0 : p 0 = 0)
    (hd : ∀ a b : A, ∃ k, ∀ x, p (x+b+a) - p (x+b) - (p (x+a) - p x) = k)
    {c d : ℂ} (hc : ‖c‖ = 1) (hd' : ‖d‖ = 1)
    (he : err (fun x => c * wave (p x)) (fun _ => d) < 1/2) :
    ∀ x, p x = 0 := by
  let f (x : A) := c * wave (p x)
  have hf : Uni f := (uni_const hc).mul (fun _ => wave_unit _)
  have heq (a : A) : dlt a f = (fun x => wave (p (x+a) - p x)) := by
    unfold f
    rw [dlt_mul, dlt_const hc]
    funext x
    rw [one_mul, dlt, wave_sub]
  have hdd (a b : A) : ∃ u, dlt b (dlt a f) = (fun _ => u) := by
    obtain ⟨k,hk⟩ := hd a b
    refine ⟨wave k, ?_⟩
    rw [heq]
    funext x
    rw [dlt, ← wave_sub, hk]
  intro x
  have he' : c * wave (p x) = c * wave (p 0) := quadratic_rigid hf hdd hd' he x
  rw [h0] at he'
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  exact wave_inj.mp (mul_left_cancel₀ hc0 he')

end Rigidity

lemma chirp_equal {q r q' r' : ZMod n} {c d : ℂ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (he : err (fun x => c * chirp q r x) (fun x => d * chirp q' r' x) < 1/2) :
    ∀ x, q*x^2+r*x = q'*x^2+r'*x := by
  let p (x : ZMod n) := q*x^2+r*x - (q'*x^2+r'*x)
  have h0 : p 0 = 0 := by simp [p]
  have hdd (a b : ZMod n) :
      ∃ k, ∀ x, p (x+b+a) - p (x+b) - (p (x+a) - p x) = k := by
    refine ⟨2*(q-q')*a*b, ?_⟩
    intro x
    unfold p
    ring
  have hmul (x : ZMod n) :
      c * chirp q r x * conj (chirp q' r' x) = c * wave (p x) := by
    unfold p chirp
    rw [mul_assoc, wave_sub]
  have hmul' (x : ZMod n) : d * chirp q' r' x * conj (chirp q' r' x) = d := by
    rw [mul_assoc, mul_cj (chirp_uni q' r' x), mul_one]
  rw [← err_mul_right (chirp_uni q' r').cj] at he
  simp only [hmul, hmul'] at he
  exact fun x => sub_eq_zero.mp (wave_rigid p h0 hdd hc hd he x)

end ToroidalQueens.Stability
end

-- StabilityCompatibility
noncomputable section
open Finset ComplexConjugate
open ToroidalQueens.Local (Cell lab)

namespace ToroidalQueens.Stability

variable {n : ℕ} [NeZero n]

def total (q r : Fin 4 → ZMod n) (p : Cell n) : ZMod n :=
  ∑ i, (q i * (lab i p)^2 + r i * lab i p)

def model (q r : Fin 4 → ZMod n) (c : Fin 4 → ℂ) : Inputs n :=
  fun i x => c i * chirp (q i) (r i) x

lemma model_uni (q r : Fin 4 → ZMod n) {c : Fin 4 → ℂ} (hc : Uni c) (i : Fin 4) :
    Uni (model q r c i) := (uni_const (hc i)).mul (chirp_uni _ _)

lemma cell_model (q r : Fin 4 → ZMod n) (c : Fin 4 → ℂ) :
    cell (model q r c) = fun p => (∏ i, c i) * wave (total q r p) := by
  funext p
  simp only [cell, model, chirp, total, Fin.sum_univ_four, Fin.prod_univ_four, wave_add]
  ring

lemma total_zero (q r : Fin 4 → ZMod n) {c : Fin 4 → ℂ} (hc : Uni c)
    {u : ℂ} (hu : ‖u‖ = 1)
    (he : err (cell (model q r c)) (fun _ => u) < 1/2) :
    ∀ p, total q r p = 0 := by
  rw [cell_model] at he
  have h₀ : total q r 0 = 0 := by
    have hz (i : Fin 4) : lab i (0 : Cell n) = 0 := by fin_cases i <;> simp [lab]
    simp [total, hz]
  have hprod : ‖∏ i, c i‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one (fun i _ => hc i)
  refine wave_rigid (total q r) h₀ ?_ hprod hu he
  intro a b
  refine ⟨∑ i, 2*q i*lab i a*lab i b, ?_⟩
  intro p
  simp only [total, lab_add, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The minus sign matches the convention for `overlap`, which twists by
positive exponents before averaging. -/
lemma compatible_model (hc : n.Coprime 2) (q r : Fin 4 → ZMod n)
    (hz : ∀ p, total q r p = 0) :
    ∃ v : Parameters n, ∀ i x, conj (weights (phasesFromParameters v).val (i,x)) =
      chirp (q i) (r i) x := by
  let e (i : Fin 4) (x : ZMod n) := -(q i*x^2+r i*x)
  let p : Phase n := ⟨e 0,e 1,e 2,e 3⟩
  have he (i : Fin 4) : e i 0 = 0 := by simp [e]
  have hp : Compatible p := by
    refine ⟨he 0,he 1,he 2,he 3,?_⟩
    intro x y
    have h := hz (x,y)
    rw [total, Fin.sum_univ_four] at h
    change -(q 0*x^2+r 0*x) + -(q 1*y^2+r 1*y) +
      -(q 2*(x+y)^2+r 2*(x+y)) + -(q 3*(x-y)^2+r 3*(x-y)) = 0
    change q 0*x^2+r 0*x + (q 1*y^2+r 1*y) +
      (q 2*(x+y)^2+r 2*(x+y)) + (q 3*(x-y)^2+r 3*(x-y)) = 0 at h
    linear_combination -h
  obtain ⟨v, hv⟩ := (phases_bijective hc).2 ⟨p,hp⟩
  refine ⟨v,fun i x => ?_⟩
  have hv' : (phasesFromParameters v).val = p := congrArg Subtype.val hv
  have hweight : weights p (i,x) = wave (e i x) := by fin_cases i <;> rfl
  rw [hv', hweight]
  unfold e chirp
  rw [wave_neg, starRingEnd_self_apply]

end ToroidalQueens.Stability
end

-- StabilityFlat
noncomputable section
open Finset ComplexConjugate MvPolynomial
open ToroidalQueens.Local (Cell)

namespace ToroidalQueens.Stability

variable {n : ℕ} [NeZero n]

/-- On zero coordinates any phase suffices. -/
lemma scale_to_phase {f v : ZMod n → ℂ} (hv : Uni v)
    (h : ∀ x, v x * (‖f x‖ : ℂ) = f x) :
    err (scale f) v = ∑ x, (‖f x‖ - (Real.sqrt (n : ℝ))⁻¹)^2 := by
  let g (x : ZMod n) := v x * (Real.sqrt (n : ℝ) : ℂ)⁻¹
  have hs : scale g = v := by
    funext x
    unfold scale g
    rw [mul_left_comm, mul_inv_cancel₀ root_ne, mul_one]
  rw [← hs, err_scale, energy]
  apply sum_congr rfl
  intro x _
  have he : f x - g x = v x * (↑(‖f x‖ - (Real.sqrt (n : ℝ))⁻¹) : ℂ) := by
    unfold g
    rw [Complex.ofReal_sub, Complex.ofReal_inv, mul_sub, h]
  rw [he, norm_mul, hv x, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal, sq]

def normalized (z : Label (ZMod n) → ℂ) (d : Fin 4) := scale (fun x => z (d,x))

lemma flat_phases {z : Label (ZMod n) → ℂ} {κ : ℝ} (hf : IsFlat κ z) :
    ∃ V : Inputs n, (∀ i, Uni (V i)) ∧ ∀ i, err (normalized z i) (V i) ≤ κ := by
  choose V hv he using fun (i : Fin 4) (x : ZMod n) =>
    Complex.exists_norm_mul_eq_self (z (i,x))
  refine ⟨V,hv,fun i => ?_⟩
  exact (scale_to_phase (f := fun x => z (i,x)) (hv i) (he i)).trans_le (hf i).le

lemma normalized_unit {z : Label (ZMod n) → ℂ} (hu : UnitBlocks z) (i : Fin 4) :
    av (fun x => ‖normalized z i x‖^2) = 1 := (scale_energy _).trans (hu i)

lemma normalized_mean (z : Label (ZMod n) → ℂ) :
    av (fun p => axes (normalized z) p * diag (normalized z) p) =
      eval z (boardPolynomial ℂ (ZMod n)) := by
  let a (p : Cell n) := z (0,p.1) * z (1,p.2) * z (2,p.1+p.2) * z (3,p.1-p.2)
  have hs : (Real.sqrt (n : ℝ) : ℂ)^4 = (n : ℂ)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, root_sq]
  have h (p : Cell n) :
      axes (normalized z) p * diag (normalized z) p = (n : ℂ)^2 * a p := by
    rw [← hs]
    simp only [axes, diag, pair, normalized, scale, diagonals, a]
    ring
  have hn := pow_ne_zero 2 (cast_ne (n := n))
  simp only [av, h, ← mul_sum, Local.cell_card, Nat.cast_pow, mul_div_cancel_left₀ _ hn]
  rw [Fintype.sum_prod_type]
  simp only [boardPolynomial, cellMonomial, map_sum, map_mul, eval_X, a]

private lemma transfer_alignment {U V : Inputs n} (hc : n.Coprime 2)
    (hU : ∀ i, av (fun x => ‖U i x‖^2) = 1) (hV : ∀ i, Uni (V i))
    {κ : ℝ} (hnear : 1-κ ≤ ‖av (fun p => axes U p * diag U p)‖)
    (he : ∀ i, err (U i) (V i) ≤ κ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ err (cell V) (fun _ => c) ≤ 32*κ := by
  have hx : av (fun p => ‖axes U p‖^2) = 1 := by
    rw [axes, pair_energy, hU 0, hU 1, one_mul]
  have hy : av (fun p => ‖diag U p‖^2) = 1 := by
    have h := av_bij (diagonals_bijective hc) (fun p => ‖pair (U 2) (U 3) p‖^2)
    rw [pair_energy, hU 2, hU 3, one_mul] at h
    exact h
  obtain ⟨c,hc',ha⟩ := aligned hx hy
  have h₁ : err (axes V) (axes U) ≤ 4*κ := by
    rw [err_symm]
    unfold axes
    have h := pair_err (f' := V 0) (g := U 1) (hU 0) (hV 1).av_sq
    linarith only [h, he 0, he 1]
  have h₂ : err (diag U) (diag V) ≤ 4*κ := by
    rw [diag_err hc]
    have h := pair_err (f' := V 2) (g := U 3) (hU 2) (hV 3).av_sq
    linarith only [h, he 2, he 3]
  have h₃ : err (axes U) (fun p => c * conj (diag V p)) ≤ 12*κ := by
    apply le_trans (err_tri _ (fun p => c * conj (diag U p)) _)
    rw [err_mul_left (uni_const hc'), err_conj]
    linarith only [ha,hnear,h₂]
  have h₄ : err (axes V) (fun p => c * conj (diag V p)) ≤ 32*κ := by
    apply le_trans (err_tri _ (axes U) _)
    linarith only [h₁,h₃]
  have hmul (p : Cell n) : c * conj (diag V p) * diag V p = c := by
    rw [mul_assoc, cj_mul (diag_uni hV p), mul_one]
  rw [← err_mul_right (diag_uni hV)] at h₄
  simp only [hmul] at h₄
  rw [cell_eq]
  exact ⟨c,hc',h₄⟩

lemma phases_of_near_extremizer (hc : n.Coprime 2) {z : Label (ZMod n) → ℂ}
    (hu : UnitBlocks z) {κ : ℝ}
    (ht : 1-κ ≤ ‖eval z (boardPolynomial ℂ (ZMod n))‖) (hf : IsFlat κ z) :
    ∃ V : Inputs n, (∀ i, Uni (V i)) ∧ (∀ i, err (normalized z i) (V i) ≤ κ) ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ err (cell V) (fun _ => c) ≤ 32*κ := by
  obtain ⟨V,hV,he⟩ := flat_phases hf
  rw [← normalized_mean] at ht
  exact ⟨V,hV,he,transfer_alignment hc (normalized_unit hu) hV ht he⟩

end ToroidalQueens.Stability
end

-- StabilityFourier
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.Stability

variable {n : ℕ} [NeZero n]

def ft (f : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  av (fun x => f x * conj (lin r x))

def corr (f : ZMod n → ℂ) (a : ZMod n) : ℂ := av (dlt a f)

lemma sum_lin (x : ZMod n) : (∑ r, lin r x) = if x = 0 then (n : ℂ) else 0 := by
  simp only [lin, wave, mul_comm _ x]
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

lemma sum_ft (f : ZMod n → ℂ) : ∑ r, ft f r = f 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h (x : ZMod n) : ∑ r, conj (lin r x) = if x = 0 then (n : ℂ) else 0 := by
    rw [← map_sum, sum_lin]
    split_ifs <;> simp
  simp only [ft, av, ZMod.card, ← sum_div]
  rw [sum_comm]
  simp only [← mul_sum, h, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    mul_div_cancel_right₀ _ hn]

lemma av_corr (f : ZMod n → ℂ) : av (corr f) = (↑(‖av f‖^2) : ℂ) := by
  unfold corr dlt
  rw [av_comm (fun a x => f (x+a) * conj (f x))]
  simp only [av_mul, av_left]
  rw [mul_av, av_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ft_corr (f : ZMod n → ℂ) (r : ZMod n) :
    ft (corr f) r = (↑(‖ft f r‖^2) : ℂ) := by
  let g (x : ZMod n) := f x * conj (lin r x)
  have hd (a x : ZMod n) : dlt a f x * conj (lin r a) = dlt a g x := by
    unfold dlt g
    rw [lin_plus, map_mul, map_mul, starRingEnd_self_apply]
    calc
      _ = f (x+a) * conj (f x) * conj (lin r a) * (conj (lin r x) * lin r x) := by
        rw [cj_mul (lin_uni r x), mul_one]
      _ = _ := by ring
  change av (fun a => av (dlt a f) * conj (lin r a)) = (↑(‖av g‖^2) : ℂ)
  rw [← av_corr]
  apply av_congr
  intro a
  rw [← av_mul]
  exact av_congr (hd a)

lemma parseval (f : ZMod n → ℂ) :
    (∑ r, ‖ft f r‖^2) = av (fun x => ‖f x‖^2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [← ft_corr]
  rw [sum_ft]
  simp only [corr, av, dlt, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

lemma fourth (f : ZMod n → ℂ) :
    av (fun a => ‖corr f a‖^2) = ∑ r, ‖ft f r‖^2 * ‖ft f r‖^2 := by
  rw [← parseval]
  simp only [ft_corr, Complex.norm_of_nonneg (sq_nonneg _)]
  exact sum_congr rfl (fun _ _ => sq _)

lemma large_coefficient {f : ZMod n → ℂ} (hf : Uni f) {t : ℝ}
    (h : ∀ a, 1-t ≤ ‖corr f a‖^2) : ∃ r, 1-t ≤ ‖ft f r‖^2 := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun r => ‖ft f r‖^2) univ_nonempty
  refine ⟨r, ?_⟩
  calc
    _ ≤ av (fun a => ‖corr f a‖^2) := av_lower h
    _ = _ := fourth f
    _ ≤ ∑ s, ‖ft f s‖^2 * ‖ft f r‖^2 :=
      sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hr s hs) (sq_nonneg _))
    _ = _ := by rw [← sum_mul, parseval, hf.av_sq, one_mul]

lemma linear_approx {f : ZMod n → ℂ} (hf : Uni f) {t : ℝ}
    (h : ∀ a, 1-t ≤ ‖corr f a‖^2) :
    ∃ r : ZMod n, ∃ c : ℂ, ‖c‖ = 1 ∧ err f (fun x => c * lin r x) ≤ 2*t := by
  obtain ⟨r, hr⟩ := large_coefficient hf h
  obtain ⟨c, hc, he⟩ := err_of_av_sq (hf.mul (lin_uni r).cj).av_sq hr
  refine ⟨r, c, hc, ?_⟩
  have heq (x : ZMod n) : c * lin r x * conj (lin r x) = c := by
    rw [mul_assoc, mul_cj (lin_uni r x), mul_one]
  rw [← err_mul_right (lin_uni r).cj]
  simp only [heq]
  exact he

/-- If all second differences lie close to one, one character suffices. -/
lemma linear_inverse {f : ZMod n → ℂ} (hf : Uni f) {t : ℝ}
    (h : ∀ a b, err (dlt b (dlt a f)) (fun _ => 1) ≤ t) :
    ∃ r : ZMod n, ∃ c : ℂ, ‖c‖ = 1 ∧ err f (fun x => c * lin r x) ≤ t := by
  have hl (a : ZMod n) : 1-t/2 ≤ ‖corr f a‖^2 := by
    have hu (b : ZMod n) : 1-t/2 ≤ (corr (dlt a f) b).re := by
      have hd := h a b
      rw [err_one ((hf.dlt a).dlt b)] at hd
      unfold corr
      linarith only [hd]
    have hm := av_lower hu
    rw [av_re, av_corr, Complex.ofReal_re] at hm
    exact hm
  obtain ⟨r,c,hc,he⟩ := linear_approx hf hl
  exact ⟨r,c,hc,by linarith only [he]⟩

end ToroidalQueens.Stability
end

-- StabilityInverse
noncomputable section
open ComplexConjugate

namespace ToroidalQueens.Stability

variable {n : ℕ} [NeZero n]

lemma lin_equal {r s : ZMod n} {c d : ℂ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (he : err (fun x => c * lin r x) (fun x => d * lin s x) < 1/2) : r = s := by
  have he' : err (fun x => c * chirp 0 r x) (fun x => d * chirp 0 s x) < 1/2 := by
    simpa only [chirp, zero_mul, zero_add, lin] using he
  simpa only [zero_mul, zero_add, mul_one] using chirp_equal hc hd he' 1

/-- The frequencies of the linear approximants to the first differences
satisfy the additive equation exactly. -/
lemma frequencies_add {f : ZMod n → ℂ} (hf : Uni f) {t : ℝ} (ht : t < 1/20)
    (w : ZMod n → ZMod n) (c : ZMod n → ℂ) (hc : Uni c)
    (he : ∀ a, err (dlt a f) (fun x => c a * lin (w a) x) ≤ t)
    (a b : ZMod n) : w (a+b) = w a + w b := by
  let g (a x : ZMod n) := c a * lin (w a) x
  have hg (a : ZMod n) : Uni (g a) := (uni_const (hc a)).mul (lin_uni (w a))
  let d := c a * c b * lin (w a) b
  have hd : ‖d‖ = 1 := by
    unfold d
    rw [norm_mul, norm_mul, hc a, hc b, lin_uni (w a) b, one_mul, one_mul]
  have hprod : (fun x => g a (x+b) * g b x) = (fun x => d * lin (w a+w b) x) := by
    funext x
    unfold d g
    rw [lin_plus, lin_add]
    ring
  have hp : err (dlt (a+b) f) (fun x => d * lin (w a+w b) x) ≤ 4*t := by
    rw [dlt_add hf, ← hprod]
    have ha : Uni (fun x => dlt a f (x+b)) := fun x => hf.dlt a (x+b)
    apply le_trans (err_mul ha (hg b))
    rw [err_right]
    change 2 * (err (dlt a f) (fun x => c a * lin (w a) x) +
      err (dlt b f) (fun x => c b * lin (w b) x)) ≤ 4*t
    linarith only [he a, he b]
  apply lin_equal (hc (a+b)) hd
  apply lt_of_le_of_lt (err_tri _ (dlt (a+b) f) _)
  rw [err_symm _ (dlt (a+b) f)]
  linarith only [ht, hp, he (a+b)]

lemma cyclic_slope (hodd : n.Coprime 2) (w : ZMod n → ZMod n)
    (h : ∀ a b, w (a+b) = w a + w b) : ∃ q, ∀ a, w a = 2*q*a := by
  obtain ⟨q,hq⟩ := (two_bijective hodd).2 (w 1)
  change 2*q = w 1 at hq
  have h0 : w 0 = 0 := by
    have he := h 0 0
    rw [zero_add] at he
    exact add_left_cancel (show w 0 + w 0 = w 0 + 0 by rw [← he, add_zero])
  have hk (k : ℕ) : w k = 2*q*(k : ZMod n) := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [Nat.cast_succ, h, ih, mul_add, mul_one, hq]
  refine ⟨q, fun a => ?_⟩
  simpa only [ZMod.natCast_zmod_val] using hk a.val

omit [NeZero n] in
lemma dlt_cj (f : ZMod n → ℂ) (a : ZMod n) :
    dlt a (fun x => conj (f x)) = (fun x => conj (dlt a f x)) := by
  funext x
  rw [dlt, dlt, map_mul]

/-- Remove the common quadratic coefficient. A second application of the
fourth moment recovers the linear coefficient. -/
lemma integrate_frequencies {f : ZMod n → ℂ} (hf : Uni f) {t : ℝ}
    (q : ZMod n) (c : ZMod n → ℂ) (hc : Uni c)
    (he : ∀ a, err (dlt a f) (fun x => c a * lin (2*q*a) x) ≤ t) :
    ∃ r : ZMod n, ∃ d : ℂ, ‖d‖ = 1 ∧ err f (fun x => d * chirp q r x) ≤ 2*t := by
  let g (x : ZMod n) := f x * conj (chirp q 0 x)
  have hg : Uni g := hf.mul (chirp_uni q 0).cj
  have hlarge (a : ZMod n) : 1-t ≤ ‖corr g a‖^2 := by
    let u := c a * conj (chirp q 0 a)
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_mul, hc a, Complex.norm_conj, chirp_uni q 0 a, one_mul]
    have hmul (x : ZMod n) :
        c a * lin (2*q*a) x * conj (dlt a (chirp q 0) x) = u := by
      rw [chirp_dlt, map_mul]
      calc
        _ = u * (lin (2*q*a) x * conj (lin (2*q*a) x)) := by unfold u; ring
        _ = u := by rw [mul_cj (lin_uni _ _), mul_one]
    have h' := he a
    rw [← err_mul_right ((chirp_uni q 0).dlt a).cj] at h'
    simp only [hmul] at h'
    have hnear : err (dlt a g) (fun _ => u) ≤ t := by
      unfold g
      rw [dlt_mul, dlt_cj]
      exact h'
    exact (sub_le_sub_left hnear 1).trans (av_sq_lower (hg.dlt a).av_sq hu)
  obtain ⟨r,d,hd,he'⟩ := linear_approx hg hlarge
  refine ⟨r,d,hd,?_⟩
  have hmul (x : ZMod n) : d * chirp q r x * conj (chirp q 0 x) = d * lin r x := by
    unfold chirp lin
    rw [mul_assoc, ← wave_sub]
    rw [show q*x^2+r*x-(q*x^2+0*x) = r*x by ring]
  rw [← err_mul_right (chirp_uni q 0).cj]
  simp only [hmul]
  exact he'

/-- Uniform inverse lemma used by the board. Uniform control of *all*
third differences yields one approximating quadratic phase. -/
lemma quadratic_inverse (hodd : n.Coprime 2) {f : ZMod n → ℂ} (hf : Uni f)
    {t : ℝ} (ht : t < 1/20)
    (h : ∀ a b c, err (dlt c (dlt b (dlt a f))) (fun _ => 1) ≤ t) :
    ∃ q r : ZMod n, ∃ d : ℂ, ‖d‖ = 1 ∧ err f (fun x => d * chirp q r x) ≤ 2*t := by
  choose w c hc he using fun a => linear_inverse (hf.dlt a) (h a)
  obtain ⟨q, hq⟩ := cyclic_slope hodd w (frequencies_add hf ht w c hc he)
  simp only [hq] at he
  exact ⟨q, integrate_frequencies hf q c hc he⟩

end ToroidalQueens.Stability
end

-- StabilitySeparation
noncomputable section
open ComplexConjugate

namespace ToroidalQueens

variable {n : ℕ} [NeZero n]

namespace Stability

omit [NeZero n] in
lemma coprime_two (h : n.Coprime 6) : n.Coprime 2 := by
  have hc : n.Coprime (2*3) := h
  exact (Nat.coprime_mul_iff_right.mp hc).1

lemma near_chirp {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/10)
    {f : ZMod n → ℂ} (hf : energy f = 1)
    {q r q' r' : ZMod n}
    (hv : 1 - η^2 < ‖(∑ x, chirp q r x * f x) / (Real.sqrt (n : ℝ) : ℂ)‖^2)
    (hw : 1 - η^2 < ‖(∑ x, chirp q' r' x * f x) / (Real.sqrt (n : ℝ) : ℂ)‖^2) :
    ∀ x, q*x^2+r*x = q'*x^2+r'*x := by
  obtain ⟨c,hc,he⟩ := weighted_align (chirp_uni q r) hf hv.le
  obtain ⟨d,hd,he'⟩ := weighted_align (chirp_uni q' r') hf hw.le
  have he'' : err (fun x => c * conj (chirp q r x))
      (fun x => d * conj (chirp q' r' x)) < 1/2 := by
    apply lt_of_le_of_lt (err_tri _ (scale f) _)
    rw [err_symm _ (scale f)]
    linarith only [he, he', pow_le_pow_left₀ hη.le hsmall 2]
  rw [← err_conj] at he''
  simp only [map_mul, starRingEnd_self_apply] at he''
  exact chirp_equal ((Complex.norm_conj _).trans hc) ((Complex.norm_conj _).trans hd) he''

end Stability

open Stability

/-- Two near-optimal quadratic directions for a tuple of unit vectors agree. -/
theorem near_unique (hc : n.Coprime 6) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/10)
    {z : Label (ZMod n) → ℂ} (hu : UnitBlocks z)
    {v w : Parameters n} (hv : IsNear η v z) (hw : IsNear η w z) : v = w := by
  apply (phases_bijective (coprime_two hc)).1
  apply Subtype.ext
  apply PhaseTuple.ext
  · exact funext (near_chirp hη hsmall (hu 0)
      (q := -2*v.1) (r := -v.2.1-v.2.2) (q' := -2*w.1) (r' := -w.2.1-w.2.2)
      (hv 0) (hw 0))
  · exact funext (near_chirp hη hsmall (hu 1)
      (q := -2*v.1) (r := -v.2.1+v.2.2) (q' := -2*w.1) (r' := -w.2.1+w.2.2)
      (hv 1) (hw 1))
  · exact funext (near_chirp hη hsmall (hu 2)
      (q := v.1) (r := v.2.1) (q' := w.1) (r' := w.2.1) (hv 2) (hw 2))
  · exact funext (near_chirp hη hsmall (hu 3)
      (q := v.1) (r := v.2.2) (q' := w.1) (r' := w.2.2) (hv 3) (hw 3))

end ToroidalQueens
end

-- Stability
noncomputable section
open MvPolynomial ComplexConjugate

namespace ToroidalQueens

open Stability

variable {n : ℕ} [NeZero n]

/-- Quantitative rigidity. No lower bound on prime factors beyond oddness
is needed for the analytic estimate. -/
theorem stability_bound (hc : n.Coprime 2) {κ : ℝ} (hk : κ ≤ 1/1000000)
    {z : Label (ZMod n) → ℂ} (hu : UnitBlocks z)
    (ht : 1-κ ≤ ‖eval z (boardPolynomial ℂ (ZMod n))‖) (hf : IsFlat κ z) :
    ∃ v : Parameters n, ∀ i, 1 - 8194*κ ≤ ‖overlap v z i‖^2 := by
  obtain ⟨V,hV,he,u,hu',he'⟩ := phases_of_near_extremizer hc hu ht hf
  have hs : 64*(32*κ) < 1/20 := by linarith only [hk]
  choose q r c hcu herr using fun i =>
    quadratic_inverse hc (hV i) hs (third_differences hc hV hu' he' i)
  have hh : ∀ i, err (V i) (model q r c i) ≤ 2*(64*(32*κ)) := herr
  have hcell := cell_err hc hV (model_uni q r hcu) hh
  have hclose : err (cell (model q r c)) (fun _ => u) < 1/2 := by
    apply lt_of_le_of_lt (err_tri _ (cell V) _)
    rw [err_symm _ (cell V)]
    linarith only [hcell,he',hk]
  obtain ⟨v,hv⟩ := compatible_model hc q r (total_zero q r hcu hu' hclose)
  refine ⟨v, fun i => ?_⟩
  let w (x : ZMod n) := weights (phasesFromParameters v).val (i,x)
  have hw : Uni w := by
    intro x
    simp only [w, weights, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hh' : err (normalized z i) (fun x => c i * conj (w x)) ≤ 8194*κ := by
    unfold w
    simp only [hv]
    apply le_trans (err_tri _ (V i) _)
    linarith only [he i, herr i]
  exact (sub_le_sub_left hh' 1).trans (weighted_lower hw (hu i) (hcu i))

/-- Qualitative version with a common threshold for the two hypotheses. -/
theorem stable (η : ℝ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (n : ℕ) [NeZero n], n.Coprime 6 →
      ∀ z : Label (ZMod n) → ℂ, UnitBlocks z →
        1-κ ≤ ‖eval z (boardPolynomial ℂ (ZMod n))‖ → IsFlat κ z →
        ∃ v, IsNear η v z := by
  let κ := min (1/1000000 : ℝ) (η^2/10000)
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hκ,?_⟩
  intro n _ hc z hu ht hf
  have hk : κ ≤ 1/1000000 := min_le_left _ _
  have hη' : κ ≤ η^2/10000 := min_le_right _ _
  obtain ⟨v,hv⟩ := stability_bound (coprime_two hc) hk hu ht hf
  exact ⟨v, fun i => by linarith only [hv i, hκ, hη']⟩

end ToroidalQueens
end

-- Pointwise
noncomputable section

namespace ToroidalQueens

open ToroidalQueens.Pointwise

/-- For every sufficiently small fixed degree fraction, all perturbed
inputs enjoy a uniform exponential saving beyond the Gaussian scale. -/
theorem pointwise : PointwiseEstimate := by
  obtain ⟨d,hd,hwin⟩ := windows
  refine ⟨d, hd, ?_⟩
  intro δ hδ hd'
  obtain ⟨η,q,w⟩ := hwin δ hδ hd'
  obtain ⟨κ,hκ,hstab⟩ := stable η w.near_pos
  let γ := min (δ/128) (κ/128)
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨N,hN⟩ := absorb hγ
  refine ⟨γ, hγ, γ, hγ, N, ?_⟩
  intro n inst hn hc z W y hw hb ha
  rw [mul_assoc]
  apply le_trans _ (hN n hn)
  exact assemble (Stability.coprime_two hc) w hγ.le (min_le_left _ _) (min_le_right _ _)
    (hstab n hc) (by
      intro u hu v t hv ht
      exact near_unique hc w.near_pos w.near_small hu hv ht)
    z W y hw hb ha

end ToroidalQueens
end

-- PointwiseNetEnergy
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.PNet

variable {I J : Type} [Fintype I] [Fintype J]

def E (u : I → ℂ) : ℝ := ∑ i, ‖u i‖^2

def dot (u v : I → ℂ) : ℝ := ∑ i, (u i * conj (v i)).re

theorem E_nn (u : I → ℂ) : 0 ≤ E u := sum_nonneg fun _ _ => sq_nonneg _

theorem E_coord (u : I → ℂ) (i : I) : ‖u i‖^2 ≤ E u :=
  single_le_sum (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

@[simp] theorem E_zero : E (0 : I → ℂ) = 0 := by simp [E]

theorem E_scale (u : I → ℂ) (a : ℂ) : E (a • u) = ‖a‖^2 * E u := by
  simp only [E, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

theorem E_add (u v : I → ℂ) : E (u+v) = E u + E v + 2 * dot v u := by
  rw [add_comm u v]
  simp only [E, dot, Pi.add_apply, Complex.sq_norm, Complex.normSq_add,
    sum_add_distrib, ← mul_sum]
  ring

theorem E_neg (u : I → ℂ) : E (-u) = E u := by simp only [E, Pi.neg_apply, norm_neg]

theorem E_add_le (u v : I → ℂ) : E (u+v) ≤ 2 * E u + 2 * E v := by
  simp only [E, mul_sum, ← sum_add_distrib, Pi.add_apply]
  refine sum_le_sum fun i _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖u i‖ - ‖v i‖)])

theorem E_sub_le (u v : I → ℂ) : E (u-v) ≤ 2 * E u + 2 * E v := by
  rw [sub_eq_add_neg, ← E_neg v]
  exact E_add_le u (-v)

theorem dot_add (u v w : I → ℂ) : dot (u+v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Complex.add_re, sum_add_distrib]

theorem dot_scale (u v : I → ℂ) (r : ℝ) : dot ((r:ℂ) • u) v = r * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul, mul_sum]

theorem eval_le (u v : I → ℂ) :
    ‖∑ i, u i * v i‖^2 ≤ E u * E v := by
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using norm_sum_le univ (fun i => u i * v i)

/-- A matrix specified by columns indexed by the input coordinates. -/
def act (M : I → J → ℂ) (a : I → ℂ) : J → ℂ := fun j => ∑ i, a i * M i j

def HS (M : I → J → ℂ) : ℝ := ∑ i, E (M i)

theorem dot_act (M : I → J → ℂ) (a : I → ℂ) (v : J → ℂ) :
    dot (act M a) v = ∑ i, dot (a i • M i) v := by
  simp only [act, dot, sum_mul, Complex.re_sum, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]

omit [Fintype J] in
theorem act_add (M : I → J → ℂ) (a b : I → ℂ) :
    act M (a+b) = act M a + act M b := by
  funext j
  simp only [act, Pi.add_apply, add_mul, sum_add_distrib]

omit [Fintype J] in
theorem act_scale (M : I → J → ℂ) (a : I → ℂ) (t : ℂ) :
    act M (t • a) = t • act M a := by
  funext j
  simp only [act, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

omit [Fintype J] in
theorem act_zero (M : I → J → ℂ) : act M 0 = 0 := by
  funext j
  simp [act]

omit [Fintype J] in
theorem act_sum {K : Type} [Fintype K] (M : I → J → ℂ) (a : K → I → ℂ) :
    act M (∑ k, a k) = ∑ k, act M (a k) := by
  funext j
  simp only [act, Finset.sum_apply, sum_mul]
  rw [sum_comm]

end ToroidalQueens.PNet
end

-- PointwiseNetAtom
noncomputable section
open Finset
open scoped Classical

namespace ToroidalQueens.PNet

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Axis := Bool × Bool

def axis (b : Axis) : ℂ :=
  (if b.1 then 1 else -1) * (if b.2 then 1 else Complex.I)

theorem axis_norm (b : Axis) : ‖axis b‖ = 1 := by
  rcases b with ⟨b,c⟩
  cases b <;> cases c <;> simp [axis]

private def sign (x : ℝ) := decide (0 ≤ x)

private theorem sign_mul (x : ℝ) :
    ((|x| : ℝ) : ℂ) * (if sign x then 1 else -1) = (x:ℂ) := by
  by_cases hx : 0 ≤ x
  · simp [sign, hx, abs_of_nonneg hx]
  · simp [sign, hx, abs_of_neg (lt_of_not_ge hx)]

omit [Fintype J] in
theorem two_axes (z : ℂ) (u : J → ℂ) :
    ∃ b c : Axis, z • u =
      ((|z.re| : ℝ) : ℂ) • (axis b • u) + ((|z.im| : ℝ) : ℂ) • (axis c • u) := by
  refine ⟨(sign z.re, true), (sign z.im, false), ?_⟩
  rw [← mul_smul, ← mul_smul, ← add_smul]
  change z • u =
    (((|z.re|:ℝ):ℂ) * ((if sign z.re then 1 else -1) * 1) +
      ((|z.im|:ℝ):ℂ) * ((if sign z.im then 1 else -1) * Complex.I)) • u
  rw [mul_one, ← mul_assoc, sign_mul, sign_mul, Complex.re_add_im]

def amp (n k : ℕ) : ℝ := 8 * (n:ℝ) / ((k:ℝ) + 1)

theorem amp_bounds {n : ℕ} (hn : 0 < (n:ℝ)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ k : Fin (n+1), 0 < amp n k.val ∧ t * amp n k.val ≤ 8 ∧
      t / amp n k.val ≤ (t^2 + (n:ℝ)⁻¹) / 8 := by
  let m := ⌊(n:ℝ) * t⌋₊
  have hm : (m:ℝ) ≤ (n:ℝ)*t := Nat.floor_le (mul_nonneg hn.le ht)
  have hm' : m ≤ n := Nat.cast_le.mp (hm.trans (mul_le_of_le_one_right hn.le ht'))
  have ht'' : (n:ℝ) * t < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨⟨m, Nat.lt_succ_of_le hm'⟩, ?_, ?_, ?_⟩
  · unfold amp
    positivity
  · change t * (8*(n:ℝ) / ((m:ℝ)+1)) ≤ 8
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [ht'']
  · change t / (8*(n:ℝ) / ((m:ℝ)+1)) ≤ _
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := inv_mul_cancel₀ hn.ne'
    linarith only [mul_le_mul_of_nonneg_right hm ht, ht', h]

abbrev Letter (I : Type) [Fintype I] :=
  Option (I × Fin (Fintype.card I + 1) × Axis)

def atom : Letter I → I → ℂ
  | none => 0
  | some (i,k,b) => fun j =>
      if i = j then (amp (Fintype.card I) k.val : ℂ) * axis b else 0

omit [Fintype J] in
theorem act_atom (M : I → J → ℂ) (i : I) (k : Fin (Fintype.card I + 1)) (b : Axis) :
    act M (atom (some (i,k,b))) = (amp (Fintype.card I) k.val : ℂ) • (axis b • M i) := by
  funext j
  simp [act, atom, ite_mul, mul_assoc]

theorem card_letter :
    Fintype.card (Letter I) = Fintype.card I * ((Fintype.card I + 1) * 4) + 1 := by
  simp [Letter, Axis, Fintype.card_prod]

end ToroidalQueens.PNet
end

-- PointwiseNetChoice
noncomputable section
open Finset

namespace ToroidalQueens.PNet

variable {I J : Type} [Fintype I] [Fintype J]

private theorem scalar_step {A t s d C X U : ℝ} (hA : 0 < A) (ht : t * A ≤ 8)
    (hd : t / A ≤ d) (hs : 0 ≤ s) (hs' : s ≤ t) (hC : C ≤ 0) (hU : 0 ≤ U)
    (h : C ≤ A^2 * U + 2 * (A * X)) :
    C * d ≤ 8 * U + 2 * (s * X) := by
  calc
    _ ≤ C * (s / A) := mul_le_mul_of_nonpos_left
      ((div_le_div_of_nonneg_right hs' hA.le).trans hd) hC
    _ ≤ (A^2 * U + 2 * (A * X)) * (s / A) :=
      mul_le_mul_of_nonneg_right h (div_nonneg hs hA.le)
    _ = (s*A) * U + 2 * (s * X) := by field_simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hs' hA.le).trans ht) hU) le_rfl

private theorem coordinate_step (M : I → J → ℂ) (a : I → ℂ) (r : J → ℂ)
    (hn : 0 < (Fintype.card I:ℝ)) (ha : E a ≤ 1) {C : ℝ} (hC : C ≤ 0)
    (h : ∀ l : Letter I, C ≤ E (act M (atom l)) + 2 * dot (act M (atom l)) r)
    (i : I) : C * ((‖a i‖^2 + (Fintype.card I:ℝ)⁻¹) / 4) ≤
      16 * E (M i) + 2 * dot (a i • M i) r := by
  have hi : ‖a i‖ ≤ 1 := by nlinarith only [(E_coord a i).trans ha]
  obtain ⟨k,hA,ht,hd⟩ := amp_bounds hn (norm_nonneg _) hi
  let A := amp (Fintype.card I) k.val
  have hb (b : Axis) : C ≤ A^2 * E (M i) + 2 * (A * dot (axis b • M i) r) := by
    have he := h (some (i,k,b))
    rw [act_atom, E_scale, E_scale, axis_norm, one_pow, one_mul,
      Complex.norm_of_nonneg hA.le, dot_scale] at he
    exact he
  obtain ⟨b,c,he⟩ := two_axes (a i) (M i)
  rw [he, dot_add, dot_scale, dot_scale]
  linarith only [scalar_step hA ht hd (abs_nonneg _) (Complex.abs_re_le_norm (a i))
      hC (E_nn _) (hb b),
    scalar_step hA ht hd (abs_nonneg _) (Complex.abs_im_le_norm (a i))
      hC (E_nn _) (hb c)]

/-- At each step one letter raises the squared error by at most sixteen
times the squared Hilbert–Schmidt norm of the matrix. -/
theorem choose_atom (M : I → J → ℂ) (a : I → ℂ) (r : J → ℂ)
    (hn : 0 < (Fintype.card I:ℝ)) (ha : E a ≤ 1) :
    ∃ l : Letter I, E (r - act M a + act M (atom l)) ≤ E r + 16 * HS M := by
  by_contra! h
  let u := act M a
  let b := r - u
  let C := E r + 16 * HS M - E b
  have hC : C < 0 := by
    have h0 := h none
    simp only [atom, act_zero, add_zero] at h0
    exact sub_neg.mpr h0
  have hl (l : Letter I) : C ≤ E (act M (atom l)) + 2 * dot (act M (atom l)) b := by
    have he : E r + 16 * HS M < E (b + act M (atom l)) := h l
    rw [E_add] at he
    unfold C
    linarith only [he]
  have hs := sum_le_sum (s := univ)
    (fun i _ => coordinate_step M a b hn ha hC.le hl i)
  rw [← mul_sum, ← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hn.ne', sum_add_distrib, ← mul_sum, ← mul_sum, ← dot_act] at hs
  change C * ((E a + 1)/4) ≤ 16 * HS M + 2 * dot u b at hs
  have he : E r = E b + E u + 2 * dot u b := by
    rw [← E_add]
    exact congrArg E (sub_add_cancel _ _).symm
  have hc : C < C * ((E a + 1)/4) := by
    have hr : (E a + 1)/4 < 1 := by linarith only [ha]
    simpa only [mul_one] using mul_lt_mul_of_neg_left hr hC
  have hz : C = E r + 16 * HS M - E b := rfl
  linarith only [he, hs, hc, hz, E_nn u]

end ToroidalQueens.PNet
end

-- PointwiseNetAverage
noncomputable section
open Finset

namespace ToroidalQueens.PNet

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

abbrev Word (I : Type) [Fintype I] (m : ℕ) := Fin m → Letter I

def decode (w : Word I m) : I → ℂ := (m:ℂ)⁻¹ • (∑ j, atom (w j))

private theorem sample_sum (M : I → J → ℂ) (a : I → ℂ)
    (hn : 0 < (Fintype.card I:ℝ)) (ha : E a ≤ 1) (m : ℕ) :
    ∃ w : Word I m, E ((∑ j, act M (atom (w j))) - (m:ℂ) • act M a) ≤
      (m:ℝ) * (16 * HS M) := by
  induction m with
  | zero => exact ⟨fun _ => none, by simp⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    let r := (∑ j, act M (atom (w j))) - (m:ℂ) • act M a
    obtain ⟨l,hl⟩ := choose_atom M a r hn ha
    refine ⟨Fin.cons l w, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ, add_smul, one_smul]
    have he : act M (atom l) + ∑ j, act M (atom (w j)) -
        ((m:ℂ) • act M a + act M a) = r - act M a + act M (atom l) := by
      unfold r
      abel
    rw [he, add_mul, one_mul]
    exact hl.trans (add_le_add hw le_rfl)

theorem sample (M : I → J → ℂ) (a : I → ℂ)
    (hn : 0 < (Fintype.card I:ℝ)) (ha : E a ≤ 1) (hm : 0 < (m:ℝ)) :
    ∃ w : Word I m, E (act M (decode w) - act M a) ≤ 16 * HS M / m := by
  obtain ⟨w,hw⟩ := sample_sum M a hn ha m
  refine ⟨w, ?_⟩
  let t := ∑ j, act M (atom (w j))
  have hn' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (m:ℂ)⁻¹ • t - act M a = (m:ℂ)⁻¹ • (t - (m:ℂ) • act M a) := by
    rw [smul_sub, ← mul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [decode, act_scale, act_sum, he, E_scale, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hw (sq_nonneg (m:ℝ)⁻¹)).trans_eq
  field_simp

end ToroidalQueens.PNet
end

-- PointwiseNetStage
noncomputable section
open Finset
open scoped Classical

namespace ToroidalQueens.PNet

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

private def augment (s : ℝ) (M : I → J → ℂ) (i : I) : I ⊕ J → ℂ :=
  Sum.elim (fun k => if i = k then (s:ℂ) else 0) (M i)

private theorem HS_augment (s : ℝ) (M : I → J → ℂ) :
    HS (augment s M) = (Fintype.card I:ℝ) * s^2 + HS M := by
  have h (i : I) : E (augment s M i) = s^2 + E (M i) := by
    have he (k : I) : ‖if i = k then (s:ℂ) else 0‖^2 = if i = k then s^2 else 0 := by
      by_cases hk : i = k <;> simp [hk]
    rw [E, Fintype.sum_sum_type]
    simp [augment, he, E]
  simp only [HS, h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]

private theorem err_augment (s : ℝ) (hs : 0 ≤ s) (M : I → J → ℂ) (a b : I → ℂ) :
    E (act (augment s M) a - act (augment s M) b) =
      s^2 * E (a-b) + E (act M a - act M b) := by
  have h (u : I → ℂ) (i : I) : act (augment s M) u (Sum.inl i) = (s:ℂ) * u i := by
    simp [act, augment, mul_ite, mul_comm]
  have h' (u : I → ℂ) (j : J) : act (augment s M) u (Sum.inr j) = act M u j := rfl
  rw [E, Fintype.sum_sum_type]
  simp only [Pi.sub_apply, h, h', ← mul_sub, norm_mul, Complex.norm_of_nonneg hs,
    mul_pow, ← mul_sum, E]

/-- An m-letter approximant for one input to a multilinear contraction. -/
theorem stage (M : I → J → ℂ) (a : I → ℂ) {H : ℝ} (hp : 0 < H)
    (hM : HS M ≤ H) (ha : E a ≤ 1) (hm : 0 < (m:ℝ)) (hn : (m:ℝ) ≤ Fintype.card I) :
    ∃ w : Word I m, E (decode w) ≤ 66 * (Fintype.card I:ℝ) / m ∧
      E (act M (decode w) - act M a) ≤ 32 * H / m := by
  let n := (Fintype.card I:ℝ)
  have hn' : 0 < n := hm.trans_le hn
  let s := Real.sqrt (H / n)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : s^2 = H / n := Real.sq_sqrt (by positivity)
  obtain ⟨w,hw⟩ := sample (augment s M) a hn' ha hm
  rw [err_augment s hs, HS_augment s, hs', mul_div_cancel₀ _ hn'.ne'] at hw
  have h : H/n * E (decode w-a) + E (act M (decode w) - act M a) ≤ 32*H / m :=
    hw.trans (div_le_div_of_nonneg_right (by linarith only [hM]) hm.le)
  refine ⟨w, ?_, (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (E_nn _))).trans h⟩
  have h₁ : H/n * E (decode w - a) ≤ 32 * H / m :=
    (le_add_of_nonneg_right (E_nn _)).trans h
  have h₂ : E (decode w-a) ≤ 32 * n / m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < H/n)
    exact h₁.trans_eq (by field_simp)
  have h₃ := E_add_le (decode w-a) a
  rw [sub_add_cancel] at h₃
  have h₄ : 1 ≤ n / m := (le_div_iff₀ hm).mpr (by rw [one_mul]; exact hn)
  change E (decode w) ≤ 66 * n / m
  rw [mul_div_assoc] at h₂ ⊢
  linarith only [h₂, h₃, h₄, ha]

end ToroidalQueens.PNet
end

-- PointwiseNetDesign
noncomputable section
open Finset Function ComplexConjugate

namespace ToroidalQueens.PNet

structure Design (I : Type) where
  x : I × I → I
  y : I × I → I
  z : I × I → I
  t : I × I → I
  xy : Bijective fun p => (x p, y p)
  xz : Bijective fun p => (x p, z p)
  xt : Bijective fun p => (x p, t p)
  yz : Bijective fun p => (y p, z p)
  yt : Bijective fun p => (y p, t p)
  zt : Bijective fun p => (z p, t p)

namespace Design

variable {I : Type} (D : Design I)

private theorem flip {f g : I × I → I} (h : Bijective fun p => (f p, g p)) :
    Bijective fun p => (g p, f p) :=
  (Equiv.prodComm I I).bijective.comp h

def cycle : Design I :=
  ⟨D.y,D.z,D.t,D.x,D.yz,D.yt,flip D.xy,D.zt,flip D.xz,flip D.xt⟩

def second : Design I :=
  ⟨D.x,D.z,D.y,D.t,D.xz,D.xy,D.xt,flip D.yz,D.zt,D.yt⟩

def third : Design I :=
  ⟨D.x,D.t,D.y,D.z,D.xt,D.xy,D.xz,flip D.yt,flip D.zt,D.yz⟩

def rows : I × I ≃ I × I := Equiv.ofBijective _ D.xy

def mat (b c : I → ℂ) (i j : I) : ℂ :=
  b (D.z (D.rows.symm (j,i))) * c (D.t (D.rows.symm (j,i)))

variable [Fintype I]

def form (u a b c : I → ℂ) :=
  ∑ p, u (D.x p) * a (D.y p) * b (D.z p) * c (D.t p)

def tri (a b c : I → ℂ) := act (D.mat b c) a

private theorem product_E {f g : I × I → I} (h : Bijective fun p => (f p,g p))
    (a b : I → ℂ) : E (fun p => a (f p) * b (g p)) = E a * E b := by
  apply (h.sum_comp (fun p => ‖a p.1 * b p.2‖^2)).trans
  rw [Fintype.sum_prod_type]
  unfold E
  simp only [norm_mul, mul_pow, ← mul_sum, ← sum_mul]

theorem HS_mat (b c : I → ℂ) : HS (D.mat b c) = E b * E c := by
  calc
    _ = ∑ p : I × I, ‖b (D.z (D.rows.symm p)) * c (D.t (D.rows.symm p))‖^2 := by
      simp only [HS, E, mat, Fintype.sum_prod_type_right]
    _ = E (fun p => b (D.z p) * c (D.t p)) :=
      D.rows.symm.bijective.sum_comp (fun p => ‖b (D.z p) * c (D.t p)‖^2)
    _ = _ := product_E D.zt _ _

theorem form_tri (u a b c : I → ℂ) : D.form u a b c = ∑ j, u j * D.tri a b c j := by
  let F (p : I × I) := u p.1 * a p.2 *
    b (D.z (D.rows.symm p)) * c (D.t (D.rows.symm p))
  calc
    _ = ∑ p, F (D.rows p) := by
      have h (p : I × I) : D.rows p = (D.x p, D.y p) := rfl
      simp only [form, F, Equiv.symm_apply_apply]
      simp only [h]
    _ = ∑ p, F p := D.rows.bijective.sum_comp F
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [F, tri, act, mat, mul_sum, mul_assoc]

theorem form_bound (u a b c : I → ℂ) :
    ‖D.form u a b c‖^2 ≤ E u * E a * (E b * E c) := by
  rw [← product_E D.xy u a, ← product_E D.zt b c]
  simpa only [form, mul_assoc] using
    eval_le (fun p => u (D.x p) * a (D.y p)) (fun p => b (D.z p) * c (D.t p))

theorem tri_unit {a b c : I → ℂ} (ha : E a ≤ 1) (hb : E b ≤ 1) (hc : E c ≤ 1) :
    E (D.tri a b c) ≤ 1 := by
  let f := D.tri a b c
  let u (j : I) := conj (f j)
  have hu : E u = E f := by simp only [E, u, Complex.norm_conj]
  have he : D.form u a b c = (E f : ℂ) := by
    rw [D.form_tri]
    change (∑ j, conj (f j) * f j) = _
    simp only [E, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sum]
  have h := D.form_bound u a b c
  rw [he, Complex.norm_of_nonneg (E_nn _), hu] at h
  have h' : E f^2 ≤ E f := by
    calc
      _ ≤ E f * E a * (E b * E c) := h
      _ ≤ E f * 1 * (1 * 1) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha (E_nn _))
          (mul_le_mul hb hc (E_nn _) zero_le_one)
          (mul_nonneg (E_nn _) (E_nn _)) (mul_nonneg (E_nn _) zero_le_one)
      _ = _ := by ring
  change E f ≤ 1
  nlinarith only [h']

private theorem eq_tri {D' : Design I} {a b c a' b' c' : I → ℂ}
    (he : ∀ u, D.form u a b c = D'.form u a' b' c') :
    D.tri a b c = D'.tri a' b' c' := by
  classical
  funext j
  have h := he (fun i => if i = j then 1 else 0)
  rw [form_tri, form_tri] at h
  simpa [ite_mul] using h

theorem tri_second (a b c : I → ℂ) : D.tri a b c = D.second.tri b a c := by
  apply D.eq_tri
  intro u
  unfold form
  refine sum_congr rfl fun p _ => ?_
  simp only [second]
  ring

theorem tri_third (a b c : I → ℂ) : D.tri a b c = D.third.tri c a b := by
  apply D.eq_tri
  intro u
  unfold form
  refine sum_congr rfl fun p _ => ?_
  simp only [third]
  ring

end Design

end ToroidalQueens.PNet
end

-- PointwiseNetDerivative
noncomputable section

namespace ToroidalQueens.PNet

variable {I : Type} [Fintype I] {m : ℕ}

abbrev Triple (I : Type) [Fintype I] (m : ℕ) :=
  Word I m × Word I m × Word I m

def Design.image (D : Design I) (w : Triple I m) :=
  D.tri (decode w.1) (decode w.2.1) (decode w.2.2)

private theorem combine {f g h k : I → ℂ} {e : ℝ}
    (h₁ : E (g-f) ≤ e) (h₂ : E (h-g) ≤ e) (h₃ : E (k-h) ≤ e) :
    E (k-f) ≤ 10 * e := by
  have ha := E_add_le (k-h) (h-g)
  have hb := E_add_le (k-g) (g-f)
  rw [show k-h + (h-g) = k-g by abel] at ha
  rw [show k-g + (g-f) = k-f by abel] at hb
  linarith only [h₁, h₂, h₃, ha, hb]

theorem Design.approx (D : Design I) {a b c : I → ℂ}
    (ha : E a ≤ 1) (hb : E b ≤ 1) (hc : E c ≤ 1)
    (hm : 0 < (m:ℝ)) (hn : (m:ℝ) ≤ Fintype.card I) :
    ∃ w : Triple I m, E (D.image w - D.tri a b c) ≤
      320 * (66 * (Fintype.card I:ℝ) / m)^2 / m := by
  let B := 66 * (Fintype.card I:ℝ) / m
  have hB : 1 ≤ B := (le_div_iff₀ hm).mpr (by linarith only [hm, hn])
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hs : B ≤ B^2 := by nlinarith only [hB]
  obtain ⟨u,hu,eu⟩ := stage (D.mat b c) a zero_lt_one
    (by rw [Design.HS_mat]; exact mul_le_one₀ hb (E_nn _) hc) ha hm hn
  obtain ⟨v,hv,ev⟩ := stage (D.second.mat (decode u) c) b hB'
    (by
      rw [Design.HS_mat]
      exact (mul_le_of_le_one_right (E_nn _) hc).trans hu) hb hm hn
  obtain ⟨w,_,ew⟩ := stage (D.third.mat (decode u) (decode v)) c
    (pow_pos hB' 2) (by
      rw [Design.HS_mat, sq]
      exact mul_le_mul hu hv (E_nn _) hB'.le) hc hm hn
  let e := 32 * B^2 / m
  have h₁ : E (D.tri (decode u) b c - D.tri a b c) ≤ e :=
    eu.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB.trans hs) (by norm_num)) hm.le)
  have h₂ : E (D.tri (decode u) (decode v) c - D.tri (decode u) b c) ≤ e := by
    rw [D.tri_second, D.tri_second]
    exact ev.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) hm.le)
  have h₃ : E (D.tri (decode u) (decode v) (decode w) - D.tri (decode u) (decode v) c) ≤ e := by
    rw [D.tri_third, D.tri_third]
    exact ew
  refine ⟨(u,v,w), (combine h₁ h₂ h₃).trans_eq ?_⟩
  unfold e B
  ring

end ToroidalQueens.PNet
end

-- PointwiseNetControl
noncomputable section
open Finset

namespace ToroidalQueens.PNet

variable {I : Type} [Fintype I] {m : ℕ} {R L α τ : ℝ}

private theorem image_le {f g : I → ℂ} (hf : E f ≤ 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (he : E (g-f) ≤ α^2) : E g ≤ 4 := by
  have h := E_add_le (g-f) f
  rw [sub_add_cancel] at h
  linarith only [h,hf,he,pow_le_pow_left₀ hα hα' 2]

private theorem norm_tri_le (D : Design I) {r a b c : I → ℂ}
    (ha : E a ≤ 1) (hb : E b ≤ 1) (hc : E c ≤ 1)
    (hR : 0 ≤ R) (hr : E r ≤ R^2) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hm : 0 < (m:ℝ)) (hn : (m:ℝ) ≤ Fintype.card I)
    (he : 320 * (66 * (Fintype.card I:ℝ) / m)^2 / m ≤ α^2)
    (ht : ∀ w : Triple I m, E (D.image w) ≤ 4 →
      ‖∑ i, r i * D.image w i‖ ≤ 4*τ) :
    ‖D.form r a b c‖ ≤ 4*τ + R*α := by
  obtain ⟨w,hw⟩ := D.approx ha hb hc hm hn
  have hw' := hw.trans he
  have hv := ht w (image_le (D.tri_unit ha hb hc) hα hα' hw')
  have h : ‖∑ i, r i * (D.image w - D.tri a b c) i‖ ≤ R*α := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR hα)).mp
    rw [mul_pow]
    exact (eval_le _ _).trans (mul_le_mul hr hw' (E_nn _) (sq_nonneg _))
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib] at h
  rw [D.form_tri]
  have h' := (norm_sub_le _ _).trans (add_le_add hv h)
  rw [sub_sub_cancel] at h'
  exact h'

private theorem normalized_E {a : I → ℂ} (hL : 0 < L) (ha : E a ≤ L^2) :
    E ((L:ℂ)⁻¹ • a) ≤ 1 := by
  rw [E_scale, norm_inv, Complex.norm_of_nonneg hL.le, inv_pow]
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (L^2)⁻¹)).trans_eq
    (inv_mul_cancel₀ (pow_ne_zero 2 hL.ne'))

theorem norm_form_le (D : Design I) {r a b c : I → ℂ}
    (hL : 0 < L) (ha : E a ≤ L^2) (hb : E b ≤ L^2) (hc : E c ≤ L^2)
    (hR : 0 ≤ R) (hr : E r ≤ R^2) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hm : 0 < (m:ℝ)) (hn : (m:ℝ) ≤ Fintype.card I)
    (he : 320 * (66 * (Fintype.card I:ℝ) / m)^2 / m ≤ α^2)
    (ht : ∀ w : Triple I m, E (D.image w) ≤ 4 →
      ‖∑ i, r i * D.image w i‖ ≤ 4*τ) :
    ‖D.form r a b c‖ ≤ (4*τ + R*α) * L^3 := by
  have hz : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have h : D.form r a b c =
      D.form r ((L:ℂ)⁻¹ • a) ((L:ℂ)⁻¹ • b) ((L:ℂ)⁻¹ • c) * (L:ℂ)^3 := by
    rw [Design.form, Design.form, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      _ = r (D.x p) * a (D.y p) * b (D.z p) * c (D.t p) *
          ((L:ℂ)⁻¹ * (L:ℂ))^3 := by rw [inv_mul_cancel₀ hz, one_pow, mul_one]
      _ = _ := by ring
  rw [h, norm_mul, norm_pow, Complex.norm_of_nonneg hL.le]
  exact mul_le_mul_of_nonneg_right
    (norm_tri_le D (normalized_E hL ha) (normalized_E hL hb) (normalized_E hL hc)
      hR hr hα hα' hm hn he ht) (pow_nonneg hL.le _)

end ToroidalQueens.PNet
end

-- PointwiseNetTest
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens.PNet

variable {I : Type} [Fintype I]

def slot (u : Label I → ℂ) (d : Fin 4) : I → ℂ := fun x => u (d,x)

theorem E_slot_le (u : Label I → ℂ) (d : Fin 4) : E (slot u d) ≤ E u := by
  have h : E u = ∑ j, E (slot u j) := by simp only [E, slot, Fintype.sum_prod_type]
  rw [h]
  exact single_le_sum (f := fun j => E (slot u j)) (fun _ _ => E_nn _) (mem_univ d)

def embed (d : Fin 4) (f : I → ℂ) (i : Label I) : ℂ :=
  if i.1 = d then f i.2 else 0

theorem E_embed (d : Fin 4) (f : I → ℂ) : E (embed d f) = E f := by
  have h (j : Fin 4) : ∑ x, ‖embed d f (j,x)‖^2 = if j = d then E f else 0 := by
    by_cases hj : j = d <;> simp [hj,embed,E]
  rw [E, Fintype.sum_prod_type]
  simp [h]

theorem embed_eval (d : Fin 4) (f : I → ℂ) (u : Label I → ℂ) :
    (∑ i, u i * conj (embed d f i)) = ∑ x, slot u d x * conj (f x) := by
  have h (j : Fin 4) : (∑ x, u (j,x) * conj (embed d f (j,x))) =
      if j = d then ∑ x, slot u d x * conj (f x) else 0 := by
    by_cases hj : j = d <;> simp [hj,embed,slot]
  rw [Fintype.sum_prod_type]
  simp [h]

def clip (f : I → ℂ) : I → ℂ := if E f ≤ 4 then f else 0

def test (d : Fin 4) (b : Axis) (f : I → ℂ) :=
  embed d (fun x => conj (axis b * clip f x / 2))

theorem test_le (d : Fin 4) (b : Axis) (f : I → ℂ) : E (test d b f) ≤ 1 := by
  have h : E (clip f) ≤ 4 := by
    unfold clip
    split
    · assumption
    · rw [E_zero]; norm_num
  have he : E (test d b f) = E (clip f) / 2^2 := by
    rw [test, E_embed]
    simp only [E, Complex.norm_conj, norm_div, norm_mul, axis_norm, one_mul, Complex.norm_two,
      div_pow, ← sum_div]
  linarith only [he, h]

private theorem axis_le (z : ℂ) {τ : ℝ} (h : ∀ b, (axis b * z / 2).re ≤ τ) :
    ‖z‖ ≤ 4 * τ := by
  have ha := h (true,true)
  have hb := h (false,true)
  have hc := h (true,false)
  have hd := h (false,false)
  simp [axis, Complex.div_ofNat_re] at ha hb hc hd
  have hr : |z.re| ≤ 2*τ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : |z.im| ≤ 2*τ := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hr,hi])

theorem norm_test {τ : ℝ} (u : Label I → ℂ) (d : Fin 4) {f : I → ℂ}
    (hf : E f ≤ 4) (ht : ∀ b, (∑ i, u i * conj (test d b f i)).re ≤ τ) :
    ‖∑ x, slot u d x * f x‖ ≤ 4 * τ := by
  apply axis_le
  intro b
  have h := ht b
  rw [test, embed_eval] at h
  have he : (∑ x, slot u d x * conj (conj (axis b * clip f x / 2))) =
      axis b * (∑ x, slot u d x * f x) / 2 := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun x _ => ?_
    simp only [clip, if_pos hf, starRingEnd_self_apply]
    ring
  rw [he] at h
  exact h

end ToroidalQueens.PNet
end

-- PointwiseNetBoard
noncomputable section
open Finset MvPolynomial
open ToroidalQueens.Pointwise

namespace ToroidalQueens.PNet

variable {n : ℕ} [NeZero n]

def board (hc : n.Coprime 2) : Design (ZMod n) where
  x p := p.1
  y p := p.2
  z p := p.1+p.2
  t p := p.1-p.2
  xy := Function.bijective_id
  xz := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have h₁ : x = a := congrArg Prod.fst h
    have h₂ : x+y = a+b := congrArg Prod.snd h
    exact Prod.ext h₁ (show y = b by linear_combination h₂ - h₁)
  xt := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have h₁ : x = a := congrArg Prod.fst h
    have h₂ : x-y = a-b := congrArg Prod.snd h
    exact Prod.ext h₁ (show y = b by linear_combination h₁ - h₂)
  yz := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have h₁ : y = b := congrArg Prod.fst h
    have h₂ : x+y = a+b := congrArg Prod.snd h
    exact Prod.ext (show x = a by linear_combination h₂ - h₁) h₁
  yt := by
    apply Finite.injective_iff_bijective.mp
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have h₁ : y = b := congrArg Prod.fst h
    have h₂ : x-y = a-b := congrArg Prod.snd h
    exact Prod.ext (show x = a by linear_combination h₂ + h₁) h₁
  zt := diagonals_bijective hc

def turn (hc : n.Coprime 2) : Fin 4 → Design (ZMod n) :=
  ![board hc, (board hc).cycle, (board hc).cycle.cycle, (board hc).cycle.cycle.cycle]

theorem board_eq (hc : n.Coprime 2) (y : Label (ZMod n) → ℂ) :
    B y = (board hc).form (slot y 0) (slot y 1) (slot y 2) (slot y 3) := by
  simp only [B, boardPolynomial, cellMonomial, map_sum, map_mul, eval_X,
    Design.form, board, Fintype.sum_prod_type, slot]

private theorem inc_form {I : Type} [Fintype I] (D : Design I) (y r : Label I → ℂ) :
    D.form (slot (y+r) 0) (slot (y+r) 1) (slot (y+r) 2) (slot (y+r) 3) -
      D.form (slot y 0) (slot y 1) (slot y 2) (slot y 3) =
    D.form (slot r 0) (slot (y+r) 1) (slot (y+r) 2) (slot (y+r) 3) +
    D.cycle.form (slot r 1) (slot (y+r) 2) (slot (y+r) 3) (slot y 0) +
    D.cycle.cycle.form (slot r 2) (slot (y+r) 3) (slot y 0) (slot y 1) +
    D.cycle.cycle.cycle.form (slot r 3) (slot y 0) (slot y 1) (slot y 2) := by
  simp only [Design.form, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [slot, Pi.add_apply, Design.cycle]
  ring

theorem B_inc (hc : n.Coprime 2) (y r : Label (ZMod n) → ℂ) :
    B (y+r) - B y =
    (turn hc 0).form (slot r 0) (slot (y+r) 1) (slot (y+r) 2) (slot (y+r) 3) +
    (turn hc 1).form (slot r 1) (slot (y+r) 2) (slot (y+r) 3) (slot y 0) +
    (turn hc 2).form (slot r 2) (slot (y+r) 3) (slot y 0) (slot y 1) +
    (turn hc 3).form (slot r 3) (slot y 0) (slot y 1) (slot y 2) := by
  rw [board_eq hc, board_eq hc]
  exact inc_form (board hc) y r

theorem four_le {a b c d : ℂ} {L : ℝ}
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ L) (hd : ‖d‖ ≤ L) :
    ‖a + b + c + d‖ ≤ 4 * L := by
  have add {x y : ℂ} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) :
      ‖x+y‖ ≤ s+t := (norm_add_le _ _).trans (add_le_add hx hy)
  exact (add (add (add ha hb) hc) hd).trans_eq (by ring)

end ToroidalQueens.PNet
end

-- PointwiseNetFlat
noncomputable section
open Finset
open ToroidalQueens.Pointwise

namespace ToroidalQueens.PNet

variable {n : ℕ} [NeZero n]

def flatVector (v : Parameters n) (d : Fin 4) (x : ZMod n) :=
  weights (phasesFromParameters v).val (d,x) / (Real.sqrt (n:ℝ) : ℂ)

theorem E_flat (v : Parameters n) (d : Fin 4) : E (flatVector v d) = 1 := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [E, flatVector, weights, norm_div, ZMod.stdAddChar_apply, Circle.norm_coe,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_div_cancel₀ _ hn]

theorem overlap_slot (v : Parameters n) (u : Label (ZMod n) → ℂ) (d : Fin 4) :
    overlap v u d = ∑ x, slot u d x * flatVector v d x := by
  rw [overlap, sum_div]
  refine sum_congr rfl fun x _ => ?_
  unfold flatVector slot
  ring

private theorem overlap_add (v : Parameters n) (y r : Label (ZMod n) → ℂ) (d : Fin 4) :
    overlap v (y+r) d = overlap v y d + overlap v r d := by
  simp only [overlap, Pi.add_apply, mul_add, sum_add_distrib, add_div]

private theorem A_inc (v : Parameters n) (y r : Label (ZMod n) → ℂ) :
    A (y+r) v - A y v =
      overlap v r 0 * overlap v (y+r) 1 * overlap v (y+r) 2 * overlap v (y+r) 3 +
      overlap v r 1 * overlap v (y+r) 2 * overlap v (y+r) 3 * overlap v y 0 +
      overlap v r 2 * overlap v (y+r) 3 * overlap v y 0 * overlap v y 1 +
      overlap v r 3 * overlap v y 0 * overlap v y 1 * overlap v y 2 := by
  simp only [A_eq, Fin.prod_univ_four, overlap_add]
  ring

private theorem four_factor {a b c d : ℂ} {s L : ℝ}
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ L) (hd : ‖d‖ ≤ L) :
    ‖a * b * c * d‖ ≤ s * L^3 := by
  have hs := (norm_nonneg _).trans ha
  have hL := (norm_nonneg _).trans hb
  rw [norm_mul, norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hs)
    hc (norm_nonneg _) (mul_nonneg hs hL)) hd (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem flat_bound {L s : ℝ} (hL : 0 ≤ L) {y r : Label (ZMod n) → ℂ}
    (hy : E y ≤ L^2) (hz : E (y+r) ≤ L^2) (v : Parameters n)
    (h : ∀ d, ‖∑ x, slot r d x * flatVector v d x‖ ≤ s) :
    ‖A (y+r) v - A y v‖ ≤ 4 * (s * L^3) := by
  have hr (d : Fin 4) : ‖overlap v r d‖ ≤ s := by rw [overlap_slot]; exact h d
  have aux (u : Label (ZMod n) → ℂ) (hu : E u ≤ L^2) (d : Fin 4) :
      ‖overlap v u d‖ ≤ L :=
    (sq_le_sq₀ (norm_nonneg _) hL).mp
      ((overlap_le u v d).trans ((E_slot_le u d).trans hu))
  have hy' := aux y hy
  have hz' := aux (y+r) hz
  rw [A_inc]
  exact four_le (four_factor (hr 0) (hz' 1) (hz' 2) (hz' 3))
    (four_factor (hr 1) (hz' 2) (hz' 3) (hy' 0))
    (four_factor (hr 2) (hz' 3) (hy' 0) (hy' 1))
    (four_factor (hr 3) (hy' 0) (hy' 1) (hy' 2))

end ToroidalQueens.PNet
end

-- PointwiseNetSchedule
noncomputable section

namespace ToroidalQueens.PNet

def alphabet (n : ℝ) := n * ((n + 1) * 4) + 1

def count (n : ℝ) (m : ℕ) := 1 + 16 * (((alphabet n)^m)^3 + n^3)

private theorem count_le {n : ℝ} {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    count n m ≤ (33 * alphabet n)^(m*3) := by
  have ha : n ≤ alphabet n := by unfold alphabet; nlinarith
  have h₁ := hn.trans ha
  have h₂ : n^3 ≤ (alphabet n)^(m*3) :=
    (pow_le_pow_left₀ (zero_le_one.trans hn) ha 3).trans
      (pow_le_pow_right₀ h₁ (by omega))
  have h₃ : 1 ≤ (alphabet n)^(m*3) := one_le_pow₀ h₁
  have h₄ : (33:ℝ) ≤ 33^(m*3) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 33) (by omega : 1 ≤ m*3)
  rw [count, ← pow_mul, mul_pow]
  exact le_trans (by linarith only [h₂, h₃])
    (mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans h₃))

private theorem alphabet_le {n k c : ℝ} (hn : 1 ≤ n) (hn' : n ≤ 16*k^4)
    (hk : 1 ≤ k) (hc : 0 < c)
    (h : 76032 * (Nat.factorial 9:ℝ) / c^9 ≤ k) :
    33 * alphabet n ≤ Real.exp (c*k) := by
  have he := (div_le_iff₀ (pow_pos hc 9)).mp h
  have hk' : 0 ≤ k := zero_le_one.trans hk
  calc
    _ ≤ 297 * n^2 := by unfold alphabet; nlinarith only [hn]
    _ ≤ 297 * (16*k^4)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hn) hn' 2) (by norm_num)
    _ = 76032 * k^8 := by ring
    _ ≤ (c*k)^9 / (Nat.factorial 9:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hk' 8)]
    _ ≤ _ := Real.pow_div_factorial_le_exp (c*k) (mul_nonneg hc.le hk') 9

private theorem approximation_le {n k α : ℝ} (hn : 0 ≤ n) (hn' : n ≤ 16*k^4)
    (hk : 0 < k) (hα : 0 < α) (h : 320 * 1056^2 / α^2 ≤ k) :
    320 * (66*n / k^3)^2 / k^3 ≤ α^2 := by
  have ht : 66*n / k^3 ≤ 1056 * k := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn']
  calc
    _ ≤ 320 * (1056*k)^2 / k^3 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num)) (by positivity)
    _ = 320 * 1056^2 / k := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ hk, mul_comm (α^2)]
      exact (div_le_iff₀ (pow_pos hα 2)).mp h

theorem schedule {α rate : ℝ} (hα : 0 < α) (hrate : 0 < rate) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, 0 < (m:ℝ) ∧ (m:ℝ) ≤ n ∧
      320 * (66 * (n:ℝ) / m)^2 / m ≤ α^2 ∧ count n m ≤ Real.exp (rate * n) := by
  let c := rate/3
  have hc : 0 < c := by unfold c; positivity
  let A := 320 * 1056^2 / α^2
  let B := 76032 * (Nat.factorial 9:ℝ) / c^9
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1:ℝ) (max A B))
  refine ⟨K^4, ?_⟩
  intro n hn
  let k := Nat.sqrt (Nat.sqrt n)
  have hroot (j : ℕ) : j ≤ k ↔ j^4 ≤ n := by
    unfold k
    rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]
  have hk : max (1:ℝ) (max A B) ≤ k := hK.le.trans
    (Nat.cast_le.mpr ((hroot K).mpr hn))
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  obtain ⟨hk₃,hk₄⟩ := max_le_iff.mp hk₂
  have hk' : 0 < (k:ℝ) := zero_lt_one.trans_le hk₁
  have h₁ : (k:ℝ)^4 ≤ n := by exact_mod_cast (hroot k).mp le_rfl
  have h₂ : (n:ℝ) ≤ 16*(k:ℝ)^4 := by
    have hh : n < (k+1)^4 := lt_of_not_ge (fun h => Nat.not_succ_le_self k ((hroot _).mpr h))
    have h' : (n:ℝ) ≤ ((k:ℝ)+1)^4 := by exact_mod_cast hh.le
    exact h'.trans ((pow_le_pow_left₀ (by positivity)
      (show (k:ℝ)+1 ≤ 2*k by linarith only [hk₁]) 4).trans_eq (by ring))
  have hn' : 1 ≤ (n:ℝ) := (one_le_pow₀ hk₁).trans h₁
  have hm : (1:ℕ) ≤ k^3 := by
    exact_mod_cast (one_le_pow₀ (n := 3) hk₁)
  refine ⟨k^3, by exact_mod_cast hm, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hk₁ (by decide : 3 ≤ 4)).trans h₁
  · rw [Nat.cast_pow]
    exact approximation_le (Nat.cast_nonneg _) h₂ hk' hα hk₃
  · have ha := alphabet_le hn' h₂ hk₁ hc hk₄
    calc
      _ ≤ _ := count_le hn' hm
      _ ≤ Real.exp (c*k) ^ (k^3*3) :=
        pow_le_pow_left₀ (by unfold alphabet; positivity) ha _
      _ = Real.exp (rate * (k:ℝ)^4) := by
        rw [← Real.exp_nat_mul]
        congr 1
        unfold c
        push_cast
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hrate.le)

end ToroidalQueens.PNet
end

-- PointwiseNetSet
noncomputable section
open Finset ComplexConjugate
open scoped Classical

namespace ToroidalQueens.PNet

variable {n m : ℕ} [NeZero n]

abbrev Index (n m : ℕ) [NeZero n] :=
  Fin 4 × Axis × (Triple (ZMod n) m ⊕ Parameters n)

def vector (hc : n.Coprime 2) (d : Fin 4) :
    Triple (ZMod n) m ⊕ Parameters n → ZMod n → ℂ
  | .inl w => (turn hc d).image w
  | .inr v => flatVector v d

def probe (hc : n.Coprime 2) (i : Index n m) :=
  test i.1 i.2.1 (vector hc i.1 i.2.2)

def tests (hc : n.Coprime 2) (m : ℕ) : Finset (Label (ZMod n) → ℂ) :=
  insert 0 ((univ : Finset (Index n m)).image (probe hc))

theorem tests_zero (hc : n.Coprime 2) (m : ℕ) : 0 ∈ tests hc m := mem_insert_self _ _

theorem tests_unit (hc : n.Coprime 2) (m : ℕ) :
    ∀ s ∈ tests hc m, E s ≤ 1 := by
  intro s hs
  rcases mem_insert.mp hs with rfl | h
  · rw [E_zero]; exact zero_le_one
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact test_le _ _ _

theorem tests_card (hc : n.Coprime 2) (m : ℕ) :
    ((tests hc m).card : ℝ) ≤ count n m := by
  have h : (tests hc m).card ≤ Fintype.card (Index n m) + 1 := by
    unfold tests
    exact (card_insert_le _ _).trans
      (Nat.succ_le_succ (card_image_le.trans_eq card_univ))
  have he : ((Fintype.card (Index n m) + 1:ℕ) : ℝ) = count n m := by
    have hA : Fintype.card Axis = 4 := by decide
    simp only [Index, Triple, Word, Parameters, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fun, Fintype.card_fin, card_letter, ZMod.card, hA,
      count, alphabet]
    push_cast
    ring
  exact (Nat.cast_le.mpr h).trans_eq he

theorem tests_bound (hc : n.Coprime 2) {r : Label (ZMod n) → ℂ} {τ : ℝ}
    (ht : ∀ s ∈ tests hc m, (∑ i, r i * conj (s i)).re ≤ τ)
    (d : Fin 4) (j : Triple (ZMod n) m ⊕ Parameters n)
    (h : E (vector hc d j) ≤ 4) :
    ‖∑ x, slot r d x * vector hc d j x‖ ≤ 4 * τ := by
  apply norm_test _ _ h
  intro b
  exact ht (probe hc (d,b,j))
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (d,b,j))))

end ToroidalQueens.PNet
end

-- PointwiseNet
noncomputable section
open Finset ComplexConjugate

namespace ToroidalQueens

namespace PNet

open ToroidalQueens.Pointwise

private theorem tolerances {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ τ α : ℝ, 0 < τ ∧ 0 < α ∧ α ≤ 1 ∧ 4 * ((4*τ + R*α) * (2*R)^3) ≤ ε := by
  let t := ε / (4 * (2*R)^3)
  have ht : 0 < t := by unfold t; positivity
  let α := min 1 (t / (2*R))
  refine ⟨t/8, α, by positivity, by unfold α; positivity, min_le_left _ _, ?_⟩
  have h : α * (2*R) ≤ t := (le_div_iff₀ (by positivity : 0 < 2*R)).mp (min_le_right _ _)
  calc
    _ = (4*(t/8) + R*α) * (4*(2*R)^3) := by ring
    _ ≤ t * (4*(2*R)^3) := mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity : 4*(2*R)^3 ≠ 0)

private theorem increments {n m : ℕ} [NeZero n] (hc : n.Coprime 2)
    {R α τ ε : ℝ} (hR : 0 < R) (hα : 0 < α) (hα' : α ≤ 1)
    (hε : 4 * ((4*τ + R*α) * (2*R)^3) ≤ ε)
    (hm : 0 < (m:ℝ)) (hn : (m:ℝ) ≤ n) (he : 320 * (66 * (n:ℝ) / m)^2 / m ≤ α^2)
    {y r : Label (ZMod n) → ℂ} (hy : E y ≤ R^2) (hr : E r ≤ R^2)
    (ht : ∀ s ∈ tests hc m, (∑ i, r i * conj (s i)).re ≤ τ) :
    ‖B (y+r) - B y‖ ≤ ε ∧ ∀ v, ‖A (y+r) v - A y v‖ ≤ ε := by
  have hz : E (y+r) ≤ (2*R)^2 := by linarith only [E_add_le y r,hy,hr]
  have hy' : E y ≤ (2*R)^2 := by nlinarith only [hy]
  have hs (d : Fin 4) := (E_slot_le y d).trans hy'
  have hs' (d : Fin 4) := (E_slot_le (y+r) d).trans hz
  have hform (d : Fin 4) {a b c : ZMod n → ℂ}
      (ha : E a ≤ (2*R)^2) (hb : E b ≤ (2*R)^2) (hc' : E c ≤ (2*R)^2) :
      ‖(turn hc d).form (slot r d) a b c‖ ≤ (4*τ + R*α) * (2*R)^3 := by
    refine norm_form_le _ (by positivity) ha hb hc' hR.le ((E_slot_le r d).trans hr)
      hα.le hα' hm (by rw [ZMod.card]; exact hn) (by rw [ZMod.card]; exact he) ?_
    exact fun w hw => tests_bound hc ht d (.inl w) hw
  constructor
  · rw [B_inc hc]
    exact (four_le (hform 0 (hs' 1) (hs' 2) (hs' 3)) (hform 1 (hs' 2) (hs' 3) (hs 0))
      (hform 2 (hs' 3) (hs 0) (hs 1)) (hform 3 (hs 0) (hs 1) (hs 2))).trans hε
  · intro v
    apply le_trans _ hε
    apply flat_bound (by positivity : 0 ≤ 2*R) hy' hz v
    intro d
    exact (tests_bound hc ht d (.inr v)
      (by rw [vector, E_flat]; norm_num)).trans (le_add_of_nonneg_right (by positivity))

end PNet

open PNet

/-- The net size has arbitrarily small exponential rate, with a fixed
correlation threshold independent of this rate. -/
theorem pointwise_net : PointwiseNet := by
  intro R ε hR hε
  obtain ⟨τ,α,hτ,hα,hα',he⟩ := tolerances hR hε
  refine ⟨τ,hτ,?_⟩
  intro rate hrate
  obtain ⟨N,hN⟩ := schedule hα hrate
  refine ⟨N,?_⟩
  intro n inst hn hc
  have h₂ : n.Coprime 2 :=
    (Nat.coprime_mul_iff_left.mp (show (2*3 : ℕ).Coprime n from hc.symm)).1.symm
  obtain ⟨m,hm,hm',hE,hc'⟩ := hN n hn
  refine ⟨tests h₂ m, tests_zero h₂ m, tests_unit h₂ m, (tests_card h₂ m).trans hc', ?_⟩
  intro y r hy hr ht
  exact increments h₂ hR hα hα' he hm hm' hE hy hr ht

end ToroidalQueens
end

-- Sharp
noncomputable section
open Filter Topology Asymptotics
namespace ToroidalQueens

theorem localization : Localization :=
  localization_of_pointwise pointwise pointwise_net

/-- The same threshold works for primes and all admissible composites. -/
theorem sharp_asymptotic : RelativeAsymptotic :=
  relative_of_limits localization local_limit

theorem ratio_tendsto :
    Tendsto (fun n => boardCount n / mainTerm n) admissible (𝓝 1) :=
  ratio_tendsto_of_relative sharp_asymptotic

theorem asymptotic_equivalent :
    boardCount ~[admissible] mainTerm :=
  equivalent_of_relative sharp_asymptotic

/-- The complete formula with the scale expanded. -/
theorem toroidal_n_queens :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n → n.Coprime 6 →
      |(T n : ℝ) / (Real.exp (-(3:ℝ)/2) * (n:ℝ)^3 * (n.factorial:ℝ)^3 /
        (n:ℝ)^(2*n)) - 1| < ε :=
  sharp_asymptotic

end ToroidalQueens
end

-- Stirling
noncomputable section
open Filter Topology Asymptotics

namespace ToroidalQueens

/-- The polynomial prefactor is n^(9/2), written without real powers. -/
def exponentialScale (n : ℕ) : ℝ :=
  Real.exp (-(3:ℝ)/2) * Real.sqrt (2 * Real.pi)^3 *
    (n:ℝ)^4 * Real.sqrt (n:ℝ) * ((n:ℝ)/Real.exp 3)^n

private theorem stirling_algebra {n : ℕ} (hn : n ≠ 0) :
    Real.exp (-(3:ℝ)/2) * (n:ℝ)^3 *
      (Real.sqrt (2 * (n:ℝ) * Real.pi) * ((n:ℝ)/Real.exp 1)^n)^3 /
        (n:ℝ)^(2*n) = exponentialScale n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have he : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hs : Real.sqrt (2 * (n:ℝ) * Real.pi) = Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hh : (((n:ℝ)/Real.exp 1)^n)^3 / (n:ℝ)^(2*n) = ((n:ℝ)/Real.exp 3)^n := by
    rw [← pow_mul, Nat.mul_comm n, pow_mul, pow_mul, ← div_pow, he]
    congr 1
    field_simp

  rw [exponentialScale, hs, mul_pow, mul_pow, ← hh, pow_succ (Real.sqrt (n:ℝ)) 2,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem mainTerm_stirling : mainTerm ~[atTop] exponentialScale := by
  let a (n : ℕ) := Real.exp (-(3:ℝ)/2) * (n:ℝ)^3
  let b (n : ℕ) := (n:ℝ)^(2*n)
  have ha : a ~[atTop] a := IsEquivalent.refl
  have hb : b ~[atTop] b := IsEquivalent.refl
  have h := (ha.mul (Stirling.factorial_isEquivalent_stirling.pow 3)).div hb
  apply h.congr_right
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact stirling_algebra hn

theorem exponential_asymptotic : boardCount ~[admissible] exponentialScale :=
  asymptotic_equivalent.trans (mainTerm_stirling.isLittleO.mono inf_le_left)

end ToroidalQueens
end

-- Conversion to the Green97 formulation. The diagonal criterion is from
-- the pooled Toroidal.legal_iff lemma.
open Green97 Filter Topology Asymptotics
namespace ToroidalQueens
open Fin.CommRing
variable {k : ℕ}
abbrev R (k : ℕ) := Fin (k+1)
lemma legal_iff (σ : Equiv.Perm (R k)) :
    IsToroidalQueens σ ↔ Function.Injective (fun i => σ i - i) ∧
      Function.Injective (fun i => σ i + i) := by
  unfold IsToroidalQueens
  change (Function.Injective (fun i => ((σ i).val : R k) - (i.val : R k)) ∧
    Function.Injective (fun i => ((σ i).val : R k) + (i.val : R k))) ↔ _
  simp only [Fin.cast_val_eq_self]

noncomputable def boardEquiv (k : ℕ) :
    {σ : Equiv.Perm (Fin (k+1)) // IsToroidalQueens σ} ≃ Board (ZMod (k+1)) where
  toFun p := ⟨p.val, p.val.bijective,
    Finite.injective_iff_bijective.mp ((legal_iff p.val).mp p.property).2,
    Finite.injective_iff_bijective.mp ((legal_iff p.val).mp p.property).1⟩
  invFun q := ⟨Equiv.ofBijective q.val q.property.1,
    (legal_iff _).mpr ⟨q.property.2.2.1, q.property.2.1.1⟩⟩
  left_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv _ := Subtype.ext rfl

theorem boardCount_eq_green {n : ℕ} (hn : 1 ≤ n) :
    boardCount n = (numToroidalQueens n : ℝ) := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    rw [boardCount_eq, T, ← Fintype.card_congr (boardEquiv k),
      Fintype.card_subtype]
    rfl

theorem restrict_degrees : toroidalDegrees ≤ admissible := by
  apply inf_le_inf_left
  apply principal_mono.mpr
  intro n hn
  change n % 6 = 1 ∨ n % 6 = 5 at hn
  change n.Coprime (2 * 3)
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.coprime_comm,
      Nat.prime_three.coprime_iff_not_dvd, Nat.odd_iff]
  omega

-- The logarithm of the prefactor is a constant plus (9/2) log n.
theorem scale_limit :
    Tendsto (fun n : ℕ => exponentialScale n ^ ((1:ℝ)/n) / n)
      admissible (𝓝 (Real.exp (-3))) := by
  let C := Real.exp (-(3:ℝ)/2) * Real.sqrt (2 * Real.pi)^3
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) admissible atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have h := ((tendsto_const_nhds (x := Real.log C)).div_atTop ht).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul (9/2 : ℝ))
  have h' := (h.sub (tendsto_const_nhds (x := (3:ℝ)))).rexp
  rw [mul_zero, add_zero, zero_sub] at h'
  apply h'.congr'
  filter_upwards [eventually_large 1] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change Real.exp (Real.log C / n + 9/2 * (Real.log n / n) - 3) =
    (C * (n:ℝ)^4 * Real.sqrt n * ((n:ℝ)/Real.exp 3)^n) ^ ((1:ℝ)/n) / n
  rw [Real.rpow_def_of_pos (by positivity)]
  have hd (a : ℝ) : Real.exp a / n = Real.exp (a - Real.log n) := by
    rw [Real.exp_sub, Real.exp_log hp]
  conv_rhs =>
    rw [hd, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
      Real.log_pow, Real.log_sqrt hp.le, Real.log_pow,
      Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem green_rate (ha : boardCount ~[admissible] exponentialScale) :
    type_of% @Green97.green_97.variants.bowtell_keevash := by
  have hz : ∀ᶠ n in admissible, exponentialScale n ≠ 0 := by
    filter_upwards [eventually_large 1] with n hn
    have hp : 0 < n := hn
    unfold exponentialScale
    positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) admissible atTop :=
    tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have hr := ((isEquivalent_iff_tendsto_one hz).mp ha).rpow
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht) (Or.inl one_ne_zero)
  have h := hr.mul scale_limit
  rw [Real.rpow_zero, one_mul] at h
  apply Tendsto.mono_left _ restrict_degrees
  apply h.congr'
  filter_upwards [eventually_large 1, hz] with n hn he
  simp only [Pi.div_apply, boardCount_eq_green hn]
  have hpos : 0 ≤ exponentialScale n := by unfold exponentialScale; positivity
  rw [← mul_div_assoc, ← Real.mul_rpow (by positivity) hpos, div_mul_cancel₀ _ he]

end ToroidalQueens

theorem OMA.solution : type_of% @Green97.green_97.variants.bowtell_keevash :=
  ToroidalQueens.green_rate ToroidalQueens.exponential_asymptotic
