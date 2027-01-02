import OMAStatements.S_arxiv_2006_04195_c2

/-!
Proof of `OMA.S_arxiv_2006_04195_c2.main` via:
1. Explicit quadratic root witnesses for the parent polynomial `P n` (`P n 0 > 0 > P n 1`).
2. `ad`-invariance of `killingForm` for `lemma:Killing-id` and `lemma:casimir`.
3. `HasDerivAt` equivalence for Lemma `lagrange` (both Lagrange multipliers and volume curve).
4. Basis-free projection-trace formulas for `so(4n) = sp(n) + sp(1) + m_2`, exact Killing-form
   scaling ratios `alpha_0 = (n + 1)/(4n - 2)` and corrected `alpha_1 = 1/(n(2n - 1))`,
   basis-free Casimir eigenvalue `c_2* = (n^2 + 2)/(4n^2 - 2n)` on `m_2`, and lifting the two
   positive roots of the corrected quadratic `(2n^2 - n + 1) t^2 - (3n^2 - n + 2) t + 1 = 0`.
-/

open scoped Matrix BigOperators
open OMA.S_arxiv_2006_04195_c2

namespace OMA.P_arxiv_2006_04195_c2

/-! ### Part 1: Parent polynomial `P n` has two distinct positive real roots -/

private lemma quad_two_pos_roots {a b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c)
    (h1 : a + b + c < 0) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      a * t₁ ^ 2 + b * t₁ + c = 0 ∧ a * t₂ ^ 2 + b * t₂ + c = 0 := by
  have hD : 0 < b ^ 2 - 4 * a * c := by
    nlinarith [sq_nonneg (2 * a + b)]
  set s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (le_of_lt hD)
  have hs_lt : s < -b := by
    nlinarith [sq_nonneg (s + b)]
  refine ⟨(-b - s) / (2 * a), (-b + s) / (2 * a), ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by linarith)
  · exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · have hne : (2 * a : ℝ) ≠ 0 := by linarith
    field_simp
    nlinarith [hs_sq]
  · have hne : (2 * a : ℝ) ≠ 0 := by linarith
    field_simp
    nlinarith [hs_sq]

private lemma part1 (n : ℕ) (hn : 2 ≤ n) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ P n t₁ = 0 ∧ P n t₂ = 0 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hq : 0 < 2 * (n : ℝ) ^ 2 - n - 1 := by nlinarith
  have ha : 0 < 3 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - n + 1) := by nlinarith
  have hb : -2 * (2 * (n : ℝ) ^ 2 - n - 1) * ((3 * (n : ℝ) ^ 2 - n + 2) / n) < 0 := by
    have hnum : 0 < 3 * (n : ℝ) ^ 2 - n + 2 := by nlinarith
    have hfrac : 0 < (3 * (n : ℝ) ^ 2 - n + 2) / n := div_pos hnum hn_pos
    nlinarith
  have hc : 0 < ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 - n - 1) := by nlinarith
  have h1 :
      3 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - n + 1)
        + (-2 * (2 * (n : ℝ) ^ 2 - n - 1) * ((3 * (n : ℝ) ^ 2 - n + 2) / n))
        + ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 - n - 1) < 0 := by
    have hmul : (n : ℝ) * (3 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2 - n + 1)
        + (-2 * (2 * (n : ℝ) ^ 2 - n - 1) * ((3 * (n : ℝ) ^ 2 - n + 2) / n))
        + ((n : ℝ) + 1) * (2 * (n : ℝ) ^ 2 - n - 1)) =
        -2 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 + n + 2) := by
      field_simp
      ring
    have hneg : -2 * ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 + n + 2) < 0 := by
      have h3 : 0 < 2 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 + n - 2 := by nlinarith [sq_nonneg (n : ℝ)]
      nlinarith
    nlinarith
  obtain ⟨t₁, t₂, ht₁, hlt, hz₁, hz₂⟩ := quad_two_pos_roots ha hb hc h1
  refine ⟨t₁, t₂, ht₁, hlt, ?_, ?_⟩
  · unfold P; linarith
  · unfold P; linarith

/-! ### Part 2 and Part 3: `lemma:Killing-id` and `lemma:casimir` -/

private lemma killing_comm {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    (x y : g) : killingForm ℝ g x y = killingForm ℝ g y x :=
  LieModule.traceForm_comm ℝ g g x y

private lemma killing_lie_apply {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    (x y z : g) : killingForm ℝ g ⁅x, y⁆ z = killingForm ℝ g x ⁅y, z⁆ :=
  LieModule.traceForm_apply_lie_apply ℝ g g x y z

private lemma basis_repr_eq_neg_killing {g : Type} [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] {d : ℕ} (b : Module.Basis (Fin d) ℝ g)
    (hb : ∀ i j : Fin d, -(killingForm ℝ g (b i) (b j)) = if i = j then 1 else 0)
    (v : g) (j : Fin d) :
    b.repr v j = -(killingForm ℝ g v (b j)) := by
  have hv : v = ∑ k : Fin d, b.repr v k • b k := (b.sum_repr v).symm
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← Finset.sum_neg_distrib, ← mul_neg]
  simp only [hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma neg_killing_eq_sum {g : Type} [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] {d : ℕ} (b : Module.Basis (Fin d) ℝ g)
    (hb : ∀ i j : Fin d, -(killingForm ℝ g (b i) (b j)) = if i = j then 1 else 0)
    (v w : g) :
    -(killingForm ℝ g v w) = ∑ k : Fin d, -(killingForm ℝ g v (b k)) * -(killingForm ℝ g w (b k)) := by
  have hw : w = ∑ k : Fin d, b.repr w k • b k := (b.sum_repr w).symm
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, ← mul_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [basis_repr_eq_neg_killing b hb w k]
  ring

private lemma part2 (g : Type) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    (d : ℕ) (b : Module.Basis (Fin d) ℝ g)
    (hb : ∀ i j : Fin d, -(killingForm ℝ g (b i) (b j)) = if i = j then 1 else 0) :
    (∀ i j k : Fin d,
      -(killingForm ℝ g ⁅b j, b i⁆ (b k)) = -(-(killingForm ℝ g ⁅b i, b j⁆ (b k))) ∧
      -(killingForm ℝ g ⁅b i, b k⁆ (b j)) = -(-(killingForm ℝ g ⁅b i, b j⁆ (b k)))) ∧
    (∀ i : Fin d,
      (∑ j : Fin d, ∑ k : Fin d, (-(killingForm ℝ g ⁅b i, b j⁆ (b k))) ^ 2 =
        ∑ j : Fin d, -(killingForm ℝ g ⁅b i, b j⁆ ⁅b i, b j⁆)) ∧
      (∑ j : Fin d, -(killingForm ℝ g ⁅b i, b j⁆ ⁅b i, b j⁆)) = 1) := by
  constructor
  · intro i j k
    constructor
    · rw [← lie_skew (b j) (b i), map_neg, LinearMap.neg_apply]
    · rw [killing_lie_apply, ← lie_skew (b k) (b j), map_neg, neg_neg, ← killing_lie_apply, neg_neg]
  · intro i
    constructor
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_killing_eq_sum b hb ⁅b i, b j⁆ ⁅b i, b j⁆]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · have hstep : ∀ j : Fin d,
          -(killingForm ℝ g ⁅b i, b j⁆ ⁅b i, b j⁆) =
            -(b.repr ((LieAlgebra.ad ℝ g (b i) ∘ₗ LieAlgebra.ad ℝ g (b i)) (b j)) j) := by
        intro j
        rw [basis_repr_eq_neg_killing b hb]
        simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, neg_neg]
        calc -(killingForm ℝ g ⁅b i, b j⁆ ⁅b i, b j⁆)
            = -(killingForm ℝ g (b i) ⁅b j, ⁅b i, b j⁆⁆) := by rw [killing_lie_apply]
          _ = killingForm ℝ g (b i) ⁅⁅b i, b j⁆, b j⁆ := by rw [← lie_skew (b j) ⁅b i, b j⁆, map_neg, neg_neg]
          _ = killingForm ℝ g ⁅b i, ⁅b i, b j⁆⁆ (b j) := by rw [← killing_lie_apply]
      simp_rw [hstep, Finset.sum_neg_distrib]
      have htr : ∑ j : Fin d,
          b.repr ((LieAlgebra.ad ℝ g (b i) ∘ₗ LieAlgebra.ad ℝ g (b i)) (b j)) j =
            killingForm ℝ g (b i) (b i) := by
        rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b]
        simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
      rw [htr]
      simpa using hb i i

private lemma part3 (g : Type) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    (d : ℕ) (b : Module.Basis (Fin d) ℝ g)
    (inK inMi : Finset (Fin d)) (cStar : ℝ)
    (hb : ∀ i j : Fin d, -(killingForm ℝ g (b i) (b j)) = if i = j then 1 else 0)
    (_hdisj : Disjoint inMi inK)
    (hKsub : ∀ u ∈ inK, ∀ v ∈ inK, ∀ a ∈ inMi, -(killingForm ℝ g ⁅b u, b v⁆ (b a)) = 0)
    (hcas : ∀ a ∈ inMi, -∑ u ∈ inK, ⁅b u, ⁅b u, b a⁆⁆ = cStar • b a) :
    ∑ a ∈ inMi, ∑ b' ∈ inKᶜ, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2 =
      (inMi.card : ℝ) * (1 - 2 * cStar) := by
  have hterm : ∀ a ∈ inMi,
      ∑ b' ∈ inKᶜ, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2 = 1 - 2 * cStar := by
    intro a ha
    have hKzero : ∀ u ∈ inK, ∀ v ∈ inK, -(killingForm ℝ g ⁅b a, b u⁆ (b v)) = 0 := by
      intro u hu v hv
      rw [killing_lie_apply, killing_comm]
      exact hKsub u hu v hv a ha
    have hsym : ∀ x y : Fin d,
        (-(killingForm ℝ g ⁅b a, b x⁆ (b y))) ^ 2 = (-(killingForm ℝ g ⁅b a, b y⁆ (b x))) ^ 2 := by
      intro x y
      have h1 : -(killingForm ℝ g ⁅b a, b y⁆ (b x)) = -(-(killingForm ℝ g ⁅b a, b x⁆ (b y))) := by
        rw [killing_lie_apply, ← lie_skew (b y) (b x), map_neg, neg_neg, ← killing_lie_apply, neg_neg]
      rw [h1]; ring
    have htot : ∑ b' : Fin d, ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2 = 1 := by
      have hp := (part2 g d b hb).2 a
      rw [hp.1, hp.2]
    have hKK : ∑ u ∈ inK, ∑ v ∈ inK, (-(killingForm ℝ g ⁅b a, b u⁆ (b v))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by rw [hKzero u hu v hv]; ring
    have hcas_sum : ∑ u ∈ inK, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2 = cStar := by
      have h1 : ∑ u ∈ inK, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2 =
          ∑ u ∈ inK, ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsp := Finset.sum_add_sum_compl inK (fun c' => (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2)
        have hz : ∑ v ∈ inK, (-(killingForm ℝ g ⁅b a, b u⁆ (b v))) ^ 2 = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hKzero u hu v hv]; ring
        linarith
      rw [h1]
      have h2 : ∀ u ∈ inK,
          ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2 =
            -(killingForm ℝ g (-(⁅b u, ⁅b u, b a⁆⁆)) (b a)) := by
        intro u _
        have hsq : ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2 =
            -(killingForm ℝ g ⁅b a, b u⁆ ⁅b a, b u⁆) := by
          rw [neg_killing_eq_sum b hb]
          refine Finset.sum_congr rfl fun c' _ => by ring
        rw [hsq]
        calc -(killingForm ℝ g ⁅b a, b u⁆ ⁅b a, b u⁆)
            = -(killingForm ℝ g ⁅b u, b a⁆ ⁅b u, b a⁆) := by
                rw [← lie_skew (b a) (b u), map_neg, map_neg, LinearMap.neg_apply, neg_neg]
          _ = -(killingForm ℝ g (b u) ⁅b a, ⁅b u, b a⁆⁆) := by rw [killing_lie_apply]
          _ = killingForm ℝ g (b u) ⁅⁅b u, b a⁆, b a⁆ := by
                rw [← lie_skew (b a) ⁅b u, b a⁆, map_neg, neg_neg]
          _ = killingForm ℝ g ⁅b u, ⁅b u, b a⁆⁆ (b a) := by rw [← killing_lie_apply]
          _ = -(killingForm ℝ g (-(⁅b u, ⁅b u, b a⁆⁆)) (b a)) := by
                rw [map_neg, LinearMap.neg_apply, neg_neg]
      calc ∑ u ∈ inK, ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2
          = ∑ u ∈ inK, -(killingForm ℝ g (-(⁅b u, ⁅b u, b a⁆⁆)) (b a)) :=
            Finset.sum_congr rfl h2
        _ = -(killingForm ℝ g (-∑ u ∈ inK, ⁅b u, ⁅b u, b a⁆⁆) (b a)) := by
            simp only [map_neg, LinearMap.neg_apply, neg_neg, map_sum, LinearMap.sum_apply]
        _ = -(killingForm ℝ g (cStar • b a) (b a)) := by rw [hcas a ha]
        _ = cStar * -(killingForm ℝ g (b a) (b a)) := by simp [map_smul]
        _ = cStar := by simpa using congrArg (cStar * ·) (hb a a)
    have hKcK : ∑ b' ∈ inKᶜ, ∑ u ∈ inK, (-(killingForm ℝ g ⁅b a, b b'⁆ (b u))) ^ 2 = cStar := by
      rw [Finset.sum_comm]
      calc ∑ u ∈ inK, ∑ b' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b u))) ^ 2
          = ∑ u ∈ inK, ∑ b' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b u⁆ (b b'))) ^ 2 :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b' _ => hsym b' u
        _ = cStar := hcas_sum
    have hsplit : ∑ b' : Fin d, ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2 =
        (∑ u ∈ inK, ∑ v ∈ inK, (-(killingForm ℝ g ⁅b a, b u⁆ (b v))) ^ 2) +
        (∑ u ∈ inK, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2) +
        (∑ b' ∈ inKᶜ, ∑ u ∈ inK, (-(killingForm ℝ g ⁅b a, b b'⁆ (b u))) ^ 2) +
        (∑ b' ∈ inKᶜ, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2) := by
      rw [← Finset.sum_add_sum_compl inK]
      have hA : ∑ u ∈ inK, ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2 =
          (∑ u ∈ inK, ∑ v ∈ inK, (-(killingForm ℝ g ⁅b a, b u⁆ (b v))) ^ 2) +
          (∑ u ∈ inK, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b u⁆ (b c'))) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl inK _).symm
      have hB : ∑ b' ∈ inKᶜ, ∑ c' : Fin d, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2 =
          (∑ b' ∈ inKᶜ, ∑ u ∈ inK, (-(killingForm ℝ g ⁅b a, b b'⁆ (b u))) ^ 2) +
          (∑ b' ∈ inKᶜ, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b' _ => (Finset.sum_add_sum_compl inK _).symm
      rw [hA, hB]; ring
    linarith
  calc ∑ a ∈ inMi, ∑ b' ∈ inKᶜ, ∑ c' ∈ inKᶜ, (-(killingForm ℝ g ⁅b a, b b'⁆ (b c'))) ^ 2
      = ∑ _a ∈ inMi, (1 - 2 * cStar) := Finset.sum_congr rfl hterm
    _ = (inMi.card : ℝ) * (1 - 2 * cStar) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Part 4: Lemma `lagrange` -/

private lemma hasDerivAt_const_div (a x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun u => a / u) (-(a / x ^ 2)) x := by
  have h := (hasDerivAt_inv hx).const_mul a
  have heq : (fun u => a * u⁻¹) = (fun u => a / u) := by ext u; rw [div_eq_mul_inv]
  rw [heq] at h
  exact h.congr_deriv (by field_simp [hx])

private lemma hasDerivAt_scalarCurv_x1 (d1 d2 s111 s122 s222 x1 x2 : ℝ)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    HasDerivAt (fun u => scalarCurv d1 d2 s111 s122 s222 u x2)
      (-(d1 / (2 * x1 ^ 2)) + s111 / (4 * x1 ^ 2) - s122 / (4 * x2 ^ 2) + s122 / (2 * x1 ^ 2)) x1 := by
  unfold scalarCurv
  have h1 : HasDerivAt (fun u => d1 / (2 * u)) (-(d1 / (2 * x1 ^ 2))) x1 := by
    have := hasDerivAt_const_div (d1 / 2) x1 hx1
    have heq : (fun u => d1 / 2 / u) = (fun u => d1 / (2 * u)) := by ext u; ring
    rw [heq] at this
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun _ : ℝ => d2 / (2 * x2)) 0 x1 := hasDerivAt_const x1 _
  have h3 : HasDerivAt (fun u => s111 / (4 * u)) (-(s111 / (4 * x1 ^ 2))) x1 := by
    have := hasDerivAt_const_div (s111 / 4) x1 hx1
    have heq : (fun u => s111 / 4 / u) = (fun u => s111 / (4 * u)) := by ext u; ring
    rw [heq] at this
    exact this.congr_deriv (by ring)
  have h4 : HasDerivAt (fun _ : ℝ => s222 / (4 * x2)) 0 x1 := hasDerivAt_const x1 _
  have h5 : HasDerivAt (fun u => s122 / 4 * (u / x2 ^ 2 + 2 / u))
      (s122 / (4 * x2 ^ 2) - s122 / (2 * x1 ^ 2)) x1 := by
    have ha : HasDerivAt (fun u => u / x2 ^ 2) (1 / x2 ^ 2) x1 :=
      (hasDerivAt_id x1).div_const (x2 ^ 2)
    have hb : HasDerivAt (fun u => 2 / u) (-(2 / x1 ^ 2)) x1 :=
      hasDerivAt_const_div 2 x1 hx1
    exact ((ha.add hb).const_mul (s122 / 4)).congr_deriv (by field_simp [hx1, hx2]; ring)
  exact ((((h1.add h2).sub h3).sub h4).sub h5).congr_deriv (by ring)

private lemma hasDerivAt_scalarCurv_x2 (d1 d2 s111 s122 s222 x1 x2 : ℝ)
    (hx2 : x2 ≠ 0) :
    HasDerivAt (fun v => scalarCurv d1 d2 s111 s122 s222 x1 v)
      (-(d2 / (2 * x2 ^ 2)) + s222 / (4 * x2 ^ 2) + s122 * x1 / (2 * x2 ^ 3)) x2 := by
  unfold scalarCurv
  have h1 : HasDerivAt (fun _ : ℝ => d1 / (2 * x1)) 0 x2 := hasDerivAt_const x2 _
  have h2 : HasDerivAt (fun v => d2 / (2 * v)) (-(d2 / (2 * x2 ^ 2))) x2 := by
    have := hasDerivAt_const_div (d2 / 2) x2 hx2
    have heq : (fun v => d2 / 2 / v) = (fun v => d2 / (2 * v)) := by ext v; ring
    rw [heq] at this
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun _ : ℝ => s111 / (4 * x1)) 0 x2 := hasDerivAt_const x2 _
  have h4 : HasDerivAt (fun v => s222 / (4 * v)) (-(s222 / (4 * x2 ^ 2))) x2 := by
    have := hasDerivAt_const_div (s222 / 4) x2 hx2
    have heq : (fun v => s222 / 4 / v) = (fun v => s222 / (4 * v)) := by ext v; ring
    rw [heq] at this
    exact this.congr_deriv (by ring)
  have h5 : HasDerivAt (fun v => s122 / 4 * (x1 / v ^ 2 + 2 / x1))
      (-(s122 * x1 / (2 * x2 ^ 3))) x2 := by
    have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * x2) x2 :=
      ((hasDerivAt_id x2).pow 2).congr_deriv (by norm_num)
    have hsq_ne : x2 ^ 2 ≠ 0 := pow_ne_zero 2 hx2
    have ha : HasDerivAt (fun v => x1 / v ^ 2) (-(2 * x1 / x2 ^ 3)) x2 :=
      ((hasDerivAt_const x2 x1).div hsq hsq_ne).congr_deriv (by field_simp [hx2]; ring)
    have hb : HasDerivAt (fun _ : ℝ => 2 / x1) 0 x2 := hasDerivAt_const x2 _
    exact ((ha.add hb).const_mul (s122 / 4)).congr_deriv (by field_simp [hx2]; ring)
  exact ((((h1.add h2).sub h3).sub h4).sub h5).congr_deriv (by ring)

private lemma deriv_eq_iff_lagrangePoly (d1 d2 s111 s122 s222 x1 x2 : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hx1 : 0 < x1) (hx2 : 0 < x2) :
    x1 / d1 * (-(d1 / (2 * x1 ^ 2)) + s111 / (4 * x1 ^ 2) - s122 / (4 * x2 ^ 2) + s122 / (2 * x1 ^ 2)) =
      x2 / d2 * (-(d2 / (2 * x2 ^ 2)) + s222 / (4 * x2 ^ 2) + s122 * x1 / (2 * x2 ^ 3)) ↔
      lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) = 0 := by
  have hd1' : d1 ≠ 0 := ne_of_gt hd1
  have hd2' : d2 ≠ 0 := ne_of_gt hd2
  have hx1' : x1 ≠ 0 := ne_of_gt hx1
  have hx2' : x2 ≠ 0 := ne_of_gt hx2
  have hfac :
      x2 / d2 * (-(d2 / (2 * x2 ^ 2)) + s222 / (4 * x2 ^ 2) + s122 * x1 / (2 * x2 ^ 3)) -
        x1 / d1 * (-(d1 / (2 * x1 ^ 2)) + s111 / (4 * x1 ^ 2) - s122 / (4 * x2 ^ 2) + s122 / (2 * x1 ^ 2)) =
      lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) / (4 * d1 * d2 * x1) := by
    unfold lagrangePoly
    field_simp
    ring
  have hden : (4 * d1 * d2 * x1 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have : lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) / (4 * d1 * d2 * x1) = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right hden
  · intro h
    have : lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) / (4 * d1 * d2 * x1) = 0 := by rw [h, zero_div]
    linarith

private lemma part4 (d1 d2 s111 s122 s222 x1 x2 c : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (hvol : x1 ^ d1 * x2 ^ d2 = c) :
    ((∃ l : ℝ,
      HasDerivAt (fun u => scalarCurv d1 d2 s111 s122 s222 u x2) (l * (d1 * c / x1)) x1 ∧
      HasDerivAt (fun v => scalarCurv d1 d2 s111 s122 s222 x1 v) (l * (d2 * c / x2)) x2) ↔
      lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) = 0) ∧
    (HasDerivAt (fun t => scalarCurv d1 d2 s111 s122 s222
        (c ^ (1 / (d1 + d2)) * t ^ (d2 / (d1 + d2)))
        (c ^ (1 / (d1 + d2)) * t ^ (-d1 / (d1 + d2)))) 0 (x1 / x2) ↔
      lagrangePoly d1 d2 s111 s122 s222 (x1 / x2) = 0) := by
  have hd1' : d1 ≠ 0 := ne_of_gt hd1
  have hd2' : d2 ≠ 0 := ne_of_gt hd2
  have hx1' : x1 ≠ 0 := ne_of_gt hx1
  have hx2' : x2 ≠ 0 := ne_of_gt hx2
  have hc_pos : 0 < c := by
    rw [← hvol]
    exact mul_pos (Real.rpow_pos_of_pos hx1 d1) (Real.rpow_pos_of_pos hx2 d2)
  have hc' : c ≠ 0 := ne_of_gt hc_pos
  have hS1 := hasDerivAt_scalarCurv_x1 d1 d2 s111 s122 s222 x1 x2 hx1' hx2'
  have hS2 := hasDerivAt_scalarCurv_x2 d1 d2 s111 s122 s222 x1 x2 hx2'
  let D1 := -(d1 / (2 * x1 ^ 2)) + s111 / (4 * x1 ^ 2) - s122 / (4 * x2 ^ 2) + s122 / (2 * x1 ^ 2)
  let D2 := -(d2 / (2 * x2 ^ 2)) + s222 / (4 * x2 ^ 2) + s122 * x1 / (2 * x2 ^ 3)
  constructor
  · rw [← deriv_eq_iff_lagrangePoly d1 d2 s111 s122 s222 x1 x2 hd1 hd2 hx1 hx2]
    constructor
    · rintro ⟨l, hl1, hl2⟩
      have e1 : D1 = l * (d1 * c / x1) := hS1.unique hl1
      have e2 : D2 = l * (d2 * c / x2) := hS2.unique hl2
      change x1 / d1 * D1 = x2 / d2 * D2
      rw [e1, e2]; field_simp
    · intro heq
      have heq' : x1 / d1 * D1 = x2 / d2 * D2 := heq
      refine ⟨x1 / (d1 * c) * D1, hS1.congr_deriv (by change D1 = _; field_simp), hS2.congr_deriv ?_⟩
      have hD2 : D2 = x1 / d1 * D1 * (d2 / x2) := by
        have h1 : x1 * D1 * d2 = x2 * D2 * d1 := by field_simp at heq'; linarith
        field_simp; linarith
      change D2 = _; rw [hD2]; field_simp
  · let t0 := x1 / x2
    have ht0_pos : 0 < t0 := div_pos hx1 hx2
    have ht0' : t0 ≠ 0 := ne_of_gt ht0_pos
    have hsum_pos : 0 < d1 + d2 := by linarith
    have hsum' : d1 + d2 ≠ 0 := ne_of_gt hsum_pos
    let g1 : ℝ → ℝ := fun t => c ^ (1 / (d1 + d2)) * t ^ (d2 / (d1 + d2))
    let g2 : ℝ → ℝ := fun t => c ^ (1 / (d1 + d2)) * t ^ (-d1 / (d1 + d2))
    have hg1_val : g1 t0 = x1 := by
      show c ^ (1 / (d1 + d2)) * (x1 / x2) ^ (d2 / (d1 + d2)) = x1
      rw [← hvol, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hx1 d1)) (le_of_lt (Real.rpow_pos_of_pos hx2 d2)),
        Real.div_rpow (le_of_lt hx1) (le_of_lt hx2),
        ← Real.rpow_mul (le_of_lt hx1), ← Real.rpow_mul (le_of_lt hx2)]
      have h2eq : d2 * (1 / (d1 + d2)) = d2 / (d1 + d2) := by ring
      rw [h2eq]
      have hne : x2 ^ (d2 / (d1 + d2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx2 _)
      have hcancel : (x1 ^ (d1 * (1 / (d1 + d2))) * x2 ^ (d2 / (d1 + d2))) *
          (x1 ^ (d2 / (d1 + d2)) / x2 ^ (d2 / (d1 + d2))) =
          x1 ^ (d1 * (1 / (d1 + d2))) * x1 ^ (d2 / (d1 + d2)) := by field_simp [hne]
      rw [hcancel, ← Real.rpow_add hx1]
      have h1eq : d1 * (1 / (d1 + d2)) + d2 / (d1 + d2) = 1 := by field_simp
      rw [h1eq, Real.rpow_one]
    have hg2_val : g2 t0 = x2 := by
      show c ^ (1 / (d1 + d2)) * (x1 / x2) ^ (-d1 / (d1 + d2)) = x2
      rw [← hvol, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hx1 d1)) (le_of_lt (Real.rpow_pos_of_pos hx2 d2)),
        Real.div_rpow (le_of_lt hx1) (le_of_lt hx2),
        ← Real.rpow_mul (le_of_lt hx1), ← Real.rpow_mul (le_of_lt hx2)]
      have hneg1 : -d1 / (d1 + d2) = -(d1 / (d1 + d2)) := by ring
      rw [hneg1, Real.rpow_neg (le_of_lt hx1), Real.rpow_neg (le_of_lt hx2)]
      have h1eq : d1 * (1 / (d1 + d2)) = d1 / (d1 + d2) := by ring
      rw [h1eq]
      have hn1 : x1 ^ (d1 / (d1 + d2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx1 _)
      have hn2 : x2 ^ (d1 / (d1 + d2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx2 _)
      have hcancel : (x1 ^ (d1 / (d1 + d2)) * x2 ^ (d2 * (1 / (d1 + d2)))) *
          ((x1 ^ (d1 / (d1 + d2)))⁻¹ / (x2 ^ (d1 / (d1 + d2)))⁻¹) =
          x2 ^ (d2 * (1 / (d1 + d2))) * x2 ^ (d1 / (d1 + d2)) := by field_simp [hn1, hn2]
      rw [hcancel, ← Real.rpow_add hx2]
      have h2eq : d2 * (1 / (d1 + d2)) + d1 / (d1 + d2) = 1 := by field_simp; ring
      rw [h2eq, Real.rpow_one]
    have hg1_d : HasDerivAt g1 (d2 / (d1 + d2) * x1 / t0) t0 := by
      have hp := (Real.hasDerivAt_rpow_const (p := d2 / (d1 + d2)) (Or.inl ht0')).const_mul (c ^ (1 / (d1 + d2)))
      refine hp.congr_deriv ?_
      rw [Real.rpow_sub ht0_pos, Real.rpow_one, ← hg1_val]
      change _ = d2 / (d1 + d2) * (c ^ (1 / (d1 + d2)) * t0 ^ (d2 / (d1 + d2))) / t0
      ring
    have hg2_d : HasDerivAt g2 (-d1 / (d1 + d2) * x2 / t0) t0 := by
      have hp := (Real.hasDerivAt_rpow_const (p := -d1 / (d1 + d2)) (Or.inl ht0')).const_mul (c ^ (1 / (d1 + d2)))
      refine hp.congr_deriv ?_
      rw [Real.rpow_sub ht0_pos, Real.rpow_one, ← hg2_val]
      change _ = -d1 / (d1 + d2) * (c ^ (1 / (d1 + d2)) * t0 ^ (-d1 / (d1 + d2))) / t0
      ring
    have hcomp_d : HasDerivAt (fun t => scalarCurv d1 d2 s111 s122 s222 (g1 t) (g2 t))
        (D1 * (d2 / (d1 + d2) * x1 / t0) + D2 * (-d1 / (d1 + d2) * x2 / t0)) t0 := by
      unfold scalarCurv
      have hg1_ne : g1 t0 ≠ 0 := by rw [hg1_val]; exact hx1'
      have hg2_ne : g2 t0 ≠ 0 := by rw [hg2_val]; exact hx2'
      have h1 : HasDerivAt (fun t => d1 / (2 * g1 t)) (-(d1 / (2 * x1 ^ 2)) * (d2 / (d1 + d2) * x1 / t0)) t0 := by
        have hinv := ((hasDerivAt_inv hg1_ne).comp t0 hg1_d).const_mul (d1 / 2)
        exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [Function.comp_apply]; ring)).congr_deriv (by rw [hg1_val]; field_simp)
      have h2 : HasDerivAt (fun t => d2 / (2 * g2 t)) (-(d2 / (2 * x2 ^ 2)) * (-d1 / (d1 + d2) * x2 / t0)) t0 := by
        have hinv := ((hasDerivAt_inv hg2_ne).comp t0 hg2_d).const_mul (d2 / 2)
        exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [Function.comp_apply]; ring)).congr_deriv (by rw [hg2_val]; field_simp)
      have h3 : HasDerivAt (fun t => s111 / (4 * g1 t)) (-(s111 / (4 * x1 ^ 2)) * (d2 / (d1 + d2) * x1 / t0)) t0 := by
        have hinv := ((hasDerivAt_inv hg1_ne).comp t0 hg1_d).const_mul (s111 / 4)
        exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [Function.comp_apply]; ring)).congr_deriv (by rw [hg1_val]; field_simp)
      have h4 : HasDerivAt (fun t => s222 / (4 * g2 t)) (-(s222 / (4 * x2 ^ 2)) * (-d1 / (d1 + d2) * x2 / t0)) t0 := by
        have hinv := ((hasDerivAt_inv hg2_ne).comp t0 hg2_d).const_mul (s222 / 4)
        exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [Function.comp_apply]; ring)).congr_deriv (by rw [hg2_val]; field_simp)
      have h5 : HasDerivAt (fun t => s122 / 4 * (g1 t / (g2 t) ^ 2 + 2 / g1 t))
          ((s122 / (4 * x2 ^ 2) - s122 / (2 * x1 ^ 2)) * (d2 / (d1 + d2) * x1 / t0) +
           (-(s122 * x1 / (2 * x2 ^ 3))) * (-d1 / (d1 + d2) * x2 / t0)) t0 := by
        have hsq : HasDerivAt (fun t => (g2 t) ^ 2) (2 * g2 t0 * (-d1 / (d1 + d2) * x2 / t0)) t0 :=
          (hg2_d.pow 2).congr_deriv (by ring)
        have hsq_ne : (g2 t0) ^ 2 ≠ 0 := pow_ne_zero 2 hg2_ne
        have ha := hg1_d.div hsq hsq_ne
        have hb : HasDerivAt (fun t => 2 / g1 t) (-(2 / x1 ^ 2) * (d2 / (d1 + d2) * x1 / t0)) t0 := by
          have hinv := ((hasDerivAt_inv hg1_ne).comp t0 hg1_d).const_mul 2
          exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [Function.comp_apply, div_eq_mul_inv])).congr_deriv (by rw [hg1_val]; field_simp)
        exact ((ha.add hb).const_mul (s122 / 4)).congr_deriv (by rw [hg1_val, hg2_val]; field_simp; ring)
      exact ((((h1.add h2).sub h3).sub h4).sub h5).congr_deriv (by dsimp only [D1, D2]; ring)
    rw [← deriv_eq_iff_lagrangePoly d1 d2 s111 s122 s222 x1 x2 hd1 hd2 hx1 hx2]
    have hcoeff : D1 * (d2 / (d1 + d2) * x1 / t0) + D2 * (-d1 / (d1 + d2) * x2 / t0) =
        d1 * d2 / ((d1 + d2) * t0) * (x1 / d1 * D1 - x2 / d2 * D2) := by
      field_simp; ring
    have hpos : (d1 * d2 / ((d1 + d2) * t0) : ℝ) ≠ 0 := ne_of_gt (by positivity)
    constructor
    · intro h0
      have heq := hcomp_d.unique h0
      rw [hcoeff] at heq
      have := (mul_eq_zero.mp heq).resolve_left hpos
      change x1 / d1 * D1 = x2 / d2 * D2
      linarith
    · intro heq
      have heq' : x1 / d1 * D1 = x2 / d2 * D2 := heq
      exact hcomp_d.congr_deriv (by rw [hcoeff, heq', sub_self, mul_zero])

/-! ### Part 5: Basis-free projection trace and matrix identities -/

private lemma trace_restrict_eq_trace_comp {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (W : Submodule ℝ M) (P T : M →ₗ[ℝ] M)
    (hPW : ∀ x, P x ∈ W) (hPid : ∀ w ∈ W, P w = w) (hTW : ∀ w ∈ W, T w ∈ W) :
    LinearMap.trace ℝ W (T.restrict hTW) = LinearMap.trace ℝ M (P ∘ₗ T) := by
  let K := LinearMap.ker P
  have hcompl : IsCompl W K := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxW hxK
      rw [← hPid x hxW]
      exact hxK
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have : x = P x + (x - P x) := by abel
      rw [this]
      refine Submodule.add_mem_sup (hPW x) ?_
      change P (x - P x) = 0
      rw [map_sub, hPid (P x) (hPW x), sub_self]
  let bW := Module.finBasis ℝ W
  let bK := Module.finBasis ℝ K
  let bSum : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ K)) ℝ M :=
    (bW.prod bK).map (Submodule.prodEquivOfIsCompl W K hcompl)
  rw [LinearMap.trace_eq_matrix_trace ℝ bW, LinearMap.trace_eq_matrix_trace ℝ bSum]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  have hK0 : ∀ j, bSum.repr ((P ∘ₗ T) (bSum (Sum.inr j))) (Sum.inr j) = 0 := by
    intro j
    let u : W := ⟨(P ∘ₗ T) (bSum (Sum.inr j)), hPW _⟩
    have hpair : (Submodule.prodEquivOfIsCompl W K hcompl) (u, 0) = (P ∘ₗ T) (bSum (Sum.inr j)) := by
      simp [u]
    rw [← hpair]
    change ((bW.prod bK).repr ((Submodule.prodEquivOfIsCompl W K hcompl).symm
      ((Submodule.prodEquivOfIsCompl W K hcompl) (u, 0)))) (Sum.inr j) = 0
    rw [LinearEquiv.symm_apply_apply]
    simp
  have hW_eq : ∀ i, bSum.repr ((P ∘ₗ T) (bSum (Sum.inl i))) (Sum.inl i) =
      bW.repr (T.restrict hTW (bW i)) i := by
    intro i
    have h1 : bSum (Sum.inl i) = (bW i : M) := by
      rw [Module.Basis.map_apply, Module.Basis.prod_apply]; simp
    have h2 : (P ∘ₗ T) (bW i : M) = ((T.restrict hTW (bW i) : W) : M) := by
      change P (T (bW i : M)) = T (bW i : M)
      exact hPid _ (hTW _ (bW i).2)
    have hpair : (Submodule.prodEquivOfIsCompl W K hcompl) (T.restrict hTW (bW i), 0) =
        ((T.restrict hTW (bW i) : W) : M) := by simp
    rw [h1, h2, ← hpair]
    change ((bW.prod bK).repr ((Submodule.prodEquivOfIsCompl W K hcompl).symm
      ((Submodule.prodEquivOfIsCompl W K hcompl) (T.restrict hTW (bW i), 0)))) (Sum.inl i) = _
    rw [LinearEquiv.symm_apply_apply]
    simp
  simp only [hW_eq, hK0, Finset.sum_const_zero, add_zero]

private lemma matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M = ∑ a : ι, ∑ b : ι, M a b • Matrix.single a b (1 : ℝ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma trace_matrix_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) :
    LinearMap.trace ℝ (Matrix ι ι ℝ) F = ∑ p : ι, ∑ q : ι, F (Matrix.single p q 1) p q := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Matrix.stdBasis ℝ ι ι)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.stdBasis_eq_single]
  have hrepr : ∀ M : Matrix ι ι ℝ, (Matrix.stdBasis ℝ ι ι).repr M (p, q) = M p q := fun M => by
    rw [Matrix.stdBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
      Module.Basis.repr_reindex_apply]
    simp only [Equiv.sigmaEquivProd_symm_apply, Pi.basis_repr, Pi.basisFun_repr]
    rfl
  exact hrepr _

private lemma trace_lr {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    LinearMap.trace ℝ (Matrix ι ι ℝ)
      { toFun := fun M => A * M * B
        map_add' := fun M N => by rw [mul_add, add_mul]
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] } =
      A.trace * B.trace := by
  rw [trace_matrix_op]
  have hentry : ∀ p q : ι, (A * Matrix.single p q (1 : ℝ) * B) p q = A p p * B q q := by
    intro p q
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      have hz : ∑ y : ι, A p y * (if p = y ∧ q = x then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hx.symm]
      rw [hz, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [hentry, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private lemma trace_ltr {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    LinearMap.trace ℝ (Matrix ι ι ℝ)
      { toFun := fun M => A * Mᵀ * B
        map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul]
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] } =
      (A * Bᵀ).trace := by
  rw [trace_matrix_op]
  have hentry : ∀ p q : ι, (A * (Matrix.single p q (1 : ℝ))ᵀ * B) p q = A p q * B p q := by
    intro p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      have hz : ∑ y : ι, A p y * (if p = x ∧ q = y then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hx.symm]
      rw [hz, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [hentry]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

private lemma sum_single_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ∑ a : ι, ∑ b : ι, Matrix.single a b (1 : ℝ) * X * Matrix.single a b (1 : ℝ) = Xᵀ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      exact Finset.sum_eq_zero fun x _ => by simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => by
      have hz : ∑ y : ι, (if a = i ∧ b = y then (1 : ℝ) else 0) * X y x = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [ha]
      rw [hz, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma sum_single_swap_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ∑ a : ι, ∑ b : ι, Matrix.single b a (1 : ℝ) * X * Matrix.single a b (1 : ℝ) =
      X.trace • (1 : Matrix ι ι ℝ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, mul_one]
    have houter : ∀ a : ι,
        (∑ b : ι, ∑ x : ι, (∑ y : ι, (if b = i ∧ a = y then (1 : ℝ) else 0) * X y x) *
          if a = x ∧ b = i then 1 else 0) = X a a := by
      intro a
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb
        exact Finset.sum_eq_zero fun x _ => by simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [houter]
  · simp only [hij, if_false, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hbi : b = i
    · subst hbi; simp [hij]
    · have hz : ∑ y : ι, (if b = i ∧ a = y then (1 : ℝ) else 0) * X y x = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hbi]
      rw [hz, zero_mul]

private lemma matrix_eq_sum_trace_single {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    M = ∑ a : ι, ∑ b : ι, (M * Matrix.single b a (1 : ℝ)).trace • Matrix.single a b (1 : ℝ) := by
  have htr : ∀ a b : ι, (M * Matrix.single b a (1 : ℝ)).trace = M a b := by
    intro a b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [htr]
  exact matrix_eq_sum_single M

/-! ### Part 5a: Quaternion block-diagonal matrix identities -/

private lemma blkDiag_mul (n : ℕ) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    blkDiag n A * blkDiag n B = blkDiag n (A * B) := by
  ext ⟨r1, i1⟩ ⟨r2, i2⟩
  simp only [Matrix.mul_apply, blkDiag, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hr : r1 = r2
  · subst hr
    rw [Finset.sum_eq_single r1]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hr, if_false]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hx : r1 = x
    · have : x ≠ r2 := fun h => hr (hx.trans h); simp [this]
    · simp [hx]

private lemma blkDiag_transpose (n : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (blkDiag n A)ᵀ = blkDiag n Aᵀ := by
  ext ⟨r1, i1⟩ ⟨r2, i2⟩
  simp only [Matrix.transpose_apply, blkDiag, Matrix.of_apply]
  by_cases hr : r1 = r2
  · subst hr; simp
  · simp [hr, Ne.symm hr]

private lemma blkDiag_one (n : ℕ) :
    blkDiag n (1 : Matrix (Fin 4) (Fin 4) ℝ) = (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := by
  ext ⟨r1, i1⟩ ⟨r2, i2⟩
  simp only [blkDiag, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hr : r1 = r2 <;> simp [hr]

private lemma blkDiag_neg (n : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    blkDiag n (-A) = -blkDiag n A := by
  ext ⟨r1, i1⟩ ⟨r2, i2⟩
  by_cases hr : r1 = r2 <;> simp [blkDiag, hr]

private lemma blkDiag_trace (n : ℕ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (blkDiag n A).trace = (n : ℝ) * A.trace := by
  simp only [Matrix.trace, Matrix.diag, blkDiag, Matrix.of_apply, Fintype.sum_prod_type, if_true]
  simp [Finset.sum_const, Finset.card_univ]

private def qR1Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0
private def qR2Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i.val, j.val with | 0, 2 => -1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0
private def qR3Z : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => match i.val, j.val with | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0
private lemma qR1_eq : qR1 = qR1Z.map Int.cast := by ext i j; fin_cases i <;> fin_cases j <;> simp [qR1, qR1Z]
private lemma qR2_eq : qR2 = qR2Z.map Int.cast := by ext i j; fin_cases i <;> fin_cases j <;> simp [qR2, qR2Z]
private lemma qR3_eq : qR3 = qR3Z.map Int.cast := by ext i j; fin_cases i <;> fin_cases j <;> simp [qR3, qR3Z]
private lemma qR_map_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := by
  ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
private lemma qR_map_neg (A : Matrix (Fin 4) (Fin 4) ℤ) :
    -(A.map (Int.cast : ℤ → ℝ)) = (-A).map Int.cast := by ext i j; simp
private lemma qR_map_tr (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.map (Int.cast : ℤ → ℝ))ᵀ = (Aᵀ).map Int.cast := by ext i j; simp
private lemma qR_map_one : (1 : Matrix (Fin 4) (Fin 4) ℝ) = (1 : Matrix (Fin 4) (Fin 4) ℤ).map Int.cast := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma qR1_tr : qR1ᵀ = -qR1 := by rw [qR1_eq, qR_map_tr, qR_map_neg]; congr 1; decide
private lemma qR2_tr : qR2ᵀ = -qR2 := by rw [qR2_eq, qR_map_tr, qR_map_neg]; congr 1; decide
private lemma qR3_tr : qR3ᵀ = -qR3 := by rw [qR3_eq, qR_map_tr, qR_map_neg]; congr 1; decide
private lemma qR1_sq : qR1 * qR1 = -1 := by rw [qR1_eq, qR_map_mul, qR_map_one, qR_map_neg]; congr 1; decide
private lemma qR2_sq : qR2 * qR2 = -1 := by rw [qR2_eq, qR_map_mul, qR_map_one, qR_map_neg]; congr 1; decide
private lemma qR3_sq : qR3 * qR3 = -1 := by rw [qR3_eq, qR_map_mul, qR_map_one, qR_map_neg]; congr 1; decide
private lemma qR1_mul_qR2 : qR1 * qR2 = -qR3 := by rw [qR1_eq, qR2_eq, qR3_eq, qR_map_mul, qR_map_neg]; congr 1; decide
private lemma qR2_mul_qR1 : qR2 * qR1 = qR3 := by rw [qR2_eq, qR1_eq, qR3_eq, qR_map_mul]; congr 1; decide
private lemma qR2_mul_qR3 : qR2 * qR3 = -qR1 := by rw [qR2_eq, qR3_eq, qR1_eq, qR_map_mul, qR_map_neg]; congr 1; decide
private lemma qR3_mul_qR2 : qR3 * qR2 = qR1 := by rw [qR3_eq, qR2_eq, qR1_eq, qR_map_mul]; congr 1; decide
private lemma qR3_mul_qR1 : qR3 * qR1 = -qR2 := by rw [qR3_eq, qR1_eq, qR2_eq, qR_map_mul, qR_map_neg]; congr 1; decide
private lemma qR1_mul_qR3 : qR1 * qR3 = qR2 := by rw [qR1_eq, qR3_eq, qR2_eq, qR_map_mul]; congr 1; decide
private lemma qR_map_trace (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).trace = ((A.trace : ℤ) : ℝ) := by
  simp [Matrix.trace, Matrix.diag, Int.cast_sum]
private lemma qR1_trace : qR1.trace = 0 := by
  have h : qR1Z.trace = 0 := by decide
  rw [qR1_eq, qR_map_trace, h]; simp
private lemma qR2_trace : qR2.trace = 0 := by
  have h : qR2Z.trace = 0 := by decide
  rw [qR2_eq, qR_map_trace, h]; simp
private lemma qR3_trace : qR3.trace = 0 := by
  have h : qR3Z.trace = 0 := by decide
  rw [qR3_eq, qR_map_trace, h]; simp
private lemma qR_trace_neg_one : (-1 : Matrix (Fin 4) (Fin 4) ℝ).trace = -4 := by
  simp [Matrix.trace, Matrix.diag]
private lemma so_tr {n : ℕ} (X : soSubalg n) : X.1ᵀ = -X.1 := by
  have h := X.2; rwa [LieAlgebra.Orthogonal.mem_so] at h

private def soMod (n : ℕ) : Submodule ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) where
  carrier := {A | Aᵀ = -A}
  add_mem' := fun {A B} hA hB => by
    change (A + B)ᵀ = -(A + B); rw [Matrix.transpose_add, hA, hB]; abel
  zero_mem' := by change (0 : Matrix _ _ ℝ)ᵀ = -0; simp
  smul_mem' := fun c {A} hA => by
    change (c • A)ᵀ = -(c • A); rw [Matrix.transpose_smul, hA, smul_neg]

private lemma mem_soMod_iff {n : ℕ} (A : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :
    A ∈ soMod n ↔ A ∈ soSubalg n := by
  rw [LieAlgebra.Orthogonal.mem_so]; rfl

private lemma sum3_swap {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ u : α, ∑ a : β, ∑ b : γ, f u a b = ∑ a : β, ∑ b : γ, ∑ u : α, f u a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

private def qMat (n : ℕ) : Fin 4 → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ
  | 0 => 1
  | 1 => blkDiag n qR1
  | 2 => blkDiag n qR2
  | 3 => blkDiag n qR3

private lemma qMat_tr_mul_self (n : ℕ) (q : Fin 4) : (qMat n q)ᵀ * qMat n q = 1 := by
  fin_cases q
  · simp [qMat]
  · simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR1_tr, qR1_sq, blkDiag_one]
  · simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR2_tr, qR2_sq, blkDiag_one]
  · simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR3_tr, qR3_sq, blkDiag_one]

private lemma qMat_mul_tr_self (n : ℕ) (q : Fin 4) : qMat n q * (qMat n q)ᵀ = 1 := by
  fin_cases q
  · simp [qMat]
  · simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR1_tr, qR1_sq, blkDiag_one]
  · simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR2_tr, qR2_sq, blkDiag_one]
  · simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR3_tr, qR3_sq, blkDiag_one]

private lemma qMat_trace (n : ℕ) (q : Fin 4) :
    (qMat n q).trace = if q = 0 then 4 * (n : ℝ) else 0 := by
  fin_cases q
  · simp [qMat, Matrix.trace, Matrix.diag, Fintype.card_prod]; ring
  · simp [qMat, blkDiag_trace, qR1_trace]
  · simp [qMat, blkDiag_trace, qR2_trace]
  · simp [qMat, blkDiag_trace, qR3_trace]

private lemma qMat_sq_trace_sign (n : ℕ) (q : Fin 4) :
    qMat n q * qMat n q = if q = 0 then 1 else -1 := by
  fin_cases q
  · simp [qMat]
  · simp [qMat, blkDiag_mul, qR1_sq, blkDiag_neg, blkDiag_one]
  · simp [qMat, blkDiag_mul, qR2_sq, blkDiag_neg, blkDiag_one]
  · simp [qMat, blkDiag_mul, qR3_sq, blkDiag_neg, blkDiag_one]

private lemma qMat_sum_tr_smul (n : ℕ) :
    ∑ q : Fin 4, (qMat n q).trace • qMat n q = (4 * (n : ℝ)) • (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := by
  rw [Fin.sum_univ_four]
  rw [qMat_trace, qMat_trace, qMat_trace, qMat_trace]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, zero_smul, add_zero, qMat]

private lemma qMat_sum_sq (n : ℕ) :
    ∑ q : Fin 4, qMat n q * qMat n q = (-2 : ℝ) • (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := by
  rw [Fin.sum_univ_four]
  simp only [qMat_sq_trace_sign]
  ext p r; simp; ring

private lemma qMat_mem_comm (n : ℕ) {X : soSubalg n} (hX : X ∈ spnSubalg n) (q : Fin 4) :
    X.1 * qMat n q = qMat n q * X.1 := by
  fin_cases q
  · simp [qMat]
  · exact hX.1
  · exact hX.2.1
  · exact hX.2.2

private lemma qMat_tr_mem_comm (n : ℕ) {X : soSubalg n} (hX : X ∈ spnSubalg n) (q : Fin 4) :
    (qMat n q)ᵀ * X.1 = X.1 * (qMat n q)ᵀ := by
  have hc := qMat_mem_comm n hX q
  have ht := congrArg (fun M => (qMat n q)ᵀ * M * (qMat n q)ᵀ) hc
  simp only [Matrix.mul_assoc, qMat_mul_tr_self, mul_one] at ht
  rw [← Matrix.mul_assoc, qMat_tr_mul_self, one_mul] at ht
  exact ht

private lemma trace_qMat_mul_spn (n : ℕ) {X : soSubalg n} (hX : X ∈ spnSubalg n) {q : Fin 4} (hq : q ≠ 0) :
    (qMat n q * X.1).trace = 0 := by
  have hanti : ∀ (s : Fin 4), qMat n s * qMat n q * (qMat n s)ᵀ = -(qMat n q) →
      (qMat n q * X.1).trace = 0 := by
    intro s hs
    have h1 : (qMat n q * X.1).trace = (qMat n s * (qMat n q * X.1) * (qMat n s)ᵀ).trace := by
      rw [Matrix.trace_mul_comm (qMat n s * (qMat n q * X.1)), ← Matrix.mul_assoc,
        qMat_tr_mul_self, one_mul]
    have h2 : qMat n s * (qMat n q * X.1) * (qMat n s)ᵀ = -(qMat n q * X.1) := by
      calc qMat n s * (qMat n q * X.1) * (qMat n s)ᵀ
          = qMat n s * qMat n q * (X.1 * (qMat n s)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = qMat n s * qMat n q * ((qMat n s)ᵀ * X.1) := by rw [qMat_tr_mem_comm n hX s]
        _ = (qMat n s * qMat n q * (qMat n s)ᵀ) * X.1 := by simp only [Matrix.mul_assoc]
        _ = -(qMat n q * X.1) := by rw [hs, neg_mul]
    rw [h2, Matrix.trace_neg] at h1
    linarith
  fin_cases q
  · exact (hq rfl).elim
  · refine hanti 2 ?_
    simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR2_tr, qR2_mul_qR1, qR3_mul_qR2]
  · refine hanti 3 ?_
    simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR3_tr, qR3_mul_qR2, qR1_mul_qR3]
  · refine hanti 1 ?_
    simp [qMat, blkDiag_transpose, blkDiag_neg, blkDiag_mul, qR1_tr, qR1_mul_qR3, qR2_mul_qR1]

private lemma Bso_eq_frob (n : ℕ) (X Y : soSubalg n) :
    Bso n X Y = (4 * (n : ℝ) - 2) * ∑ p : Fin n × Fin 4, ∑ q : Fin n × Fin 4, X.1 p q * Y.1 p q := by
  have hY : Y.1ᵀ = -Y.1 := so_tr Y
  have htr : (X.1 * Y.1).trace = -∑ p : Fin n × Fin 4, ∑ q : Fin n × Fin 4, X.1 p q * Y.1 p q := by
    have hy : ∀ p q : Fin n × Fin 4, Y.1 q p = -Y.1 p q := fun p q => by
      have := congrFun (congrFun hY p) q; simpa [Matrix.transpose_apply] using this
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [hy p q, mul_neg]
  unfold Bso; rw [htr]; ring

private lemma Bso_self_pos (n : ℕ) (hn : 2 ≤ n) {X : soSubalg n} (hX : X ≠ 0) : 0 < Bso n X X := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Bso_eq_frob]
  refine mul_pos (by linarith) ?_
  have hne : X.1 ≠ 0 := fun h => hX (Subtype.ext h)
  have hex : ∃ p q, X.1 p q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by ext p q; exact hall p q)
  obtain ⟨p0, q0, hpq0⟩ := hex
  have hpos : 0 < X.1 p0 q0 * X.1 p0 q0 := mul_self_pos.mpr hpq0
  have hle1 : X.1 p0 q0 * X.1 p0 q0 ≤ ∑ q : Fin n × Fin 4, X.1 p0 q * X.1 p0 q :=
    Finset.single_le_sum (fun q _ => mul_self_nonneg (X.1 p0 q)) (Finset.mem_univ q0)
  have hle2 : ∑ q : Fin n × Fin 4, X.1 p0 q * X.1 p0 q ≤
      ∑ p : Fin n × Fin 4, ∑ q : Fin n × Fin 4, X.1 p q * X.1 p q :=
    Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun q _ => mul_self_nonneg (X.1 p q)) (Finset.mem_univ p0)
  linarith

private lemma Bso_symm (n : ℕ) (X Y : soSubalg n) : Bso n X Y = Bso n Y X := by
  unfold Bso; rw [Matrix.trace_mul_comm]

private lemma Bso_add_left (n : ℕ) (X Y Z : soSubalg n) : Bso n (X + Y) Z = Bso n X Z + Bso n Y Z := by
  unfold Bso; change -((4 * (n : ℝ) - 2) * ((X.1 + Y.1) * Z.1).trace) = _
  rw [add_mul, Matrix.trace_add]; ring

private lemma Bso_smul_left (n : ℕ) (c : ℝ) (X Y : soSubalg n) : Bso n (c • X) Y = c * Bso n X Y := by
  unfold Bso; change -((4 * (n : ℝ) - 2) * ((c • X.1) * Y.1).trace) = _
  rw [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring

private lemma Bso_add_right (n : ℕ) (X Y Z : soSubalg n) : Bso n X (Y + Z) = Bso n X Y + Bso n X Z := by
  rw [Bso_symm n X (Y + Z), Bso_add_left, Bso_symm n Y X, Bso_symm n Z X]

private lemma Bso_smul_right (n : ℕ) (c : ℝ) (X Y : soSubalg n) : Bso n X (c • Y) = c * Bso n X Y := by
  rw [Bso_symm n X (c • Y), Bso_smul_left, Bso_symm n Y X]

private lemma Bso_sum_left {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → soSubalg n) (Y : soSubalg n) :
    Bso n (∑ i ∈ s, f i) Y = ∑ i ∈ s, Bso n (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bso]
  | insert a s ha ih => rw [Finset.sum_insert ha, Bso_add_left, ih, Finset.sum_insert ha]

/-! ### Part 5b: Orthogonal-basis helper via `EuclideanSpace` -/

private noncomputable def toEucl (n : ℕ) :
    soSubalg n →ₗ[ℝ] EuclideanSpace ℝ ((Fin n × Fin 4) × (Fin n × Fin 4)) where
  toFun X := WithLp.toLp 2 fun pq => Real.sqrt (4 * (n : ℝ) - 2) * X.1 pq.1 pq.2
  map_add' X Y := by
    apply (WithLp.equiv 2 ((Fin n × Fin 4) × (Fin n × Fin 4) → ℝ)).injective
    funext ⟨p, q⟩; change _ * (X.1 p q + Y.1 p q) = _ * X.1 p q + _ * Y.1 p q; ring
  map_smul' c X := by
    apply (WithLp.equiv 2 ((Fin n × Fin 4) × (Fin n × Fin 4) → ℝ)).injective
    funext ⟨p, q⟩; change _ * (c * X.1 p q) = c * (_ * X.1 p q); ring

private lemma toEucl_inner (n : ℕ) (hn : 2 ≤ n) (X Y : soSubalg n) :
    @inner ℝ _ _ (toEucl n X) (toEucl n Y) = Bso n X Y := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Bso_eq_frob, EuclideanSpace.inner_eq_star_dotProduct]
  have hsq : Real.sqrt (4 * (n : ℝ) - 2) * Real.sqrt (4 * (n : ℝ) - 2) = 4 * (n : ℝ) - 2 :=
    Real.mul_self_sqrt (by linarith)
  simp only [star_trivial, dotProduct, toEucl, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  calc Real.sqrt (4 * (n : ℝ) - 2) * Y.1 p q * (Real.sqrt (4 * (n : ℝ) - 2) * X.1 p q)
      = (Real.sqrt (4 * (n : ℝ) - 2) * Real.sqrt (4 * (n : ℝ) - 2)) * (X.1 p q * Y.1 p q) := by ring
    _ = (4 * (n : ℝ) - 2) * (X.1 p q * Y.1 p q) := by rw [hsq]

private lemma toEucl_inj (n : ℕ) (hn : 2 ≤ n) : Function.Injective (toEucl n) := by
  intro X Y h
  by_contra hne
  have hsub : X - Y ≠ 0 := sub_ne_zero.mpr hne
  have hpos := Bso_self_pos n hn hsub
  rw [← toEucl_inner n hn (X - Y) (X - Y), map_sub, h, sub_self, inner_zero_left] at hpos
  linarith

private lemma exists_bso_onb (n : ℕ) (hn : 2 ≤ n) (W : Submodule ℝ (soSubalg n)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W,
      ∀ i j, Bso n (b i).1 (b j).1 = if i = j then 1 else 0 := by
  let f := toEucl n
  let U : Submodule ℝ _ := W.map f
  have hinj : Function.Injective f := toEucl_inj n hn
  have hrng : LinearMap.range (f.comp W.subtype) = U := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let e : W ≃ₗ[ℝ] U :=
    (LinearEquiv.ofInjective (f.comp W.subtype) (hinj.comp Subtype.val_injective)).trans
      (LinearEquiv.ofEq _ _ hrng)
  have hrank : Module.finrank ℝ U = Module.finrank ℝ W := e.finrank_eq.symm
  let bU := (stdOrthonormalBasis ℝ U).reindex (finCongr hrank)
  let b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := bU.toBasis.map e.symm
  refine ⟨b, fun i j => ?_⟩
  rw [← toEucl_inner n hn (b i).1 (b j).1]
  have hi : f (b i).1 = (bU i : EuclideanSpace ℝ _) := by
    change (e (e.symm (bU i)) : U).1 = (bU i : U).1; rw [LinearEquiv.apply_symm_apply]
  have hj : f (b j).1 = (bU j : EuclideanSpace ℝ _) := by
    change (e (e.symm (bU j)) : U).1 = (bU j : U).1; rw [LinearEquiv.apply_symm_apply]
  rw [hi, hj]
  simpa using (orthonormal_iff_ite.mp bU.orthonormal) i j

/-! ### Part 5c: `rho` on `so(4n)` and `pi` on `sp(n)` -/

private noncomputable def rho (n : ℕ) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ where
  toFun M := (1 / 2 : ℝ) • (M - Mᵀ)
  map_add' M N := by rw [Matrix.transpose_add]; ext p q; simp; ring
  map_smul' c M := by simp [Matrix.transpose_smul]; ext p q; simp; ring

private lemma rho_mem (n : ℕ) (M : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :
    rho n M ∈ soSubalg n := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext p q; simp [rho]; ring

private lemma rho_id (n : ℕ) {X : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ}
    (hX : X ∈ soSubalg n) : rho n X = X := by
  rw [LieAlgebra.Orthogonal.mem_so] at hX
  simp [rho, hX]; ext p q; simp; ring

private lemma so_ad_comp_trace (n : ℕ) (X Y : soSubalg n) :
    killingForm ℝ (soSubalg n) X Y = (4 * (n : ℝ) - 2) * (X.1 * Y.1).trace := by
  rw [killingForm_apply_apply]
  let T : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
    { toFun := fun M => X.1 * (Y.1 * M - M * Y.1) - (Y.1 * M - M * Y.1) * X.1
      map_add' := fun M N => by simp only [mul_add, add_mul, mul_sub, sub_mul]; abel
      map_smul' := fun c M => by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, RingHom.id_apply] }
  have hTW : ∀ w ∈ soMod n, T w ∈ soMod n := fun w hw => by
    have hX : X.1ᵀ = -X.1 := so_tr X
    have hY : Y.1ᵀ = -Y.1 := so_tr Y
    have hw' : wᵀ = -w := hw
    show (X.1 * (Y.1 * w - w * Y.1) - (Y.1 * w - w * Y.1) * X.1)ᵀ = _
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_sub, Matrix.transpose_mul,
      hX, hY, hw', neg_mul, mul_neg, neg_neg, sub_mul, mul_sub, Matrix.mul_assoc, neg_smul, one_smul]
    abel
  let eSo : soSubalg n ≃ₗ[ℝ] soMod n :=
    { toFun := fun x => ⟨x.1, so_tr x⟩
      invFun := fun x => ⟨x.1, (mem_soMod_iff x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hreq : T.restrict hTW = eSo.conj (LieAlgebra.ad ℝ (soSubalg n) X ∘ₗ LieAlgebra.ad ℝ (soSubalg n) Y) := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext; rfl
  rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ (soSubalg n) X ∘ₗ LieAlgebra.ad ℝ (soSubalg n) Y) eSo,
      ← hreq,
      trace_restrict_eq_trace_comp (soMod n) (rho n) T (fun M => (mem_soMod_iff _).mpr (rho_mem n M))
        (fun w hw => rho_id n ((mem_soMod_iff w).mp hw)) hTW]
  have hXtr : X.1ᵀ = -X.1 := so_tr X
  have hYtr : Y.1ᵀ = -Y.1 := so_tr Y
  have htrX : X.1.trace = 0 := by
    have : X.1.trace = (X.1ᵀ).trace := (Matrix.trace_transpose _).symm
    rw [hXtr, Matrix.trace_neg] at this; linarith
  have htrY : Y.1.trace = 0 := by
    have : Y.1.trace = (Y.1ᵀ).trace := (Matrix.trace_transpose _).symm
    rw [hYtr, Matrix.trace_neg] at this; linarith
  have htr1 : LinearMap.trace ℝ _ T = 8 * (n : ℝ) * (X.1 * Y.1).trace := by
    let f1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => (X.1 * Y.1) * M * 1, map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let f2 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => X.1 * M * Y.1, map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let f3 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => Y.1 * M * X.1, map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let f4 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => 1 * M * (Y.1 * X.1), map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    have hTeq : T = f1 - f2 - f3 + f4 := by
      ext M p q
      have hm : T M = f1 M - f2 M - f3 M + f4 M := by
        simp only [T, f1, f2, f3, f4, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul,
          Matrix.mul_assoc, mul_one, one_mul]
        abel
      exact congrFun (congrFun hm p) q
    rw [hTeq, map_add, map_sub, map_sub]
    have h1tr : (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ).trace = 4 * (n : ℝ) := by
      simp [Matrix.trace, Matrix.diag, Fintype.card_prod]; ring
    rw [show LinearMap.trace ℝ _ f1 = (X.1 * Y.1).trace * (1 : Matrix _ _ ℝ).trace from trace_lr _ _,
        show LinearMap.trace ℝ _ f2 = X.1.trace * Y.1.trace from trace_lr _ _,
        show LinearMap.trace ℝ _ f3 = Y.1.trace * X.1.trace from trace_lr _ _,
        show LinearMap.trace ℝ _ f4 = (1 : Matrix _ _ ℝ).trace * (Y.1 * X.1).trace from trace_lr _ _,
        h1tr, htrX, htrY, Matrix.trace_mul_comm Y.1 X.1]
    ring
  let Ttr : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
    { toFun := fun M => (T M)ᵀ
      map_add' := fun M N => by rw [map_add, Matrix.transpose_add]
      map_smul' := fun c M => by simp [Matrix.transpose_smul] }
  have htr2 : LinearMap.trace ℝ _ Ttr = 4 * (X.1 * Y.1).trace := by
    let g1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => 1 * Mᵀ * (Y.1 * X.1), map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let g2 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => Y.1 * Mᵀ * X.1, map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let g3 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => X.1 * Mᵀ * Y.1, map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let g4 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => (X.1 * Y.1) * Mᵀ * 1, map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    have hgeq : Ttr = g1 - g2 - g3 + g4 := by
      ext M p q
      have hm : (T M)ᵀ = g1 M - g2 M - g3 M + g4 M := by
        simp only [T, g1, g2, g3, g4, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul,
          Matrix.transpose_sub, Matrix.transpose_mul, hXtr, hYtr, neg_mul, mul_neg, neg_neg,
          Matrix.mul_assoc, mul_one, one_mul]
        abel
      exact congrFun (congrFun hm p) q
    rw [hgeq, map_add, map_sub, map_sub]
    rw [show LinearMap.trace ℝ _ g1 = (1 * (Y.1 * X.1)ᵀ).trace from trace_ltr _ _,
        show LinearMap.trace ℝ _ g2 = (Y.1 * X.1ᵀ).trace from trace_ltr _ _,
        show LinearMap.trace ℝ _ g3 = (X.1 * Y.1ᵀ).trace from trace_ltr _ _,
        show LinearMap.trace ℝ _ g4 = ((X.1 * Y.1) * (1 : Matrix _ _ ℝ)ᵀ).trace from trace_ltr _ _]
    simp only [one_mul, mul_one, Matrix.transpose_one, Matrix.transpose_mul, hXtr, hYtr,
      neg_mul, mul_neg, neg_neg, Matrix.trace_neg, Matrix.trace_mul_comm Y.1 X.1]
    ring
  have hcomp : rho n ∘ₗ T = (1 / 2 : ℝ) • (T - Ttr) := by
    ext M p q; simp [rho, Ttr]
  rw [hcomp, map_smul, map_sub, htr1, htr2, smul_eq_mul]
  ring

private lemma finrank_so (n : ℕ) : Module.finrank ℝ (soSubalg n) = 2 * n * (4 * n - 1) := by
  have htr : LinearMap.trace ℝ _ (rho n) = (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) := by
    let f1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => 1 * M * 1, map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp }
    let f2 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => 1 * Mᵀ * 1, map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp }
    have hreq : rho n = (1 / 2 : ℝ) • (f1 - f2) := by
      ext M p q; simp [rho, f1, f2]
    rw [hreq, map_smul, map_sub, smul_eq_mul]
    have h1tr : (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ).trace = 4 * (n : ℝ) := by
      simp [Matrix.trace, Matrix.diag, Fintype.card_prod]; ring
    rw [show LinearMap.trace ℝ _ f1 = _ from trace_lr 1 1,
        show LinearMap.trace ℝ _ f2 = _ from trace_ltr 1 1]
    simp only [Matrix.transpose_one, one_mul, h1tr]
    ring
  let eSo : soSubalg n ≃ₗ[ℝ] soMod n :=
    { toFun := fun x => ⟨x.1, so_tr x⟩
      invFun := fun x => ⟨x.1, (mem_soMod_iff x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := trace_restrict_eq_trace_comp (soMod n) (rho n) LinearMap.id
    (fun M => (mem_soMod_iff _).mpr (rho_mem n M))
    (fun w hw => rho_id n ((mem_soMod_iff w).mp hw)) (fun _ h => h)
  have hid : (LinearMap.id : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _).restrict (fun _ (h : _ ∈ soMod n) => h) = LinearMap.id := by ext x; rfl
  rw [hid, LinearMap.trace_id, LinearMap.comp_id] at h1
  have hcast : ((Module.finrank ℝ (soSubalg n) : ℕ) : ℝ) = ((2 * n * (4 * n - 1) : ℕ) : ℝ) := by
    rw [eSo.finrank_eq, h1, htr]
    by_cases hn : n = 0
    · subst hn; simp
    · have h4 : 1 ≤ 4 * n := by omega
      push_cast [Nat.cast_sub h4]; ring
  exact_mod_cast hcast

/-! ### Part 5d: Projection `pi` onto `sp(n)` and Killing form on `sp(n)` -/

private noncomputable def piMat (n : ℕ) :
    Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ where
  toFun M := (1 / 8 : ℝ) • ∑ q : Fin 4, qMat n q * (M - Mᵀ) * (qMat n q)ᵀ
  map_add' M N := by
    rw [Matrix.transpose_add]
    have h : (M + N - (Mᵀ + Nᵀ)) = (M - Mᵀ) + (N - Nᵀ) := by abel
    simp_rw [h, mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c M := by
    rw [Matrix.transpose_smul, ← smul_sub]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply]
    ext p q; simp; ring

private lemma piMat_mem_so (n : ℕ) (M : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :
    piMat n M ∈ soSubalg n := by
  rw [LieAlgebra.Orthogonal.mem_so]
  simp only [piMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_smul,
    Matrix.transpose_sum, ← Finset.sum_neg_distrib, ← smul_neg]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.mul_assoc]
  rw [show Mᵀ - M = -(M - Mᵀ) by abel, neg_mul, mul_neg]

private lemma piMat_comm (n : ℕ) (M : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) (s : Fin 4) :
    piMat n M * qMat n s = qMat n s * piMat n M := by
  set S := M - Mᵀ
  have hsum : (∑ q : Fin 4, qMat n q * S * (qMat n q)ᵀ) * qMat n s =
      qMat n s * (∑ q : Fin 4, qMat n q * S * (qMat n q)ᵀ) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Matrix.mul_assoc]
    fin_cases s
    · simp [qMat]
    · rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [qMat, blkDiag_transpose, blkDiag_neg, qR1_tr, qR2_tr, qR3_tr,
        Matrix.transpose_one, mul_one, one_mul, neg_mul, mul_neg, neg_neg,
        Matrix.mul_assoc, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq,
        qR1_mul_qR2, qR2_mul_qR1, qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3, blkDiag_one]
      simp only [← Matrix.mul_assoc, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq,
        qR1_mul_qR2, qR2_mul_qR1, qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3,
        blkDiag_neg, blkDiag_one, neg_mul, mul_neg, neg_neg, one_mul]
      abel
    · rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [qMat, blkDiag_transpose, blkDiag_neg, qR1_tr, qR2_tr, qR3_tr,
        Matrix.transpose_one, mul_one, one_mul, neg_mul, mul_neg, neg_neg,
        Matrix.mul_assoc, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq,
        qR1_mul_qR2, qR2_mul_qR1, qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3, blkDiag_one]
      simp only [← Matrix.mul_assoc, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq,
        qR1_mul_qR2, qR2_mul_qR1, qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3,
        blkDiag_neg, blkDiag_one, neg_mul, mul_neg, neg_neg, one_mul]
      abel
    · rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [qMat, blkDiag_transpose, blkDiag_neg, qR1_tr, qR2_tr, qR3_tr,
        Matrix.transpose_one, mul_one, one_mul, neg_mul, mul_neg, neg_neg,
        Matrix.mul_assoc, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq,
        qR1_mul_qR2, qR2_mul_qR1, qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3, blkDiag_one]
      simp only [← Matrix.mul_assoc, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq,
        qR1_mul_qR2, qR2_mul_qR1, qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3,
        blkDiag_neg, blkDiag_one, neg_mul, mul_neg, neg_neg, one_mul]
      abel
  simp only [piMat, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [hsum]

private lemma piMat_mem_spn (n : ℕ) (M : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :
    (⟨piMat n M, piMat_mem_so n M⟩ : soSubalg n) ∈ spnSubalg n :=
  ⟨piMat_comm n M 1, piMat_comm n M 2, piMat_comm n M 3⟩

private lemma piMat_id (n : ℕ) {X : soSubalg n} (hX : X ∈ spnSubalg n) :
    piMat n X.1 = X.1 := by
  have hXtr : X.1ᵀ = -X.1 := so_tr X
  simp only [piMat, LinearMap.coe_mk, AddHom.coe_mk, hXtr, sub_neg_eq_add]
  have hterm : ∀ q : Fin 4, qMat n q * (X.1 + X.1) * (qMat n q)ᵀ = X.1 + X.1 := by
    intro q
    calc qMat n q * (X.1 + X.1) * (qMat n q)ᵀ
        = (qMat n q * X.1 + qMat n q * X.1) * (qMat n q)ᵀ := by rw [mul_add]
      _ = (X.1 * qMat n q + X.1 * qMat n q) * (qMat n q)ᵀ := by rw [← qMat_mem_comm n hX q]
      _ = (X.1 + X.1) * (qMat n q * (qMat n q)ᵀ) := by rw [← add_mul, Matrix.mul_assoc]
      _ = X.1 + X.1 := by rw [qMat_mul_tr_self, mul_one]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext p q
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

private lemma finrank_spn (n : ℕ) : Module.finrank ℝ (spnSubalg n) = n * (2 * n + 1) := by
  let W : Submodule ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
    (spnSubalg n).toSubmodule.map (soSubalg n).subtype
  let fW : spnSubalg n →ₗ[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
    { toFun := fun x => x.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hW_rng : LinearMap.range fW = W := by ext M; simp [fW, W]
  have hW_eq : Module.finrank ℝ W = Module.finrank ℝ (spnSubalg n) :=
    ((LinearEquiv.ofInjective fW (Subtype.val_injective.comp Subtype.val_injective)).trans
      (LinearEquiv.ofEq _ _ hW_rng)).finrank_eq.symm
  have hPW : ∀ M, piMat n M ∈ W := fun M =>
    ⟨⟨piMat n M, piMat_mem_so n M⟩, piMat_mem_spn n M, rfl⟩
  have hPid : ∀ w ∈ W, piMat n w = w := fun w ⟨X, hX, hw⟩ => by
    rw [← hw]; exact piMat_id n hX
  have h1 := trace_restrict_eq_trace_comp W (piMat n) LinearMap.id hPW hPid (fun _ h => h)
  have hid : (LinearMap.id : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _).restrict (fun _ (h : _ ∈ W) => h) = LinearMap.id := by ext x; rfl
  rw [hid, LinearMap.trace_id, LinearMap.comp_id] at h1
  let Qop : Fin 4 → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ := fun q =>
    { toFun := fun M => qMat n q * (M - Mᵀ) * (qMat n q)ᵀ
      map_add' := fun M N => by
        rw [Matrix.transpose_add, show M + N - (Mᵀ + Nᵀ) = (M - Mᵀ) + (N - Nᵀ) by abel, mul_add, add_mul]
      map_smul' := fun c M => by
        rw [Matrix.transpose_smul, ← smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; rfl }
  have htr : LinearMap.trace ℝ _ (piMat n) = (n : ℝ) * (2 * (n : ℝ) + 1) := by
    have hqtr : ∀ q : Fin 4, LinearMap.trace ℝ _ (Qop q) =
        (qMat n q).trace * (qMat n q)ᵀ.trace - (qMat n q * qMat n q).trace := by
      intro q
      let f1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
        { toFun := fun M => qMat n q * M * (qMat n q)ᵀ, map_add' := fun M N => by rw [mul_add, add_mul],
          map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
      let f2 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
        { toFun := fun M => qMat n q * Mᵀ * (qMat n q)ᵀ, map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
          map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
      have heq : Qop q = f1 - f2 := by ext M p r; simp [Qop, f1, f2, mul_sub, sub_mul]
      rw [heq, map_sub,
          show LinearMap.trace ℝ _ f1 = _ from trace_lr (qMat n q) (qMat n q)ᵀ,
          show LinearMap.trace ℝ _ f2 = _ from trace_ltr (qMat n q) (qMat n q)ᵀ,
          Matrix.transpose_transpose]
    have hsum_eq : piMat n = (1 / 8 : ℝ) • ∑ q : Fin 4, Qop q := by
      ext M p r; simp [piMat, Qop, Matrix.sum_apply, LinearMap.sum_apply]
    rw [hsum_eq, map_smul, map_sum, smul_eq_mul]
    simp_rw [hqtr, Matrix.trace_transpose, qMat_sq_trace_sign]
    rw [Fin.sum_univ_four]
    simp only [qMat_trace]
    have h1tr : (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ).trace = 4 * (n : ℝ) := by
      simp [Matrix.trace, Matrix.diag, Fintype.card_prod]; ring
    simp [Matrix.trace_neg, h1tr]
    ring
  rw [← hW_eq]
  have hcast : ((Module.finrank ℝ W : ℕ) : ℝ) = ((n * (2 * n + 1) : ℕ) : ℝ) := by
    rw [h1, htr]; push_cast; ring
  exact_mod_cast hcast

private lemma spn_killing_diag (n : ℕ) (hn : 2 ≤ n) (X : spnSubalg n) :
    -(killingForm ℝ (spnSubalg n) X X) =
      (((n : ℝ) + 1) / (4 * (n : ℝ) - 2)) * Bso n X.1 X.1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4ne : (4 * (n : ℝ) - 2) ≠ 0 := by linarith
  suffices h : killingForm ℝ (spnSubalg n) X X = ((n : ℝ) + 1) * (X.1.1 * X.1.1).trace by
    rw [h, Bso]
    calc -(((n : ℝ) + 1) * (X.1.1 * X.1.1).trace)
        = -((n : ℝ) + 1) * (X.1.1 * X.1.1).trace := by ring
      _ = (((n : ℝ) + 1) / (4 * (n : ℝ) - 2)) * -((4 * (n : ℝ) - 2) * (X.1.1 * X.1.1).trace) := by
          rw [mul_neg, ← mul_assoc, div_mul_cancel₀ _ h4ne]; ring
  rw [killingForm_apply_apply]
  let W : Submodule ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
    (spnSubalg n).toSubmodule.map (soSubalg n).subtype
  let fW : spnSubalg n →ₗ[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
    { toFun := fun x => x.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hW_rng : LinearMap.range fW = W := by ext M; simp [fW, W]
  let e : spnSubalg n ≃ₗ[ℝ] W :=
    (LinearEquiv.ofInjective fW (Subtype.val_injective.comp Subtype.val_injective)).trans
      (LinearEquiv.ofEq _ _ hW_rng)
  let T : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
    { toFun := fun M => X.1.1 * (X.1.1 * M - M * X.1.1) - (X.1.1 * M - M * X.1.1) * X.1.1
      map_add' := fun M N => by simp only [mul_add, add_mul, mul_sub, sub_mul]; abel
      map_smul' := fun c M => by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, RingHom.id_apply] }
  have hTW : ∀ w ∈ W, T w ∈ W := by
    rintro w ⟨Y, hY, rfl⟩
    exact ⟨⁅X.1, ⁅X.1, Y⁆⁆, (spnSubalg n).lie_mem X.2 ((spnSubalg n).lie_mem X.2 hY), rfl⟩
  have hconj : LinearMap.trace ℝ (spnSubalg n)
      (LieAlgebra.ad ℝ (spnSubalg n) X ∘ₗ LieAlgebra.ad ℝ (spnSubalg n) X) =
      LinearMap.trace ℝ W (T.restrict hTW) := by
    have heq : (T.restrict hTW) =
        e.conj (LieAlgebra.ad ℝ (spnSubalg n) X ∘ₗ LieAlgebra.ad ℝ (spnSubalg n) X) := by
      apply LinearMap.ext; rintro ⟨w, hw⟩; obtain ⟨Y, hY, rfl⟩ := hw
      apply Subtype.ext
      have hsy : e.symm ⟨Y.1, ⟨Y, hY, rfl⟩⟩ = ⟨Y, hY⟩ := e.symm_apply_eq.mpr rfl
      change T Y.1 = fW ⁅X, ⁅X, e.symm ⟨Y.1, ⟨Y, hY, rfl⟩⟩⁆⁆
      rw [hsy]; rfl
    rw [heq, LinearMap.trace_conj']
  rw [hconj, trace_restrict_eq_trace_comp W (piMat n) T
    (fun M => ⟨⟨piMat n M, piMat_mem_so n M⟩, piMat_mem_spn n M, rfl⟩)
    (fun w ⟨Y, hY, hw⟩ => by rw [← hw]; exact piMat_id n hY) hTW]
  have hXtr : X.1.1ᵀ = -X.1.1 := so_tr X.1
  have htrX : X.1.1.trace = 0 := by
    have := (Matrix.trace_transpose X.1.1).symm
    rw [hXtr, Matrix.trace_neg] at this; linarith
  have htr_qX : ∀ q : Fin 4, (qMat n q * X.1.1).trace = 0 := fun q => by
    by_cases hq : q = 0
    · subst hq; simpa [qMat] using htrX
    · exact trace_qMat_mul_spn n X.2 hq
  let QT : Fin 4 → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ := fun q =>
    { toFun := fun M => qMat n q * (T M - (T M)ᵀ) * (qMat n q)ᵀ
      map_add' := fun M N => by
        rw [map_add, Matrix.transpose_add, show T M + T N - ((T M)ᵀ + (T N)ᵀ) = (T M - (T M)ᵀ) + (T N - (T N)ᵀ) by abel, mul_add, add_mul]
      map_smul' := fun c M => by
        simp [Matrix.transpose_smul, ← smul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  have hqterm : ∀ q : Fin 4, LinearMap.trace ℝ _ (QT q) =
      (if q = 0 then 8 * (n : ℝ) - 4 else 4) * (X.1.1 * X.1.1).trace := by
    intro q
    let f1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => (qMat n q * (X.1.1 * X.1.1)) * M * (qMat n q)ᵀ,
        map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let f2 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => (qMat n q * X.1.1) * M * (X.1.1 * (qMat n q)ᵀ),
        map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let f3 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => qMat n q * M * ((X.1.1 * X.1.1) * (qMat n q)ᵀ),
        map_add' := fun M N => by rw [mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let g1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => qMat n q * Mᵀ * ((X.1.1 * X.1.1) * (qMat n q)ᵀ),
        map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let g2 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => (qMat n q * X.1.1) * Mᵀ * (X.1.1 * (qMat n q)ᵀ),
        map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    let g3 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ →ₗ[ℝ] _ :=
      { toFun := fun M => (qMat n q * (X.1.1 * X.1.1)) * Mᵀ * (qMat n q)ᵀ,
        map_add' := fun M N => by rw [Matrix.transpose_add, mul_add, add_mul],
        map_smul' := fun c M => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    have hsplit : QT q = (f1 - (2 : ℝ) • f2 + f3) - (g1 - (2 : ℝ) • g2 + g3) := by
      ext M p r
      change (qMat n q * (T M - (T M)ᵀ) * (qMat n q)ᵀ) p r = _
      have hT : T M = X.1.1 * (X.1.1 * M) - (2 : ℝ) • (X.1.1 * (M * X.1.1)) + M * (X.1.1 * X.1.1) := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul, Matrix.mul_assoc, two_smul]; abel
      have hTt : (T M)ᵀ = Mᵀ * (X.1.1 * X.1.1) - (2 : ℝ) • (X.1.1 * (Mᵀ * X.1.1)) + X.1.1 * (X.1.1 * Mᵀ) := by
        rw [hT]; simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_mul, hXtr, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
      have hlin : qMat n q * (T M - (T M)ᵀ) * (qMat n q)ᵀ =
          (f1 M - (2 : ℝ) • f2 M + f3 M) - (g1 M - (2 : ℝ) • g2 M + g3 M) := by
        rw [hTt, hT]
        simp only [f1, f2, f3, g1, g2, g3, LinearMap.coe_mk, AddHom.coe_mk,
          mul_sub, sub_mul, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Matrix.mul_assoc]
      exact congrFun (congrFun hlin p) r
    rw [hsplit, map_sub, map_add, map_sub, map_smul, map_add, map_sub, map_smul, smul_eq_mul, smul_eq_mul]
    have hcomm := qMat_mem_comm n X.2 q
    have tf1 : LinearMap.trace ℝ _ f1 = (qMat n q * (X.1.1 * X.1.1)).trace * (qMat n q)ᵀ.trace := trace_lr _ _
    have tf2 : LinearMap.trace ℝ _ f2 = 0 := by
      rw [show LinearMap.trace ℝ _ f2 = _ from trace_lr _ _, htr_qX q, zero_mul]
    have tf3 : LinearMap.trace ℝ _ f3 = (qMat n q).trace * ((X.1.1 * X.1.1) * (qMat n q)ᵀ).trace := trace_lr _ _
    have tg1 : LinearMap.trace ℝ _ g1 = (qMat n q * qMat n q * (X.1.1 * X.1.1)).trace := by
      rw [show LinearMap.trace ℝ _ g1 = _ from trace_ltr _ _]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXtr, neg_mul, mul_neg, neg_neg,
        Matrix.mul_assoc]
    have tg2 : LinearMap.trace ℝ _ g2 = -(qMat n q * qMat n q * (X.1.1 * X.1.1)).trace := by
      rw [show LinearMap.trace ℝ _ g2 = _ from trace_ltr _ _]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXtr, mul_neg, Matrix.trace_neg,
        Matrix.mul_assoc]
      congr 1
      rw [← Matrix.mul_assoc X.1.1 (qMat n q) X.1.1, hcomm, Matrix.mul_assoc]
    have tg3 : LinearMap.trace ℝ _ g3 = (qMat n q * qMat n q * (X.1.1 * X.1.1)).trace := by
      rw [show LinearMap.trace ℝ _ g3 = _ from trace_ltr _ _]
      simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
      have hc1 : X.1.1 * (X.1.1 * qMat n q) = qMat n q * (X.1.1 * X.1.1) := by
        calc X.1.1 * (X.1.1 * qMat n q) = X.1.1 * (qMat n q * X.1.1) := by rw [hcomm]
          _ = (X.1.1 * qMat n q) * X.1.1 := by rw [← Matrix.mul_assoc]
          _ = (qMat n q * X.1.1) * X.1.1 := by rw [hcomm]
          _ = qMat n q * (X.1.1 * X.1.1) := by rw [Matrix.mul_assoc]
      rw [hc1]
    rw [tf1, tf2, tf3, tg1, tg2, tg3, Matrix.trace_transpose, qMat_trace, qMat_sq_trace_sign]
    fin_cases q
    · have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      simp only [h0, ↓reduceIte, qMat, one_mul, mul_one, Matrix.transpose_one]
      ring
    · simp; ring
    · simp; ring
    · simp; ring
  have hsum_eq : piMat n ∘ₗ T = (1 / 8 : ℝ) • ∑ q : Fin 4, QT q := by ext M p r; simp [piMat, QT]
  rw [hsum_eq, map_smul, map_sum, smul_eq_mul]
  simp_rw [hqterm]
  rw [Fin.sum_univ_four]
  simp; ring

/-! ### Part 5e: `sp(1)` basis, dimension, Killing form, orthogonality, and `m_2` dimension -/

private lemma blkDiag_qR_mem_so (n : ℕ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Qᵀ = -Q) :
    blkDiag n Q ∈ soSubalg n := by
  rw [LieAlgebra.Orthogonal.mem_so, blkDiag_transpose, hQ, blkDiag_neg]

private def sp1Vec (n : ℕ) : Fin 3 → soSubalg n
  | 0 => ⟨blkDiag n qR1, blkDiag_qR_mem_so n qR1 qR1_tr⟩
  | 1 => ⟨blkDiag n qR2, blkDiag_qR_mem_so n qR2 qR2_tr⟩
  | 2 => ⟨blkDiag n qR3, blkDiag_qR_mem_so n qR3 qR3_tr⟩

private lemma sp1Vec_mem (n : ℕ) (i : Fin 3) : sp1Vec n i ∈ sp1Subalg n := by
  fin_cases i
  · exact ⟨1, 0, 0, by simp [sp1Vec]⟩
  · exact ⟨0, 1, 0, by simp [sp1Vec]⟩
  · exact ⟨0, 0, 1, by simp [sp1Vec]⟩

private lemma sp1Vec_lie_01 (n : ℕ) : ⁅sp1Vec n 0, sp1Vec n 1⁆ = (-2 : ℝ) • sp1Vec n 2 := by
  apply Subtype.ext
  change blkDiag n qR1 * blkDiag n qR2 - blkDiag n qR2 * blkDiag n qR1 = (-2 : ℝ) • blkDiag n qR3
  rw [blkDiag_mul, blkDiag_mul, qR1_mul_qR2, qR2_mul_qR1, blkDiag_neg]
  ext p q; simp; ring

private lemma sp1Vec_lie_12 (n : ℕ) : ⁅sp1Vec n 1, sp1Vec n 2⁆ = (-2 : ℝ) • sp1Vec n 0 := by
  apply Subtype.ext
  change blkDiag n qR2 * blkDiag n qR3 - blkDiag n qR3 * blkDiag n qR2 = (-2 : ℝ) • blkDiag n qR1
  rw [blkDiag_mul, blkDiag_mul, qR2_mul_qR3, qR3_mul_qR2, blkDiag_neg]
  ext p q; simp; ring

private lemma sp1Vec_lie_20 (n : ℕ) : ⁅sp1Vec n 2, sp1Vec n 0⁆ = (-2 : ℝ) • sp1Vec n 1 := by
  apply Subtype.ext
  change blkDiag n qR3 * blkDiag n qR1 - blkDiag n qR1 * blkDiag n qR3 = (-2 : ℝ) • blkDiag n qR2
  rw [blkDiag_mul, blkDiag_mul, qR3_mul_qR1, qR1_mul_qR3, blkDiag_neg]
  ext p q; simp; ring

private lemma sp1_basis_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ b1 : Module.Basis (Fin 3) ℝ (sp1Subalg n),
      ∀ i : Fin 3, (b1 i).1 = sp1Vec n i := by
  let v : Fin 3 → sp1Subalg n := fun i => ⟨sp1Vec n i, sp1Vec_mem n i⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmat : g 0 • blkDiag n qR1 + g 1 • blkDiag n qR2 + g 2 • blkDiag n qR3 = 0 := by
      have := congrArg (fun x : sp1Subalg n => x.1.1) hg
      simpa [Fin.sum_univ_three, v, sp1Vec, add_assoc] using this
    let r0 : Fin n := ⟨0, by omega⟩
    have e1 := congrFun (congrFun hmat (r0, 0)) (r0, 1)
    have e2 := congrFun (congrFun hmat (r0, 0)) (r0, 2)
    have e3 := congrFun (congrFun hmat (r0, 0)) (r0, 3)
    simp [blkDiag, qR1, qR2, qR3] at e1 e2 e3
    intro i; fin_cases i <;> assumption
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro ⟨X, a, b, c, hX⟩ _
    have heq : (⟨X, ⟨a, b, c, hX⟩⟩ : sp1Subalg n) = a • v 0 + b • v 1 + c • v 2 := by
      apply Subtype.ext; apply Subtype.ext
      simpa [v, sp1Vec, add_assoc] using hX
    rw [heq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  exact ⟨Module.Basis.mk hli hspan, fun i => by simp [v]⟩

private lemma finrank_sp1 (n : ℕ) (hn : 2 ≤ n) : Module.finrank ℝ (sp1Subalg n) = 3 := by
  obtain ⟨b1, _⟩ := sp1_basis_exists n hn
  rw [Module.finrank_eq_card_basis b1, Fintype.card_fin]

private lemma Bso_sp1Vec (n : ℕ) (i j : Fin 3) :
    Bso n (sp1Vec n i) (sp1Vec n j) = if i = j then 4 * (n : ℝ) * (4 * (n : ℝ) - 2) else 0 := by
  have htr : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
      (blkDiag n A * blkDiag n B).trace = (n : ℝ) * (A * B).trace := fun A B => by
    rw [blkDiag_mul, blkDiag_trace]
  fin_cases i <;> fin_cases j <;>
    simp [Bso, sp1Vec, htr, qR1_sq, qR2_sq, qR3_sq, qR1_mul_qR2, qR2_mul_qR1,
      qR2_mul_qR3, qR3_mul_qR2, qR3_mul_qR1, qR1_mul_qR3,
      qR1_trace, qR2_trace, qR3_trace, qR_trace_neg_one] <;> ring

private lemma sp1_killing_diag (n : ℕ) (hn : 2 ≤ n) (X : sp1Subalg n) :
    -(killingForm ℝ (sp1Subalg n) X X) =
      (1 / ((n : ℝ) * (2 * (n : ℝ) - 1))) * Bso n X.1 X.1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨b1, hb1⟩ := sp1_basis_exists n hn
  obtain ⟨a, b, c, hX⟩ := X.2
  have hXeq : X = a • b1 0 + b • b1 1 + c • b1 2 := by
    apply Subtype.ext; apply Subtype.ext
    simpa [hb1, sp1Vec] using hX
  have hB : Bso n X.1 X.1 = 8 * (n : ℝ) * (2 * (n : ℝ) - 1) * (a ^ 2 + b ^ 2 + c ^ 2) := by
    have hX1 : X.1 = a • sp1Vec n 0 + b • sp1Vec n 1 + c • sp1Vec n 2 := by
      apply Subtype.ext; simpa [sp1Vec] using hX
    rw [hX1]
    simp only [Bso_add_left, Bso_add_right, Bso_smul_left, Bso_smul_right, Bso_sp1Vec,
      ↓reduceIte, Fin.reduceEq]
    ring
  have hK : killingForm ℝ (sp1Subalg n) X X = -8 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b1]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Fin.sum_univ_three]
    have hl01 : ⁅b1 0, b1 1⁆ = (-2 : ℝ) • b1 2 := Subtype.ext (by change ⁅(b1 0).1, (b1 1).1⁆ = (-2 : ℝ) • (b1 2).1; simp [hb1, sp1Vec_lie_01])
    have hl12 : ⁅b1 1, b1 2⁆ = (-2 : ℝ) • b1 0 := Subtype.ext (by change ⁅(b1 1).1, (b1 2).1⁆ = (-2 : ℝ) • (b1 0).1; simp [hb1, sp1Vec_lie_12])
    have hl20 : ⁅b1 2, b1 0⁆ = (-2 : ℝ) • b1 1 := Subtype.ext (by change ⁅(b1 2).1, (b1 0).1⁆ = (-2 : ℝ) • (b1 1).1; simp [hb1, sp1Vec_lie_20])
    have hl10 : ⁅b1 1, b1 0⁆ = (2 : ℝ) • b1 2 := by rw [← lie_skew, hl01]; simp
    have hl21 : ⁅b1 2, b1 1⁆ = (2 : ℝ) • b1 0 := by rw [← lie_skew, hl12]; simp
    have hl02 : ⁅b1 0, b1 2⁆ = (2 : ℝ) • b1 1 := by rw [← lie_skew, hl20]; simp
    have had : ∀ j : Fin 3, ⁅X, b1 j⁆ =
        match j with
        | 0 => (-2 * c) • b1 1 + (2 * b) • b1 2
        | 1 => (2 * c) • b1 0 + (-2 * a) • b1 2
        | 2 => (-2 * b) • b1 0 + (2 * a) • b1 1 := by
      intro j; rw [hXeq]
      fin_cases j <;>
        simp [add_lie, smul_lie, hl01, hl12, hl20, hl10, hl21, hl02, lie_self] <;>
        module
    have ha0' := had 0; have ha1' := had 1; have ha2' := had 2
    dsimp only at ha0' ha1' ha2'
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, ha0', ha1', ha2',
      lie_add, lie_smul, hl01, hl12, hl20, hl10, hl21, hl02, lie_self,
      map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hK, hB]
  have hden : (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by nlinarith
  have hcancel : 1 / ((n : ℝ) * (2 * (n : ℝ) - 1)) * (8 * (n : ℝ) * (2 * (n : ℝ) - 1) * (a ^ 2 + b ^ 2 + c ^ 2)) = 8 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [show 8 * (n : ℝ) * (2 * (n : ℝ) - 1) * (a ^ 2 + b ^ 2 + c ^ 2) = ((n : ℝ) * (2 * (n : ℝ) - 1)) * (8 * (a ^ 2 + b ^ 2 + c ^ 2)) by ring,
      ← mul_assoc, one_div_mul_cancel hden, one_mul]
  rw [hcancel]; ring

private lemma spn_sp1_comm_orth (n : ℕ) (X : soSubalg n) (hX : X ∈ spnSubalg n)
    (Y : soSubalg n) (hY : Y ∈ sp1Subalg n) : ⁅X, Y⁆ = 0 ∧ Bso n X Y = 0 := by
  obtain ⟨a, b, c, hYc⟩ := hY
  constructor
  · apply Subtype.ext
    change X.1 * Y.1 - Y.1 * X.1 = 0
    rw [hYc, mul_add, mul_add, add_mul, add_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      hX.1, hX.2.1, hX.2.2, sub_self]
  · simp only [Bso, hYc, mul_add, Algebra.mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have h1 : (X.1 * blkDiag n qR1).trace = 0 := by
      rw [Matrix.trace_mul_comm]; exact trace_qMat_mul_spn n hX (q := 1) (by decide)
    have h2 : (X.1 * blkDiag n qR2).trace = 0 := by
      rw [Matrix.trace_mul_comm]; exact trace_qMat_mul_spn n hX (q := 2) (by decide)
    have h3 : (X.1 * blkDiag n qR3).trace = 0 := by
      rw [Matrix.trace_mul_comm]; exact trace_qMat_mul_spn n hX (q := 3) (by decide)
    rw [h1, h2, h3]; ring

private lemma kSubalg_toSubmodule (n : ℕ) :
    (kSubalg n).toSubmodule = (spnSubalg n).toSubmodule ⊔ (sp1Subalg n).toSubmodule := by
  apply le_antisymm
  · let L : LieSubalgebra ℝ (soSubalg n) :=
      { toSubmodule := (spnSubalg n).toSubmodule ⊔ (sp1Subalg n).toSubmodule
        lie_mem' := fun {x y} hx hy => by
          change x ∈ (spnSubalg n).toSubmodule ⊔ (sp1Subalg n).toSubmodule at hx
          change y ∈ (spnSubalg n).toSubmodule ⊔ (sp1Subalg n).toSubmodule at hy
          rw [Submodule.mem_sup] at hx hy
          obtain ⟨x0, hx0, x1, hx1, rfl⟩ := hx
          obtain ⟨y0, hy0, y1, hy1, rfl⟩ := hy
          have hc01 : ⁅x0, y1⁆ = 0 := (spn_sp1_comm_orth n x0 hx0 y1 hy1).1
          have hc10 : ⁅x1, y0⁆ = 0 := by
            rw [← lie_skew x1 y0, (spn_sp1_comm_orth n y0 hy0 x1 hx1).1, neg_zero]
          rw [add_lie, lie_add, lie_add, hc01, hc10, add_zero, zero_add]
          exact Submodule.add_mem_sup ((spnSubalg n).lie_mem hx0 hy0) ((sp1Subalg n).lie_mem hx1 hy1) }
    have hle : kSubalg n ≤ L := sup_le
      (fun x hx => Submodule.mem_sup_left hx)
      (fun x hx => Submodule.mem_sup_right hx)
    exact hle
  · exact sup_le (fun x hx => (le_sup_left : spnSubalg n ≤ kSubalg n) hx)
      (fun x hx => (le_sup_right : sp1Subalg n ≤ kSubalg n) hx)

private lemma spn_disjoint_sp1 (n : ℕ) (hn : 2 ≤ n) :
    Disjoint (spnSubalg n).toSubmodule (sp1Subalg n).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro X h0 h1
  by_contra hne
  have hpos := Bso_self_pos n hn hne
  rw [(spn_sp1_comm_orth n X h0 X h1).2] at hpos
  linarith

private lemma isCompl_k_m2 (n : ℕ) (hn : 2 ≤ n) :
    IsCompl (kSubalg n).toSubmodule (m2Submodule n) := by
  let f := toEucl n
  let U := (kSubalg n).toSubmodule.map f
  have hdisj : Disjoint (kSubalg n).toSubmodule (m2Submodule n) := by
    rw [Submodule.disjoint_def]
    intro X hK hM
    by_contra hne
    have hpos := Bso_self_pos n hn hne
    rw [hM X hK] at hpos
    linarith
  have hcodisj : Codisjoint (kSubalg n).toSubmodule (m2Submodule n) := by
    rw [codisjoint_iff, eq_top_iff]
    intro X _
    let bk := stdOrthonormalBasis ℝ U
    let pX : soSubalg n := ∑ u, Bso n X (Classical.choose (bk u).2) • Classical.choose (bk u).2
    have hmem : ∀ u, Classical.choose (bk u).2 ∈ kSubalg n := fun u => (Classical.choose_spec (bk u).2).1
    have hval : ∀ u, f (Classical.choose (bk u).2) = (bk u : EuclideanSpace ℝ _) := fun u =>
      (Classical.choose_spec (bk u).2).2
    have hpK : pX ∈ (kSubalg n).toSubmodule :=
      Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hmem u)
    have hdiff : X - pX ∈ m2Submodule n := by
      intro W hW
      have hfW : f W ∈ U := ⟨W, hW, rfl⟩
      have hsub : Bso n (X - pX) W = Bso n X W - Bso n pX W := by
        rw [show X - pX = X + (-1 : ℝ) • pX by simp [sub_eq_add_neg], Bso_add_left, Bso_smul_left]; ring
      rw [hsub, Bso_sum_left]
      have hpW : ∑ u, Bso n (Bso n X (Classical.choose (bk u).2) • Classical.choose (bk u).2) W =
          ∑ u, @inner ℝ _ _ (f X) (bk u : EuclideanSpace ℝ _) * @inner ℝ _ _ (bk u : EuclideanSpace ℝ _) (f W) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Bso_smul_left, ← toEucl_inner n hn X, ← toEucl_inner n hn (Classical.choose (bk u).2) W, hval u]
      rw [hpW, ← toEucl_inner n hn X W]
      have hparseval : ∑ u, @inner ℝ _ _ (f X) (bk u : EuclideanSpace ℝ _) *
          @inner ℝ _ _ (bk u : EuclideanSpace ℝ _) (f W) = @inner ℝ _ _ (f X) (f W) := by
        have hWexp : (⟨f W, hfW⟩ : U) = ∑ u, @inner ℝ _ _ (bk u : EuclideanSpace ℝ _) (f W) • bk u :=
          (bk.sum_repr' ⟨f W, hfW⟩).symm
        have hWexp' : f W = ∑ u, @inner ℝ _ _ (bk u : EuclideanSpace ℝ _) (f W) • (bk u : EuclideanSpace ℝ _) := by
          have := congrArg Subtype.val hWexp
          rw [AddSubmonoidClass.coe_finsetSum] at this
          simpa only [SetLike.val_smul] using this
        have hinner : @inner ℝ _ _ (f X) (f W) =
            ∑ u, @inner ℝ _ _ (f X) (@inner ℝ _ _ (bk u : EuclideanSpace ℝ _) (f W) • (bk u : EuclideanSpace ℝ _)) := by
          rw [congrArg (@inner ℝ _ _ (f X)) hWexp', inner_sum]
        rw [hinner]
        exact Finset.sum_congr rfl fun u _ => by rw [inner_smul_right, mul_comm]
      linarith
    have hsplit : X = pX + (X - pX) := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hpK hdiff
  exact ⟨hdisj, hcodisj⟩

private lemma finrank_m2 (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℝ (m2Submodule n) = 6 * n ^ 2 - 3 * n - 3 := by
  have hk_dim : Module.finrank ℝ (kSubalg n) = n * (2 * n + 1) + 3 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (spnSubalg n).toSubmodule (sp1Subalg n).toSubmodule
    rw [← kSubalg_toSubmodule n, (spn_disjoint_sp1 n hn).eq_bot, finrank_bot, add_zero] at hsup
    change Module.finrank ℝ (kSubalg n).toSubmodule = _
    rw [hsup, show Module.finrank ℝ (spnSubalg n).toSubmodule = Module.finrank ℝ (spnSubalg n) from rfl,
      show Module.finrank ℝ (sp1Subalg n).toSubmodule = Module.finrank ℝ (sp1Subalg n) from rfl,
      finrank_spn n, finrank_sp1 n hn]
  have htot := Submodule.finrank_sup_add_finrank_inf_eq (kSubalg n).toSubmodule (m2Submodule n)
  have hc := isCompl_k_m2 n hn
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_bot, add_zero, finrank_top, finrank_so n] at htot
  have htot' : Module.finrank ℝ (kSubalg n) + Module.finrank ℝ (m2Submodule n) = 2 * n * (4 * n - 1) := htot.symm
  rw [hk_dim] at htot'
  have hge : 3 * n + 3 ≤ 6 * n ^ 2 := by nlinarith
  have hge2 : 1 ≤ 4 * n := by omega
  have hge0 : 3 * n ≤ 6 * n ^ 2 := by nlinarith
  have hcalc : (n * (2 * n + 1) + 3) + (6 * n ^ 2 - 3 * n - 3) = 2 * n * (4 * n - 1) := by
    have hge_sub : 3 ≤ 6 * n ^ 2 - 3 * n := by omega
    zify [hge_sub, hge0, hge2]; ring
  omega

/-! ### Part 5f: Basis-free Casimir eigenvalue `c_2* = (n^2 + 2)/(4n^2 - 2n)` on `m_2` -/

private lemma m2_qsum_zero (n : ℕ) (hn : 2 ≤ n) {Z : soSubalg n} (hZ : Z ∈ m2Submodule n) :
    ∑ q : Fin 4, qMat n q * Z.1 * (qMat n q)ᵀ = 0 := by
  have hZtr : Z.1ᵀ = -Z.1 := so_tr Z
  have hpi0 : piMat n Z.1 = 0 := by
    let pZ : soSubalg n := ⟨piMat n Z.1, piMat_mem_so n Z.1⟩
    have hpZ_spn : pZ ∈ spnSubalg n := piMat_mem_spn n Z.1
    have horth : Bso n Z pZ = 0 := hZ pZ ((le_sup_left : spnSubalg n ≤ kSubalg n) hpZ_spn)
    by_contra hne
    have hne' : pZ ≠ 0 := fun h => hne (congrArg Subtype.val h)
    have hpos := Bso_self_pos n hn hne'
    have htr_eq : (pZ.1 * Z.1).trace = (pZ.1 * pZ.1).trace := by
      have hpi_rhs : pZ.1 = (1 / 8 : ℝ) • ∑ q : Fin 4, qMat n q * (Z.1 + Z.1) * (qMat n q)ᵀ := by
        simp [pZ, piMat, hZtr, sub_neg_eq_add]
      conv_rhs => arg 1; arg 2; rw [hpi_rhs]
      simp only [Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]
      have ht : ∀ q : Fin 4, (piMat n Z.1 * (qMat n q * (Z.1 + Z.1) * (qMat n q)ᵀ)).trace =
          2 * (piMat n Z.1 * Z.1).trace := by
        intro q
        calc (piMat n Z.1 * (qMat n q * (Z.1 + Z.1) * (qMat n q)ᵀ)).trace
            = ((qMat n q)ᵀ * (piMat n Z.1 * (qMat n q * (Z.1 + Z.1)))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (((qMat n q)ᵀ * piMat n Z.1 * qMat n q) * (Z.1 + Z.1)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (piMat n Z.1 * (Z.1 + Z.1)).trace := by
              have hc : piMat n Z.1 * qMat n q = qMat n q * piMat n Z.1 := qMat_mem_comm n hpZ_spn q
              rw [Matrix.mul_assoc (qMat n q)ᵀ (piMat n Z.1) (qMat n q), hc,
                ← Matrix.mul_assoc (qMat n q)ᵀ, qMat_tr_mul_self, one_mul]
          _ = 2 * (piMat n Z.1 * Z.1).trace := by rw [mul_add, Matrix.trace_add]; ring
      rw [← Finset.mul_sum]
      have hs : ∑ q : Fin 4, (piMat n Z.1 * (qMat n q * (Z.1 + Z.1) * (qMat n q)ᵀ)).trace = ∑ _q : Fin 4, 2 * (piMat n Z.1 * Z.1).trace := Finset.sum_congr rfl fun q _ => ht q
      rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have heq : Bso n Z pZ = Bso n pZ pZ := by
      simp only [Bso, Matrix.trace_mul_comm Z.1 pZ.1, htr_eq]
    linarith
  simp only [piMat, LinearMap.coe_mk, AddHom.coe_mk, hZtr, sub_neg_eq_add] at hpi0
  have h2Z : ∑ q : Fin 4, qMat n q * (Z.1 + Z.1) * (qMat n q)ᵀ =
      (2 : ℝ) • ∑ q : Fin 4, qMat n q * Z.1 * (qMat n q)ᵀ := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [mul_add, add_mul, two_smul]
  rw [h2Z] at hpi0
  have := congrArg (fun M => (4 : ℝ) • M) hpi0
  simpa [smul_smul] using this

private lemma m2_trace_qMat_zero (n : ℕ) (hn : 2 ≤ n) {Z : soSubalg n} (hZ : Z ∈ m2Submodule n)
    (q : Fin 4) : ((qMat n q)ᵀ * Z.1).trace = 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4ne : (4 * (n : ℝ) - 2) ≠ 0 := by linarith
  fin_cases q
  · have hZtr : Z.1ᵀ = -Z.1 := so_tr Z
    have h := (Matrix.trace_transpose Z.1).symm
    rw [hZtr, Matrix.trace_neg] at h
    simp only [qMat, Matrix.transpose_one, one_mul]; linarith
  · have h0 := hZ (sp1Vec n 0) ((le_sup_right : sp1Subalg n ≤ kSubalg n) (sp1Vec_mem n 0))
    simp only [Bso, sp1Vec, neg_eq_zero, mul_eq_zero, h4ne, false_or] at h0
    rw [Matrix.trace_mul_comm] at h0
    simpa [qMat, blkDiag_transpose, blkDiag_neg, qR1_tr] using h0
  · have h0 := hZ (sp1Vec n 1) ((le_sup_right : sp1Subalg n ≤ kSubalg n) (sp1Vec_mem n 1))
    simp only [Bso, sp1Vec, neg_eq_zero, mul_eq_zero, h4ne, false_or] at h0
    rw [Matrix.trace_mul_comm] at h0
    simpa [qMat, blkDiag_transpose, blkDiag_neg, qR2_tr] using h0
  · have h0 := hZ (sp1Vec n 2) ((le_sup_right : sp1Subalg n ≤ kSubalg n) (sp1Vec_mem n 2))
    simp only [Bso, sp1Vec, neg_eq_zero, mul_eq_zero, h4ne, false_or] at h0
    rw [Matrix.trace_mul_comm] at h0
    simpa [qMat, blkDiag_transpose, blkDiag_neg, qR3_tr] using h0

private lemma spn_casimir_on_m2 (n : ℕ) (hn : 2 ≤ n)
    (b0 : Module.Basis (Fin (Module.finrank ℝ (spnSubalg n))) ℝ (spnSubalg n))
    (hb0 : ∀ i j, Bso n (b0 i).1 (b0 j).1 = if i = j then 1 else 0)
    {Z : soSubalg n} (hZ : Z ∈ m2Submodule n) :
    -∑ u, ⁅(b0 u).1, ⁅(b0 u).1, Z⁆⁆ = ((n : ℝ) / (4 * (n : ℝ) - 2)) • Z := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4ne : (4 * (n : ℝ) - 2) ≠ 0 := by linarith
  have hZtr : Z.1ᵀ = -Z.1 := so_tr Z
  have hrepr : ∀ A : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ,
      ∑ u, ((b0 u).1.1 * A).trace • (b0 u).1.1 = -(1 / (4 * (n : ℝ) - 2)) • piMat n A := by
    intro A
    let P : spnSubalg n := ⟨⟨piMat n A, piMat_mem_so n A⟩, piMat_mem_spn n A⟩
    have hPexp : P = ∑ u, Bso n P.1 (b0 u).1 • b0 u := by
      have hr : ∀ j, b0.repr P j = Bso n P.1 (b0 j).1 := fun j => by
        have hv : P = ∑ k, b0.repr P k • b0 k := (b0.sum_repr P).symm
        conv_rhs => rw [hv]
        have : (∑ k, b0.repr P k • b0 k).1 = ∑ k, b0.repr P k • (b0 k).1 := by
          rw [AddSubmonoidClass.coe_finsetSum]
          exact Finset.sum_congr rfl fun k _ => SetLike.val_smul _ _ _
        rw [this, Bso_sum_left]
        simp_rw [Bso_smul_left, hb0]
        simp
      conv_lhs => rw [(b0.sum_repr P).symm]
      exact Finset.sum_congr rfl fun u _ => by rw [hr u]
    have hBP : ∀ X : spnSubalg n, Bso n P.1 X.1 = -(4 * (n : ℝ) - 2) * (X.1.1 * A).trace := by
      intro X
      have hXtr : X.1.1ᵀ = -X.1.1 := so_tr X.1
      simp only [Bso, P, piMat, LinearMap.coe_mk, AddHom.coe_mk,
        Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
      have ht : ∀ q : Fin 4, (qMat n q * (A - Aᵀ) * (qMat n q)ᵀ * X.1.1).trace =
          2 * (X.1.1 * A).trace := by
        intro q
        calc (qMat n q * (A - Aᵀ) * (qMat n q)ᵀ * X.1.1).trace
            = (qMat n q * (A - Aᵀ) * (X.1.1 * (qMat n q)ᵀ)).trace := by
              rw [Matrix.mul_assoc, qMat_tr_mem_comm n X.2 q]
          _ = ((X.1.1 * (qMat n q)ᵀ) * (qMat n q * (A - Aᵀ))).trace := Matrix.trace_mul_comm _ _
          _ = (X.1.1 * (A - Aᵀ)).trace := by
              rw [Matrix.mul_assoc X.1.1, ← Matrix.mul_assoc (qMat n q)ᵀ, qMat_tr_mul_self, one_mul]
          _ = (X.1.1 * A).trace - (X.1.1 * Aᵀ).trace := by rw [mul_sub, Matrix.trace_sub]
          _ = 2 * (X.1.1 * A).trace := by
              have htr2 : (X.1.1 * Aᵀ).trace = -(X.1.1 * A).trace := by
                rw [← Matrix.trace_transpose (X.1.1 * Aᵀ), Matrix.transpose_mul,
                  Matrix.transpose_transpose, hXtr, mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
              linarith
      simp_rw [ht]; simp; ring
    have hPmat : piMat n A = -(4 * (n : ℝ) - 2) • ∑ u, ((b0 u).1.1 * A).trace • (b0 u).1.1 := by
      have := congrArg (fun x : spnSubalg n => x.1.1) hPexp
      change piMat n A = _ at this
      rw [this]
      simp only [AddSubmonoidClass.coe_finset_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hBP (b0 u)]
      ext p r; simp; ring
    rw [hPmat, smul_smul]
    have : -(1 / (4 * (n : ℝ) - 2)) * -(4 * (n : ℝ) - 2) = 1 := by field_simp
    rw [this, one_smul]
  have hS1 : ∑ u, (b0 u).1.1 * Z.1 * (b0 u).1.1 = -(1 / (4 * (n : ℝ) - 2)) •
      ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
        piMat n (Matrix.single b a 1) * Z.1 * Matrix.single a b 1 := by
    have hstep : ∀ u, (b0 u).1.1 * Z.1 * (b0 u).1.1 =
        ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
          (((b0 u).1.1 * Matrix.single b a 1).trace • (b0 u).1.1) * Z.1 * Matrix.single a b 1 := by
      intro u
      have hm := matrix_eq_sum_trace_single (b0 u).1.1
      calc (b0 u).1.1 * Z.1 * (b0 u).1.1
          = (b0 u).1.1 * Z.1 * (∑ a, ∑ b, ((b0 u).1.1 * Matrix.single b a 1).trace • Matrix.single a b 1) := by
            conv_lhs => arg 2; rw [hm]
        _ = _ := by simp only [Finset.mul_sum, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp_rw [hstep]
    rw [sum3_swap]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hrepr (Matrix.single b a 1),
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have hS2 : ∑ u, (b0 u).1.1 * (b0 u).1.1 * Z.1 = -(1 / (4 * (n : ℝ) - 2)) •
      ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
        piMat n (Matrix.single b a 1) * Matrix.single a b 1 * Z.1 := by
    have hstep : ∀ u, (b0 u).1.1 * (b0 u).1.1 * Z.1 =
        ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
          (((b0 u).1.1 * Matrix.single b a 1).trace • (b0 u).1.1) * Matrix.single a b 1 * Z.1 := by
      intro u
      have hm := matrix_eq_sum_trace_single (b0 u).1.1
      calc (b0 u).1.1 * (b0 u).1.1 * Z.1
          = ((b0 u).1.1 * (∑ a, ∑ b, ((b0 u).1.1 * Matrix.single b a 1).trace • Matrix.single a b 1)) * Z.1 := by
            conv_lhs => arg 1; arg 2; rw [hm]
        _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp_rw [hstep]
    rw [sum3_swap]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hrepr (Matrix.single b a 1),
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have hS3 : ∑ u, Z.1 * ((b0 u).1.1 * (b0 u).1.1) = -(1 / (4 * (n : ℝ) - 2)) •
      ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
        Z.1 * (piMat n (Matrix.single b a 1) * Matrix.single a b 1) := by
    have hstep : ∀ u, Z.1 * ((b0 u).1.1 * (b0 u).1.1) =
        ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
          Z.1 * ((((b0 u).1.1 * Matrix.single b a 1).trace • (b0 u).1.1) * Matrix.single a b 1) := by
      intro u
      have hm := matrix_eq_sum_trace_single (b0 u).1.1
      calc Z.1 * ((b0 u).1.1 * (b0 u).1.1)
          = Z.1 * ((b0 u).1.1 * (∑ a, ∑ b, ((b0 u).1.1 * Matrix.single b a 1).trace • Matrix.single a b 1)) := by
            conv_lhs => arg 2; arg 2; rw [hm]
        _ = _ := by simp only [Finset.mul_sum, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp_rw [hstep]
    rw [sum3_swap]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, hrepr (Matrix.single b a 1),
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hpi_sum_Z : ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
      piMat n (Matrix.single b a 1) * Z.1 * Matrix.single a b 1 = (1 / 4 : ℝ) • Z.1 := by
    have hstep : ∀ a b : Fin n × Fin 4, piMat n (Matrix.single b a 1) * Z.1 * Matrix.single a b 1 =
        (1 / 8 : ℝ) • ∑ q : Fin 4,
          qMat n q * (Matrix.single b a 1 * ((qMat n q)ᵀ * Z.1) * Matrix.single a b 1 -
            Matrix.single a b 1 * ((qMat n q)ᵀ * Z.1) * Matrix.single a b 1) := by
      intro a b
      simp only [piMat, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_mul_assoc,
        Finset.sum_mul, Matrix.transpose_single, mul_sub, sub_mul, Matrix.mul_assoc]
    simp_rw [hstep, ← Finset.smul_sum]
    rw [sum3_swap, sum3_swap]
    have hq : ∀ q : Fin 4,
        ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
          qMat n q * (Matrix.single b a 1 * ((qMat n q)ᵀ * Z.1) * Matrix.single a b 1 -
            Matrix.single a b 1 * ((qMat n q)ᵀ * Z.1) * Matrix.single a b 1) =
        qMat n q * Z.1 * qMat n q := by
      intro q
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_single_swap_mul_single, sum_single_mul_single, m2_trace_qMat_zero n hn hZ q,
        zero_smul, mul_zero, zero_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hZtr,
        neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
    have hq_sum : ∑ q : Fin 4, qMat n q * Z.1 * qMat n q = (2 : ℝ) • Z.1 := by
      have hz0 := m2_qsum_zero n hn hZ
      rw [Fin.sum_univ_four] at hz0 ⊢
      simp only [qMat, Matrix.transpose_one, one_mul, mul_one, blkDiag_transpose, blkDiag_neg,
        qR1_tr, qR2_tr, qR3_tr, mul_neg] at hz0 ⊢
      ext p r
      have := congrFun (congrFun hz0 p) r
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at this ⊢
      linarith
    have hs : ∑ q : Fin 4, ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4, qMat n q * (Matrix.single b a 1 * ((qMat n q)ᵀ * Z.1) * Matrix.single a b 1 - Matrix.single a b 1 * ((qMat n q)ᵀ * Z.1) * Matrix.single a b 1) = ∑ q : Fin 4, qMat n q * Z.1 * qMat n q := Finset.sum_congr rfl fun q _ => hq q
    rw [hs, hq_sum, smul_smul]; norm_num
  have hpi_sum_I : ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
      piMat n (Matrix.single b a 1) * Matrix.single a b 1 =
      ((2 * (n : ℝ) + 1) / 4) • (1 : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) := by
    have hstep : ∀ a b : Fin n × Fin 4, piMat n (Matrix.single b a 1) * Matrix.single a b 1 =
        (1 / 8 : ℝ) • ∑ q : Fin 4,
          qMat n q * (Matrix.single b a 1 * (qMat n q)ᵀ * Matrix.single a b 1 -
            Matrix.single a b 1 * (qMat n q)ᵀ * Matrix.single a b 1) := by
      intro a b
      simp only [piMat, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_mul_assoc,
        Finset.sum_mul, Matrix.transpose_single, mul_sub, sub_mul, Matrix.mul_assoc]
    simp_rw [hstep, ← Finset.smul_sum]
    rw [sum3_swap, sum3_swap]
    have hq : ∀ q : Fin 4,
        ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
          qMat n q * (Matrix.single b a 1 * (qMat n q)ᵀ * Matrix.single a b 1 -
            Matrix.single a b 1 * (qMat n q)ᵀ * Matrix.single a b 1) =
        (qMat n q).trace • qMat n q - qMat n q * qMat n q := by
      intro q
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_single_swap_mul_single, sum_single_mul_single, Matrix.trace_transpose,
        Matrix.transpose_transpose, Algebra.mul_smul_comm, mul_one]
    have hs : ∑ q : Fin 4, ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4, qMat n q * (Matrix.single b a 1 * (qMat n q)ᵀ * Matrix.single a b 1 - Matrix.single a b 1 * (qMat n q)ᵀ * Matrix.single a b 1) = ∑ q : Fin 4, ((qMat n q).trace • qMat n q - qMat n q * qMat n q) := Finset.sum_congr rfl fun q _ => hq q
    rw [hs, Finset.sum_sub_distrib]
    rw [qMat_sum_tr_smul n, qMat_sum_sq n]
    ext p r; simp; ring
  have hpi_sum_L : ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
      piMat n (Matrix.single b a 1) * Matrix.single a b 1 * Z.1 = ((2 * (n : ℝ) + 1) / 4) • Z.1 := by
    have h1 : ∀ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4, piMat n (Matrix.single b a 1) * Matrix.single a b 1 * Z.1 = (∑ b : Fin n × Fin 4, piMat n (Matrix.single b a 1) * Matrix.single a b 1) * Z.1 := fun a => (Finset.sum_mul _ _ _).symm
    simp_rw [h1]; rw [← Finset.sum_mul, hpi_sum_I, Algebra.smul_mul_assoc, one_mul]
  have hpi_sum_R : ∑ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4,
      Z.1 * (piMat n (Matrix.single b a 1) * Matrix.single a b 1) = ((2 * (n : ℝ) + 1) / 4) • Z.1 := by
    have h1 : ∀ a : Fin n × Fin 4, ∑ b : Fin n × Fin 4, Z.1 * (piMat n (Matrix.single b a 1) * Matrix.single a b 1) = Z.1 * (∑ b : Fin n × Fin 4, piMat n (Matrix.single b a 1) * Matrix.single a b 1) := fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [h1]; rw [← Finset.mul_sum, hpi_sum_I, Algebra.mul_smul_comm, mul_one]
  apply Subtype.ext
  have hbr : ∀ u, (⁅(b0 u).1, ⁅(b0 u).1, Z⁆⁆ : soSubalg n).1 =
      (b0 u).1.1 * (b0 u).1.1 * Z.1 - (2 : ℝ) • ((b0 u).1.1 * Z.1 * (b0 u).1.1) +
        Z.1 * ((b0 u).1.1 * (b0 u).1.1) := by
    intro u
    change (b0 u).1.1 * ((b0 u).1.1 * Z.1 - Z.1 * (b0 u).1.1) -
      ((b0 u).1.1 * Z.1 - Z.1 * (b0 u).1.1) * (b0 u).1.1 = _
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, two_smul]; abel
  rw [show (-(∑ u, ⁅(b0 u).1, ⁅(b0 u).1, Z⁆⁆)).1 = -(∑ u, (⁅(b0 u).1, ⁅(b0 u).1, Z⁆⁆ : soSubalg n).1) by change -(∑ u, ⁅(b0 u).1, ⁅(b0 u).1, Z⁆⁆).1 = _; congr 1; exact AddSubmonoidClass.coe_finsetSum _ _, SetLike.val_smul]
  simp_rw [hbr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [hS1, hS2, hS3, hpi_sum_Z, hpi_sum_L, hpi_sum_R]
  ext p r; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

private lemma sp1_casimir_on_m2 (n : ℕ) (hn : 2 ≤ n) {Z : soSubalg n} (hZ : Z ∈ m2Submodule n) :
    -∑ j : Fin 3, ⁅(1 / Real.sqrt (4 * (n : ℝ) * (4 * (n : ℝ) - 2))) • sp1Vec n j,
      ⁅(1 / Real.sqrt (4 * (n : ℝ) * (4 * (n : ℝ) - 2))) • sp1Vec n j, Z⁆⁆ =
      (2 / ((n : ℝ) * (4 * (n : ℝ) - 2))) • Z := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : 0 < 4 * (n : ℝ) * (4 * (n : ℝ) - 2) := by nlinarith
  let c := 1 / Real.sqrt (4 * (n : ℝ) * (4 * (n : ℝ) - 2))
  have hc2 : c * c = 1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2)) := by
    simp only [c, one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt hden_pos)]
  have hqsum : blkDiag n qR1 * Z.1 * blkDiag n qR1 + blkDiag n qR2 * Z.1 * blkDiag n qR2 +
      blkDiag n qR3 * Z.1 * blkDiag n qR3 = Z.1 := by
    have hz0 := m2_qsum_zero n hn hZ
    rw [Fin.sum_univ_four] at hz0
    simp only [qMat, Matrix.transpose_one, one_mul, mul_one, blkDiag_transpose, blkDiag_neg,
      qR1_tr, qR2_tr, qR3_tr, mul_neg] at hz0
    ext p r
    have := congrFun (congrFun hz0 p) r
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at this ⊢
    linarith
  apply Subtype.ext
  have hterm : ∀ j : Fin 3,
      (⁅c • sp1Vec n j, ⁅c • sp1Vec n j, Z⁆⁆ : soSubalg n).1 =
        (c * c) • ((sp1Vec n j).1 * (sp1Vec n j).1 * Z.1 -
          (2 : ℝ) • ((sp1Vec n j).1 * Z.1 * (sp1Vec n j).1) +
          Z.1 * ((sp1Vec n j).1 * (sp1Vec n j).1)) := by
    intro j
    rw [smul_lie, smul_lie, lie_smul, smul_smul]
    change (c * c) • ((sp1Vec n j).1 * ((sp1Vec n j).1 * Z.1 - Z.1 * (sp1Vec n j).1) -
      ((sp1Vec n j).1 * Z.1 - Z.1 * (sp1Vec n j).1) * (sp1Vec n j).1) = _
    congr 1
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, two_smul]; abel
  show -(∑ j : Fin 3, (⁅c • sp1Vec n j, ⁅c • sp1Vec n j, Z⁆⁆ : soSubalg n).1) = _
  simp_rw [hterm, ← Finset.smul_sum, Fin.sum_univ_three]
  simp only [sp1Vec, blkDiag_mul, qR1_sq, qR2_sq, qR3_sq, blkDiag_neg, blkDiag_one]
  rw [hc2]
  ext p r
  have hq := congrFun (congrFun hqsum p) r
  simp only [Matrix.add_apply] at hq
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    neg_mul, mul_neg, one_mul, mul_one, smul_eq_mul]
  have hval : -(Z.1 p r) - 2 * (blkDiag n qR1 * Z.1 * blkDiag n qR1) p r + -(Z.1 p r) +
      (-(Z.1 p r) - 2 * (blkDiag n qR2 * Z.1 * blkDiag n qR2) p r + -(Z.1 p r)) +
      (-(Z.1 p r) - 2 * (blkDiag n qR3 * Z.1 * blkDiag n qR3) p r + -(Z.1 p r)) =
      -8 * Z.1 p r := by linarith
  have hrew : -((1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2))) *
      (-(Z.1 p r) - 2 * (blkDiag n qR1 * Z.1 * blkDiag n qR1) p r + -(Z.1 p r) +
      (-(Z.1 p r) - 2 * (blkDiag n qR2 * Z.1 * blkDiag n qR2) p r + -(Z.1 p r)) +
      (-(Z.1 p r) - 2 * (blkDiag n qR3 * Z.1 * blkDiag n qR3) p r + -(Z.1 p r)))) =
      -((1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2))) * (-8 * Z.1 p r)) := by rw [hval]
  rw [hrew]; have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h4 : 4 * (n : ℝ) - 2 ≠ 0 := by linarith
  have h8 : -((1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2))) * (-8 * Z.1 p r)) = (2 / ((n : ℝ) * (4 * (n : ℝ) - 2))) * Z.1 p r := by
    field_simp [hn0, h4]; ring
  exact h8

/-! ### Part 5g: Assemble `part5` (split into small lemmas) -/

private lemma part5_poly (n : ℕ) (hn : 2 ≤ n) :
    ∀ t : ℝ,
      lagrangePoly 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
        (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
          (2 * (n : ℝ) ^ 2 - (n : ℝ))) t =
        (9 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1))) *
          ((2 * (n : ℝ) ^ 2 - (n : ℝ) + 1) * t ^ 2 -
            (3 * (n : ℝ) ^ 2 - (n : ℝ) + 2) * t + 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  intro t; unfold lagrangePoly
  have d0 : (n : ℝ) ≠ 0 := by linarith
  have d3 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have d1 : (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by nlinarith
  have d2 : 2 * (n : ℝ) ^ 2 - (n : ℝ) ≠ 0 := by nlinarith
  field_simp [d0, d3, d1, d2]; ring

private lemma part5_crit (n : ℕ) (hn : 2 ≤ n) :
    ∃ x1 x2 y1 y2 : ℝ,
      0 < x1 ∧ 0 < x2 ∧ 0 < y1 ∧ 0 < y2 ∧
      x1 ^ (3 : ℝ) * x2 ^ (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) = 1 ∧
      y1 ^ (3 : ℝ) * y2 ^ (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) = 1 ∧
      x1 / x2 < y1 / y2 ∧
      (∃ l : ℝ,
        HasDerivAt (fun u => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) u x2) (l * (3 / x1)) x1 ∧
        HasDerivAt (fun v => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) x1 v)
          (l * ((6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) / x2)) x2) ∧
      (∃ l : ℝ,
        HasDerivAt (fun u => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) u y2) (l * (3 / y1)) y1 ∧
        HasDerivAt (fun v => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) y1 v)
          (l * ((6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) / y2)) y2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly := part5_poly n hn
  have hq_pos : 0 < 2 * (n : ℝ) ^ 2 - (n : ℝ) + 1 := by nlinarith
  have hq_neg : -(3 * (n : ℝ) ^ 2 - (n : ℝ) + 2) < 0 := by nlinarith
  have hq_1 : (2 * (n : ℝ) ^ 2 - (n : ℝ) + 1) + -(3 * (n : ℝ) ^ 2 - (n : ℝ) + 2) + 1 < 0 := by
    nlinarith
  obtain ⟨t₁, t₂, ht₁, hlt, hr₁, hr₂⟩ := quad_two_pos_roots hq_pos hq_neg one_pos hq_1
  set D2 := 6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3
  have hD2_pos : 0 < D2 := by nlinarith
  have hS_pos : 0 < 3 + D2 := by linarith
  have hlift : ∀ t : ℝ, 0 < t →
      (2 * (n : ℝ) ^ 2 - (n : ℝ) + 1) * t ^ 2 - (3 * (n : ℝ) ^ 2 - (n : ℝ) + 2) * t + 1 = 0 →
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u ^ (3 : ℝ) * v ^ D2 = 1 ∧ u / v = t ∧
        ∃ l : ℝ,
          HasDerivAt (fun x => scalarCurv 3 D2
            (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
              (2 * (n : ℝ) ^ 2 - (n : ℝ))) x v) (l * (3 / u)) u ∧
          HasDerivAt (fun y => scalarCurv 3 D2
            (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
            (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
              (2 * (n : ℝ) ^ 2 - (n : ℝ))) u y) (l * (D2 / v)) v := by
    intro t ht hrt
    set u := t ^ (D2 / (3 + D2))
    set v := t ^ (-(3 : ℝ) / (3 + D2))
    have hu : 0 < u := Real.rpow_pos_of_pos ht _
    have hv : 0 < v := Real.rpow_pos_of_pos ht _
    have huv_vol : u ^ (3 : ℝ) * v ^ D2 = 1 := by
      rw [← Real.rpow_mul (le_of_lt ht), ← Real.rpow_mul (le_of_lt ht), ← Real.rpow_add ht]
      have : D2 / (3 + D2) * 3 + -3 / (3 + D2) * D2 = 0 := by field_simp; ring
      rw [this, Real.rpow_zero]
    have huv_div : u / v = t := by
      rw [← Real.rpow_sub ht]
      have : D2 / (3 + D2) - -3 / (3 + D2) = 1 := by field_simp; ring
      rw [this, Real.rpow_one]
    have hlp : lagrangePoly 3 D2
        (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
          (2 * (n : ℝ) ^ 2 - (n : ℝ))) (u / v) = 0 := by
      rw [huv_div, hpoly t, hrt, mul_zero]
    have hp4 := (part4 3 D2
      (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
      (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
      (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
        (2 * (n : ℝ) ^ 2 - (n : ℝ))) u v 1 (by norm_num) hD2_pos hu hv huv_vol).1.mpr hlp
    refine ⟨u, v, hu, hv, huv_vol, huv_div, ?_⟩
    simpa [mul_one] using hp4
  obtain ⟨x1, x2, hx1, hx2, hxvol, hxdiv, hxd⟩ := hlift t₁ ht₁ (by linarith)
  obtain ⟨y1, y2, hy1, hy2, hyvol, hydiv, hyd⟩ := hlift t₂ (lt_trans ht₁ hlt) (by linarith)
  exact ⟨x1, x2, y1, y2, hx1, hx2, hy1, hy2, hxvol, hyvol, by rw [hxdiv, hydiv]; exact hlt, hxd, hyd⟩

private lemma part5_k_data (n : ℕ) (hn : 2 ≤ n) :
    ∃ (d0 : ℕ) (bk : Module.Basis (Fin (d0 + 3)) ℝ (kSubalg n)) (cs : ℝ),
      cs * cs = 1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2)) ∧
      (∀ u : Fin d0, (bk (finSumFinEquiv (Sum.inl u))).1 ∈ spnSubalg n) ∧
      (∀ v : Fin 3, (bk (finSumFinEquiv (Sum.inr v))).1 = cs • sp1Vec n v) ∧
      (∀ i j : Fin 3, Bso n (cs • sp1Vec n i) (cs • sp1Vec n j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin (d0 + 3), Bso n (bk i).1 (bk j).1 = if i = j then 1 else 0) ∧
      (∀ Z : soSubalg n, Z ∈ m2Submodule n →
        -∑ u : Fin (d0 + 3), ⁅(bk u).1, ⁅(bk u).1, Z⁆⁆ =
          (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) • Z) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcomm := spn_sp1_comm_orth n
  obtain ⟨b0, hb0⟩ := exists_bso_onb n hn (spnSubalg n).toSubmodule
  obtain ⟨b1_raw, hb1_raw⟩ := sp1_basis_exists n hn
  set d0 := Module.finrank ℝ (spnSubalg n)
  set cs := 1 / Real.sqrt (4 * (n : ℝ) * (4 * (n : ℝ) - 2))
  have hden_pos : 0 < 4 * (n : ℝ) * (4 * (n : ℝ) - 2) := by nlinarith
  have hcs_ne : cs ≠ 0 := ne_of_gt (div_pos one_pos (Real.sqrt_pos.mpr hden_pos))
  have hcs2 : cs * cs = 1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2)) := by
    simp only [cs, one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt hden_pos)]
  let e1 : Fin 3 → soSubalg n := fun j => cs • sp1Vec n j
  have he1_mem : ∀ j, e1 j ∈ sp1Subalg n := fun j => (sp1Subalg n).smul_mem cs (sp1Vec_mem n j)
  have he1_orth : ∀ i j, Bso n (e1 i) (e1 j) = if i = j then 1 else 0 := fun i j => by
    simp only [e1, Bso_smul_left, Bso_smul_right, Bso_sp1Vec]
    split_ifs with h
    · subst h; rw [← mul_assoc, hcs2]
      have hd : 4 * (n : ℝ) * (4 * (n : ℝ) - 2) ≠ 0 := ne_of_gt hden_pos
      field_simp [hd]; exact div_self (by linarith)
    · ring
  let b1 : Module.Basis (Fin 3) ℝ (sp1Subalg n) :=
    b1_raw.unitsSMul fun _ => Units.mk0 cs hcs_ne
  have hb1_val : ∀ j : Fin 3, (b1 j).1 = e1 j := fun j => by
    rw [Module.Basis.unitsSMul_apply]
    simp only [Units.smul_def, Units.val_mk0, SetLike.val_smul, hb1_raw, e1]
  let eK_lin : (↥(spnSubalg n) × ↥(sp1Subalg n)) →ₗ[ℝ] ↥(kSubalg n) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem _
        ((le_sup_left : spnSubalg n ≤ kSubalg n) p.1.2)
        ((le_sup_right : sp1Subalg n ≤ kSubalg n) p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1); abel)
      map_smul' := fun r p => Subtype.ext (by
        change (r • p.1).1 + (r • p.2).1 = r • (p.1.1 + p.2.1)
        rw [SetLike.val_smul, SetLike.val_smul, smul_add]) }
  let eK : (↥(spnSubalg n) × ↥(sp1Subalg n)) ≃ₗ[ℝ] ↥(kSubalg n) :=
    LinearEquiv.ofBijective eK_lin
      ⟨fun p q hpq => by
        have hv : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
        have heq : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
          calc p.1.1 - q.1.1 = (p.1.1 + p.2.1) - q.1.1 - p.2.1 := by abel
            _ = (q.1.1 + q.2.1) - q.1.1 - p.2.1 := by rw [hv]
            _ = q.2.1 - p.2.1 := by abel
        have h0 : p.1.1 - q.1.1 ∈ (spnSubalg n).toSubmodule ⊓ (sp1Subalg n).toSubmodule :=
          ⟨(spnSubalg n).sub_mem p.1.2 q.1.2, heq ▸ (sp1Subalg n).sub_mem q.2.2 p.2.2⟩
        rw [(spn_disjoint_sp1 n hn).eq_bot] at h0
        have h1eq : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
        have h2eq : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp (heq.symm.trans h0)).symm
        exact Prod.ext h1eq h2eq,
       fun ⟨x, hx⟩ => by
        have hx' : x ∈ (spnSubalg n).toSubmodule ⊔ (sp1Subalg n).toSubmodule := by
          rw [← kSubalg_toSubmodule n]; exact hx
        obtain ⟨x0, hx0, x1, hx1, rfl⟩ := Submodule.mem_sup.mp hx'
        exact ⟨(⟨x0, hx0⟩, ⟨x1, hx1⟩), rfl⟩⟩
  let eqK : Fin d0 ⊕ Fin 3 ≃ Fin (d0 + 3) := finSumFinEquiv
  let bk : Module.Basis (Fin (d0 + 3)) ℝ (kSubalg n) :=
    ((b0.prod b1).map eK).reindex eqK
  have hbk_inl : ∀ u : Fin d0, (bk (eqK (Sum.inl u))).1 = (b0 u).1 := fun u => by
    simp only [bk, Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_apply_apply,
      Module.Basis.prod_apply]
    change (b0 u).1 + (0 : soSubalg n) = (b0 u).1; exact add_zero _
  have hbk_inr : ∀ v : Fin 3, (bk (eqK (Sum.inr v))).1 = e1 v := fun v => by
    simp only [bk, Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_apply_apply,
      Module.Basis.prod_apply]
    change (0 : soSubalg n) + (b1 v).1 = e1 v; rw [zero_add, hb1_val]
  have hbk_val : ∀ k : Fin (d0 + 3),
      (bk k).1 = match eqK.symm k with | Sum.inl u => (b0 u).1 | Sum.inr v => e1 v := fun k => by
    have hk : k = eqK (eqK.symm k) := (eqK.apply_symm_apply k).symm
    cases h : eqK.symm k with
    | inl u => rw [hk, h]; exact hbk_inl u
    | inr v => rw [hk, h]; exact hbk_inr v
  have hbk_orth : ∀ i j : Fin (d0 + 3), Bso n (bk i).1 (bk j).1 = if i = j then 1 else 0 := by
    intro i j
    rw [hbk_val i, hbk_val j]
    have hij : i = j ↔ eqK.symm i = eqK.symm j := (eqK.symm.injective.eq_iff).symm
    cases hi' : eqK.symm i with
    | inl u1 => cases hj' : eqK.symm j with
      | inl u2 => simpa [hij, hi', hj'] using hb0 u1 u2
      | inr v2 => simp [hij, hi', hj', (hcomm (b0 u1).1 (b0 u1).2 (e1 v2) (he1_mem v2)).2]
    | inr v1 => cases hj' : eqK.symm j with
      | inl u2 =>
        rw [Bso_symm]
        simpa [hij, hi', hj'] using (hcomm (b0 u2).1 (b0 u2).2 (e1 v1) (he1_mem v1)).2
      | inr v2 => simpa [hij, hi', hj'] using he1_orth v1 v2
  have hcas_full : ∀ (Z : soSubalg n), Z ∈ m2Submodule n →
      -∑ u : Fin (d0 + 3), ⁅(bk u).1, ⁅(bk u).1, Z⁆⁆ =
        (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) • Z := by
    intro Z hZ
    have hsplit : ∑ u : Fin (d0 + 3), ⁅(bk u).1, ⁅(bk u).1, Z⁆⁆ =
        (∑ u : Fin d0, ⁅(b0 u).1, ⁅(b0 u).1, Z⁆⁆) +
        (∑ v : Fin 3, ⁅e1 v, ⁅e1 v, Z⁆⁆) := by
      rw [← eqK.sum_comp, Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun u _ => by rw [hbk_inl]
      · exact Finset.sum_congr rfl fun v _ => by rw [hbk_inr]
    rw [hsplit, neg_add, spn_casimir_on_m2 n hn b0 hb0 hZ, sp1_casimir_on_m2 n hn hZ, ← add_smul]
    congr 1; field_simp
  exact ⟨d0, bk, cs, hcs2, fun u => by rw [hbk_inl]; exact (b0 u).2, hbk_inr,
    he1_orth, hbk_orth, hcas_full⟩

private lemma part5_hs111 (n : ℕ) (hn : 2 ≤ n) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (soSubalg n)) (cs : ℝ)
    (hcs2 : cs * cs = 1 / (4 * (n : ℝ) * (4 * (n : ℝ) - 2)))
    (f : Fin 3 → Fin d) (hf_inj : Function.Injective f)
    (hf_val : ∀ v : Fin 3, b (f v) = cs • sp1Vec n v)
    (he1_orth : ∀ i j : Fin 3, Bso n (cs • sp1Vec n i) (cs • sp1Vec n j) = if i = j then 1 else 0) :
    ∑ i ∈ Finset.univ.image f, ∑ j ∈ Finset.univ.image f, ∑ k ∈ Finset.univ.image f,
        (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      3 / ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let e1 : Fin 3 → soSubalg n := fun v => cs • sp1Vec n v
  have hsum_eq :
      ∑ i ∈ Finset.univ.image f, ∑ j ∈ Finset.univ.image f, ∑ k ∈ Finset.univ.image f,
          (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (Bso n ⁅e1 i, e1 j⁆ (e1 k)) ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    exact Finset.sum_congr rfl fun k _ => by rw [hf_val i, hf_val j, hf_val k]
  rw [hsum_eq]
  have hlie01 : ⁅e1 0, e1 1⁆ = (-2 * cs) • e1 2 := by
    simp only [e1, smul_lie, lie_smul, sp1Vec_lie_01, smul_smul]; congr 1; ring
  have hlie12 : ⁅e1 1, e1 2⁆ = (-2 * cs) • e1 0 := by
    simp only [e1, smul_lie, lie_smul, sp1Vec_lie_12, smul_smul]; congr 1; ring
  have hlie20 : ⁅e1 2, e1 0⁆ = (-2 * cs) • e1 1 := by
    simp only [e1, smul_lie, lie_smul, sp1Vec_lie_20, smul_smul]; congr 1; ring
  have hlie10 : ⁅e1 1, e1 0⁆ = (2 * cs) • e1 2 := by rw [← lie_skew, hlie01]; simp
  have hlie21 : ⁅e1 2, e1 1⁆ = (2 * cs) • e1 0 := by rw [← lie_skew, hlie12]; simp
  have hlie02 : ⁅e1 0, e1 2⁆ = (2 * cs) • e1 1 := by rw [← lie_skew, hlie20]; simp
  have hB0 : ∀ x : soSubalg n, Bso n 0 x = 0 := fun _ => by simp [Bso]
  have he1_orth' : ∀ i j : Fin 3, Bso n (e1 i) (e1 j) = if i = j then 1 else 0 := he1_orth
  simp only [Fin.sum_univ_three, lie_self, hlie01, hlie12, hlie20, hlie10, hlie21, hlie02,
    Bso_smul_left, he1_orth', hB0, Fin.isValue, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  have hden_pos : 0 < (n : ℝ) * (2 * (n : ℝ) - 1) := by nlinarith
  have hden : (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := ne_of_gt hden_pos
  have h8 : 8 * ((n : ℝ) * (2 * (n : ℝ) - 1)) ≠ 0 := by positivity
  have hcs_sq : cs ^ 2 = 1 / (8 * ((n : ℝ) * (2 * (n : ℝ) - 1))) := by
    rw [pow_two, hcs2]; congr 1; ring
  have hlhs : 24 * cs ^ 2 = 3 / ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
    rw [hcs_sq, eq_div_iff hden]
    calc 24 * (1 / (8 * ((n : ℝ) * (2 * (n : ℝ) - 1)))) * ((n : ℝ) * (2 * (n : ℝ) - 1))
        = 3 * ((8 * ((n : ℝ) * (2 * (n : ℝ) - 1))) / (8 * ((n : ℝ) * (2 * (n : ℝ) - 1)))) := by ring
      _ = 3 := by rw [div_self h8, mul_one]
  rw [← hlhs]; ring

private lemma part5_hs122 (n : ℕ) (hn : 2 ≤ n) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (soSubalg n))
    (I0 I1 I2 : Finset (Fin d))
    (hBso_eq : ∀ X Y : soSubalg n, Bso n X Y = -(killingForm ℝ (soSubalg n) X Y))
    (hb_kill_orth : ∀ i j, -(killingForm ℝ (soSubalg n) (b i) (b j)) = if i = j then 1 else 0)
    (hI1_card : I1.card = 3) (hdisj12 : Disjoint I1 I2)
    (hI0_mem : ∀ i ∈ I0, b i ∈ spnSubalg n)
    (hI1_mem : ∀ i ∈ I1, b i ∈ sp1Subalg n)
    (hI2_mem : ∀ i ∈ I2, b i ∈ m2Submodule n)
    (hcover : ∀ j : Fin d, j ∈ I0 ∨ j ∈ I1 ∨ j ∈ I2)
    (hs111 : ∑ i ∈ I1, ∑ j ∈ I1, ∑ k ∈ I1, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      3 / ((n : ℝ) * (2 * (n : ℝ) - 1))) :
    ∑ i ∈ I1, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcomm := spn_sp1_comm_orth n
  have htot : ∑ i ∈ I1, ∑ j : Fin d, ∑ k : Fin d, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 = 3 := by
    have hterm : ∀ i ∈ I1, ∑ j, ∑ k, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 = 1 := fun i _ => by
      have hp := (part2 (soSubalg n) d b hb_kill_orth).2 i
      simp_rw [hBso_eq]; rw [hp.1, hp.2]
    calc ∑ i ∈ I1, ∑ j, ∑ k, (Bso n ⁅b i, b j⁆ (b k)) ^ 2
        = ∑ _i ∈ I1, (1 : ℝ) := Finset.sum_congr rfl hterm
      _ = (I1.card : ℝ) := by simp
      _ = 3 := by rw [hI1_card]; norm_num
  have hpart : ∀ i ∈ I1,
      ∑ j : Fin d, ∑ k : Fin d, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      (∑ j ∈ I1, ∑ k ∈ I1, (Bso n ⁅b i, b j⁆ (b k)) ^ 2) +
      (∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2) := by
    intro i hi
    have hdisj_all : ∀ j, j ∉ I1 → j ∉ I2 → j ∈ I0 := fun j hj1 hj2 => by
      rcases hcover j with h0 | h1 | h2
      · exact h0
      · exact (hj1 h1).elim
      · exact (hj2 h2).elim
    have h1 : ∀ j, j ∉ I1 → j ∉ I2 → ⁅b i, b j⁆ = 0 := fun j hj1 hj2 => by
      rw [← lie_skew, (hcomm (b j) (hI0_mem j (hdisj_all j hj1 hj2)) (b i) (hI1_mem i hi)).1, neg_zero]
    have h2 : ∀ j ∈ I1, ∀ k, k ∉ I1 → Bso n ⁅b i, b j⁆ (b k) = 0 := fun j hj k hk => by
      have hlie : ⁅b i, b j⁆ ∈ sp1Subalg n := (sp1Subalg n).lie_mem (hI1_mem i hi) (hI1_mem j hj)
      rcases hcover k with hk0 | hk1 | hk2
      · rw [Bso_symm]; exact (hcomm (b k) (hI0_mem k hk0) ⁅b i, b j⁆ hlie).2
      · exact (hk hk1).elim
      · rw [Bso_symm]; exact hI2_mem k hk2 ⁅b i, b j⁆ ((le_sup_right : sp1Subalg n ≤ kSubalg n) hlie)
    have h3 : ∀ j ∈ I2, ∀ k ∈ I1, Bso n ⁅b i, b j⁆ (b k) = 0 := fun j hj k hk => by
      rw [hBso_eq, killing_lie_apply, ← lie_skew (b j) (b k), map_neg, neg_neg,
        ← killing_lie_apply]
      have hlie : ⁅b i, b k⁆ ∈ sp1Subalg n := (sp1Subalg n).lie_mem (hI1_mem i hi) (hI1_mem k hk)
      have h0 := hI2_mem j hj ⁅b i, b k⁆ ((le_sup_right : sp1Subalg n ≤ kSubalg n) hlie)
      rw [Bso_symm, hBso_eq] at h0
      linarith
    have h4 : ∀ j ∈ I2, ∀ k ∈ I0, Bso n ⁅b i, b j⁆ (b k) = 0 := fun j hj k hk => by
      rw [hBso_eq, killing_lie_apply, ← lie_skew (b j) (b k), map_neg, neg_neg,
        ← killing_lie_apply]
      rw [← lie_skew, (hcomm (b k) (hI0_mem k hk) (b i) (hI1_mem i hi)).1, neg_zero]
      simp
    have hsub12 : ∑ j, ∑ k, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        ∑ j ∈ I1 ∪ I2, ∑ k, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      rw [Finset.mem_union, not_or] at hj
      simp [h1 j hj.1 hj.2, Bso]
    rw [hsub12, Finset.sum_union hdisj12]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by simp [h2 j hj k hk]
    · refine Finset.sum_congr rfl fun j hj => ?_
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      by_cases hk1 : k ∈ I1
      · simp [h3 j hj k hk1]
      · simp [h4 j hj k (hdisj_all k hk1 hk)]
  have hsplit : ∑ i ∈ I1, ∑ j, ∑ k, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      (∑ i ∈ I1, ∑ j ∈ I1, ∑ k ∈ I1, (Bso n ⁅b i, b j⁆ (b k)) ^ 2) +
      (∑ i ∈ I1, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpart
  rw [hsplit, hs111] at htot
  have hden : (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by nlinarith
  have hsub : ∑ i ∈ I1, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      3 - 3 / ((n : ℝ) * (2 * (n : ℝ) - 1)) := by linarith
  rw [hsub, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]; ring

private lemma part5_hs222 (n : ℕ) (hn : 2 ≤ n) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (soSubalg n))
    (inK I2 : Finset (Fin d))
    (hBso_eq : ∀ X Y : soSubalg n, Bso n X Y = -(killingForm ℝ (soSubalg n) X Y))
    (hb_kill_orth : ∀ i j, -(killingForm ℝ (soSubalg n) (b i) (b j)) = if i = j then 1 else 0)
    (hI2_card : I2.card = 6 * n ^ 2 - 3 * n - 3)
    (hdisj2K : Disjoint I2 inK) (hinKc : inKᶜ = I2)
    (hinK_mem : ∀ u ∈ inK, b u ∈ kSubalg n)
    (hI2_mem : ∀ i ∈ I2, b i ∈ m2Submodule n)
    (hcas_K : ∀ a ∈ I2, -∑ u ∈ inK, ⁅b u, ⁅b u, b a⁆⁆ =
      (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) • b a) :
    ∑ i ∈ I2, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
      3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
        (2 * (n : ℝ) ^ 2 - (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hKsub : ∀ u ∈ inK, ∀ v ∈ inK, ∀ a ∈ I2,
      -(killingForm ℝ (soSubalg n) ⁅b u, b v⁆ (b a)) = 0 := by
    intro u hu v hv a ha
    rw [← hBso_eq, Bso_symm]
    exact hI2_mem a ha _ ((kSubalg n).lie_mem (hinK_mem u hu) (hinK_mem v hv))
  have hp3 := part3 (soSubalg n) d b inK I2
    (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) hb_kill_orth hdisj2K hKsub hcas_K
  rw [hinKc, hI2_card] at hp3
  simp_rw [hBso_eq]
  rw [hp3]
  have hcast : ((6 * n ^ 2 - 3 * n - 3 : ℕ) : ℝ) = 6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3 := by
    have hge1 : 3 * n ≤ 6 * n ^ 2 := by nlinarith
    have hge2 : 3 ≤ 6 * n ^ 2 - 3 * n := by
      have : 3 * n + 3 ≤ 6 * n ^ 2 := by nlinarith
      omega
    rw [Nat.cast_sub hge2, Nat.cast_sub hge1]; push_cast; ring
  rw [hcast]
  have hden_pos : 0 < 2 * (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
  have hden : 2 * (n : ℝ) ^ 2 - (n : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hden2 : 2 * (2 * (n : ℝ) ^ 2 - (n : ℝ)) ≠ 0 := by positivity
  rw [show 4 * (n : ℝ) ^ 2 - 2 * (n : ℝ) = 2 * (2 * (n : ℝ) ^ 2 - (n : ℝ)) by ring, eq_div_iff hden]
  have hinner : (1 - 2 * (((n : ℝ) ^ 2 + 2) / (2 * (2 * (n : ℝ) ^ 2 - (n : ℝ))))) *
      (2 * (n : ℝ) ^ 2 - (n : ℝ)) = (2 * (n : ℝ) ^ 2 - (n : ℝ)) - ((n : ℝ) ^ 2 + 2) := by
    rw [sub_mul, one_mul]
    congr 1
    calc 2 * (((n : ℝ) ^ 2 + 2) / (2 * (2 * (n : ℝ) ^ 2 - (n : ℝ)))) * (2 * (n : ℝ) ^ 2 - (n : ℝ))
        = ((n : ℝ) ^ 2 + 2) * ((2 * (2 * (n : ℝ) ^ 2 - (n : ℝ))) / (2 * (2 * (n : ℝ) ^ 2 - (n : ℝ)))) := by ring
      _ = (n : ℝ) ^ 2 + 2 := by rw [div_self hden2, mul_one]
  calc (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) *
        (1 - 2 * (((n : ℝ) ^ 2 + 2) / (2 * (2 * (n : ℝ) ^ 2 - (n : ℝ))))) *
        (2 * (n : ℝ) ^ 2 - (n : ℝ))
      = (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) *
          ((1 - 2 * (((n : ℝ) ^ 2 + 2) / (2 * (2 * (n : ℝ) ^ 2 - (n : ℝ))))) *
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) := by ring
    _ = (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) *
          ((2 * (n : ℝ) ^ 2 - (n : ℝ)) - ((n : ℝ) ^ 2 + 2)) := by rw [hinner]
    _ = 3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) := by ring

private lemma part5_full_basis (n : ℕ) (hn : 2 ≤ n) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (soSubalg n))
        (I1 I2 : Finset (Fin d)),
      I1.card = 3 ∧ I2.card = 6 * n ^ 2 - 3 * n - 3 ∧ Disjoint I1 I2 ∧
      (∀ i ∈ I1, b i ∈ sp1Subalg n) ∧
      (∀ i ∈ I2, b i ∈ m2Submodule n) ∧
      (∀ i j : Fin d, Bso n (b i) (b j) = if i = j then 1 else 0) ∧
      (∑ i ∈ I1, ∑ j ∈ I1, ∑ k ∈ I1, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        3 / ((n : ℝ) * (2 * (n : ℝ) - 1))) ∧
      (∑ i ∈ I1, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1))) ∧
      (∑ i ∈ I2, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
          (2 * (n : ℝ) ^ 2 - (n : ℝ))) := by
  have hBso_eq : ∀ X Y : soSubalg n, Bso n X Y = -(killingForm ℝ (soSubalg n) X Y) := fun X Y => by
    rw [so_ad_comp_trace n X Y, Bso]
  have hdim_m2 := finrank_m2 n hn
  obtain ⟨d0, bk, cs, hcs2, hbk_inl_mem, hbk_inr_val, he1_orth, hbk_orth, hcas_full⟩ :=
    part5_k_data n hn
  obtain ⟨b2, hb2⟩ := exists_bso_onb n hn (m2Submodule n)
  let d2 := Module.finrank ℝ (m2Submodule n)
  let eqK : Fin d0 ⊕ Fin 3 ≃ Fin (d0 + 3) := finSumFinEquiv
  let eqG : Fin (d0 + 3) ⊕ Fin d2 ≃ Fin ((d0 + 3) + d2) := finSumFinEquiv
  let eG : (↥(kSubalg n) × ↥(m2Submodule n)) ≃ₗ[ℝ] soSubalg n :=
    Submodule.prodEquivOfIsCompl (kSubalg n).toSubmodule (m2Submodule n) (isCompl_k_m2 n hn)
  let b : Module.Basis (Fin ((d0 + 3) + d2)) ℝ (soSubalg n) :=
    ((bk.prod b2).map eG).reindex eqG
  have hb_inl : ∀ u : Fin (d0 + 3), b (eqG (Sum.inl u)) = (bk u).1 := fun u => by
    simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_apply_apply,
      Module.Basis.prod_apply]
    change (bk u).1 + (0 : soSubalg n) = (bk u).1; exact add_zero _
  have hb_inr : ∀ w : Fin d2, b (eqG (Sum.inr w)) = (b2 w).1 := fun w => by
    simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_apply_apply,
      Module.Basis.prod_apply]
    change (0 : soSubalg n) + (b2 w).1 = (b2 w).1; exact zero_add _
  let f0 : Fin d0 → Fin ((d0 + 3) + d2) := fun u => eqG (Sum.inl (eqK (Sum.inl u)))
  let f1 : Fin 3 → Fin ((d0 + 3) + d2) := fun v => eqG (Sum.inl (eqK (Sum.inr v)))
  let f2 : Fin d2 → Fin ((d0 + 3) + d2) := fun w => eqG (Sum.inr w)
  let fK : Fin (d0 + 3) → Fin ((d0 + 3) + d2) := fun u => eqG (Sum.inl u)
  let I0 := Finset.univ.image f0
  let I1 := Finset.univ.image f1
  let I2 := Finset.univ.image f2
  let inK := Finset.univ.image fK
  have hf1_inj : Function.Injective f1 := fun x y h => by
    have := eqK.injective (Sum.inl.inj (eqG.injective h)); exact Sum.inr.inj this
  have hf2_inj : Function.Injective f2 := fun x y h => Sum.inr.inj (eqG.injective h)
  have hfK_inj : Function.Injective fK := fun x y h => Sum.inl.inj (eqG.injective h)
  have hI1_card : I1.card = 3 := by rw [Finset.card_image_of_injective _ hf1_inj]; simp
  have hI2_card : I2.card = 6 * n ^ 2 - 3 * n - 3 := by
    rw [Finset.card_image_of_injective _ hf2_inj]; simp [d2, hdim_m2]
  have hdisj12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun _ hx1 hx2 => by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx2
    cases eqG.injective hw
  have hdisj2K : Disjoint I2 inK := Finset.disjoint_left.mpr fun _ hx2 hxK => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx2
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hxK
    cases eqG.injective hu
  have hinKc : inKᶜ = I2 := by
    ext x; simp only [Finset.mem_compl, inK, I2, Finset.mem_image, Finset.mem_univ, true_and]
    cases hx : eqG.symm x with
    | inl u =>
      exact ⟨fun h => (h ⟨u, by simp [fK, ← hx]⟩).elim,
        fun ⟨w, hw⟩ => by have := congrArg eqG.symm hw; rw [hx, Equiv.symm_apply_apply] at this; cases this⟩
    | inr w =>
      exact ⟨fun _ => ⟨w, by simp [f2, ← hx]⟩,
        fun _ ⟨u, hu⟩ => by have := congrArg eqG.symm hu; rw [hx, Equiv.symm_apply_apply] at this; cases this⟩
  have hI0_mem : ∀ i ∈ I0, b i ∈ spnSubalg n := fun i hi => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    rw [show f0 u = eqG (Sum.inl (eqK (Sum.inl u))) from rfl, hb_inl]
    exact hbk_inl_mem u
  have hf1_val : ∀ v : Fin 3, b (f1 v) = cs • sp1Vec n v := fun v => by
    rw [show f1 v = eqG (Sum.inl (eqK (Sum.inr v))) from rfl, hb_inl]
    exact hbk_inr_val v
  have hI1_mem : ∀ i ∈ I1, b i ∈ sp1Subalg n := fun i hi => by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    rw [hf1_val v]; exact (sp1Subalg n).smul_mem cs (sp1Vec_mem n v)
  have hI2_mem : ∀ i ∈ I2, b i ∈ m2Submodule n := fun i hi => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hi
    rw [show f2 w = eqG (Sum.inr w) from rfl, hb_inr]
    exact (b2 w).2
  have hinK_mem : ∀ u ∈ inK, b u ∈ kSubalg n := fun u hu => by
    obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hu
    rw [show fK u' = eqG (Sum.inl u') from rfl, hb_inl]
    exact (bk u').2
  have hcover : ∀ j : Fin ((d0 + 3) + d2), j ∈ I0 ∨ j ∈ I1 ∨ j ∈ I2 := fun j => by
    cases h : eqG.symm j with
    | inr w => exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, by simp [f2, ← h]⟩))
    | inl u => cases h2 : eqK.symm u with
      | inl u0 => exact Or.inl (Finset.mem_image.mpr ⟨u0, Finset.mem_univ _, by simp [f0, ← h2, ← h]⟩)
      | inr v => exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [f1, ← h2, ← h]⟩))
  have hb_val : ∀ k : Fin ((d0 + 3) + d2),
      b k = match eqG.symm k with | Sum.inl u => (bk u).1 | Sum.inr w => (b2 w).1 := fun k => by
    have hk : k = eqG (eqG.symm k) := (eqG.apply_symm_apply k).symm
    cases h : eqG.symm k with
    | inl u => rw [hk, h]; exact hb_inl u
    | inr w => rw [hk, h]; exact hb_inr w
  have hb_orth : ∀ i j : Fin ((d0 + 3) + d2), Bso n (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    rw [hb_val i, hb_val j]
    have hij : i = j ↔ eqG.symm i = eqG.symm j := (eqG.symm.injective.eq_iff).symm
    cases hi' : eqG.symm i with
    | inl u1 => cases hj' : eqG.symm j with
      | inl u2 => simpa [hij, hi', hj'] using hbk_orth u1 u2
      | inr w2 =>
        rw [Bso_symm]
        simpa [hij, hi', hj'] using (b2 w2).2 (bk u1).1 (bk u1).2
    | inr w1 => cases hj' : eqG.symm j with
      | inl u2 => simp [hij, hi', hj', (b2 w1).2 (bk u2).1 (bk u2).2]
      | inr w2 => simpa [hij, hi', hj'] using hb2 w1 w2
  have hb_kill_orth : ∀ i j, -(killingForm ℝ (soSubalg n) (b i) (b j)) = if i = j then 1 else 0 :=
    fun i j => by rw [← hBso_eq]; exact hb_orth i j
  have hs111 := part5_hs111 n hn b cs hcs2 f1 hf1_inj hf1_val he1_orth
  have hs122 := part5_hs122 n hn b I0 I1 I2 hBso_eq hb_kill_orth hI1_card hdisj12
    hI0_mem hI1_mem hI2_mem hcover hs111
  have hcas_K : ∀ a ∈ I2, -∑ u ∈ inK, ⁅b u, ⁅b u, b a⁆⁆ =
      (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) • b a := fun a ha => by
    have hsum : ∑ u ∈ inK, ⁅b u, ⁅b u, b a⁆⁆ =
        ∑ u : Fin (d0 + 3), ⁅(bk u).1, ⁅(bk u).1, b a⁆⁆ := by
      rw [Finset.sum_image (fun x _ y _ h => hfK_inj h)]
      exact Finset.sum_congr rfl fun u _ => by rw [show fK u = eqG (Sum.inl u) from rfl, hb_inl]
    rw [hsum]; exact hcas_full (b a) (hI2_mem a ha)
  have hs222 := part5_hs222 n hn b inK I2 hBso_eq hb_kill_orth hI2_card hdisj2K hinKc
    hinK_mem hI2_mem hcas_K
  exact ⟨(d0 + 3) + d2, b, I1, I2, hI1_card, hI2_card, hdisj12, hI1_mem, hI2_mem, hb_orth,
    hs111, hs122, hs222⟩

private lemma part5 (n : ℕ) (hn : 2 ≤ n) :
    (∀ X Y : soSubalg n, Bso n X Y = -(killingForm ℝ (soSubalg n) X Y)) ∧
    (∀ X ∈ spnSubalg n, ∀ Y ∈ sp1Subalg n, ⁅X, Y⁆ = 0 ∧ Bso n X Y = 0) ∧
    Module.finrank ℝ (soSubalg n) = 2 * n * (4 * n - 1) ∧
    Module.finrank ℝ (spnSubalg n) = n * (2 * n + 1) ∧
    Module.finrank ℝ (sp1Subalg n) = 3 ∧
    Module.finrank ℝ (m2Submodule n) = 6 * n ^ 2 - 3 * n - 3 ∧
    (∀ X : spnSubalg n,
      -(killingForm ℝ (spnSubalg n) X X) =
        (((n : ℝ) + 1) / (4 * (n : ℝ) - 2)) * Bso n X.1 X.1) ∧
    (∀ X : sp1Subalg n,
      -(killingForm ℝ (sp1Subalg n) X X) =
        (1 / ((n : ℝ) * (2 * (n : ℝ) - 1))) * Bso n X.1 X.1) ∧
    (1 / ((n : ℝ) * (2 * (n : ℝ) - 1)) ≠ ((n : ℝ) + 1) / (4 * (n : ℝ) - 2)) ∧
    (∃ (dk : ℕ) (bk : Module.Basis (Fin dk) ℝ (kSubalg n)),
      (∀ i j : Fin dk, Bso n (bk i).1 (bk j).1 = if i = j then 1 else 0) ∧
      ∀ (Z : soSubalg n), Z ∈ m2Submodule n →
        -∑ u : Fin dk, ⁅(bk u).1, ⁅(bk u).1, Z⁆⁆ =
          (((n : ℝ) ^ 2 + 2) / (4 * (n : ℝ) ^ 2 - 2 * (n : ℝ))) • (Z : soSubalg n)) ∧
    (∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (soSubalg n))
        (I1 I2 : Finset (Fin d)),
      I1.card = 3 ∧ I2.card = 6 * n ^ 2 - 3 * n - 3 ∧ Disjoint I1 I2 ∧
      (∀ i ∈ I1, b i ∈ sp1Subalg n) ∧
      (∀ i ∈ I2, b i ∈ m2Submodule n) ∧
      (∀ i j : Fin d, Bso n (b i) (b j) = if i = j then 1 else 0) ∧
      (∑ i ∈ I1, ∑ j ∈ I1, ∑ k ∈ I1, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        3 / ((n : ℝ) * (2 * (n : ℝ) - 1))) ∧
      (∑ i ∈ I1, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1))) ∧
      (∑ i ∈ I2, ∑ j ∈ I2, ∑ k ∈ I2, (Bso n ⁅b i, b j⁆ (b k)) ^ 2 =
        3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
          (2 * (n : ℝ) ^ 2 - (n : ℝ)))) ∧
    (∀ t : ℝ,
      lagrangePoly 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
        (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
        (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
          (2 * (n : ℝ) ^ 2 - (n : ℝ))) t =
        (9 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1))) *
          ((2 * (n : ℝ) ^ 2 - (n : ℝ) + 1) * t ^ 2 -
            (3 * (n : ℝ) ^ 2 - (n : ℝ) + 2) * t + 1)) ∧
    (∃ x1 x2 y1 y2 : ℝ,
      0 < x1 ∧ 0 < x2 ∧ 0 < y1 ∧ 0 < y2 ∧
      x1 ^ (3 : ℝ) * x2 ^ (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) = 1 ∧
      y1 ^ (3 : ℝ) * y2 ^ (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) = 1 ∧
      x1 / x2 < y1 / y2 ∧
      (∃ l : ℝ,
        HasDerivAt (fun u => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) u x2) (l * (3 / x1)) x1 ∧
        HasDerivAt (fun v => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) x1 v)
          (l * ((6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) / x2)) x2) ∧
      (∃ l : ℝ,
        HasDerivAt (fun u => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) u y2) (l * (3 / y1)) y1 ∧
        HasDerivAt (fun v => scalarCurv 3 (6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3)
          (3 / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) * (2 * (n : ℝ) - 1)))
          (3 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) - 2) /
            (2 * (n : ℝ) ^ 2 - (n : ℝ))) y1 v)
          (l * ((6 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 3) / y2)) y2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha_ne : 1 / ((n : ℝ) * (2 * (n : ℝ) - 1)) ≠ ((n : ℝ) + 1) / (4 * (n : ℝ) - 2) := by
    intro h
    have d1 : (n : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by nlinarith
    have d2 : 4 * (n : ℝ) - 2 ≠ 0 := by linarith
    have hm : 4 * (n : ℝ) - 2 = ((n : ℝ) + 1) * ((n : ℝ) * (2 * (n : ℝ) - 1)) := by
      rw [div_eq_div_iff d1 d2] at h; linarith
    nlinarith [sq_nonneg (n : ℝ)]
  obtain ⟨d0, bk, _, _, _, _, _, hbk_orth, hcas_full⟩ := part5_k_data n hn
  exact ⟨fun X Y => by rw [so_ad_comp_trace n X Y, Bso],
    spn_sp1_comm_orth n,
    finrank_so n,
    finrank_spn n,
    finrank_sp1 n hn,
    finrank_m2 n hn,
    spn_killing_diag n hn,
    sp1_killing_diag n hn,
    ha_ne,
    ⟨d0 + 3, bk, hbk_orth, hcas_full⟩,
    part5_full_basis n hn,
    part5_poly n hn,
    part5_crit n hn⟩

end OMA.P_arxiv_2006_04195_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04195_c2.main :=
  ⟨OMA.P_arxiv_2006_04195_c2.part1,
   OMA.P_arxiv_2006_04195_c2.part2,
   OMA.P_arxiv_2006_04195_c2.part3,
   OMA.P_arxiv_2006_04195_c2.part4,
   OMA.P_arxiv_2006_04195_c2.part5⟩
