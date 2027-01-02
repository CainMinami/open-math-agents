import OMAStatements.S_yang_maximal_eigenvalue_k_electron_density_matrix

-- Reduction yang-maximal-eigenvalue-k-electron-density-matrix.R2 of How many electron groups can share one state? Yang's bound for K-electron density matrices
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open scoped BigOperators

private lemma orbitalNorm_unit {M p : ℕ} (e : Fin M)
    (x : {s : Finset (Fin M) // s.card = p} → ℂ) (hx : ∑ s, ‖x s‖ ^ 2 = 1) :
    let orbitalNorm (occupied : Bool) :=
      Real.sqrt (∑ s : {s : Finset (Fin M) // s.card = p},
        if decide (e ∈ s.val) = occupied then ‖x s‖ ^ 2 else 0)
    orbitalNorm false ^ 2 + orbitalNorm true ^ 2 = 1 := by
  intro orbitalNorm
  have hn (occupied : Bool) :
      0 ≤ ∑ s : {s : Finset (Fin M) // s.card = p},
        if decide (e ∈ s.val) = occupied then ‖x s‖ ^ 2 else 0 := by
    apply Finset.sum_nonneg
    intro s _
    split <;> positivity
  dsimp only [orbitalNorm]
  rw [Real.sq_sqrt (hn false), Real.sq_sqrt (hn true), ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans hx
  cases h : decide (e ∈ s.val) <;> simp [h]

private lemma pairingSquares (A B C D E F x₀ x₁ y₀ y₁ z₀ z₁ : ℝ)
    (hA : A ^ 2 + D ^ 2 = 1) (hB : B ^ 2 + E ^ 2 = 1) (hC : C ^ 2 + F ^ 2 = 1)
    (hAB : A * B = F + D * E) (hx : x₀ ^ 2 + x₁ ^ 2 = 1)
    (hy : y₀ ^ 2 + y₁ ^ 2 = 1) (hz : z₀ ^ 2 + z₁ ^ 2 = 1) :
    ((A * x₁ * y₀ + B * x₀ * y₁) * z₀ + C * x₀ * y₀ * z₁) ^ 2 ≤ 1 := by
  have hsos : (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) -
      (A * x₁ * y₀ + B * x₀ * y₁) ^ 2 - (C * x₀ * y₀) ^ 2 =
      (x₁ * y₁ - F * x₀ * y₀) ^ 2 + (D * x₁ * y₀ - E * x₀ * y₁) ^ 2 := by
    linear_combination -(x₁ ^ 2 * y₀ ^ 2) * hA - (x₀ ^ 2 * y₁ ^ 2) * hB -
      (x₀ ^ 2 * y₀ ^ 2) * hC - (2 * x₀ * x₁ * y₀ * y₁) * hAB
  rw [hx, hy, one_mul] at hsos
  have hu : (A * x₁ * y₀ + B * x₀ * y₁) ^ 2 + (C * x₀ * y₀) ^ 2 ≤ 1 := by
    linarith only [hsos, sq_nonneg (x₁ * y₁ - F * x₀ * y₀),
      sq_nonneg (D * x₁ * y₀ - E * x₀ * y₁)]
  let U := A * x₁ * y₀ + B * x₀ * y₁
  let V := C * x₀ * y₀
  have hcs : (U * z₀ + V * z₁) ^ 2 + (U * z₁ - V * z₀) ^ 2 =
      (U ^ 2 + V ^ 2) * (z₀ ^ 2 + z₁ ^ 2) := by ring
  rw [hz, mul_one] at hcs
  change U ^ 2 + V ^ 2 ≤ 1 at hu
  change (U * z₀ + V * z₁) ^ 2 ≤ 1
  linarith only [hcs, hu, sq_nonneg (U * z₁ - V * z₀)]

private lemma yang_nonneg (m n k : ℕ) (even : Bool) : 0 ≤ yangBound m n k even := by
  cases even <;> simp [yangBound] <;> positivity

/-- The top-form estimate with two odd degrees and one even degree. The top
coefficient uses the inversion count of a concatenation of ordered subsets. -/
def H1 : Prop := by
  classical
  let BasisIndex (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
  let Form (M p : ℕ) := BasisIndex M p → ℂ
  let UnitForm {M p : ℕ} (x : Form M p) : Prop := ∑ s, ‖x s‖ ^ 2 = 1
  let topOverlap {M p q r : ℕ} (x : Form M p) (y : Form M q) (z : Form M r) : ℂ :=
    let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
    ∑ s : BasisIndex M p, ∑ t : BasisIndex M q, ∑ u : BasisIndex M r,
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0
  exact ∀ a b c : ℕ,
    ∀ (x : Form (2 * (a + b + c + 1)) (2 * a + 1))
      (y : Form (2 * (a + b + c + 1)) (2 * b + 1))
      (z : Form (2 * (a + b + c + 1)) (2 * c)),
      UnitForm x → UnitForm y → UnitForm z →
      ‖topOverlap x y z‖ ^ 2 ≤ yangBound (a + b + c + 1) (a + b + 1) a false

/-- Split each form at one fixed orbital. Exactly one factor occupies it in
each top-degree term. Contract the occupied factor and wedge the same orbital
onto the next factor before applying H1 to each cyclic term. For example,
the squared first weight is the ratio of the odd constant for pair counts
`(a-1,b,c)` to the even constant for `(a,b,c)`. -/
def H2 : Prop := by
  classical
  let BasisIndex (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
  let Form (M p : ℕ) := BasisIndex M p → ℂ
  let UnitForm {M p : ℕ} (x : Form M p) : Prop := ∑ s, ‖x s‖ ^ 2 = 1
  let topOverlap {M p q r : ℕ} (x : Form M p) (y : Form M q) (z : Form M r) : ℂ :=
    let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
    ∑ s : BasisIndex M p, ∑ t : BasisIndex M q, ∑ u : BasisIndex M r,
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0
  let orbitalNorm {M p : ℕ} (e : Fin M) (occupied : Bool) (x : Form M p) : ℝ :=
    Real.sqrt (∑ s : BasisIndex M p, if decide (e ∈ s.val) = occupied then ‖x s‖ ^ 2 else 0)
  let weight (a b c : ℝ) := Real.sqrt (a * (a + b + c) / ((a + b) * (a + c)))
  let remainder (a b c : ℝ) := Real.sqrt (b * c / ((a + b) * (a + c)))
  exact ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ∀ (e : Fin (2 * (a + b + c)))
      (x : Form (2 * (a + b + c)) (2 * a))
      (y : Form (2 * (a + b + c)) (2 * b))
      (z : Form (2 * (a + b + c)) (2 * c)),
      UnitForm x → UnitForm y → UnitForm z →
      let A := weight a b c
      let B := weight b a c
      let C := weight c a b
      let D := remainder a b c
      let E := remainder b a c
      let F := remainder c a b
      A ^ 2 + D ^ 2 = 1 ∧ B ^ 2 + E ^ 2 = 1 ∧ C ^ 2 + F ^ 2 = 1 ∧
      A * B = F + D * E ∧
      ‖topOverlap x y z‖ ^ 2 ≤ yangBound (a + b + c) (a + b) a true *
        ((A * orbitalNorm e true x * orbitalNorm e false y +
          B * orbitalNorm e false x * orbitalNorm e true y) * orbitalNorm e false z +
          C * orbitalNorm e false x * orbitalNorm e false y * orbitalNorm e true z) ^ 2

/-- The comparison of normalized tensor contractions with top-form overlaps,
using the exterior complement of the state and the original binomial factor. -/
def H3 : Prop := by
  classical
  let BasisIndex (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
  let Form (M p : ℕ) := BasisIndex M p → ℂ
  let UnitForm {M p : ℕ} (x : Form M p) : Prop := ∑ s, ‖x s‖ ^ 2 = 1
  let topOverlap {M p q r : ℕ} (x : Form M p) (y : Form M q) (z : Form M r) : ℂ :=
    let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
    ∑ s : BasisIndex M p, ∑ t : BasisIndex M q, ∑ u : BasisIndex M r,
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0
  exact ∀ (m n K R : ℕ), 1 ≤ n → n ≤ m → 3 ≤ K → K + R = 2 * n →
    ∀ Ψ : (Fin (K + R) → Fin (2 * m)) → ℂ,
      Antisymmetric Ψ → (∑ f, ‖Ψ f‖ ^ 2 = 1) →
      (∀ (x : Form (2 * m) K) (y : Form (2 * m) R) (z : Form (2 * m) (2 * (m - n))),
        UnitForm x → UnitForm y → UnitForm z →
        ‖topOverlap x y z‖ ^ 2 ≤ yangBound m n (K / 2) (K % 2 == 0)) →
      ((2 * n).choose K : ℝ) * maxEigenvalue (rdm Ψ) ≤ yangBound m n (K / 2) (K % 2 == 0)

/-- A degree-zero factor leaves the pairing of complementary forms. -/
def H4 : Prop := by
  classical
  let BasisIndex (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
  let Form (M p : ℕ) := BasisIndex M p → ℂ
  let UnitForm {M p : ℕ} (x : Form M p) : Prop := ∑ s, ‖x s‖ ^ 2 = 1
  let topOverlap {M p q r : ℕ} (x : Form M p) (y : Form M q) (z : Form M r) : ℂ :=
    let inv (s t : Finset (Fin M)) := ∑ i ∈ s, (t.filter (fun j => j < i)).card
    ∑ s : BasisIndex M p, ∑ t : BasisIndex M q, ∑ u : BasisIndex M r,
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0
  exact ∀ M p q r : ℕ, p + q + r = M → (p = 0 ∨ q = 0 ∨ r = 0) →
    ∀ (x : Form M p) (y : Form M q) (z : Form M r),
      UnitForm x → UnitForm y → UnitForm z → ‖topOverlap x y z‖ ^ 2 ≤ 1

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix.main := by
  intro h₁ h₂ h₃ h₄ m n K R hn hnm hK hKR Ψ ha hΨ
  apply h₃ m n K R hn hnm hK hKR Ψ ha hΨ
  intro x y z hx hy hz
  let a := K / 2
  let b := R / 2
  let c := m - n
  by_cases he : K % 2 = 0
  · have hK' : K = 2 * a := by dsimp [a]; omega
    have hR' : R = 2 * b := by dsimp [b]; omega
    have hn' : a + b = n := by omega
    have hm' : a + b + c = m := by dsimp [c]; omega
    have hBool : (K % 2 == 0) = true := by simp [he]
    by_cases hdeg : b = 0 ∨ c = 0
    · have htop := h₄ (2 * m) K R (2 * (m - n)) (by omega)
        (by rcases hdeg with hb | hc
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by dsimp [c] at hc; omega))) x y z hx hy hz
      have hY : yangBound m n (K / 2) (K % 2 == 0) = 1 := by
        rw [hBool]
        change yangBound m n a true = 1
        have hmk : (m.choose a : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (show a ≤ m by omega)).ne'
        rcases hdeg with hb | hc
        · have hann : a = n := by omega
          have hmk' : (m.choose n : ℝ) ≠ 0 := by simpa [hann] using hmk
          simp [yangBound, hann, show m - n + n = m by omega, hmk']
        · have hmn : m = n := by dsimp [c] at hc; omega
          have hmk' : (n.choose a : ℝ) ≠ 0 := by
            rw [← hmn]
            exact hmk
          rw [hmn]
          simp [yangBound, hmk']
      exact htop.trans hY.ge
    · have hb : 0 < b := by omega
      have hc : 0 < c := by omega
      have haa : 0 < a := by omega
      let e : Fin (2 * m) := ⟨0, by omega⟩
      have hEven := h₂ a b c haa hb hc
      rw [hm', ← hK', ← hR', hn'] at hEven
      obtain ⟨hA, hB, hC, hAB, htop⟩ := hEven e x y z hx hy hz
      have hscalar := pairingSquares _ _ _ _ _ _ _ _ _ _ _ _ hA hB hC hAB
        (orbitalNorm_unit e x hx) (orbitalNorm_unit e y hy) (orbitalNorm_unit e z hz)
      rw [hBool]
      exact htop.trans ((mul_le_mul_of_nonneg_left hscalar (yang_nonneg m n a true)).trans_eq
        (mul_one _))
  · have hK' : K = 2 * a + 1 := by dsimp [a]; omega
    have hR' : R = 2 * b + 1 := by dsimp [b]; omega
    have hn' : a + b + 1 = n := by omega
    have hm' : a + b + c + 1 = m := by dsimp [c]; omega
    have hBool : (K % 2 == 0) = false := by simp [he]
    have hOdd := h₁ a b c
    rw [hm', ← hK', ← hR', hn'] at hOdd
    rw [hBool]
    exact hOdd x y z hx hy hz

end OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2
