import OMAStatements.S_mo_273389
import Mathlib

/-! New: only bilinearity, the cyclic trace form, the norm and left alternativity of the octonions are checked on coordinates. The adjoint identity
`(A#)# = det A • A` then needs one fact, `(x y) (z x) = 2 ⟨x, conj (y z)⟩ x - N x conj (y z)`, which is the middle Moufang identity `V`, proved for any
biadditive alternative product. `det A# = (det A)²` and the vanishing of the quartic and of its gradient on the cone follow from `tr (A# A) = 3 det A`
and its polarization `J8`. -/

open OMA.S_mo_273389
open OMA.S_mo_273389 renaming octCMul → μ, octCStar → κ, octCDot → β, octCNormSq → ν, jTraceMul → τ, jSharp → σ, jDet → δ, jCross → χ, e6Chart → ε, fQuartic → φ, freudCone → ψ, fSymp → ω, fDQ → η

variable (x y z : OctC) (A B C : J3OC) (t : ℂ)

theorem N1 : ν (μ x y) = ν x * ν y := by
  simp [ν, μ, qNormSq, qMul, qConj]
  ring

theorem A1 : μ (μ x x) y = μ x (μ x y) := by
  ext <;> simp [μ, qMul, qConj] <;> ring

theorem S1 : κ (μ x y) = μ (κ y) (κ x) := by
  ext <;> simp [μ, qMul, qConj, κ] <;> ring

theorem D1 : μ x (y + z) = μ x y + μ x z ∧ μ (y + z) x = μ y x + μ z x := by
  constructor <;> ext <;> simp [μ, qMul, qConj] <;> ring

theorem T1 : μ (t • x) y = t • μ x y ∧ μ x (t • y) = t • μ x y := by
  constructor <;> ext <;> simp [μ, qMul, qConj] <;> ring

theorem C1 : β x (μ (κ y) (κ z)) = β z (μ (κ x) (κ y)) := by
  simp [β, qDot, κ, μ, qMul, qConj]
  ring

theorem E : β (x + y) z = β x z + β y z ∧ β z (x + y) = β z x + β z y ∧ β (x - y) z = β x z - β y z ∧ β z (x - y) = β z x - β z y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [β, qDot] <;> ring

theorem E2 : β (t • x) y = t * β x y ∧ β x (t • y) = t * β x y := by
  constructor <;> simp [β, qDot] <;> ring

theorem E3 : β x y = β y x := by
  simp [β, qDot, mul_comm]

theorem E4 : ν x = β x x := by
  simp [β, qDot, ν, qNormSq, sq]

theorem S2 : κ (x + y) = κ x + κ y ∧ κ (x - y) = κ x - κ y := by
  constructor <;> ext <;> simp [κ, qConj] <;> ring

theorem S3 : κ (t • x) = t • κ x := by
  simp [κ, qConj]

theorem S4 : κ (κ x) = x := by
  simp [κ, qConj]

theorem T3 : τ (σ A) A = 3 * δ A := by
  obtain ⟨⟨r, s, t⟩, x, y, z⟩ := A
  simp only [τ, σ, δ, E, E2, E4, E3 (μ _ _), C1 z, C1 y]
  ring

theorem J1 : τ (A + B) C = τ A C + τ B C ∧ τ C (A + B) = τ C A + τ C B := by
  constructor <;> simp [τ, E] <;> ring

theorem J4 : τ (t • A) B = t * τ A B ∧ τ A (t • B) = t * τ A B := by
  constructor <;> simp [τ, E2] <;> ring

theorem J5 : τ A B = τ B A := by
  simp [τ, β, qDot, mul_comm]

theorem J2 : δ (A + t • B) = δ A + t * τ (σ A) B + t ^ 2 * τ (σ B) A + t ^ 3 * δ B := by
  obtain ⟨⟨r, s, u⟩, x, y, z⟩ := A
  obtain ⟨⟨r', s', u'⟩, x', y', z'⟩ := B
  simp [τ, σ, δ, E, E2, E4, S2, S3, D1, T1, E3 (μ _ _), C1 z, C1 y, C1 z', C1 y', E3 x' x, E3 y' y, E3 z' z]
  ring

theorem J3 : σ (A + t • B) = σ A + t • χ A B + t ^ 2 • σ B := by
  obtain ⟨⟨r, s, u⟩, x, y, z⟩ := A
  obtain ⟨⟨r', s', u'⟩, x', y', z'⟩ := B
  simp [χ, σ, E, E2, E4, S2, S3, D1, T1, E3 x' x, E3 y' y, E3 z' z]
  and_intros
  iterate 3 ring
  all_goals module

theorem V {R} [AddCommGroup R] [Mul R] (D : ∀ a b c : R, a * (b + c) = a * b + a * c ∧ (b + c) * a = b * a + c * a) (l : ∀ a b : R, a * a * b = a * (a * b)) (r : ∀ a b : R, a * b * b = a * (b * b)) (x y z : R) : z * x * (y * z) = z * (x * y * z) := by
  have L a b c := l (a + b) c
  have U a b c := r c (a + b)
  simp only [D, l, r] at L U
  have f (a b : R) : a * b * a = a * (b * a) := by grind
  have X a b c := congrArg (z * ·) (L a b c)
  have X' a b c := congrArg (z * ·) (U a b c)
  simp only [D] at X X'
  have t x y : z * (x * (z * y)) = z * x * z * y := by
    have := U x y (z * z)
    have := X' x y z
    have := L (z * x) z y
    have := U x (z * y) z
    grind
  have := X y x z
  have := X' x z y
  have := U x (y * z) z
  grind

theorem R1 : μ (μ x y) y = μ x (μ y y) := by
  simpa [S1, S4] using (congrArg κ (A1 (κ y) (κ x))).symm

theorem M1 : μ (μ x y) (κ y) = β y y • x ∧ μ (κ x) (μ x y) = β x x • y := by
  constructor <;> ext <;> simp [μ, qMul, qConj, κ, β, qDot] <;> ring

theorem M2 : β (μ (κ x) (κ y)) (μ (κ x) (κ y)) = β x x * β y y := by
  simp [μ, qMul, qConj, κ, β, qDot]
  ring

theorem Q1 : μ x (μ y x) = (2 * β x (κ y)) • x - β x x • κ y := by
  ext <;> simp [μ, qMul, qConj, κ, β, qDot] <;> ring

theorem K1 : μ (μ x y) (μ z x) = (2 * β x (μ (κ z) (κ y))) • x - β x x • μ (κ z) (κ y) := by
  rw [← S1, ← Q1]
  exact @V OctC _ ⟨μ⟩ D1 A1 R1 y z x

theorem J6 : σ (σ A) = δ A • A := by
  obtain ⟨⟨r, s, u⟩, x, y, z⟩ := A
  simp [σ, δ, E, E2, E4, S1, S2, S3, S4, D1, T1, M1, M2, K1, sub_eq_add_neg, ← neg_smul, E3 (μ _ _), C1 z, C1 y]
  and_intros
  iterate 3 ring
  all_goals module

theorem Z4 : δ 0 = 0 ∧ σ 0 = 0 := by
  simp [δ, σ, ν, qNormSq, μ, κ, β, qMul, qConj, qDot]

theorem Z3 : τ 0 A = 0 ∧ τ A 0 = 0 ∧ χ 0 A = 0 := by
  simpa [χ, Z4] using J4 A A 0

theorem J7 : δ (t • A) = t ^ 3 * δ A ∧ σ (t • A) = t ^ 2 • σ A := by
  simpa [Z3, Z4] using And.intro (J2 0 A t) (J3 0 A t)

theorem J8 : τ (χ A B) A = 2 * τ (σ A) B := by
  have a := T3 (A + (1 : ℂ) • B)
  have b := T3 (A + (-1 : ℂ) • B)
  simp only [J2, J3, J1, J4] at a b
  have := T3 A
  have := T3 B
  grind [J5]

theorem J9 : χ (t • A) B = t • χ A B := by
  have h A : χ A B = χ B A := by
    simp [χ, add_comm]
    abel
  rw [h, h, χ, J3, (J7 A t).2]
  abel

theorem J0 : δ (σ A) = δ A ^ 2 := by
  have := T3 (σ A)
  rw [J6, (J4 _ _ _).1, J5, T3] at this
  grind

theorem Z1 (h : ∀ y, β x y = 0) : x = 0 := by
  have := h (star x)
  simp [β, qDot, Complex.mul_conj] at this
  norm_cast at this
  simp only [Prod.ext_iff]
  and_intros <;> apply Complex.normSq_eq_zero.1 <;> grind [Complex.normSq_nonneg]

theorem Z2 (h : ∀ B, τ A B = 0) : A = 0 := by
  have a := h ((1, 0, 0), 0)
  have b := h ((0, 1, 0), 0)
  have c := h ((0, 0, 1), 0)
  have d := Z1 _ fun y ↦ by simpa [τ, β, qDot] using h (0, y, 0, 0)
  have e := Z1 _ fun y ↦ by simpa [τ, β, qDot] using h (0, 0, y, 0)
  have f := Z1 _ fun y ↦ by simpa [τ, β, qDot] using h (0, 0, 0, y)
  simp [τ, β, qDot] at a b c
  simp [Prod.ext_iff, *]

theorem OMA.solution : type_of% @OMA.S_mo_273389.main := by
  intro x y A B t u v
  refine ⟨by simp, ⟨N1 x y, A1 x y, R1 y x⟩, ⟨((0, 1, 0, 0), 0), ((0, 0, 1, 0), 0), (0, (1, 0, 0, 0)), ?_⟩, ⟨((1, Complex.I, 0, 0), 0), ?_, ?_⟩, by simp, ⟨?_, ?_⟩, ⟨(J7 A t).1, (J7 A t).2, T3 A, J2 A B t, J6 A, J0 A⟩, fun C h ↦ ?_, fun p h ↦ ?_, fun C h i ↦ ?_, fun p q h ↦ ?_, by have : Module.Finite ℂ J3OC := inferInstance; simp, ⟨?_, fun h ↦ ?_⟩, ?_, ?_, fun p h ↦ ?_, fun p q h ↦ ?_, ?_⟩
  · norm_num [μ, qMul, qConj, Prod.ext_iff]
  · simp [Prod.ext_iff]
  · simp [ν, qNormSq]
  · simp [jMul, E3 A.2.1, E3 A.2.2.1, E3 A.2.2.2, mul_comm, add_comm]
  · simp [jMul, jOne, κ, μ, qMul, qConj, β, qDot]
    ext <;> simp
  · simpa [h, Z3, eq_comm] using T3 C
  · obtain ⟨r, x, y⟩ := p
    simp at h
    simp [ε, σ, E2, E4, S1, S3, S4, T1, M1, M2, smul_smul, h]
    grind
  · obtain ⟨⟨r, s, t⟩, x, y, z⟩ := C
    simp [σ, sub_eq_zero] at h i
    simp [ε, h, smul_smul, i]
    grind
  · simp_all [ε, Prod.ext_iff]
  · simp [ω, J5 v.2.2.1, J5 v.2.2.2]
    ring
  · have a := h (0, 1, 0, 0)
    have b := h (1, 0, 0, 0)
    have c := Z2 _ fun B ↦ by simpa [ω, Z3] using h (0, 0, 0, B)
    have d := Z2 _ fun B ↦ by simpa [ω, Z3, J5 B] using h (0, 0, B, 0)
    simp [ω, Z3] at a b
    simp [Prod.ext_iff, *]
  · simp [φ, J7, J4]
    ring
  · simp [φ, J1, J2, J3, J4]
    refine (by fun_prop : DifferentiableAt ℂ _ _).hasDerivAt.congr_deriv ?_
    simp (disch := fun_prop) [η, deriv_fun_add, deriv_fun_mul, deriv_fun_sub]
    ring
  · obtain ⟨r, A⟩ := p
    have e := (J5 _ _).trans (T3 A)
    have g w : τ (σ A) (χ (σ A) w) = 2 * (δ A * τ A w) := by rw [J5, J8, J6, (J4 _ _ _).1]
    constructor
    · simp [φ, ψ, J4, J7, J6, J0, T3, e]
      field_simp
      ring
    · intro w
      simp [η, ψ, J4, J7, J6, J8, J9, J5 w.2.2.1, J0, e, g]
      field_simp
      ring
  · exact Prod.ext (congrArg (·.1) h) (congrArg (·.2.2.1) h)
  · simp [φ, η, Z3, Z4]
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
