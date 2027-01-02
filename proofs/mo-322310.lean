import OMAStatements.S_mo_322310
import Mathlib

/-! New: the Clifford-Ricci identity adds the three cyclic orders of `R i j k l • e j * (e k * e l)`, where the cubic term cancels by Bianchi; its value
is `ι` of the Ricci row, whose square is minus the norm. `u(m)` is isomorphic to the real matrices by `A ↦ Re A + Im A`, with the trace as the
imaginary trace, which gives `su(m)`. The relations of the nine generators come from polarizing `|x y|² = |x|² |y|²` on octonions, and the products
`γ a * γ b` are orthogonal for the trace, because some generator commutes with one of them and anticommutes with the other. -/

open OMA.S_mo_322310 Matrix Finset Module CliffordAlgebra
open OMA.S_mo_322310 renaming octLeftMat → ω, cliff9Gen → γ, octMul → μ, curvCliff → κ, negQuad → ν, IsCurvTensor → I, ricciOf → χ

theorem P (x x' y y' : Fin 8 → ℝ) : μ x y ⬝ᵥ μ x' y' + μ x' y ⬝ᵥ μ x y' = 2 * (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp [μ, quatMul, quatConj, dotProduct, Fin.sum_univ_succ]
  ring

theorem L a b : (ω a)ᵀ * ω b + (ω b)ᵀ * ω a = if a = b then (2 : ℝ) • 1 else 0 := by
  ext j k
  refine (P (Pi.single a 1) (Pi.single b 1) (Pi.single j 1) (Pi.single k 1)).trans ?_
  split_ifs <;> simp_all [one_apply, Pi.single_apply, eq_comm]

variable {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ} (h : I n R) (i j : Fin n)

noncomputable def ε := ι (ν n) (Pi.single i 1)

theorem q : ε i * ε j = (if i = j then (-2 : ℝ) else 0) • 1 - ε j * ε i := by
  rw [eq_sub_iff_add_eq, ε, ε, ι_mul_ι_add_swap, ← Algebra.algebraMap_eq_smul_one]
  congr 1
  simp [QuadraticMap.polar, ν, Pi.single_apply, mul_add, add_mul, sum_add_distrib]
  grind

include h in
theorem A : ∑ j, ε j * κ n R i j = (2 : ℝ) • ∑ k, χ n R i k • ε k := by
  let F j k l := R i j k l • (ε j * (ε k * ε l))
  have x := sum_comm_cycle (s := univ) (t := univ) (u := univ) (f := F)
  have y := sum_comm_cycle (s := univ) (t := univ) (u := univ) (f := fun j k l ↦ F k l j)
  have w j k l : F j k l + F k l j + F l j k = (if j = k then (2 * R i k l j) • ε l else 0) + (if l = k then (2 * R i l j k) • ε j else 0) + if l = j then (2 * (R i l k j - R i k l j)) • ε k else 0 := by
    unfold F
    rw [q l j, mul_sub, ← mul_assoc _ (ε j), q k j, ← mul_assoc (ε l), q l j, sub_mul, sub_mul, mul_assoc, mul_assoc, q l k, show R i j k l = -R i k l j - R i l j k by linarith [h.2 i j k l], h.1 i l k j]
    simp [mul_sub, eq_comm (a := k), -ite_smul, -smul_ite]
    split_ifs <;> module
  have c k l : R i k l l = 0 := by linarith [h.1 i k l l]
  have u : ∑ j, ∑ k, ∑ l, (F j k l + F k l j + F l j k) = (6 : ℝ) • ∑ k, χ n R i k • ε k := by
    simp [w, c, sum_add_distrib, χ, sum_smul, mul_smul, ← smul_sum]
    rw [sum_comm (f := fun x y ↦ R i x y x • ε y)]
    module
  simp only [sum_add_distrib, ← x, ← y] at u
  rw [show ∑ j, ε j * κ n R i j = ∑ j, ∑ k, ∑ l, F j k l by simp [κ, mul_sum, ε, F]]
  linear_combination (norm := module) (3⁻¹ : ℝ) • u

include h in
theorem B {S} [AddCommGroup S] [Module ℝ S] [Module (CliffordAlgebra (ν n)) S] [IsScalarTower ℝ (CliffordAlgebra (ν n)) S] {ψ : S} (k : ψ ≠ 0) (l : ∀ i j, κ n R i j • ψ = 0) : χ n R i = 0 := by
  have a := congrArg (· • ψ) (A h i)
  have b : ι (ν n) (χ n R i) = ∑ l, χ n R i l • ε l := by
    conv_lhs => rw [← univ_sum_single (χ n R i)]
    simp [ε, ← map_smul, ← Pi.single_smul]
  simp [sum_smul, mul_smul, l, ← b, eq_comm (a := (0 : S))] at a
  have c := congrArg (ι (ν n) (χ n R i) • ·) a
  simp only [← mul_smul, ι_sq_scalar, smul_zero, algebraMap_smul, smul_eq_zero, k, or_false] at c
  simp [ν, sum_eq_zero_iff_of_nonneg, mul_self_nonneg] at c
  exact funext c

noncomputable def U m : uLie m ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A := of fun i j ↦ (A.1 i j).re + (A.1 i j).im
  invFun M := ⟨of fun i j ↦ ⟨(M i j - M j i) / 2, (M i j + M j i) / 2⟩, by ext; apply Complex.ext <;> simp <;> ring⟩
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring
  left_inv A := by
    ext i j
    have := congrFun₂ A.2 j i
    simp [Complex.ext_iff] at this
    apply Complex.ext <;> simp <;> linarith
  right_inv _ := by ext; simp; ring

abbrev J n := {p : Fin n × Fin n // p.1 < p.2}

def V n : soR n ≃ₗ[ℝ] J n → ℝ where
  toFun A p := A.1 p.1.1 p.1.2
  invFun f := ⟨of fun i j ↦ if h : i < j then f ⟨(i, j), h⟩ else if h : j < i then -f ⟨(j, i), h⟩ else 0, by ext i j; simp; grind⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by
    ext i j
    have := congrFun₂ A.2 j i
    simp at *
    grind
  right_inv _ := by ext ⟨_, h⟩; simp [h]

theorem C n : Fintype.card (J n) = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype, card_filter, ← univ_product_univ, sum_product_right]
  simp [filter_gt_eq_Iio, ← sum_range_id, Fin.sum_univ_eq_sum_range (fun i ↦ i)]

theorem C' n : finrank ℝ (soR n) = n * (n - 1) / 2 := by
  rw [(V n).finrank_eq, finrank_fintype_fun_eq_card, C]

theorem D m : finrank ℝ (uLie m) = m * m := by
  simp [(U m).finrank_eq, finrank_matrix]

theorem D' m (h : 1 ≤ m) : finrank ℝ (suLie m) = m * m - 1 := by
  let f := traceLinearMap (Fin m) ℝ ℝ ∘ₗ (U m).toLinearMap
  have a := f.finrank_range_add_finrank_ker
  have b : suLie m = (LinearMap.ker f).map (uLie m).subtype := by
    ext A
    have k (h : A ∈ uLie m) : A.trace.re = 0 := by
      have := congrArg (·.trace.re) h
      simp at this
      linarith
    have l h : f ⟨A, h⟩ = A.trace.re + A.trace.im := by simp [f, U, trace, sum_add_distrib]
    change A ∈ uLie m ∧ A.trace = 0 ↔ _
    simp [Complex.ext_iff, l]
    grind
  have c : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun c ↦ ⟨(U m).symm (Matrix.single ⟨0, h⟩ ⟨0, h⟩ c), by simp [f]⟩
  rw [b, Submodule.finrank_map_subtype_eq]
  rw [c, D] at a
  simp at a
  omega

theorem M a b : ω a * (ω b)ᵀ + ω b * (ω a)ᵀ = if a = b then (2 : ℝ) • 1 else 0 := by
  have h a : ω a * (ω a)ᵀ = 1 := mul_eq_one_comm.1 (by simpa [← two_smul ℝ] using L a a)
  split_ifs with i
  · simp [i, h, two_smul]
  have := congrArg (ω a * · * (ω a)ᵀ) (L a b)
  simpa [i, mul_add, add_mul, mul_assoc, h, show ω a * ((ω a)ᵀ * _) = _ by rw [← mul_assoc, h, one_mul], add_comm] using this

def e : Fin 8 ⊕ Fin 8 ≃ Fin 16 := finSumFinEquiv

theorem e1 i : (e (.inl i)).1 = i := rfl

theorem e2 i : (e (.inr i)).1 = 8 + i := rfl

def ρ := reindexAlgEquiv ℝ ℝ e.symm

theorem G a : ρ (γ a) = if h : a.1 < 8 then fromBlocks 0 (ω ⟨a, h⟩) (ω ⟨a, h⟩)ᵀ 0 else fromBlocks 1 0 0 (-1) := by
  split_ifs with h <;> ext (i | i) (j | j) <;> simp [ρ, γ, h, e1, e2, one_apply, Fin.ext_iff] <;> grind

theorem H a b : γ a * γ b + γ b * γ a = if a = b then (2 : ℝ) • 1 else 0 := by
  apply ρ.injective
  rw [map_add, map_mul, map_mul, G, G]
  split_ifs <;> simp_all [fromBlocks_multiply, fromBlocks_add, L, M, Fin.ext_iff, ← fromBlocks_one, fromBlocks_smul, two_smul] <;> omega

theorem T a : (γ a)ᵀ = γ a := by
  apply ρ.injective
  change (ρ (γ a))ᵀ = _
  rw [G]
  split_ifs <;> simp [fromBlocks_transpose]

theorem H' a : γ a * γ a = 1 := by
  simpa [← two_smul ℝ] using H a a

theorem K c a : SemiconjBy (γ c) (γ a) ((if c = a then (1 : ℝ) else -1) • γ a) := by
  have := H c a
  split_ifs at * with h
  · simp [h, SemiconjBy]
  · simpa [SemiconjBy, add_eq_zero_iff_eq_neg] using this

theorem O (p q : J 9) : (γ p.1.2 * γ p.1.1 * γ q.1.1 * γ q.1.2).trace = if p = q then 16 else 0 := by
  split_ifs with h
  · simp [h, mul_assoc, H', ← mul_assoc (γ q.1.1)]
  obtain ⟨⟨a, b⟩, j⟩ := p
  obtain ⟨⟨d, f⟩, k⟩ := q
  have ⟨c, i⟩ : ∃ c, (if c = b then (1 : ℝ) else -1) * (if c = a then 1 else -1) * (if c = d then 1 else -1) * (if c = f then 1 else -1) = -1 := by
    simp at *
    by_contra! l
    have := l a
    have := l b
    have := l d
    have := l f
    grind
  have j := (((K c b).mul_right (K c a)).mul_right (K c d)).mul_right (K c f)
  simp only [smul_mul_smul_comm, i, SemiconjBy] at j
  replace j := congrArg (fun X ↦ (X * γ c).trace) j
  rw [mul_assoc, trace_mul_comm] at j
  simpa [mul_assoc, H', self_eq_neg] using j

theorem OMA.solution : type_of% @OMA.S_mo_322310.main := by
  have t a b (h : a ≠ b) := (H a b).trans (if_neg h)
  refine ⟨fun n R ↦ A, fun n S _ _ _ _ R ψ h i j k l ↦ congrFun (B h k i j) l, C', D, D', fun n m k ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun a ↦ ⟨T a, H' a⟩, t, fun a b h ↦ ?_, ?_, ?_⟩
  · simp only [C', ← Nat.choose_two_right, Nat.choose_succ_succ' n 1]
    simp
  · rw [D, D' _ (by simp)]
    grind
  · grind
  iterate 2 simp [C']
  · change (_ * _)ᵀ = _
    rw [transpose_mul, T, T]
    exact eq_neg_of_add_eq_zero_left (t b a h.ne')
  · refine linearIndependent_iff'.2 fun s g h p i ↦ ?_
    simpa [mul_sum, ← mul_assoc, O, i] using congrArg (fun X ↦ (γ p.1.2 * γ p.1.1 * X).trace) h
  · rw [C, C']
