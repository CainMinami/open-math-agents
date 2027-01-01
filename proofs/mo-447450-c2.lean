import OMAStatements.S_mo_447450_c2
import Mathlib

namespace W447450

variable {k : Type} [Field k]

theorem cross {v1 v2 v3 u1 u2 u3 w1 w2 w3 : k} (hv : ¬ (v1 = 0 ∧ v2 = 0 ∧ v3 = 0))
    (E1 : v1 * u2 = v2 * u1) (E2 : u1 * v3 = v1 * u3) (E3 : v2 * u3 = u2 * v3)
    (F1 : v1 * w2 = v2 * w1) (F2 : w1 * v3 = v1 * w3) (F3 : v2 * w3 = w2 * v3) :
    u1 * w2 = u2 * w1 ∧ u1 * w3 = w1 * u3 ∧ u2 * w3 = w2 * u3 := by
  have key : ∀ t : k, v1 * t = 0 → v2 * t = 0 → v3 * t = 0 → t = 0 := by
    intro t h1 h2 h3
    by_contra ht
    exact hv ⟨by simpa [ht] using h1, by simpa [ht] using h2, by simpa [ht] using h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [← sub_eq_zero] <;> apply key <;> grind

abbrev M2 (k : Type) [Field k] := Matrix (Fin 2) (Fin 2) k

/-- Entrywise form of commutation of two `2 × 2` matrices. -/
theorem comm_iff (A B : M2 k) : A * B = B * A ↔
    (A 0 1 * B 1 0 = A 1 0 * B 0 1 ∧ B 0 1 * (A 0 0 - A 1 1) = A 0 1 * (B 0 0 - B 1 1) ∧
      A 1 0 * (B 0 0 - B 1 1) = B 1 0 * (A 0 0 - A 1 1)) := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
  · rintro ⟨h1, h2, h3⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      (first | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2 | linear_combination h3)

/-- If `A` is not scalar, anything commuting with `A` commutes with everything commuting with `A`. -/
theorem comm_trans (A B X : M2 k) (hA : ¬ (A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 - A 1 1 = 0))
    (hB : A * B = B * A) (hX : A * X = X * A) : B * X = X * B := by
  rw [comm_iff] at hB hX ⊢
  obtain ⟨E1, E2, E3⟩ := hB
  obtain ⟨F1, F2, F3⟩ := hX
  obtain ⟨G1, G2, G3⟩ := cross hA E1 E2 E3 F1 F2 F3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination G1
  · linear_combination -G2
  · linear_combination G3

/-- A non-central element of `GL₂(k)` is a non-scalar matrix. -/
theorem nonscalar_of_noncentral (a g : GL (Fin 2) k) (h : g * a ≠ a * g) :
    ¬ ((a : M2 k) 0 1 = 0 ∧ (a : M2 k) 1 0 = 0 ∧ (a : M2 k) 0 0 - (a : M2 k) 1 1 = 0) := by
  rintro ⟨h1, h2, h3⟩
  apply h
  ext i j
  simp only [Units.val_mul]
  have h3' : (a : M2 k) 0 0 = (a : M2 k) 1 1 := sub_eq_zero.mp h3
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3'] <;> ring

theorem gl_comm_trans (a y x g : GL (Fin 2) k) (hg : g * a ≠ a * g)
    (hy : a * y = y * a) (hx : a * x = x * a) : y * x = x * y := by
  have h := comm_trans (a : M2 k) y x (nonscalar_of_noncentral a g hg)
    (by rw [← Units.val_mul, ← Units.val_mul, hy]) (by rw [← Units.val_mul, ← Units.val_mul, hx])
  exact Units.ext (by simpa using h)

theorem chain_le_two (m : ℕ) (S : Fin (m + 1) → Set (GL (Fin 2) k))
    (hS : StrictAnti (fun i => Subgroup.centralizer (S i))) : m ≤ 2 := by
  by_contra hm
  set f := fun i => Subgroup.centralizer (S i) with hf
  have l01 : f ⟨1, by omega⟩ < f ⟨0, by omega⟩ := hS (by simp [Fin.lt_def])
  have l12 : f ⟨2, by omega⟩ < f ⟨1, by omega⟩ := hS (by simp [Fin.lt_def])
  have l23 : f ⟨3, by omega⟩ < f ⟨2, by omega⟩ := hS (by simp [Fin.lt_def])
  -- a non-central element `a` of `S 1`
  obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt l01
  simp only [hf, Subgroup.mem_centralizer_iff, not_forall] at hg
  obtain ⟨a, ha, hga⟩ := hg
  -- a non-central element `y` of the centralizer of `S 2`
  obtain ⟨y, hy2, hy3⟩ := SetLike.exists_of_lt l23
  simp only [hf, Subgroup.mem_centralizer_iff, not_forall] at hy3
  obtain ⟨t, -, hty⟩ := hy3
  have hy1 : y ∈ f ⟨1, by omega⟩ := l12.le hy2
  apply l12.2
  intro x hx
  simp only [hf, Subgroup.mem_centralizer_iff] at hx hy1 hy2 ⊢
  intro s hs
  have hyx : y * x = x * y := gl_comm_trans a y x g (fun h => hga h.symm) (hy1 a ha) (hx a ha)
  have := gl_comm_trans y s x t hty (hy2 s hs).symm hyx
  exact this

/-- The upper unipotent matrix. -/
noncomputable def uU : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)

/-- The lower unipotent matrix. -/
noncomputable def uL : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)

theorem uU_uL : (uL : GL (Fin 2) k) * uU ≠ uU * uL := by
  intro h
  have := congrArg (fun g : GL (Fin 2) k => (g : M2 k) 0 0) h
  simp [uU, uL, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at this

theorem lt_top_uU :
    Subgroup.centralizer ({uU} : Set (GL (Fin 2) k)) < Subgroup.centralizer (∅ : Set (GL (Fin 2) k)) := by
  have hle : Subgroup.centralizer ({uU} : Set (GL (Fin 2) k)) ≤
      Subgroup.centralizer (∅ : Set (GL (Fin 2) k)) := Subgroup.centralizer_le (Set.empty_subset _)
  refine lt_of_le_of_ne hle ?_
  intro h
  have h2 : (uL : GL (Fin 2) k) ∈ Subgroup.centralizer (∅ : Set (GL (Fin 2) k)) := by
    rw [Subgroup.mem_centralizer_iff]; intro x hx; exact absurd hx (Set.notMem_empty x)
  rw [← h, Subgroup.mem_centralizer_singleton_iff] at h2
  exact uU_uL (k := k) h2

theorem lt_uU_univ :
    Subgroup.centralizer (Set.univ : Set (GL (Fin 2) k)) < Subgroup.centralizer ({uU} : Set (GL (Fin 2) k)) := by
  refine lt_of_le_of_ne (Subgroup.centralizer_le (Set.subset_univ _)) ?_
  intro h
  have h2 : (uU : GL (Fin 2) k) ∈ Subgroup.centralizer ({uU} : Set (GL (Fin 2) k)) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
  rw [← h, Subgroup.mem_centralizer_iff] at h2
  exact uU_uL (k := k) (h2 uL (Set.mem_univ _))

/-- The chain `∅ ⊆ {uU} ⊆ univ`. -/
def chainSets (i : Fin 3) : Set (GL (Fin 2) k) :=
  if i.val = 0 then ∅ else if i.val = 1 then {uU} else Set.univ

theorem chain_two : ∃ S : Fin 3 → Set (GL (Fin 2) k),
    StrictAnti (fun i => Subgroup.centralizer (S i)) := by
  refine ⟨chainSets, ?_⟩
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  fin_cases i
  · simpa [chainSets] using (lt_top_uU (k := k))
  · simpa [chainSets] using (lt_uU_univ (k := k))

end W447450

theorem OMA.solution : type_of% @OMA.S_mo_447450_c2.main := by
  intro k _
  exact ⟨W447450.chain_le_two, W447450.chain_two⟩
