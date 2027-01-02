import OMAStatements.S_arxiv_1811_04524_c2
import Mathlib

open Matrix

namespace WF

open OMA.S_arxiv_1811_04524_c2



theorem nMat_diag (r : ℕ) (x) (i) : nMat r x i i = 1 := by
  have : (Finset.univ.filter (fun k : Fin (r+1) => i ≤ k ∧ k < i)) = ∅ := by
    ext k; simp
  simp [nMat, this]

theorem nMat_low (r : ℕ) (x) (i j) (h : j < i) : nMat r x i j = 0 := by
  simp [nMat, not_le.2 h]

theorem E_mul (r : ℕ) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i j) :
    (principalE r * A) i j = if h : i.1 + 1 < r + 1 then A ⟨i.1 + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
    · simp [principalE]
    · intro b _ hb
      have : i.1 + 1 ≠ b.1 := fun hh => hb (Fin.ext hh.symm)
      simp [principalE, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : i.1 + 1 ≠ b.1 := fun hh => h (hh ▸ b.2)
    simp [principalE, this]

theorem mul_E (r : ℕ) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i j : Fin (r + 1))
    (k : Fin (r + 1)) (h : k.1 + 1 = j.1) : (A * principalE r) i j = A i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [principalE, h]
  · intro b _ hb
    have : b.1 + 1 ≠ j.1 := fun hh => hb (Fin.ext (by omega))
    simp [principalE, this]
  · simp

theorem mul_E0 (r : ℕ) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (i j : Fin (r + 1))
    (h : j.1 = 0) : (A * principalE r) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro b _
  simp [principalE, h]

theorem nMat_eq (r : ℕ) (x : Fin (r + 1) → ℂ) (hx : Function.Injective x) :
    nMat r x * diagonal x = (diagonal x + principalE r) * nMat r x := by
  ext i j
  rw [Matrix.add_mul, Matrix.add_apply, E_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases lt_trichotomy i j with h | h | h
  · have h1 : i.1 + 1 < r + 1 := by have := Fin.lt_def.1 h; omega
    rw [dif_pos h1]
    have hle : (⟨i.1 + 1, h1⟩ : Fin (r + 1)) ≤ j := by
      rw [Fin.le_def]; exact Fin.lt_def.1 h
    have hS : (Finset.univ.filter (fun k : Fin (r+1) => i ≤ k ∧ k < j))
        = insert i (Finset.univ.filter (fun k : Fin (r+1) => (⟨i.1 + 1, h1⟩ : Fin (r+1)) ≤ k ∧ k < j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.lt_def, Fin.ext_iff]
      have := Fin.lt_def.1 h
      omega
    have hn : i ∉ (Finset.univ.filter (fun k : Fin (r+1) => (⟨i.1 + 1, h1⟩ : Fin (r+1)) ≤ k ∧ k < j)) := by
      simp [Fin.le_def]
    simp only [nMat, Matrix.of_apply, if_pos h.le, if_pos hle]
    rw [hS, Finset.prod_insert hn]
    have : x j - x i ≠ 0 := sub_ne_zero.2 (fun hh => h.ne (hx hh).symm)
    field_simp
    ring
  · subst h
    rw [nMat_diag]
    split_ifs with h1
    · rw [nMat_low _ _ _ _ (by rw [Fin.lt_def]; simp)]; ring
    · ring
  · rw [nMat_low _ _ _ _ h]
    split_ifs with h1
    · rw [nMat_low _ _ _ _ (by rw [Fin.lt_def] at *; simp; omega)]; ring
    · ring

theorem nMat_upper (r x) : IsUpperUnipotent (nMat r x) :=
  ⟨fun i j h => nMat_low r x i j h, nMat_diag r x⟩

theorem nMat_det (r : ℕ) (x) : (nMat r x).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j h => nMat_low r x i j h)]
  simp [nMat_diag]

theorem nMat_row (r : ℕ) (x : Fin (r + 1) → ℂ) (hx : Function.Injective x) (j) : nMat r x 0 j ≠ 0 := by
  simp only [nMat, Matrix.of_apply, Fin.zero_le, if_true, true_and]
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact inv_ne_zero (sub_ne_zero.2 (fun hh => hk.ne (hx hh).symm))

theorem lower_det (r : ℕ) (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (h : IsLowerUnipotent y) :
    y.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular y (fun i j hij => h.1 i j hij)]
  simp [h.2]

theorem lower_of (r : ℕ) (x x' : Fin (r + 1) → ℂ) (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (h : y * (diagonal x + principalE r) = (diagonal x' + principalE r) * y)
    (h0 : ∀ j, y 0 j = if j = 0 then 1 else 0) : IsLowerUnipotent y := by
  have key : ∀ i : ℕ, ∀ hi : i < r + 1,
      (∀ j : Fin (r + 1), i < j.1 → y ⟨i, hi⟩ j = 0) ∧ y ⟨i, hi⟩ ⟨i, hi⟩ = 1 := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h0 j
        rw [if_neg (fun hh => by simp [hh] at hj)] at this
        exact this
      · exact (h0 0).trans (if_pos rfl)
    | succ i ih =>
      intro hi
      obtain ⟨a, b⟩ := ih (by omega)
      have E : ∀ j : Fin (r + 1), ∀ k : Fin (r + 1), k.1 + 1 = j.1 →
          y ⟨i, by omega⟩ j * x j + y ⟨i, by omega⟩ k
            = x' ⟨i, by omega⟩ * y ⟨i, by omega⟩ j + y ⟨i + 1, hi⟩ j := by
        intro j k hk
        have := congrFun (congrFun h ⟨i, by omega⟩) j
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.add_apply, mul_E _ _ _ _ k hk,
          E_mul, dif_pos hi, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
        exact this
      refine ⟨fun j hj => ?_, ?_⟩
      · have := E j ⟨j.1 - 1, by omega⟩ (by simp; omega)
        rw [a j (by omega), a ⟨j.1 - 1, by omega⟩ (by simp; omega)] at this
        simpa using this.symm
      · have := E ⟨i + 1, hi⟩ ⟨i, by omega⟩ rfl
        rw [a ⟨i + 1, hi⟩ (by simp), b] at this
        simpa using this.symm
  exact ⟨fun i j hij => (key i.1 i.2).1 j hij, fun i => (key i.1 i.2).2⟩

theorem factor (r : ℕ) (x : Fin (r + 1) → ℂ) (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin (r + 1))) (w : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hw : w.det = 1)
    (hσ : Represents w σ) :
    ∃ (y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (t : Fin (r + 1) → ℂ),
      IsLowerUnipotent y ∧ (diagonal t).det = 1 ∧
      nMat r (x ∘ σ) = y * nMat r x * w * diagonal t := by
  have hx' : Function.Injective (x ∘ σ) := hx.comp σ.injective
  have hw0 : ∀ j, w (σ j) j ≠ 0 := by
    intro j hj
    have : w.det = 0 := Matrix.det_eq_zero_of_column_eq_zero j (fun i => by
      by_cases h : i = σ j
      · rw [h, hj]
      · exact hσ i j h)
    rw [hw] at this; exact one_ne_zero this
  set M := nMat r x * w with hM
  have hM0 : ∀ j, M 0 j = nMat r x 0 (σ j) * w (σ j) j := by
    intro j
    rw [hM, Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · intro b _ hb; rw [hσ b j hb, mul_zero]
    · simp
  have hM0' : ∀ j, M 0 j ≠ 0 := fun j => by
    rw [hM0]; exact mul_ne_zero (nMat_row r x hx _) (hw0 j)
  have hMdet : M.det = 1 := by rw [hM, det_mul, nMat_det, hw, one_mul]
  set t : Fin (r + 1) → ℂ := fun j => nMat r (x ∘ σ) 0 j / M 0 j with ht
  have ht0 : ∀ j, t j ≠ 0 := fun j => div_ne_zero (nMat_row r _ hx' j) (hM0' j)
  have htdet : (diagonal t).det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun j _ => ht0 j
  set P := M * diagonal t with hP
  have hPdet : IsUnit P.det := by
    rw [hP, det_mul, hMdet, one_mul]; exact isUnit_iff_ne_zero.2 htdet
  have hwD : w * diagonal (x ∘ σ) = diagonal x * w := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : i = σ j
    · subst h; simp [mul_comm]
    · rw [hσ i j h]; simp
  have hPD : (diagonal x + principalE r) * P = P * diagonal (x ∘ σ) := by
    have c : diagonal t * diagonal (x ∘ σ) = diagonal (x ∘ σ) * diagonal t := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext; ring
    calc (diagonal x + principalE r) * P
        = ((diagonal x + principalE r) * nMat r x) * w * diagonal t := by
          simp only [hP, hM, Matrix.mul_assoc]
      _ = nMat r x * (diagonal x * w) * diagonal t := by rw [← nMat_eq r x hx]; simp only [Matrix.mul_assoc]
      _ = nMat r x * w * (diagonal (x ∘ σ) * diagonal t) := by rw [← hwD]; simp only [Matrix.mul_assoc]
      _ = P * diagonal (x ∘ σ) := by rw [← c]; simp only [hP, hM, Matrix.mul_assoc]
  set y := nMat r (x ∘ σ) * P⁻¹ with hy
  have hyP : y * P = nMat r (x ∘ σ) := by
    rw [hy, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
  have hcan : ∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, A * P = B * P → A = B := by
    intro A B h
    have := congrArg (· * P⁻¹) h
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet] using this
  have hyl : IsLowerUnipotent y := by
    apply lower_of r x (x ∘ σ) y
    · apply hcan
      rw [Matrix.mul_assoc, hPD, ← Matrix.mul_assoc, hyP, nMat_eq r _ hx', ← hyP]
      simp only [Matrix.mul_assoc]
    · have hrow : Matrix.vecMul (fun j => y 0 j - if j = 0 then 1 else 0) P = 0 := by
        ext j
        have h1 := congrFun (congrFun hyP 0) j
        rw [Matrix.mul_apply] at h1
        simp only [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, h1, Pi.zero_apply]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hP, Matrix.mul_diagonal, ht]
        field_simp [hM0' j]
        ring
      have := Matrix.eq_zero_of_vecMul_eq_zero hPdet.ne_zero hrow
      intro j
      have := congrFun this j
      simpa [sub_eq_zero] using this
  refine ⟨y, t, hyl, ?_, ?_⟩
  · have := congrArg Matrix.det hyP
    rw [det_mul, lower_det r y hyl, nMat_det, hP, det_mul, hMdet] at this
    simpa using this
  · rw [← hyP]; simp only [hP, hM, Matrix.mul_assoc]

theorem main :
    (∀ (r : ℕ) (x : Fin (r + 1) → ℂ), Function.Injective x →
      (nMat r x).det = 1 ∧ IsUpperUnipotent (nMat r x) ∧
        nMat r x * diagonal x = (diagonal x + principalE r) * nMat r x) ∧
    ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ) V) (ξ : V →ₗ[ℂ] ℂ),
      (∀ y : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ, IsLowerUnipotent y.1 →
        ∀ v : V, ξ (ρ y v) = ξ v) →
      ∀ v : V, (∀ (t : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ) (a : Fin (r + 1) → ℂ),
        t.1 = diagonal a → ρ t v = v) →
      ∀ (σ : Equiv.Perm (Fin (r + 1))) (w : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ),
        Represents w.1 σ →
      ∀ (x : Fin (r + 1) → ℂ), Function.Injective x →
      ∀ n n' : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ,
        n.1 = nMat r x → n'.1 = nMat r (x ∘ σ) →
        ξ (ρ n' v) = ξ (ρ n (ρ w v)) := by
  refine ⟨fun r x hx => ⟨nMat_det r x, nMat_upper r x, nMat_eq r x hx⟩, ?_⟩
  intro r V _ _ ρ ξ hξ v hv σ w hw x hx n n' hn hn'
  obtain ⟨y, t, hy, ht, h⟩ := factor r x hx σ w.1 w.2 hw
  let Y : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ := ⟨y, lower_det r y hy⟩
  let T : Matrix.SpecialLinearGroup (Fin (r + 1)) ℂ := ⟨diagonal t, ht⟩
  have : n' = Y * (n * (w * T)) := by
    apply Subtype.ext
    change n'.1 = y * (n.1 * (w.1 * diagonal t))
    rw [hn', hn, h]
    simp only [Matrix.mul_assoc]
  rw [this, map_mul, map_mul, map_mul]
  simp only [Module.End.mul_apply]
  rw [hξ Y hy, hv T t rfl]

end WF

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524_c2.main := WF.main
