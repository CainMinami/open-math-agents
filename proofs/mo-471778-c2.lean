import OMAStatements.S_mo_471778_c2
import Mathlib

open OMA.S_mo_471778_c2

-- The matrix construction is adapted from the proof of mo-471778.
private theorem buildIso {F : Type} [Field F] (a b p r : F)
    (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : p ^ 2 - a * r ^ 2 = b) :
    ∃ e : QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
      e ⟨0, 1, 0, 0⟩ = !![0, a; 1, 0] ∧ e ⟨0, 0, 1, 0⟩ = !![p, -(a * r); r, -p] := by
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) a 0 b :=
    { i := !![0, a; 1, 0]
      j := !![p, -(a * r); r, -p]
      k := !![a * r, -(a * p); p, -(a * r)]
      i_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | ring1 | linear_combination h
      i_mul_j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_i := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hinj : Function.Injective B.liftHom := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h00 := congrFun (congrFun hq 0) 0
    have h01 := congrFun (congrFun hq 0) 1
    have h10 := congrFun (congrFun hq 1) 0
    have h11 := congrFun (congrFun hq 1) 1
    simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B,
      Algebra.algebraMap_eq_smul_one] at h00 h01 h10 h11
    have ht : q.re = 0 := by
      have : 2 * q.re = 0 := by linear_combination h00 + h11
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h2
      · exact h'
    have hx : q.imI = 0 := by
      have : (2 * a) * q.imI = 0 := by linear_combination h01 + a * h10
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (mul_ne_zero h2 ha)
      · exact h'
    have hy : q.imJ = 0 := by
      have : b * q.imJ = 0 := by
        linear_combination p * h00 - a * r * h10 - p * ht + a * r * hx - q.imJ * h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hb
      · exact h'
    have hz : q.imK = 0 := by
      have : b * q.imK = 0 := by
        linear_combination p * h10 - r * h00 + r * ht - p * hx - q.imK * h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hb
      · exact h'
    ext <;> simp [ht, hx, hy, hz]
  have hfr : Module.finrank F (QuaternionAlgebra F a 0 b)
      = Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
    simp
  have hsurj : Function.Surjective B.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := B.liftHom.toLinearMap)).mp hinj
  refine ⟨AlgEquiv.ofBijective B.liftHom ⟨hinj, hsurj⟩, ?_, ?_⟩
  · simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B]
  · simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, B]


private theorem normPoint {F : Type} [Field F] (a b x y z u v w : F)
    (h2 : (2 : F) ≠ 0) (ha : a ≠ 0)
    (hi : x * x + z * y = a) (hj : u * u + w * v = b)
    (hc : x * u + z * v + (u * x + w * y) = 0) :
    ∃ p r : F, p ^ 2 - a * r ^ 2 = b := by
  by_cases hy : y = 0
  · rw [hy, mul_zero, add_zero] at hi
    have hx : x ≠ 0 := fun h => ha (by rw [← hi, h, mul_zero])
    refine ⟨(b + 1) / 2, (b - 1) / (2 * x), ?_⟩
    rw [← hi]
    field_simp
    ring
  · refine ⟨(u * y - x * v) / y, v / y, ?_⟩
    field_simp
    linear_combination y ^ 2 * hj + v ^ 2 * hi - v * y * hc

private theorem entries {F : Type} [Field F] {a b : F}
    (e : QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :
    let A := e ⟨0, 1, 0, 0⟩
    let B := e ⟨0, 0, 1, 0⟩
    A 0 0 * A 0 0 + A 0 1 * A 1 0 = a ∧
    B 0 0 * B 0 0 + B 0 1 * B 1 0 = b ∧
    A 0 0 * B 0 0 + A 0 1 * B 1 0 + (B 0 0 * A 0 0 + B 0 1 * A 1 0) = 0 := by
  let i : QuaternionAlgebra F a 0 b := ⟨0, 1, 0, 0⟩
  let j : QuaternionAlgebra F a 0 b := ⟨0, 0, 1, 0⟩
  have hi : i * i = a • (1 : QuaternionAlgebra F a 0 b) := by ext <;> simp [i]
  have hj : j * j = b • (1 : QuaternionAlgebra F a 0 b) := by ext <;> simp [j]
  have hc : i * j + j * i = 0 := by ext <;> simp [i, j]
  have h := congrArg e hi
  have k := congrArg e hj
  have l := congrArg e hc
  rw [map_mul, map_smul, map_one] at h k
  rw [map_add, map_mul, map_mul, map_zero] at l
  exact ⟨by simpa [Matrix.mul_apply, Fin.sum_univ_two, i] using congrFun (congrFun h 0) 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two, j] using congrFun (congrFun k 0) 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_two, i, j] using congrFun (congrFun l 0) 0⟩

theorem OMA.solution : type_of% @OMA.S_mo_471778_c2.main := by
  constructor
  · intro F _ _ a b h2 ha hb enum he
    constructor
    · rintro ⟨e⟩
      obtain ⟨hi, hj, hc⟩ := entries e
      obtain ⟨p, r, h⟩ := normPoint a b _ _ _ _ _ _ h2 ha hi hj hc
      obtain ⟨s, rfl⟩ := he p
      obtain ⟨t, rfl⟩ := he r
      exact ⟨Nat.pair s t, by simp [trial, Nat.unpair_pair, h]⟩
    · intro n p r ht
      unfold trial at ht
      dsimp only at ht
      split at ht
      · rename_i h
        cases ht
        exact buildIso a b _ _ h2 ha hb h
      · contradiction
  · obtain ⟨e₀, _⟩ := buildIso (-1 : ℂ) (-1) Complex.I 0 (by norm_num)
      (by norm_num) (by norm_num) (by simp [Complex.I_sq])
    refine ⟨ℂ, inferInstance, -1, -1, Complex.ofRealHom.fieldRange,
      by norm_num, by norm_num, by norm_num, by simp, by simp, ⟨e₀⟩, ?_⟩
    intro e he
    obtain ⟨hi, hj, hc⟩ := entries e
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp (he 0 0).1
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (he 1 0).1
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp (he 0 1).1
    obtain ⟨u, hu⟩ := RingHom.mem_fieldRange.mp (he 0 0).2
    obtain ⟨v, hv⟩ := RingHom.mem_fieldRange.mp (he 1 0).2
    obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.mp (he 0 1).2
    rw [← hx, ← hz, ← hy] at hi
    rw [← hu, ← hw, ← hv] at hj
    rw [← hx, ← hu, ← hz, ← hv, ← hw, ← hy] at hc
    simp only [Complex.ofRealHom_eq_coe] at hi hj hc
    obtain ⟨p, r, h⟩ := normPoint (-1 : ℝ) (-1) x y z u v w (by norm_num)
      (by norm_num) (by exact_mod_cast hi) (by exact_mod_cast hj) (by exact_mod_cast hc)
    nlinarith [sq_nonneg p, sq_nonneg r]
