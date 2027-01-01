import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1

open scoped BigOperators Matrix

noncomputable section

/-- The maximal minor criterion for a stack of maps on a nine-plane. -/
def H1 : Prop :=
 ∀ (K : Submodule ℝ (Fin 21 → ℝ)) (L : Fin 9 → Matrix (Fin 21) (Fin 21) ℝ),
 Module.finrank ℝ K = 9 →
 (∀ (x : Fin 9 → Fin 21 → ℝ), (∀ j, x j ∈ K) →
   ∀ (s : Fin 9 → Fin 9) (i : Fin 9 → Fin 21),
   (Matrix.of fun a b : Fin 9 => (L (s a) *ᵥ x b) (i a)).det = 0) →
 ∃ x : Fin 21 → ℝ, x ∈ K ∧ x ≠ 0 ∧ ∀ s, L s *ᵥ x = 0

/-- The nine positive blocks have stacked rank at most eight on the kernel. -/
def H2 : Prop :=
 ∀ (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
  (v : Fin 10 → Fin 10 → Fin 21 → ℝ),
 let p s (x : Fin 21 → ℝ) := ∑ i, ∑ j, A s i j * x i * x j
 let q a (x : Fin 21 → ℝ) := ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k
 let g (y : Fin 10 → ℝ) (x : Fin 21 → ℝ) i := ∑ a, y a * (3 * ∑ j, ∑ k, Q a i j k * x j * x k)
 let M (y : Fin 10 → ℝ) := ∑ s, y s • A s
 let dy (u w : Fin 10 → ℝ) := ∑ s, u s * w s
 let dp (u w : Fin 21 → ℝ) := ∑ i, u i * w i
 let D := A 0
 let P := (1 / 2 : ℝ) • (D * D + D)
 let N := (1 / 2 : ℝ) • (D * D - D)
 let R := 1 - D * D
 let K := LinearMap.ker D.toLin'
 let L (s : Fin 9) := P * A s.succ
 (∀ s, (A s).transpose = A s) → (∀ a i j k, Q a i j k = Q a j i k ∧ Q a i j k = Q a i k j) →
 (∀ y, M y * M y * M y = dy y y • M y) → (∀ s, (A s).trace = 0) → (∀ y, (M y * M y).trace = 12 * dy y y) →
 (∀ y x, dp (M y *ᵥ x) (g y x) = 0) →
 (∀ y x, dp ((M y * M y) *ᵥ x) (g y x) = 2 * dy y y * ∑ a, y a * q a x) →
 (∀ y x, (∑ s, y s * p s x) ^ 2 + (∑ i, g y x i ^ 2) + 3 * dy y y * (∑ s, p s x ^ 2) -
  4 * (∑ s, p s x * dp (A s *ᵥ x) ((M y * M y) *ᵥ x)) - 4 * dp x x * (∑ i, (M y *ᵥ x) i ^ 2) +
  4 * (∑ s, dp (A s *ᵥ x) (M y *ᵥ x) ^ 2) = 0) →
 (∀ x, ∑ s, p s x * q s x = 0) →
 (∀ x, (∑ s, q s x ^ 2) + (∑ i, (∑ s, p s x * (A s *ᵥ x) i) ^ 2) = dp x x * ∑ s, p s x ^ 2) →
 (∀ a x, q a x = ∑ s, dp (v a s) x * p s x) → (∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0) →
 Module.finrank ℝ K = 9 →
 Module.finrank ℝ (LinearMap.range P.toLin') = 6 →
 Module.finrank ℝ (LinearMap.range N.toLin') = 6 →
 (∀ s, R * A s * R = 0) →
 ∀ (x : Fin 9 → Fin 21 → ℝ), (∀ j, x j ∈ K) →
 ∀ (s : Fin 9 → Fin 9) (i : Fin 9 → Fin 21),
 (Matrix.of fun a b : Fin 9 => (L (s a) *ᵥ x b) (i a)).det = 0

section Helpers

private abbrev Shape := Matrix (Fin 21) (Fin 21) ℝ
private abbrev Tangent := Fin 21 → ℝ
private abbrev Normal := Fin 10 → ℝ
private abbrev Family := Fin 10 → Shape

private def M (A : Family) (y : Normal) : Shape := ∑ s, y s • A s

private def plusProj (D : Shape) : Shape := (1 / 2 : ℝ) • (D * D + D)
private def minusProj (D : Shape) : Shape := (1 / 2 : ℝ) • (D * D - D)
private def nullProj (D : Shape) : Shape := 1 - D * D

/-- We measure rank as the dimension of the image of the matrix on column vectors. -/
private structure Projection (P : Shape) (k : ℕ) : Prop where
  symm : P.transpose = P
  idempotent : P * P = P
  tr : P.trace = (k : ℝ)
  dim : Module.finrank ℝ (LinearMap.range P.toLin') = k

private theorem projection_of_trace {P : Shape} {k : ℕ}
    (ht : P.transpose = P) (hp : P * P = P) (htr : P.trace = (k : ℝ)) :
    Projection P k := by
  refine ⟨ht, hp, htr, ?_⟩
  have hid : IsIdempotentElem P.toLin' := by
    show P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hp]
  have h : (Module.finrank ℝ (LinearMap.range P.toLin') : ℝ) = (k : ℝ) := by
    rw [← (LinearMap.IsIdempotentElem.isProj_range _ hid).trace, Matrix.trace_toLin'_eq, htr]
  exact_mod_cast h

private structure Splitting (D : Shape) : Prop where
  symm : D.transpose = D
  cube : D * D * D = D
  divides : minpoly ℝ D ∣ (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℝ)
  square : Projection (D * D) 12
  plus : Projection (plusProj D) 6
  minus : Projection (minusProj D) 6
  null : Projection (nullProj D) 9
  sum_eq : plusProj D + minusProj D + nullProj D = 1
  plus_left : D * plusProj D = plusProj D
  minus_left : D * minusProj D = -minusProj D
  null_left : D * nullProj D = 0
  null_right : nullProj D * D = 0
  plus_space : ∀ x : Tangent, x ∈ LinearMap.range (plusProj D).toLin' ↔ D *ᵥ x = x
  minus_space : ∀ x : Tangent, x ∈ LinearMap.range (minusProj D).toLin' ↔ D *ᵥ x = -x
  null_space : LinearMap.range (nullProj D).toLin' = LinearMap.ker D.toLin'
  nullity : Module.finrank ℝ (LinearMap.ker D.toLin') = 9

private theorem null_fixed {D : Shape} {x : Tangent} (hx : D *ᵥ x = 0) :
    nullProj D *ᵥ x = x := by
  rw [nullProj, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero, sub_zero]

private theorem split_shape {D : Shape} (ht : D.transpose = D)
    (hc : D * D * D = D) (hz : D.trace = 0) (hs : (D * D).trace = 12) :
    Splitting D := by
  have h3 : D * (D * D) = D := by rw [← Matrix.mul_assoc, hc]
  have h4 : D * D * (D * D) = D * D := by rw [← Matrix.mul_assoc, hc]
  have hp : D * plusProj D = plusProj D := by
    rw [plusProj, Matrix.mul_smul, Matrix.mul_add, h3, add_comm]
  have hm : D * minusProj D = -minusProj D := by
    rw [minusProj, Matrix.mul_smul, Matrix.mul_sub, h3]
    module
  have hq : D * nullProj D = 0 := by
    rw [nullProj, Matrix.mul_sub, Matrix.mul_one, h3, sub_self]
  have hq' : nullProj D * D = 0 := by
    rw [nullProj, Matrix.sub_mul, Matrix.one_mul, hc, sub_self]
  have projQ : Projection (nullProj D) 9 := by
    apply projection_of_trace
    · rw [nullProj, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, ht]
    · rw [nullProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h4,
        sub_self, sub_zero]
    · rw [nullProj, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hs]
      norm_num
  have hker : LinearMap.range (nullProj D).toLin' = LinearMap.ker D.toLin' := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ w, nullProj D *ᵥ w = x) ↔ D *ᵥ x = 0
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hq, Matrix.zero_mulVec]
    · exact fun hx => ⟨x, null_fixed hx⟩
  refine ⟨ht, hc, ?_, ?_, ?_, ?_, projQ, ?_, hp, hm, hq, hq', ?_, ?_, hker, ?_⟩
  · apply minpoly.dvd
    rw [map_sub, map_pow, Polynomial.aeval_X, pow_succ D 2, pow_two, hc, sub_self]
  · exact projection_of_trace (by rw [Matrix.transpose_mul, ht]) h4 (by norm_num [hs])
  · apply projection_of_trace
    · rw [plusProj, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, ht]
    · simp only [plusProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
        Matrix.mul_add, h4, h3, hc]
      module
    · rw [plusProj, Matrix.trace_smul, Matrix.trace_add, hs, hz, smul_eq_mul]
      norm_num
  · apply projection_of_trace
    · rw [minusProj, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, ht]
    · simp only [minusProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.mul_sub, h4, h3, hc]
      module
    · rw [minusProj, Matrix.trace_smul, Matrix.trace_sub, hs, hz, smul_eq_mul]
      norm_num
  · unfold plusProj minusProj nullProj
    module
  · intro x
    rw [LinearMap.mem_range]
    change (∃ w, plusProj D *ᵥ w = x) ↔ D *ᵥ x = x
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hp]
    · intro hx
      refine ⟨x, ?_⟩
      simp only [plusProj, Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx]
      module
  · intro x
    rw [LinearMap.mem_range]
    change (∃ w, minusProj D *ᵥ w = x) ↔ D *ᵥ x = -x
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hm, Matrix.neg_mulVec]
    · intro hx
      refine ⟨x, ?_⟩
      simp only [minusProj, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        hx, Matrix.mulVec_neg, neg_neg]
      module
  · rw [← hker]
    exact projQ.dim

private def Cubic (A : Family) : Prop :=
  ∀ y, M A y * M A y * M A y = (y ⬝ᵥ y) • M A y

private def UnitSplittings (A : Family) : Prop :=
  ∀ y : Normal, y ⬝ᵥ y = 1 → Splitting (M A y)

private theorem pencil_symm {A : Family} (ht : ∀ s, (A s).transpose = A s)
    (y : Normal) : (M A y).transpose = M A y := by
  rw [M, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, ht]

private theorem unit_splittings {A : Family} (ht : ∀ s, (A s).transpose = A s)
    (hc : Cubic A) (hz : ∀ s, (A s).trace = 0)
    (hs : ∀ y, (M A y * M A y).trace = 12 * (y ⬝ᵥ y)) : UnitSplittings A := by
  intro y hy
  apply split_shape (pencil_symm ht y)
  · rw [hc y, hy, one_smul]
  · rw [M, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hz, smul_zero]
  · rw [hs, hy, mul_one]

private def Triple (A : Family) : Prop :=
  ∀ y z, M A y * M A y * M A z + M A y * M A z * M A y + M A z * (M A y * M A y) =
    (2 * (y ⬝ᵥ z)) • M A y + (y ⬝ᵥ y) • M A z

private theorem M_add (A : Family) (y z : Normal) : M A (y + z) = M A y + M A z := by
  simp only [M, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Subtract the two cubes and remove the term cubic in z. -/
private theorem polarize {A : Family} (hc : Cubic A) : Triple A := by
  intro y z
  have a := hc (y + z)
  have b := hc (y + (-1 : ℝ) • z)
  have hneg : M A ((-1 : ℝ) • z) = (-1 : ℝ) • M A z := by
    simp only [M, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [M_add] at a
  rw [M_add, hneg] at b
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_comm z y, smul_eq_mul] at a b
  have odd : M A y * M A y * M A z + M A y * M A z * M A y + M A z * (M A y * M A y) =
      (1 / 2 : ℝ) • ((M A y + M A z) * (M A y + M A z) * (M A y + M A z) -
      (M A y + (-1 : ℝ) • M A z) * (M A y + (-1 : ℝ) • M A z) *
        (M A y + (-1 : ℝ) • M A z) - (2 : ℝ) • (M A z * M A z * M A z)) := by
    have twice : ∀ X Y : Shape,
        (X + Y) * (X + Y) * (X + Y) - (X + (-1 : ℝ) • Y) * (X + (-1 : ℝ) • Y) *
        (X + (-1 : ℝ) • Y) - (2 : ℝ) • (Y * Y * Y) =
        (2 : ℝ) • (X * X * Y + X * Y * X + Y * (X * X)) := by
      intro X Y
      simp only [neg_smul, one_smul, two_smul]
      noncomm_ring
    rw [twice, smul_smul]
    norm_num
  rw [odd, a, b, hc z]
  module

private theorem move_symm {S : Shape} (ht : S.transpose = S) (x y : Tangent) :
    (S *ᵥ x) ⬝ᵥ y = x ⬝ᵥ S *ᵥ y := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]

/-- The second normal is arbitrary. The first must be nonzero. -/
private theorem kernel_orthogonal {A : Family} (ht : ∀ s, (A s).transpose = A s)
    (triple : Triple A) (y z : Normal) (hy : y ≠ 0) (u x : Tangent)
    (hu : M A y *ᵥ u = 0) (hx : M A y *ᵥ x = 0) :
    u ⬝ᵥ M A z *ᵥ x = 0 := by
  have hn : y ⬝ᵥ y ≠ 0 := fun h => hy (dotProduct_self_eq_zero.1 h)
  have vanish : ∀ w, u ⬝ᵥ M A y *ᵥ w = 0 := by
    intro w
    rw [← move_symm (pencil_symm ht y), hu, zero_dotProduct]
  have h := congrArg (fun S : Shape => u ⬝ᵥ S *ᵥ x) (triple y z)
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hx,
    Matrix.mulVec_zero, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
    vanish, mul_zero, add_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn

private theorem M_single (A : Family) (s : Fin 10) : M A (Pi.single s 1) = A s := by
  rw [M, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]

/-- Compress both polarizations to the zero eigenspace. The second compression
equates the two Gram matrices for the maps to the signed eigenspaces. -/
private theorem compressed {A : Family} (triple : Triple A)
    (sp : Splitting (A 0)) (z : Normal) :
    nullProj (A 0) * M A z * nullProj (A 0) = 0 ∧
    nullProj (A 0) * M A z * A 0 * M A z * nullProj (A 0) = 0 := by
  let D := A 0
  let K := nullProj D
  let T := M A z
  let e : Normal := Pi.single 0 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hd : M A e = D := M_single A 0
  have kl : K * D = 0 := sp.null_right
  have kr : D * K = 0 := sp.null_left
  have left : ∀ X : Shape, K * (D * X) * K = 0 := by
    intro X
    rw [← Matrix.mul_assoc, kl, zero_mul, zero_mul]
  have right : ∀ X : Shape, K * (X * D) * K = 0 := by
    intro X
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (K * X), kr, mul_zero]
  have mid : K * ((D * D) * T + D * T * D + T * (D * D)) * K =
      K * ((2 * (e ⬝ᵥ z)) • D + T) * K := by
    have h := triple e z
    rw [hd, he, one_smul] at h
    exact congrArg (fun X : Shape => K * X * K) h
  have kd : K * T * K = 0 := by
    rw [Matrix.mul_assoc D D T, ← Matrix.mul_assoc T D D] at mid
    simp only [Matrix.mul_add, Matrix.add_mul, left, right, Matrix.mul_smul, kl,
      smul_zero, zero_mul, zero_add] at mid
    exact mid.symm
  refine ⟨kd, ?_⟩
  have h := triple z e
  rw [hd] at h
  have hh : K * (T * T * D + T * D * T + D * (T * T)) * K =
      K * ((2 * (z ⬝ᵥ e)) • T + (z ⬝ᵥ z) • D) * K :=
    congrArg (fun X : Shape => K * X * K) h
  simp only [Matrix.mul_add, Matrix.add_mul, right, left, Matrix.mul_smul, Matrix.smul_mul,
    kd, kl, smul_zero, zero_mul, zero_add, add_zero] at hh
  change K * T * D * T * K = 0
  simpa only [Matrix.mul_assoc] using hh

private theorem diagonal_zero {D T F : Shape} {c : ℝ} (hc : c * c = 1)
    (hl : F * D = c • F) (hr : D * F = c • F)
    (ht : D * D * T + D * T * D + T * (D * D) = T) : F * T * F = 0 := by
  have a : F * (D * D * T) * F = F * T * F := by
    calc
      _ = F * D * D * T * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl, Matrix.smul_mul, hl, smul_smul, hc, one_smul]
  have b : F * (D * T * D) * F = F * T * F := by
    calc
      _ = (F * D) * T * (D * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hl, hr, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
  have d : F * (T * (D * D)) * F = F * T * F := by
    calc
      _ = F * T * (D * (D * F)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr, Matrix.mul_smul, hr, smul_smul, hc, one_smul]
  have h := congrArg (fun X : Shape => F * X * F) ht
  simp only [Matrix.mul_add, Matrix.add_mul, a, b, d] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
  linarith only [hij]

private theorem off_diagonal {D T : Shape} (sp : Splitting D)
    (ht : D * D * T + D * T * D + T * (D * D) = T) :
    plusProj D * T * plusProj D = 0 ∧ minusProj D * T * minusProj D = 0 := by
  have hp := congrArg Matrix.transpose sp.plus_left
  rw [Matrix.transpose_mul, sp.symm, sp.plus.symm] at hp
  have hm := congrArg Matrix.transpose sp.minus_left
  rw [Matrix.transpose_mul, Matrix.transpose_neg, sp.symm, sp.minus.symm] at hm
  constructor
  · exact diagonal_zero (c := 1) (by norm_num) (by rw [one_smul, hp])
      (by rw [one_smul, sp.plus_left]) ht
  · exact diagonal_zero (c := -1) (by norm_num) (by rw [neg_smul, one_smul, hm])
      (by rw [neg_smul, one_smul, sp.minus_left]) ht

private theorem double_block (D S T : Shape)
    (ht : nullProj D * T * nullProj D = 0) :
    (2 : ℝ) • (nullProj D * S * plusProj D * T * nullProj D) =
    nullProj D * S * T * nullProj D + nullProj D * S * D * T * nullProj D := by
  let K := nullProj D
  have fix : (D * D) * (T * K) = T * K := by
    have h : (1 - D * D) * (T * K) = 0 := by
      rw [← Matrix.mul_assoc]
      exact ht
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    exact (sub_eq_zero.mp h).symm
  have h : K * S * (D * D) * T * K = K * S * T * K := by
    calc
      _ = K * S * ((D * D) * (T * K)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [fix, ← Matrix.mul_assoc]
  rw [plusProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, h]

/-- The map on the null space really has codomain the image of D. -/
private theorem restrict_block (D T : Shape) (ht : nullProj D * T * nullProj D = 0) :
    ∃ B : LinearMap.ker D.toLin' →ₗ[ℝ] LinearMap.range D.toLin',
      ∀ x, (B x : Tangent) = T *ᵥ (x : Tangent) := by
  let f := T.toLin'.comp (LinearMap.ker D.toLin').subtype
  have hf : ∀ x, f x ∈ LinearMap.range D.toLin' := by
    intro x
    rw [LinearMap.mem_range]
    have hx : D *ᵥ (x : Tangent) = 0 := x.property
    have h := congrArg (fun U : Shape => U *ᵥ (x : Tangent)) ht
    simp only [← Matrix.mulVec_mulVec, null_fixed hx, Matrix.zero_mulVec] at h
    rw [nullProj, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
    exact ⟨D *ᵥ (T *ᵥ (x : Tangent)), (sub_eq_zero.mp h).symm⟩
  exact ⟨f.codRestrict (LinearMap.range D.toLin') hf, fun _ => rfl⟩

/-- Block relations with respect to the three spectral projections of A 0.
The last equality expresses the symmetrized product using only the positive block. -/
private structure Blocks (A : Family) : Prop where
  split : Splitting (A 0)
  jordan : ∀ s, s ≠ 0 →
    A 0 * A 0 * A s + A 0 * A s * A 0 + A s * (A 0 * A 0) = A s
  signed_diagonal : ∀ s, s ≠ 0 →
    plusProj (A 0) * A s * plusProj (A 0) = 0 ∧
    minusProj (A 0) * A s * minusProj (A 0) = 0
  zero_diagonal : ∀ s, nullProj (A 0) * A s * nullProj (A 0) = 0
  induced : ∀ s, ∃ B : LinearMap.ker (A 0).toLin' →ₗ[ℝ] LinearMap.range (A 0).toLin',
    ∀ x, (B x : Tangent) = A s *ᵥ (x : Tangent)
  balance : ∀ s t,
    let K := nullProj (A 0)
    K * A s * A 0 * A t * K + K * A t * A 0 * A s * K = 0
  gram : ∀ s t,
    let K := nullProj (A 0)
    K * A s * A t * K + K * A t * A s * K =
    (2 : ℝ) • (K * A s * plusProj (A 0) * A t * K + K * A t * plusProj (A 0) * A s * K)

private theorem blocks_of_triple {A : Family} (units : UnitSplittings A) (triple : Triple A) :
    Blocks A := by
  have sp := units (Pi.single 0 1) (by simp)
  rw [M_single] at sp
  have jordan : ∀ s, s ≠ 0 →
      A 0 * A 0 * A s + A 0 * A s * A 0 + A s * (A 0 * A 0) = A s := by
    intro s hs
    have h := triple (Pi.single 0 1) (Pi.single s 1)
    have h0 : (Pi.single 0 1 : Normal) ⬝ᵥ Pi.single s 1 = 0 := by
      rw [dotProduct_single]
      simp [Pi.single_apply, hs]
    have h1 : (Pi.single 0 1 : Normal) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    rw [M_single, M_single, h0, h1, mul_zero, zero_smul, zero_add, one_smul] at h
    exact h
  let K := nullProj (A 0)
  have pair : ∀ s, K * A s * K = 0 ∧ K * A s * A 0 * A s * K = 0 := by
    intro s
    have h := compressed triple sp (Pi.single s 1)
    rw [M_single] at h
    exact h
  have bal : ∀ s t, K * A s * A 0 * A t * K + K * A t * A 0 * A s * K = 0 := by
    intro s t
    have h := (compressed triple sp (Pi.single s 1 + Pi.single t 1)).2
    rw [M_add, M_single, M_single] at h
    change K * (A s + A t) * A 0 * (A s + A t) * K = 0 at h
    simp only [Matrix.mul_add, Matrix.add_mul, (pair s).2, (pair t).2, zero_add, add_zero] at h
    first | exact h | exact (add_comm _ _).trans h
  refine ⟨sp, jordan, fun s hs => off_diagonal sp (jordan s hs), fun s => (pair s).1,
    fun s => restrict_block _ _ (pair s).1, bal, ?_⟩
  intro s t
  dsimp only
  rw [smul_add, double_block (A 0) (A s) (A t) (pair t).1,
    double_block (A 0) (A t) (A s) (pair s).1,
    add_add_add_comm, bal, add_zero]

private theorem lift_zero {A : Family} (ht : ∀ s, (A s).transpose = A s)
    (blocks : Blocks A) {x : Tangent} (hx : A 0 *ᵥ x = 0) (s : Fin 10)
    (hp : (plusProj (A 0) * A s) *ᵥ x = 0) : A s *ᵥ x = 0 := by
  rw [← Matrix.mulVec_mulVec] at hp
  have h := congrArg (fun U : Shape => x ⬝ᵥ U *ᵥ x) (blocks.gram s s)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, null_fixed hx,
    hp, Matrix.mulVec_zero, add_zero, smul_zero, dotProduct_zero, dotProduct_add] at h
  rw [← move_symm blocks.split.null.symm, null_fixed hx, ← move_symm (ht s)] at h
  apply dotProduct_self_eq_zero.1
  linarith only [h]

private theorem unit_of_nonzero {A : Family} {x : Tangent} (hne : x ≠ 0)
    (hx : ∀ s, A s *ᵥ x = 0) : ∃ e : Tangent, e ⬝ᵥ e = 1 ∧ ∀ s, A s *ᵥ e = 0 := by
  have hp : 0 < x ⬝ᵥ x := by
    have hn : (0 : ℝ) ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hn fun h => hne (dotProduct_self_eq_zero.1 h.symm)
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, r ≠ 0 ∧ r * r = x ⬝ᵥ x :=
    ⟨Real.sqrt (x ⬝ᵥ x), (Real.sqrt_pos.2 hp).ne', Real.mul_self_sqrt hp.le⟩
  refine ⟨r⁻¹ • x, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, ← hr2, smul_eq_mul, smul_eq_mul]
    field_simp
  · intro s
    rw [Matrix.mulVec_smul, hx, smul_zero]

end Helpers

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro rank_step core_step A Q v
  have core := core_step A Q v
  dsimp only at core ⊢
  intro ht hQ hc hz hs hg₁ hg₂ hg₃ hpq hnorm hq hv
  have units := unit_splittings (A := A) ht hc hz hs
  have triple := polarize (A := A) hc
  have blocks := blocks_of_triple units triple
  have small := core ht hQ hc hz hs hg₁ hg₂ hg₃ hpq hnorm hq hv
    blocks.split.nullity blocks.split.plus.dim blocks.split.minus.dim blocks.zero_diagonal
  obtain ⟨x, hk, hne, hpos⟩ := rank_step (LinearMap.ker (A 0).toLin')
    (fun s : Fin 9 => plusProj (A 0) * A s.succ) blocks.split.nullity small
  have hx : A 0 *ᵥ x = 0 := hk
  apply unit_of_nonzero (A := A) hne
  intro s
  exact Fin.cases (motive := fun j : Fin 10 => A j *ᵥ x = 0) hx
    (fun i => lift_zero ht blocks hx i.succ (hpos i)) s

end

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
