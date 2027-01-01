import OMAStatements.S_mo_491013_c2

open Matrix
open scoped Kronecker
open OMA.S_mo_491013_c2

namespace QuantumEmbedding

noncomputable section

variable {K : Type} [Field K] {n : ℕ} {v : K}

/- 先在单个张量因子上计算，再沿余乘法归纳得到
(v - v⁻¹)(EF - FE) = D - D⁻¹。 -/
lemma different (i : Adj n) : i.val.1 ≠ i.val.2 := by
  have h := i.property
  omega

lemma shift (v : K) (i : Adj n) :
    localD v i * single i.val.2 i.val.1 1 =
      v⁻¹ • (single i.val.2 i.val.1 (1 : K)) := by
  ext x y
  simp only [localD, diagonal_mul, single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.val.2 = x ∧ i.val.1 = y
  · obtain ⟨rfl, rfl⟩ := h
    simp [(different i).symm]
  · simp [h]

lemma shift' (v : K) (i : Adj n) :
    single i.val.2 i.val.1 1 * localD v i =
      v • (single i.val.2 i.val.1 (1 : K)) := by
  ext x y
  simp only [localD, mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.val.2 = x ∧ i.val.1 = y
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

lemma shiftE (v : K) (i : Adj n) :
    (single i.val.1 i.val.2 1 * localD v⁻¹ i) =
      (v ^ 2) • (localD v⁻¹ i * single i.val.1 i.val.2 1) := by
  ext x y
  simp only [localD, mul_diagonal, diagonal_mul, single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i.val.1 = x ∧ i.val.2 = y
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hv : v = 0
    · simp [hv, (different i).symm]
    simp [(different i).symm, sq, hv]
  · simp [h]

lemma localComm (v : K) (i : Adj n) :
    (v - v⁻¹) •
      (single i.val.1 i.val.2 (1 : K) * single i.val.2 i.val.1 1 -
       single i.val.2 i.val.1 1 * single i.val.1 i.val.2 1) =
    localD v i - localD v⁻¹ i := by
  rw [single_mul_single_same, single_mul_single_same]
  ext x y
  by_cases h : x = y
  · subst y
    by_cases ha : x = i.val.1
    · subst x
      simp [localD, (different i).symm]
    by_cases hb : x = i.val.2
    · subst x
      simp [localD, different i, (different i).symm]
    simp [localD, ha, hb, Ne.symm ha, Ne.symm hb]
  · simp [localD, single_apply, h]
    grind

lemma DF (hv : v ≠ 0) (i : Adj n) (r : ℕ) :
    D v i r * F v i r = (v⁻¹ ^ 2) • (F v i r * D v i r) ∧
    D v⁻¹ i r * F v i r = (v ^ 2) • (F v i r * D v⁻¹ i r) := by
  have hd : localD v i * localD v⁻¹ i = localD v⁻¹ i * localD v i := by
    simp only [localD, diagonal_mul_diagonal, mul_comm]
  induction r with
  | zero => simp [F]
  | succ r ih =>
    constructor
    · simp only [D, F, mul_add, add_mul, ← mul_kronecker_mul, shift, shift',
        ih.1, hd, one_mul, mul_one, smul_kronecker, kronecker_smul, smul_add, smul_smul]
      rw [sq, mul_assoc, inv_mul_cancel₀ hv, mul_one]
    · simp only [D, F, mul_add, add_mul, ← mul_kronecker_mul, shift, shift',
        inv_inv, ih.2, one_mul, mul_one, smul_kronecker, kronecker_smul, smul_add, smul_smul]
      rw [sq, mul_assoc, mul_inv_cancel₀ hv, mul_one]

lemma subK {I J : Type} (a b : Matrix I I K) (c : Matrix J J K) :
    (a - b) ⊗ₖ c = a ⊗ₖ c - b ⊗ₖ c := by
  ext ⟨x, y⟩ ⟨z, w⟩
  simp [sub_mul]

lemma Ksub {I J : Type} (a : Matrix I I K) (b c : Matrix J J K) :
    a ⊗ₖ (b - c) = a ⊗ₖ b - a ⊗ₖ c := by
  ext ⟨x, y⟩ ⟨z, w⟩
  simp [mul_sub]

lemma tensorComm (hv : v ≠ 0) (i : Adj n) (r : ℕ) :
    (v - v⁻¹) • (E v i r * F v i r - F v i r * E v i r) = D v i r - D v⁻¹ i r := by
  induction r with
  | zero => simp [E, F, D]
  | succ r ih =>
    have hc : (single i.val.1 i.val.2 1 * localD v⁻¹ i) ⊗ₖ (D v i r * F v i r) =
        (localD v⁻¹ i * single i.val.1 i.val.2 1) ⊗ₖ (F v i r * D v i r) := by
      rw [shiftE, (DF hv i r).1, smul_kronecker, kronecker_smul, smul_smul,
          ← mul_pow, mul_inv_cancel₀ hv, one_pow, one_smul]
    simp only [E, F, D, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, hc]
    have hx := congrArg (fun x => x ⊗ₖ (D v i r)) (localComm v i)
    have hy := congrArg (fun x => (localD v⁻¹ i) ⊗ₖ x) ih
    simp only [smul_kronecker, kronecker_smul, subK, Ksub, smul_sub, smul_add] at hx hy ⊢
    rw [← sub_add_sub_cancel ((localD v i) ⊗ₖ (D v i r)) ((localD v⁻¹ i) ⊗ₖ (D v i r)) _, ← hx, ← hy]
    abel

/-- 投影到唯一的常值字 a⋯a。下面用 K_a 的插值多项式实现它。 -/
def P (K : Type) [Field K] (a : Fin n) : (r : ℕ) → Mat K n r
  | 0 => 1
  | r+1 => (single a a 1) ⊗ₖ (P K a r)

lemma count_le (a : Fin n) (r : ℕ) (w : Word n r) : count a r w ≤ r := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    have t := ih w.2
    rw [count]
    split <;> omega

lemma P_diag (a : Fin n) (r : ℕ) :
    P K a r = diagonal (fun w => if count a r w = r then 1 else 0) := by
  induction r with
  | zero => simp [P, count]
  | succ r ih =>
    rw [P, ih]
    ext ⟨x, u⟩ ⟨y, t⟩
    have h := count_le a r u
    simp only [kronecker_apply, diagonal_apply, single_apply, count, Prod.mk.injEq]
    split_ifs <;> simp_all <;> grind

lemma isHighest (hin : Function.Injective (fun k : ℕ => v ^ k)) (a : Fin n) (r : ℕ) :
    highest v a r = P K a r := by
  rw [highest, P_diag]
  congr 1
  funext w
  simp only [torus, diagonal_apply_eq]
  split
  next h =>
    refine Finset.prod_eq_one fun j hj => ?_
    rw [h, div_self (sub_ne_zero.mpr (hin.ne (Finset.mem_range.mp hj).ne'))]
  next h =>
    apply Finset.prod_eq_zero (Finset.mem_range.mpr ((count_le a r w).lt_of_ne h))
    simp

lemma P_mem (hin : Function.Injective (fun k : ℕ => v ^ k)) (a : Fin n) (r : ℕ) :
    P K a r ∈ Schur v n r := by
  rw [← isHighest hin, highest]
  have ht : torus v a r ∈ Schur v n r := Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  generalize Finset.range r = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hf : diagonal (fun w => (torus v a r w w - v^j) / (v^r - v^j)) ∈ Schur v n r := by
      have hm := (Schur v n r).smul_mem
        (sub_mem ht ((Schur v n r).smul_mem (one_mem _) (v^j))) ((v^r - v^j)⁻¹)
      convert hm using 1
      ext x y
      by_cases h : x = y
      · subst y
        simp [div_eq_mul_inv, mul_comm]
      · simp [torus, h]
    simp only [Finset.prod_insert hj]
    rw [← diagonal_mul_diagonal]
    exact mul_mem hf ih

lemma P_sq (a : Fin n) (r : ℕ) : P K a r * P K a r = P K a r := by
  rw [P_diag, diagonal_mul_diagonal]
  congr 1
  funext w
  split <;> simp

lemma P_ne (a : Fin n) (r : ℕ) : P K a r ≠ 0 := by
  suffices ∃ w, P K a r w w = 1 by
    obtain ⟨w, hw⟩ := this
    intro h
    simp [h] at hw
  induction r with
  | zero => exact ⟨(), by simp [P]⟩
  | succ r ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨(a,w), by rw [P, kronecker_apply, hw]; simp⟩

lemma EP (v : K) (i : Adj n) (r : ℕ) : E v i r * P K i.val.1 r = 0 := by
  induction r with
  | zero => simp [E]
  | succ r ih =>
    simp only [E, P, add_mul, ← mul_kronecker_mul, ih, kronecker_zero,
      single_mul_single_of_ne _ _ _ _ (different i).symm, zero_kronecker, add_zero]

lemma PF (v : K) (i : Adj n) (r : ℕ) : P K i.val.1 r * F v i r = 0 := by
  induction r with
  | zero => simp [F]
  | succ r ih =>
    simp only [F, P, mul_add, ← mul_kronecker_mul, ih, kronecker_zero,
      single_mul_single_of_ne _ _ _ _ (different i), zero_kronecker, add_zero]

lemma DP (v : K) (i : Adj n) (r : ℕ) :
    D v i r * P K i.val.1 r = v^r • P K i.val.1 r := by
  have hs : localD v i * single i.val.1 i.val.1 1 = v • single i.val.1 i.val.1 (1 : K) := by
    ext x y
    simp only [localD, diagonal_mul, single_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i.val.1 = x ∧ i.val.1 = y
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  induction r with
  | zero => simp [D]
  | succ r ih =>
    simp only [D, P, ← mul_kronecker_mul, hs, ih, smul_kronecker,
      kronecker_smul, smul_smul, pow_succ]

lemma vdiff (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0) :
    v - v⁻¹ ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have h2 : v^2 = v^0 := by
    rw [sq, pow_zero]
    exact (congrArg (v * ·) h).trans (mul_inv_cancel₀ hv)
  exact (by decide : (2:ℕ) ≠ 0) (hin h2)

lemma step_nonzero (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    {r k : ℕ} (hk : 0 < k) (hr : k ≤ r) : stepCoeff v r k ≠ 0 := by
  apply div_ne_zero _ (pow_ne_zero _ (vdiff hin hv))
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro h
    have he : v^(k+k) = v^0 := by
      rw [pow_add, pow_zero]
      exact (congrArg (v^k * ·) h).trans (mul_inv_cancel₀ (pow_ne_zero k hv))
    have := hin he
    omega
  · apply sub_ne_zero.mpr
    intro h
    have he : v^((r+1)+(r+1)) = v^(k+k) := by
      rw [pow_add, pow_add v k k, pow_succ]
      exact (div_eq_div_iff (pow_ne_zero k hv) (mul_ne_zero (pow_ne_zero r hv) hv)).mp h
    have := hin he
    omega

lemma norm_ne (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    {r k : ℕ} (hk : k ≤ r) : normCoeff v r k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => step_nonzero hin hv (Nat.succ_pos _) ?_
  exact le_trans (Finset.mem_range.mp hj) hk


section Powers

variable {A : Type} [Ring A] [Algebra K A]

lemma weight_power (x y p : A) (q μ : K) (h : x * y = q • (y * x)) (hp : x * p = μ • p)
    (k : ℕ) : x * (y^k * p) = (q^k * μ) • (y^k * p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ' y, mul_assoc, ← mul_assoc x, h, smul_mul_assoc, mul_assoc,
        ih, mul_smul_comm, smul_smul, ← mul_assoc q, ← pow_succ']

end Powers

lemma step_rec (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0) (r k : ℕ) :
    stepCoeff v r (k+1) = stepCoeff v r k +
      (v - v⁻¹)⁻¹ * ((v⁻¹ ^ 2)^k * v^r - (v^2)^k * (v⁻¹)^r) := by
  have h := vdiff hin hv
  unfold stepCoeff
  rw [pow_succ, pow_right_comm v⁻¹ 2 k, pow_right_comm v 2 k, inv_pow v k, inv_pow v r]
  field_simp
  ring

/-- 从最高权向量出发，第 k+1 次下降之后上升一步的系数为 [k+1][r-k]。 -/
lemma ladder (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    (i : Adj n) (r k : ℕ) :
    E v i r * (F v i r ^ (k+1) * P K i.val.1 r) =
      stepCoeff v r (k+1) • (F v i r ^ k * P K i.val.1 r) := by
  have hc : E v i r * F v i r = F v i r * E v i r +
      (v - v⁻¹)⁻¹ • (D v i r - D v⁻¹ i r) := by
    rw [← tensorComm hv, inv_smul_smul₀ (vdiff hin hv)]
    abel
  have hd := weight_power _ _ _ _ _ (DF hv i r).1 (DP v i r)
  have hb := weight_power _ _ _ _ _ (DF hv i r).2 (DP v⁻¹ i r)
  induction k with
  | zero =>
    rw [pow_one, ← mul_assoc, hc, add_mul, mul_assoc, EP, mul_zero, zero_add,
        smul_mul_assoc, sub_mul, DP, DP, ← sub_smul, smul_smul, pow_zero, one_mul,
        step_rec hin hv]
    simp [stepCoeff]
  | succ k ih =>
    rw [pow_succ' (F v i r) (k+1), mul_assoc, ← mul_assoc (E v i r), hc, add_mul,
        mul_assoc, ih, mul_smul_comm, ← mul_assoc (F v i r), ← pow_succ',
        smul_mul_assoc, sub_mul, hd, hb, ← sub_smul, smul_smul, ← add_smul,
        step_rec hin hv r (k+1)]


/-- 两端的最高权投影只保留次数相等的项，由此确定矩阵单位的归一化系数。 -/
lemma sandwich (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    (i : Adj n) (r a b : ℕ) :
    P K i.val.1 r * (E v i r ^ a * (F v i r ^ b * P K i.val.1 r)) =
    if a = b then normCoeff v r a • P K i.val.1 r else 0 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [normCoeff, P_sq]
    | succ b =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc, ← mul_assoc, PF]
      simp
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ, mul_assoc (E v i r ^ a), EP]
      simp
    | succ b =>
      rw [pow_succ (E v i r), mul_assoc (E v i r ^ a), ladder hin hv,
          mul_smul_comm, mul_smul_comm, ih]
      by_cases h : a = b
      · subst b
        simp only [ite_true, normCoeff, Finset.prod_range_succ, smul_smul]
        rw [mul_comm]
      · simp [h]

lemma pos_inj : Function.Injective (@pos n) :=
  fun _ _ h => (Fintype.equivFin (Perm n)).injective (Fin.ext h)

lemma bound {r : ℕ} (hr : n.factorial ≤ r + 1) (w : Perm n) : pos w ≤ r := by
  have h : pos w < Fintype.card (Perm n) := (Fintype.equivFin (Perm n) w).isLt
  simp only [Perm, Fintype.card_perm, Fintype.card_fin] at h
  omega


lemma rearrange {A : Type} [Semigroup A] (x p e f y : A) :
    x * p * e * (f * p * y) = x * (p * (e * (f * p))) * y := by simp only [mul_assoc]

lemma units_mul (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    (i : Adj n) {r : ℕ} (hr : n.factorial ≤ r + 1) (w u x y : Perm n) :
    unitOp v r i w u * unitOp v r i x y =
      if u = x then unitOp v r i w y else 0 := by
  simp only [unitOp, isHighest hin]
  rw [smul_mul_assoc, mul_smul_comm, rearrange, sandwich hin hv]
  by_cases h : u = x
  · subst x
    rw [if_pos rfl, if_pos rfl, mul_smul_comm, smul_mul_assoc, smul_comm,
        inv_smul_smul₀ (norm_ne hin hv (bound hr u))]
  · simp [h, pos_inj.ne h]

lemma base_unit (hin : Function.Injective (fun k : ℕ => v ^ k)) (i : Adj n) (r : ℕ) :
    ∃ z : Perm n, unitOp v r i z z ≠ 0 := by
  let t : Fin (Fintype.card (Perm n)) := ⟨0, Fintype.card_pos⟩
  let z := (Fintype.equivFin (Perm n)).symm t
  have hz : pos z = 0 := by simp [pos, z, t]
  exact ⟨z, by simp [unitOp, hz, isHighest hin, normCoeff, P_ne]⟩

lemma block_mem (hin : Function.Injective (fun k : ℕ => v ^ k)) (i : Adj n) (r : ℕ)
    (A : Matrix (Perm n) (Perm n) K) : blockOp v r i A ∈ Schur v n r := by
  have he : E v i r ∈ Schur v n r := Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hf : F v i r ∈ Schur v n r := Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))
  have hp := P_mem hin i.val.1 r
  simp only [blockOp, unitOp, isHighest hin]
  refine sum_mem fun w _ => sum_mem fun u _ => ?_
  exact (Schur v n r).smul_mem ((Schur v n r).smul_mem
    (mul_mem (mul_mem (pow_mem hf _) hp) (pow_mem he _)) _) _


lemma block_add (v : K) (r : ℕ) (i : Adj n) (A B : Matrix (Perm n) (Perm n) K) :
    blockOp v r i (A + B) = blockOp v r i A + blockOp v r i B := by
  simp only [blockOp, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma block_smul (v : K) (r : ℕ) (i : Adj n) (c : K) (A : Matrix (Perm n) (Perm n) K) :
    blockOp v r i (c • A) = c • blockOp v r i A := by
  simp only [blockOp, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

section WithBound

variable (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    (i : Adj n) {r : ℕ} (hr : n.factorial ≤ r + 1)
include hin hv hr

lemma unit_block (A : Matrix (Perm n) (Perm n) K) (w u : Perm n) :
    unitOp v r i w u * blockOp v r i A = ∑ t, A u t • unitOp v r i w t := by
  unfold blockOp
  rw [Finset.mul_sum, Finset.sum_eq_single u]
  · simp only [Finset.mul_sum, mul_smul_comm, units_mul hin hv i hr, if_true]
  · intro x _ hx
    simp [Finset.mul_sum, units_mul hin hv i hr, Ne.symm hx]
  · simp

/-- 用左右两个矩阵单位取回任意系数，从而证明整个矩阵代数嵌入。 -/
lemma read_entry (A : Matrix (Perm n) (Perm n) K) (z u x : Perm n) :
    unitOp v r i z u * blockOp v r i A * unitOp v r i x z =
      A u x • unitOp v r i z z := by
  rw [unit_block hin hv i hr, Finset.sum_mul, Finset.sum_eq_single x]
  · simp only [smul_mul_assoc, units_mul hin hv i hr, if_true]
  · intro y _ hy
    simp [units_mul hin hv i hr, hy]
  · simp

lemma block_inj : Function.Injective (blockOp v r i) := by
  intro A B hab
  obtain ⟨z, hz⟩ := base_unit hin i r
  ext u x
  have h := read_entry hin hv i hr A z u x
  rw [hab, read_entry hin hv i hr] at h
  exact (smul_left_injective K hz) h.symm

lemma block_mul (A B : Matrix (Perm n) (Perm n) K) :
    blockOp v r i (A * B) = blockOp v r i A * blockOp v r i B := by
  conv_rhs => lhs; unfold blockOp
  simp only [Finset.sum_mul, smul_mul_assoc, unit_block hin hv i hr, Finset.smul_sum, smul_smul]
  unfold blockOp
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

end WithBound


/- 正则表示中，所有行和都是平凡特征的值。用这个特征在角的补上延拓。 -/

def row (A : Matrix (Perm n) (Perm n) K) (x : Perm n) : K := ∑ y, A x y

lemma row_T (v : K) (j : Adj n) (x : Perm n) :
    row (regularT v j) x = v^2 := by
  unfold row regularT
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split <;> ring

lemma row_scalar (c : K) (x : Perm n) :
    row (algebraMap K (Matrix (Perm n) (Perm n) K) c) x = c := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp [row, Matrix.one_apply]

lemma row_add (A B : Matrix (Perm n) (Perm n) K) (x : Perm n) :
    row (A + B) x = row A x + row B x := by
  simp [row, Finset.sum_add_distrib]

lemma row_mul (A B : Matrix (Perm n) (Perm n) K) (x : Perm n)
    (hb : ∀ y, row B y = row B 1) :
    row (A * B) x = row A x * row B 1 := by
  unfold row
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, show ∑ z, B y z = ∑ z, B 1 z from hb y]

lemma row_constant {A : Matrix (Perm n) (Perm n) K} (ha : A ∈ Hecke v n) :
    ∀ x, row A x = row A 1 := by
  unfold Hecke at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro w
    rw [row_T, row_T]
  | algebraMap c =>
    intro w
    rw [row_scalar, row_scalar]
  | add x y _ _ hx hy =>
    intro w
    rw [row_add, row_add, hx w, hy w]
  | mul x y _ _ hx hy =>
    intro w
    rw [row_mul _ _ _ hy, row_mul _ _ _ hy, hx w]


lemma row_one (K : Type) [Field K] (x : Perm n) :
    row (1 : Matrix (Perm n) (Perm n) K) x = 1 := by
  simpa using row_scalar (1 : K) x

def extendBlock (v : K) (r : ℕ) (i : Adj n) (A : Matrix (Perm n) (Perm n) K) : Mat K n r :=
  blockOp v r i A + row A 1 • (1 - blockOp v r i 1)

lemma extend_mem (hin : Function.Injective (fun k : ℕ => v ^ k))
    (i : Adj n) (r : ℕ) (A : Matrix (Perm n) (Perm n) K) :
    extendBlock v r i A ∈ Schur v n r :=
  add_mem (block_mem hin i r A)
    ((Schur v n r).smul_mem (sub_mem (one_mem _) (block_mem hin i r 1)) _)

section Extend

variable (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    (i : Adj n) {r : ℕ} (hr : n.factorial ≤ r + 1)
include hin hv hr

lemma right_zero (A : Matrix (Perm n) (Perm n) K) :
    blockOp v r i A * (1 - blockOp v r i 1) = 0 := by
  rw [mul_sub, mul_one, ← block_mul hin hv i hr, mul_one, sub_self]

lemma left_zero (A : Matrix (Perm n) (Perm n) K) :
    (1 - blockOp v r i 1) * blockOp v r i A = 0 := by
  rw [sub_mul, one_mul, ← block_mul hin hv i hr, one_mul, sub_self]

lemma extend_mul (A B : Hecke v n) :
    extendBlock v r i (A.val * B.val) = extendBlock v r i A.val * extendBlock v r i B.val := by
  have hid : (1 - blockOp v r i 1) * (1 - blockOp v r i 1) = 1 - blockOp v r i 1 := by
    rw [mul_sub, mul_one, left_zero hin hv i hr, sub_zero]
  simp only [extendBlock, block_mul hin hv i hr, row_mul _ _ _ (row_constant B.property),
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, right_zero hin hv i hr,
    left_zero hin hv i hr, smul_zero, zero_add, add_zero, hid, smul_smul]
  rw [mul_comm (row A.val 1)]

lemma extend_inj : Function.Injective (extendBlock v r i) := by
  have cut (A : Matrix (Perm n) (Perm n) K) :
      extendBlock v r i A * blockOp v r i 1 = blockOp v r i A := by
    rw [extendBlock, add_mul, smul_mul_assoc, left_zero hin hv i hr,
      smul_zero, add_zero, ← block_mul hin hv i hr, mul_one]
  intro A B h
  apply block_inj hin hv i hr
  rw [← cut A, ← cut B, h]


lemma construct (hi : i.val.1.val = 0) :
    ∃ φ : Hecke v n →ₐ[K] Schur v n r, Function.Injective φ ∧
      ∀ j : Adj n, ∃ a : Adj n, a.val.1.val = 0 ∧
        (φ (T v j) : Mat K n r) = imageT v r a j := by
  let φ : Hecke v n →ₐ[K] Schur v n r :=
    { toFun := fun A => ⟨extendBlock v r i A.val, extend_mem hin i r A.val⟩
      map_zero' := by
        apply Subtype.ext
        change extendBlock v r i 0 = 0
        simp [extendBlock, blockOp, row]
      map_one' := by
        apply Subtype.ext
        change extendBlock v r i 1 = 1
        rw [extendBlock, row_one, one_smul]
        abel
      map_add' := by
        intro A B
        apply Subtype.ext
        change extendBlock v r i (A.val + B.val) = extendBlock v r i A.val + extendBlock v r i B.val
        simp only [extendBlock, block_add, row_add, add_smul]
        abel
      map_mul' := by
        intro A B
        exact Subtype.ext (extend_mul hin hv i hr A B)
      commutes' := by
        intro c
        apply Subtype.ext
        change extendBlock v r i (algebraMap K (Matrix (Perm n) (Perm n) K) c) =
          algebraMap K (Mat K n r) c
        rw [extendBlock, row_scalar, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            block_smul, smul_sub]
        abel }
  refine ⟨φ, ?_, ?_⟩
  · intro A B h
    exact Subtype.ext (extend_inj hin hv i hr (congrArg Subtype.val h))
  · intro j
    refine ⟨i, hi, ?_⟩
    change extendBlock v r i (regularT v j) = _
    rw [extendBlock, row_T, imageT]

end Extend

lemma rank_one (v : K) (r : ℕ) :
    ∃ φ : Hecke v 1 →ₐ[K] Schur v 1 r, Function.Injective φ ∧
      ∀ j : Adj 1, ∃ a : Adj 1, a.val.1.val = 0 ∧
        (φ (T v j) : Mat K 1 r) = imageT v r a j := by
  let _ : Nonempty (Word 1 r) := by
    induction r with
    | zero => exact ⟨()⟩
    | succ r ih => exact ⟨(0, Classical.choice ih)⟩
  let ε : Hecke v 1 →ₐ[K] K :=
    { toFun := fun A => row A.val 1
      map_zero' := by change row (0 : Matrix (Perm 1) (Perm 1) K) 1 = 0; simp [row]
      map_one' := row_one K (1 : Perm 1)
      map_add' := fun A B => row_add A.val B.val 1
      map_mul' := fun A B => row_mul A.val B.val 1 (row_constant B.property)
      commutes' := fun c => row_scalar c (1 : Perm 1) }
  have he : Function.Injective ε := by
    intro A B h
    change row A.val 1 = row B.val 1 at h
    apply Subtype.ext
    ext w u
    rw [Subsingleton.elim w 1, Subsingleton.elim u 1]
    simpa [row, Fintype.sum_unique, show (default : Perm 1) = 1 from Subsingleton.elim _ _] using h
  refine ⟨(Algebra.ofId K (Schur v 1 r)).comp ε, (algebraMap K (Schur v 1 r)).injective.comp he, ?_⟩
  intro j
  have h := j.property
  omega

end
end QuantumEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_491013_c2.main := by
  intro K inst v hv hin n r hn hr
  by_cases h : n = 1
  · subst n
    exact QuantumEmbedding.rank_one v r
  · let i : Adj n := ⟨(⟨0, hn⟩, ⟨1, by omega⟩), rfl⟩
    exact QuantumEmbedding.construct hin hv i hr rfl

