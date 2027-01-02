import OMAStatements.S_mo_491013_c2

section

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

lemma dS (d : Fin n → K) (a b : Fin n) :
    diagonal d * single a b 1 = d a • single a b 1 ∧
      single a b 1 * diagonal d = d b • single a b (1 : K) := by
  constructor <;> ext x y <;>
    simp only [diagonal_mul, mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul] <;>
    split_ifs with h <;> simp [h]

lemma shift (v : K) (i : Adj n) :
    localD v i * single i.val.2 i.val.1 1 = v⁻¹ • single i.val.2 i.val.1 (1 : K) ∧
      single i.val.2 i.val.1 1 * localD v i = v • single i.val.2 i.val.1 (1 : K) := by
  simp [localD, dS, (different i).symm]

lemma shiftE (v : K) (i : Adj n) :
    (single i.val.1 i.val.2 1 * localD v⁻¹ i) =
      (v ^ 2) • (localD v⁻¹ i * single i.val.1 i.val.2 1) := by
  simp [localD, dS, (different i).symm, sq]

lemma localComm (v : K) (i : Adj n) :
    (v - v⁻¹) •
      (single i.val.1 i.val.2 (1 : K) * single i.val.2 i.val.1 1 -
       single i.val.2 i.val.1 1 * single i.val.1 i.val.2 1) =
    localD v i - localD v⁻¹ i := by
  simp only [single_mul_single_same, mul_one, ← diagonal_single, diagonal_sub, ← diagonal_smul, localD]
  refine congrArg diagonal (funext fun x => ?_)
  have := different i
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

lemma DF (v : K) {w : K} (hw : w ≠ 0) (i : Adj n) (r : ℕ) :
    D w i r * F v i r = (w⁻¹ ^ 2) • (F v i r * D w i r) := by
  have hd : localD w i * localD v⁻¹ i = localD v⁻¹ i * localD w i := by
    simp only [localD, diagonal_mul_diagonal, mul_comm]
  induction r with
  | zero => simp [F]
  | succ r ih =>
    simp only [D, F, mul_add, add_mul, ← mul_kronecker_mul, (shift w i).1, (shift w i).2,
      ih, hd, one_mul, mul_one, smul_kronecker, kronecker_smul, smul_add, smul_smul]
    rw [sq, mul_assoc, inv_mul_cancel₀ hw, mul_one]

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
      rw [shiftE, DF v hv, smul_kronecker, kronecker_smul, smul_smul,
          ← mul_pow, mul_inv_cancel₀ hv, one_pow, one_smul]
    simp only [E, F, D, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, hc]
    have hx := congrArg (fun x => x ⊗ₖ (D v i r)) (localComm v i)
    have hy := congrArg (fun x => (localD v⁻¹ i) ⊗ₖ x) ih
    simp only [smul_kronecker, kronecker_smul, subK, Ksub, smul_sub, smul_add] at hx hy ⊢
    linear_combination (norm := abel) hx + hy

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
  let S := (Schur v n r).comap (diagonalAlgHom K)
  have ht : (fun w => v ^ count a r w) ∈ S :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  rw [← isHighest hin, show highest v a r = diagonalAlgHom K (∏ j ∈ Finset.range r,
      (v ^ r - v ^ j)⁻¹ • ((fun w => v ^ count a r w) - algebraMap K _ (v ^ j))) from
    congrArg diagonal (funext fun w => by simp [torus, div_eq_inv_mul])]
  exact (prod_mem fun j _ => S.smul_mem (sub_mem ht (S.algebraMap_mem _)) _ : _ ∈ S)

lemma P_sq (a : Fin n) (r : ℕ) : P K a r * P K a r = P K a r := by
  simp [P_diag]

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
    simp [localD, dS]
  induction r with
  | zero => simp [D]
  | succ r ih =>
    simp only [D, P, ← mul_kronecker_mul, hs, ih, smul_kronecker,
      kronecker_smul, smul_smul, pow_succ]

lemma vdiff (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    v^m - (v^m)⁻¹ ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  have e := mul_inv_cancel₀ (pow_ne_zero m hv)
  rw [← h, ← pow_add, ← pow_zero v] at e
  have := hin e
  omega

lemma step_nonzero (hin : Function.Injective (fun k : ℕ => v ^ k)) (hv : v ≠ 0)
    {r k : ℕ} (hk : 0 < k) (hr : k ≤ r) : stepCoeff v r k ≠ 0 := by
  have h : v^r * v / v^k = v^(r+1-k) := by
    rw [pow_sub₀ v hv (by omega), pow_succ, div_eq_mul_inv]
  rw [stepCoeff, ← inv_div (v^r * v), h]
  exact div_ne_zero (mul_ne_zero (vdiff hin hv hk.ne') (vdiff hin hv (by omega)))
    (pow_ne_zero _ (by simpa using vdiff hin hv one_ne_zero))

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
  have h : v - v⁻¹ ≠ 0 := by simpa using vdiff hin hv one_ne_zero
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
    rw [← tensorComm hv, inv_smul_smul₀ (by simpa using vdiff hin hv one_ne_zero : v - v⁻¹ ≠ 0)]
    abel
  have hd := weight_power _ _ _ _ _ (DF v hv i r) (DP v i r)
  have hb := weight_power _ _ _ (v^2) _ (by rw [DF v (inv_ne_zero hv), inv_inv]) (DP v⁻¹ i r)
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
  Fin.val_injective.comp (Fintype.equivFin _).injective

lemma bound {r : ℕ} (hr : n.factorial ≤ r + 1) (w : Perm n) : pos w ≤ r := by
  have : pos w < n.factorial := by
    simpa [pos, Fintype.card_perm] using (Fintype.equivFin (Perm n) w).isLt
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
    ∃ z : Perm n, unitOp v r i z z ≠ 0 :=
  ⟨(Fintype.equivFin (Perm n)).symm ⟨0, Fintype.card_pos⟩, by
    simp [unitOp, pos, isHighest hin, normCoeff, P_ne]⟩

lemma block_mem (hin : Function.Injective (fun k : ℕ => v ^ k)) (i : Adj n) (r : ℕ)
    (A : Matrix (Perm n) (Perm n) K) : blockOp v r i A ∈ Schur v n r := by
  have he : E v i r ∈ Schur v n r := Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hf : F v i r ∈ Schur v n r := Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))
  simp only [blockOp, unitOp, isHighest hin]
  exact sum_mem fun w _ => sum_mem fun u _ => Subalgebra.smul_mem _ (Subalgebra.smul_mem _
    (mul_mem (mul_mem (pow_mem hf _) (P_mem hin _ _)) (pow_mem he _)) _) _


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

def rowSum (A : Matrix (Perm n) (Perm n) K) (x : Perm n) : K := ∑ y, A x y

lemma row_T (v : K) (j : Adj n) (x : Perm n) :
    rowSum (regularT v j) x = v^2 := by
  unfold rowSum regularT
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split <;> ring

lemma row_add (A B : Matrix (Perm n) (Perm n) K) (x : Perm n) :
    rowSum (A + B) x = rowSum A x + rowSum B x := by
  simp [rowSum, Finset.sum_add_distrib]

lemma row_mul (A B : Matrix (Perm n) (Perm n) K) (x : Perm n)
    (hb : ∀ y, rowSum B y = rowSum B 1) :
    rowSum (A * B) x = rowSum A x * rowSum B 1 := by
  unfold rowSum
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, show ∑ z, B y z = ∑ z, B 1 z from hb y]

lemma row_constant {A : Matrix (Perm n) (Perm n) K} (ha : A ∈ Hecke v n) :
    ∀ x, rowSum A x = rowSum A 1 := by
  unfold Hecke at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro w
    rw [row_T, row_T]
  | algebraMap c =>
    intro w
    simp [rowSum, algebraMap_matrix_apply]
  | add x y _ _ hx hy =>
    intro w
    rw [row_add, row_add, hx w, hy w]
  | mul x y _ _ hx hy =>
    intro w
    rw [row_mul _ _ _ hy, row_mul _ _ _ hy, hx w]

def extendBlock (v : K) (r : ℕ) (i : Adj n) (A : Matrix (Perm n) (Perm n) K) : Mat K n r :=
  blockOp v r i A + rowSum A 1 • (1 - blockOp v r i 1)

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
  rw [mul_comm (rowSum A.val 1)]

lemma extend_inj : Function.Injective (extendBlock v r i) := by
  have cut (A : Matrix (Perm n) (Perm n) K) :
      extendBlock v r i A * blockOp v r i 1 = blockOp v r i A := by
    rw [extendBlock, add_mul, smul_mul_assoc, left_zero hin hv i hr,
      smul_zero, add_zero, ← block_mul hin hv i hr, mul_one]
  intro A B h
  apply block_inj hin hv i hr
  rw [← cut A, ← cut B, h]

end Extend

end
end QuantumEmbedding

open QuantumEmbedding in
theorem OMA.solution : type_of% @OMA.S_mo_491013_c2.main := by
  intro K inst v hv hin n r hn hr
  by_cases h : n = 1
  · subst n
    have : IsEmpty (Adj 1) := ⟨fun j => by have := j.2; omega⟩
    have : Nontrivial (Mat K 1 r) := nontrivial_of_ne _ _ (P_ne 0 r)
    let e := (Subalgebra.equivOfEq (Hecke v 1) ⊥
      (by rw [Hecke, Set.range_eq_empty, Algebra.adjoin_empty])).trans
        (Algebra.botEquiv K (Matrix (Perm 1) (Perm 1) K))
    exact ⟨(Algebra.ofId K _).comp e.toAlgHom,
      (algebraMap K (Schur v 1 r)).injective.comp e.injective, isEmptyElim⟩
  · let i : Adj n := ⟨(⟨0, hn⟩, ⟨1, by omega⟩), rfl⟩
    let f : Hecke v n →ₗ[K] Mat K n r :=
      { toFun := fun A => extendBlock v r i A.val
        map_add' := fun A B => by
          simp [extendBlock, block_add, row_add, add_smul]
          abel
        map_smul' := fun c A => by
          simp [extendBlock, block_smul, rowSum, ← Finset.mul_sum, mul_smul] }
    have h1 : f 1 = 1 := by
      change extendBlock v r i 1 = 1
      simp [extendBlock, rowSum, Matrix.one_apply]
    refine ⟨(AlgHom.ofLinearMap f h1 (extend_mul hin hv i hr)).codRestrict (Schur v n r) fun A =>
        add_mem (block_mem hin i r _) (Subalgebra.smul_mem _
          (sub_mem (one_mem _) (block_mem hin i r 1)) _),
      fun A B h => Subtype.ext (extend_inj hin hv i hr (congrArg Subtype.val h)),
      fun j => ⟨i, rfl, ?_⟩⟩
    change extendBlock v r i (regularT v j) = _
    rw [extendBlock, row_T, imageT]

end
