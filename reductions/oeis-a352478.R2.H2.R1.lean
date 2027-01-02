import OMAReductions.R_oeis_a352478_R2
import Mathlib

open Matrix Finset OMA.S_oeis_a352478
namespace OMA.R_oeis_a352478_R2_H2_R1

/-- An onto intertwiner takes an invertible endomorphism to
an invertible endomorphism and intertwines the inverses. -/
def H1 : Prop :=
  ∀ n h : ℕ, ∀ (A : Matrix (Fin n) (Fin n) ℚ) (Q : Matrix (Fin h) (Fin h) ℚ)
    (U : Matrix (Fin h) (Fin n) ℚ),
    A.det ≠ 0 → U * Uᵀ = (2 : ℚ) • (1 : Matrix (Fin h) (Fin h) ℚ) → Q * U = U * A →
    Q.det ≠ 0 ∧ U * A⁻¹ = Q⁻¹ * U

/-- The row differences on the two-element reversal orbits carry
the anti-invariant block. The fixed point makes no contribution. -/
def H2 : Prop :=
  ∀ n h : ℕ, ∀ (e : Fin h → Fin n) (A : Matrix (Fin n) (Fin n) ℚ),
    Function.Injective e → (∀ i j, e i ≠ (e j).rev) →
    (∀ j : Fin n, (∃ k, e k = j) ∨ (∃ k, (e k).rev = j) ∨ j.rev = j) →
    (∀ i j, A i.rev j.rev = A i j) →
    let Q : Matrix (Fin h) (Fin h) ℚ := Matrix.of fun i j =>
      A (e i) (e j) - A (e i).rev (e j)
    ∃ U : Matrix (Fin h) (Fin n) ℚ,
      U * Uᵀ = (2 : ℚ) • (1 : Matrix (Fin h) (Fin h) ℚ) ∧ Q * U = U * A ∧
      ∀ (B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n),
        (Uᵀ * (U * B)) i j = B i j - B i.rev j

/-- Conjugating by the rectangular difference map scales the
squared Frobenius norm by exactly four. -/
def H3 : Prop :=
  ∀ n h : ℕ, ∀ (U : Matrix (Fin h) (Fin n) ℚ) (B : Matrix (Fin h) (Fin h) ℚ),
    U * Uᵀ = (2 : ℚ) • (1 : Matrix (Fin h) (Fin h) ℚ) →
    (∑ i, ∑ j, ((Uᵀ * B * U) i j)^2) = 4 * ∑ i, ∑ j, (B i j)^2

/-- A finite determinant comparison in order floor(n/2).
For the symmetric word, only the compressed matrix and its
cofactors enter the bound. -/
def H4 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let G : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
      if i.val+1 = j.val ∨ i.val+3 = j.val ∨
        (j.val ≤ i.val ∧ ((i.val-j.val)%4 = 0 ∨ (i.val-j.val)%4 = 3)) then 1 else 0
    ∀ m ∈ S n, (T n m)ᵀ = T n m →
      let e : Fin (n/2) → Fin n := fun k => ⟨k.val,by omega⟩
      let Q : Matrix (Fin (n/2)) (Fin (n/2)) ℚ := Matrix.of fun i j =>
        T n m (e i) (e j) - T n m (e i).rev (e j)
      Q.det ≠ 0 →
        4 * (∑ i, ∑ j, (Q.adjugate i j)^2) <
          Q.det^2 * (2 * ∑ i, ∑ j, (G⁻¹ i j)^2)

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a352478_R2.H2 := by
  intro splitMap fold count cmp n hn G m hm tr
  let h := n/2
  let e : Fin h → Fin n := fun k => ⟨k.val,by unfold h at k; omega⟩
  have inj : Function.Injective e := by
    intro i j hij
    exact Fin.ext (congrArg (fun j : Fin n => j.val) hij)
  have sep (i j : Fin h) : e i ≠ (e j).rev := by
    intro hij
    have hi := i.isLt
    have hj := j.isLt
    unfold h at hi hj
    have z := congrArg Fin.val hij
    simp only [e,Fin.val_rev] at z
    omega
  have covers (j : Fin n) : (∃ k, e k = j) ∨ (∃ k, (e k).rev = j) ∨ j.rev = j := by
    by_cases a : j.val < h
    · exact Or.inl ⟨⟨j.val,a⟩,rfl⟩
    by_cases b : j.rev.val < h
    · exact Or.inr (Or.inl ⟨⟨j.rev.val,b⟩,Fin.rev_rev j⟩)
    right; right
    apply Fin.ext
    unfold h at a b
    rw [Fin.val_rev] at b ⊢
    omega
  let A := T n m
  have ha : A.det ≠ 0 := (Finset.mem_filter.mp hm).2
  have symm (i j : Fin n) : A i.rev j.rev = A i j := by
    have he : T n m j i = T n m i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) tr
    change T n m i.rev j.rev = T n m i j
    rw [←he]
    simp only [T,Matrix.of_apply,Fin.val_rev]
    exact congrArg (fun t : ℕ => if m.testBit t then (1 : ℚ) else 0)
      (show n-(i.val+1)+n-1-(n-(j.val+1))=j.val+n-1-i.val by omega)
  let Q : Matrix (Fin h) (Fin h) ℚ := Matrix.of fun i j =>
    A (e i) (e j) - A (e i).rev (e j)
  obtain ⟨U,uu,qu,left⟩ := fold n h e A inj sep covers symm
  obtain ⟨hq,inv⟩ := splitMap n h A Q U ha uu qu
  have entry (i j : Fin n) : A⁻¹ i j - A⁻¹ i.rev j = (Uᵀ * Q⁻¹ * U) i j := by
    rw [←left,inv,Matrix.mul_assoc]
  have adj : Q.adjugate = Q.det • Q⁻¹ := by
    calc
      _ = (Q⁻¹ * Q) * Q.adjugate := by
        rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hq),Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  have bound : 4 * (∑ i, ∑ j, (Q.adjugate i j)^2) <
      Q.det^2 * (2 * ∑ i, ∑ j, (G⁻¹ i j)^2) := cmp n hn m hm tr hq
  have score : (∑ i, ∑ j, (A⁻¹ i j + (-1:ℚ)*A⁻¹ i.rev j)^2) <
      2 * ∑ i, ∑ j, (G⁻¹ i j)^2 := by
    simp only [neg_one_mul,← sub_eq_add_neg,entry]
    rw [count n h U Q⁻¹ uu]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg Q.det)
    refine lt_of_eq_of_lt ?_ bound
    rw [adj,mul_left_comm (Q.det^2) 4]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.smul_apply,smul_eq_mul]
    ring
  intro X hx
  exact (OMA.R_oeis_a352478_R2.sector_max A ha (-1) (by norm_num) _).mpr score X
    (by simpa only [neg_one_mul] using hx)

end OMA.R_oeis_a352478_R2_H2_R1

