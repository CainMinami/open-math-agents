import OMAReductions.R_oeis_a352478_R2
import Mathlib

open Matrix Finset OMA.S_oeis_a352478
namespace OMA.R_oeis_a352478_R2_H1_R1

/-- An onto intertwiner takes an invertible endomorphism to
an invertible endomorphism and intertwines the inverses. -/
def H1 : Prop :=
  ∀ n h : ℕ, ∀ (A : Matrix (Fin n) (Fin n) ℚ) (Q : Matrix (Fin h) (Fin h) ℚ)
    (U : Matrix (Fin h) (Fin n) ℚ) (V : Matrix (Fin n) (Fin h) ℚ),
    A.det ≠ 0 → U * V = 1 → Q * U = U * A →
    Q.det ≠ 0 ∧ U * A⁻¹ = Q⁻¹ * U

/-- Fold each reversal orbit to its representative. The middle
column has multiplicity two in the row-sum projection. -/
def H2 : Prop :=
  ∀ n h : ℕ, ∀ (e : Fin h → Fin n) (f : Fin n → Fin h)
    (A : Matrix (Fin n) (Fin n) ℚ),
    (∀ k, f (e k) = k) → (∀ j, f j.rev = f j) →
    (∀ j, e (f j) = j ∨ e (f j) = j.rev) →
    (∀ i j, A i.rev j.rev = A i j) →
    let c (j : Fin n) : ℚ := if j.rev = j then 2 else 1
    let Q : Matrix (Fin h) (Fin h) ℚ := Matrix.of fun i j =>
      (A (e i) (e j) + A (e i).rev (e j)) / c (e j)
    ∃ (U : Matrix (Fin h) (Fin n) ℚ) (V : Matrix (Fin n) (Fin h) ℚ),
      U * V = 1 ∧ Q * U = U * A ∧
      (∀ (B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n),
        (U * B) (f i) j = B i j + B i.rev j) ∧
      (∀ (B : Matrix (Fin h) (Fin h) ℚ) (i : Fin h) (j : Fin n),
        (B * U) i j = B i (f j) * c j)

/-- Sum over representatives, keeping the multiplicity of each orbit
in both variables. -/
def H3 : Prop :=
  ∀ n h : ℕ, ∀ (e : Fin h → Fin n) (f : Fin n → Fin h),
    (∀ k, f (e k) = k) → (∀ j, f j.rev = f j) →
    (∀ j, e (f j) = j ∨ e (f j) = j.rev) →
    let c (j : Fin n) : ℚ := if j.rev = j then 2 else 1
    let w (k : Fin h) : ℚ := if (e k).rev = e k then 1 else 2
    ∀ B : Matrix (Fin h) (Fin h) ℚ,
      (∑ i : Fin n, ∑ j : Fin n, (B (f i) (f j) * c j)^2) =
        ∑ i, ∑ j, w i * w j * (B i j * c (e j))^2

/-- A finite determinant comparison in order ceil(n/2).
For the symmetric word, only the compressed matrix and its
cofactors enter the bound. -/
def H4 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let G : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
      if i.val+1 = j.val ∨ i.val+3 = j.val ∨
        (j.val ≤ i.val ∧ ((i.val-j.val)%4 = 0 ∨ (i.val-j.val)%4 = 3)) then 1 else 0
    ∀ m ∈ S n, (T n m)ᵀ = T n m →
      let e : Fin ((n+1)/2) → Fin n := fun k => ⟨k.val,by omega⟩
      let c (j : Fin n) : ℚ := if j.rev = j then 2 else 1
      let w (k : Fin ((n+1)/2)) : ℚ := if (e k).rev = e k then 1 else 2
      let Q : Matrix (Fin ((n+1)/2)) (Fin ((n+1)/2)) ℚ := Matrix.of fun i j =>
        (T n m (e i) (e j) + T n m (e i).rev (e j)) / c (e j)
      Q.det ≠ 0 →
        (∑ i, ∑ j, w i * w j * (Q.adjugate i j * c (e j))^2) <
          Q.det^2 * (2 * ∑ i, ∑ j, (G⁻¹ i j)^2)

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a352478_R2.H1 := by
  intro splitMap fold count cmp n hn G m hm tr
  let h := (n+1)/2
  let e : Fin h → Fin n := fun k => ⟨k.val,by unfold h at k; omega⟩
  let f : Fin n → Fin h := fun i => ⟨min i.val i.rev.val,by unfold h; rw [Fin.val_rev]; omega⟩
  have fe (k : Fin h) : f (e k) = k := by
    apply Fin.ext
    have := k.isLt
    unfold h at this
    change min k.val (e k).rev.val = k.val
    rw [Fin.val_rev]
    change min k.val (n-(k.val+1)) = k.val
    omega
  have fr (i : Fin n) : f i.rev = f i := by
    apply Fin.ext
    simp [f,min_comm]
  have ef (i : Fin n) : e (f i) = i ∨ e (f i) = i.rev := by
    rcases le_total i.val i.rev.val with l|l
    · exact Or.inl (Fin.ext (min_eq_left l))
    · exact Or.inr (Fin.ext (min_eq_right l))
  let A := T n m
  have ha : A.det ≠ 0 := (Finset.mem_filter.mp hm).2
  have symm (i j : Fin n) : A i.rev j.rev = A i j := by
    have he : T n m j i = T n m i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) tr
    change T n m i.rev j.rev = T n m i j
    rw [←he]
    simp only [T,Matrix.of_apply,Fin.val_rev]
    exact congrArg (fun t : ℕ => if m.testBit t then (1 : ℚ) else 0)
      (show n-(i.val+1)+n-1-(n-(j.val+1))=j.val+n-1-i.val by omega)
  let c (j : Fin n) : ℚ := if j.rev = j then 2 else 1
  let w (k : Fin h) : ℚ := if (e k).rev = e k then 1 else 2
  let Q : Matrix (Fin h) (Fin h) ℚ := Matrix.of fun i j =>
    (A (e i) (e j) + A (e i).rev (e j)) / c (e j)
  obtain ⟨U,V,uv,qu,left,right⟩ := fold n h e f A fe fr ef symm
  obtain ⟨hq,inv⟩ := splitMap n h A Q U V ha uv qu
  have entry (i j : Fin n) : A⁻¹ i j + A⁻¹ i.rev j = Q⁻¹ (f i) (f j) * c j := by
    rw [←left,inv,right]
  have adj : Q.adjugate = Q.det • Q⁻¹ := by
    calc
      _ = (Q⁻¹ * Q) * Q.adjugate := by
        rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hq),Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  have bound : (∑ i, ∑ j, w i * w j * (Q.adjugate i j * c (e j))^2) <
      Q.det^2 * (2 * ∑ i, ∑ j, (G⁻¹ i j)^2) := cmp n hn m hm tr hq
  have score : (∑ i, ∑ j, (A⁻¹ i j + (1:ℚ)*A⁻¹ i.rev j)^2) <
      2 * ∑ i, ∑ j, (G⁻¹ i j)^2 := by
    simp only [one_mul,entry]
    rw [count n h e f fe fr ef Q⁻¹]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg Q.det)
    refine lt_of_eq_of_lt ?_ bound
    rw [adj,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.smul_apply,smul_eq_mul]
    ring
  intro X hx
  exact (OMA.R_oeis_a352478_R2.sector_max A ha 1 (by norm_num) _).mpr score X
    (by simpa only [one_mul] using hx)

end OMA.R_oeis_a352478_R2_H1_R1

