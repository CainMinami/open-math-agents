import OMAStatements.S_mo_483753

/-!
# Proof of Kurkov's generalized Stirling identity

Source: https://mathoverflow.net/questions/483753 (Mikhail Kurkov).
The two triangles are OEIS A358612 and A373183.

We work in the integral falling-factorial basis. For E_j=(X)_j, the
identities X E_j=E_{j+1}+j E_j and X E_j(X-1)=E_{j+1} give the two
operators needed to recover the coefficients. For an even binary row,
multiply the shifted-polynomial recurrence by X-1 before comparing
coefficients. This both recovers the integer quotient in the question
and proves that its denominator divides its numerator exactly.
-/

namespace OMA.S_mo_483753
open Polynomial Finset
noncomputable section

def fallingSequence : Polynomial.Sequence ℤ :=
  ⟨descPochhammer ℤ,fun k => (degree_eq_natDegree (monic_descPochhammer ℤ k).ne_zero).trans
    (by rw [descPochhammer_natDegree])⟩

lemma units (k : ℕ) : IsUnit (fallingSequence k).leadingCoeff := by
  change IsUnit (descPochhammer ℤ k).leadingCoeff
  rw [(monic_descPochhammer ℤ k).leadingCoeff]
  exact isUnit_one

def fallingBasis : Module.Basis ℕ ℤ ℤ[X] := fallingSequence.basis units

@[simp] lemma basis_apply (k : ℕ) : fallingBasis k=descPochhammer ℤ k :=
  fallingSequence.basis_eq_self _ _

def nc (P : ℤ[X]) (k : ℕ) : ℤ := fallingBasis.repr P k

@[simp] lemma coordinate_basis (j k : ℕ) : nc (descPochhammer ℤ j) k = if j=k then 1 else 0 := by
  rw [nc,←basis_apply,Module.Basis.repr_self_apply]

@[simp] lemma coordinate_zero (k : ℕ) : nc 0 k=0 := by simp [nc]
@[simp] lemma coordinate_add (p q : ℤ[X]) (k : ℕ) : nc (p+q) k=nc p k+nc q k := by simp [nc]
@[simp] lemma coordinate_sub (p q : ℤ[X]) (k : ℕ) : nc (p-q) k=nc p k-nc q k := by simp [nc]
@[simp] lemma coordinate_smul (z : ℤ) (p : ℤ[X]) (k : ℕ) : nc (z • p) k=z*nc p k := by
  unfold nc
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
@[simp] lemma coordinate_C_mul (z : ℤ) (p : ℤ[X]) (k : ℕ) : nc (C z*p) k=z*nc p k := by
  rw [←smul_eq_C_mul,coordinate_smul]

def prev (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => v k

lemma coordinates_X (P : ℤ[X]) (k : ℕ) :
    nc (X*P) k = (k:ℤ)*nc P k + prev (nc P) k ∧
    nc (X*P.comp (X-1)) k = prev (nc P) k := by
  have hp := fallingBasis.mem_span P
  induction hp using Submodule.span_induction with
  | mem Q h =>
    obtain ⟨j,rfl⟩ := h
    have hmul : X*descPochhammer ℤ j =
        descPochhammer ℤ (j+1) + C (j:ℤ) * descPochhammer ℤ j := by
      rw [descPochhammer_succ_right, map_natCast]
      ring
    rw [basis_apply,hmul,←descPochhammer_succ_left]
    cases k with
    | zero =>
      simp only [coordinate_add,coordinate_C_mul,coordinate_basis,prev,Nat.succ_ne_zero,if_false,Nat.cast_zero,zero_mul,add_zero,zero_add]
      split_ifs <;> simp_all
    | succ k =>
      simp only [prev,coordinate_basis,coordinate_add,coordinate_C_mul]
      split_ifs <;> simp_all
  | zero => cases k <;> simp [prev]
  | add x y hx hy ih ih' =>
    cases k <;> simp_all [prev,mul_add,add_comp]; ring
  | smul z x hx ih =>
    rw [mul_smul_comm,show (z • x).comp (X-1)=z • x.comp (X-1) by
      simp only [smul_eq_C_mul,mul_comp,C_comp],mul_smul_comm,coordinate_smul,coordinate_smul,coordinate_smul,ih.1,ih.2]
    constructor <;> cases k <;> simp only [prev,coordinate_smul] <;> ring

lemma first_coordinates (P : ℤ[X]) : nc P 0=P.eval 0 ∧ nc P 1=P.eval 1-P.eval 0 := by
  induction P using Polynomial.induction_on with
  | C a =>
    have e (k : ℕ) : nc (C a) k = a * (if 0=k then 1 else 0) := by
      rw [← coordinate_basis,← coordinate_C_mul]; simp
    rw [e,e]; simp
  | add p q hp hq => simp [hp,hq]; ring
  | monomial n a h =>
    rw [pow_succ',←mul_assoc,mul_comm (C a),mul_assoc]
    rw [(coordinates_X _ 0).1,(coordinates_X _ 1).1]
    simp only [prev,h.1,h.2,eval_mul,eval_X];simp

lemma expand (P : ℤ[X]) (d : ℕ) (h : P.natDegree ≤ d) :
    (∑ i ∈ range (d+1), C (nc P i)*descPochhammer ℤ i) = P := by
  have hspan : P ∈ Submodule.span ℤ (fallingBasis '' Set.Iic d) := by
    change P ∈ Submodule.span ℤ ((fun i => fallingBasis i) '' Set.Iic d)
    simp only [basis_apply]
    change P ∈ Submodule.span ℤ (fallingSequence '' Set.Iic d)
    rw [fallingSequence.span_degreeLE (fun i _ => units i),mem_degreeLE]
    exact (degree_le_natDegree.trans (by exact_mod_cast h))
  have hsup := fallingBasis.repr_support_subset_of_mem_span _ hspan
  have hs : (fallingBasis.repr P).support ⊆ range (d+1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (hsup hi))
  have e := fallingBasis.linearCombination_repr P
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs _ (by simp)] at e
  simpa [nc,smul_eq_C_mul] using e
end
end OMA.S_mo_483753

namespace OMA.S_mo_483753
open Polynomial
noncomputable section

def signedRow (n : ℕ) : ℤ[X] := C ((-1:ℤ)^(weight n+1))*X*(row n).comp (-X)

lemma weight_bit (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    weight (n.bit b) = weight n + (if b then 1 else 0) := by
  unfold weight
  rw [Nat.bits_append_bit _ _ h]
  cases b <;> simp

lemma row_bit (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    row (n.bit b) = if b then X*row n else X*((row n).comp (X+1)-row n) := by
  unfold row
  rw [Nat.binaryRec_eq _ _ (Or.inr h)]

lemma entries_bit (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    entries (n.bit b) = if b then fun (k : ℕ) => (k:ℤ)*entries n k + entries n (k-1) else evenRow (entries n) := by
  unfold entries
  rw [Nat.binaryRec_eq _ _ (Or.inr h)]

lemma odd_identity (n : ℕ) : signedRow (n.bit true)=X*signedRow n := by
  simp only [signedRow,row_bit _ _ (fun _ => rfl),weight_bit _ _ (fun _ => rfl),
    ↓reduceIte,mul_comp,X_comp,pow_succ,map_mul,map_neg,map_one]
  ring

lemma even_identity (n : ℕ) (h : n ≠ 0) :
    (X-1)*signedRow (n.bit false) =
    (X-1)*(X*signedRow n) - X*(X*(signedRow n).comp (X-1)) := by
  have hc : (X + 1 : ℤ[X]).comp (-X) = (-X).comp (X-1) := by
    simp [add_comp,neg_comp];ring
  simp only [signedRow,row_bit _ _ (fun h' => (h h').elim),
    weight_bit _ _ (fun h' => (h h').elim),Bool.false_eq_true,↓reduceIte,
    add_zero,mul_comp,X_comp,sub_comp,comp_assoc,C_comp,hc]
  ring

lemma row_values (n : ℕ) : (row n).eval 0=0 ∧ (row n).eval (-1)=(-1:ℤ)^(weight n+1) := by
  induction n using Nat.binaryRec' with
  | zero => simp [row,weight]
  | bit b n h ih =>
    rw [row_bit _ _ h,weight_bit _ _ h]
    cases b <;> simp [eval_mul,eval_sub,eval_comp,eval_add,ih.1,ih.2,pow_succ]

lemma signedRow_values (n : ℕ) : (signedRow n).eval 0=0 ∧ (signedRow n).eval 1=1 := by
  simp only [signedRow,eval_mul,eval_C,eval_X,eval_comp,eval_neg,
    mul_zero,zero_mul,mul_one,(row_values n).2]
  rw [←mul_pow];simp

lemma degree_difference (p : ℤ[X]) : (X*(p.comp (X+1)-p)).natDegree ≤ p.natDegree := by
  have he : p.comp (X+1)=taylor 1 p := by simp [taylor_apply]
  rw [he]
  by_cases hz : taylor 1 p-p=0
  · simp [hz]
  have hp : p ≠ 0 := by rintro rfl; simp at hz
  have hlt := degree_sub_lt_right (degree_taylor p 1) hp (leadingCoeff_taylor (r:=1) (f:=p))
  have h' := natDegree_lt_natDegree hz hlt
  exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

lemma degree_bound (n : ℕ) : (signedRow n).natDegree ≤ weight n+2 := by
  have aux (m : ℕ) : (row m).natDegree ≤ weight m+1 := by
    induction m using Nat.binaryRec' with
    | zero => simp [row,weight]
    | bit b m h ih =>
      rw [row_bit _ _ h,weight_bit _ _ h]
      cases b
      · simpa using (degree_difference (row m)).trans ih
      · simp only [↓reduceIte]
        exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
  unfold signedRow
  have hd := aux n
  calc
    _ ≤ (C ((-1:ℤ)^(weight n+1))*X).natDegree+((row n).comp (-X)).natDegree := natDegree_mul_le
    _ ≤ _ := by
      rw [natDegree_comp]
      have h := natDegree_mul_le (p:=C ((-1:ℤ)^(weight n+1))) (q:=X)
      simp at h ⊢
      omega

end
end OMA.S_mo_483753

namespace OMA.S_mo_483753
open Polynomial
noncomputable section

lemma coordinate_X_sub_one (P : ℤ[X]) (k : ℕ) :
    nc ((X-1)*P) (k+1)=(k:ℤ)*nc P (k+1) + nc P k := by
  rw [sub_mul,one_mul,coordinate_sub,(coordinates_X P _).1]
  simp only [prev,Nat.cast_succ]
  ring

lemma even_cleared (n k : ℕ) (h : n ≠ 0) :
    nc (signedRow (n.bit false)) (k+1)+nc (signedRow n) (k+1) =
      ((k+2:ℤ)*nc (signedRow n) (k+2) + nc (signedRow n) (k+1) -
        nc (signedRow (n.bit false)) (k+2))*(k+1:ℤ) := by
  let p := signedRow n
  let q := signedRow (n.bit false)
  have hpoly : (X-1)*q = (X-1)*(X*p) - X*(X*p.comp (X-1)) := even_identity n h
  have he := congrArg (fun P => nc P (k+2)) hpoly
  change nc ((X-1)*q) (k+2)=nc ((X-1)*(X*p)-X*(X*p.comp (X-1))) (k+2) at he
  rw [coordinate_X_sub_one,coordinate_sub,coordinate_X_sub_one,(coordinates_X p (k+2)).1,(coordinates_X p (k+1)).1,
    (coordinates_X (X*p.comp (X-1)) (k+2)).1] at he
  simp only [prev,(coordinates_X p _).2,Nat.cast_succ] at he
  change nc q (k+1)+nc p (k+1) = ((k+2:ℤ)*nc p (k+2)+nc p (k+1)-nc q (k+2))*(k+1:ℤ)
  linarith only [he]

lemma even_coordinate (n k : ℕ) (h : n ≠ 0) :
    nc (signedRow (n.bit false)) (k+2) =
      (k+2:ℤ)*nc (signedRow n) (k+2) + nc (signedRow n) (k+1) -
      (nc (signedRow (n.bit false)) (k+1)+nc (signedRow n) (k+1))/(k+1:ℤ) := by
  rw [Int.ediv_eq_of_eq_mul_left (by omega : (k+1:ℤ) ≠ 0) (even_cleared n k h)]
  ring

lemma coordinates_eq (n : ℕ) : ∀ k, nc (signedRow n) k=entries n k := by
  induction n using Nat.binaryRec' with
  | zero =>
    have h : signedRow 0 = descPochhammer ℤ 2 + descPochhammer ℤ 1 := by
      simp [signedRow,weight,row,descPochhammer_succ_right];ring
    intro k
    rw [h,coordinate_add,coordinate_basis,coordinate_basis]
    simp only [entries,Nat.binaryRec_zero]
    split_ifs <;> omega
  | bit b n h ih =>
    cases b
    · intro k
      induction k with
      | zero =>
        rw [(first_coordinates _).1,(signedRow_values _).1,entries_bit _ _ h];rfl
      | succ k ihk =>
        cases k with
        | zero =>
          rw [(first_coordinates _).2,(signedRow_values _).1,(signedRow_values _).2,entries_bit _ _ h];rfl
        | succ k =>
          simp only [entries_bit false n h,Bool.false_eq_true,↓reduceIte] at ihk ⊢
          rw [evenRow,←ihk,←ih _,←ih _]
          exact even_coordinate n k (fun hn => by simpa using h hn)
    · intro k
      rw [odd_identity,entries_bit _ _ h,(coordinates_X _ _).1]
      cases k with
      | zero => simp [prev,←ih,(first_coordinates _).1,(signedRow_values _).1]
      | succ k => simp [prev,ih]

/-- The divisions in the displayed recurrence for the integer array A358612 are exact. -/
lemma exact_division (n k : ℕ) (h : n ≠ 0) :
    (k+1:ℤ) ∣ entries (n.bit false) (k+1)+entries n (k+1) := by
  simp only [←coordinates_eq]
  exact ⟨_,(even_cleared n k h).trans (mul_comm _ _)⟩

lemma extended_stirling_formula (n : ℕ) :
    (∑ k ∈ Finset.range (weight n+3), C (entries n k)*descPochhammer ℤ k)=signedRow n := by
  simpa only [coordinates_eq] using expand (signedRow n) (weight n+2) (degree_bound n)

end
end OMA.S_mo_483753

theorem OMA.solution : type_of% @OMA.S_mo_483753.main := OMA.S_mo_483753.extended_stirling_formula


