import OMAStatements.S_mo_495575

/-! Alternating convexity argument from #32368. The common estimate
k² ≤ 2^(k-2) handles both terminal errors. -/
namespace OMA.S_mo_495575
open Finset
/-- The two positive fractions with denominator offset c=0 and c=1. -/
def piece (k m c : ℕ) : ℚ := 1/((m:ℚ)*((k+c-m:ℕ):ℚ)^m)
def magnitude (k m : ℕ) : ℚ := piece k m 0 + piece k m 1
def partialSum (k t : ℕ) : ℚ := ∑ i ∈ range t,(-1:ℚ)^i*magnitude k (i+2)
lemma reciprocal_midpoint (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : a*c ≤ b^2) :
    2/b ≤ 1/a+1/c := by
  field_simp
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (a+c)),
    mul_nonneg (mul_pos ha hc).le (sq_nonneg (a-c))]

private lemma middle {m y : ℕ} (hm : 0 < m) (hy : 0 < y) :
    2/(((m:ℚ)+1)*((y:ℚ)+1)^(m+1)) ≤
      1/((m:ℚ)*((y:ℚ)+2)^m) + 1/(((m:ℚ)+2)*(y:ℚ)^(m+2)) := by
  apply reciprocal_midpoint <;> try positivity
  have h₁ : (m:ℚ)*((m:ℚ)+2) ≤ ((m:ℚ)+1)^2 := by nlinarith
  have h₂ : ((y:ℚ)+2)*(y:ℚ) ≤ ((y:ℚ)+1)^2 := by nlinarith
  calc
    _ = ((m:ℚ)*(m+2))*(((y:ℚ)+2)*y)^m*(y:ℚ)^2 := by rw [mul_pow,pow_add];ring
    _ ≤ ((m:ℚ)+1)^2*(((y:ℚ)+1)^2)^m*((y:ℚ)+1)^2 := by gcongr; linarith
    _ = _ := by rw [mul_pow,mul_assoc,←pow_succ,←pow_mul,←pow_mul,Nat.mul_comm 2 (m+1)]

lemma piece_convex (k m c : ℕ) (hm : 0 < m) (hk : m+2 < k) :
    2*piece k (m+1) c ≤ piece k m c + piece k (m+2) c := by
  let y := k+c-(m+2)
  have hy : 0 < y := by dsimp [y];omega
  have h := middle hm hy
  simpa only [piece,show k+c-m=y+2 by dsimp [y];omega,show k+c-(m+1)=y+1 by dsimp [y];omega,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_div_assoc',mul_one] using h
lemma magnitude_convex (k m : ℕ) (hm : 0 < m) (hk : m+2 < k) :
    2*magnitude k (m+1) ≤ magnitude k m+magnitude k (m+2) := by
  dsimp [magnitude]
  linarith only [piece_convex k m 0 hm hk,piece_convex k m 1 hm hk]

lemma magnitude_nonneg (k m : ℕ) : 0 ≤ magnitude k m := by unfold magnitude piece;positivity

lemma partialSum_succ (k t : ℕ) :
    partialSum k (t+1)=partialSum k t+(-1:ℚ)^t*magnitude k (t+2) := by simp [partialSum,sum_range_succ]

lemma odd_prefix (k s : ℕ) (hk : 2*s+4 < k) :
    magnitude k 2 - magnitude k 3 + (magnitude k 4 + magnitude k (2*s+4))/2 ≤ partialSum k (2*s+3) := by
  induction s with
  | zero => norm_num [partialSum,sum_range_succ]
  | succ s ih =>
    have cv := magnitude_convex k (2*s+4) (by omega) (by omega)
    have hh := ih (by omega)
    rw [show 2*(s+1)+3=(2*s+3+1)+1 by omega,partialSum_succ,partialSum_succ k (2*s+3)]
    rw [show (-1:ℚ)^(2*s+3) = -1 by rw [pow_add,pow_mul];norm_num,
      show (-1:ℚ)^(2*s+3+1) = 1 by rw [pow_add,pow_add,pow_mul];norm_num]
    convert_to magnitude k 2-magnitude k 3+(magnitude k 4+magnitude k (2*s+6))/2 ≤
      partialSum k (2*s+3)+(-1)*magnitude k (2*s+5)+1*magnitude k (2*s+6) using 2 <;>
      try congr 2 <;> try omega
    linarith only [cv,hh]
lemma square_bound (t : ℕ) : ((t+10:ℕ):ℚ)^2 ≤ (2:ℚ)^(t+8) := by
  induction t with
  | zero => norm_num
  | succ t h =>
    rw [show t+1+8=(t+8)+1 by omega,pow_succ (2:ℚ)]
    push_cast at h ⊢
    nlinarith [Nat.cast_nonneg (α:=ℚ) t,sq_nonneg (t:ℚ)]

lemma head_bound {k : ℕ} (hk : 10 ≤ k) :
    1/((k:ℚ)*(k-1)) + 1/((k:ℚ)^2*(k-1)) < magnitude k 2-magnitude k 3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [magnitude,piece]
  rw [show 10+t+0-2=t+8 by omega,show 10+t+1-2=t+9 by omega,show 10+t+0-3=t+7 by omega,
    show 10+t+1-3=t+8 by omega]
  push_cast
  have ht : 0 ≤ (t:ℚ) := Nat.cast_nonneg _
  rw [show (10:ℚ)+t-1=t+9 by ring]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

lemma tail_bounds {k : ℕ} (hk : 10 ≤ k) :
    magnitude k (k-1) = 1/((k:ℚ)-1) + 1/(((k:ℚ)-1)*(2:ℚ)^(k-1)) ∧
    magnitude k (k-2) ≤ 1/((k:ℚ)*(k-1)) ∧
    1/(((k:ℚ)-1)*(2:ℚ)^(k-1)) ≤ 1/((k:ℚ)^2*(k-1)) := by
  have hK : (10:ℚ) ≤ k := by exact_mod_cast hk
  have b0 : 0 < (k:ℚ)-1 := by linarith
  have b1 : 0 < (k:ℚ)-2 := by linarith
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hk
  have h2 : (k:ℚ)^2 ≤ (2:ℚ)^(k-2) := by
    convert square_bound t using 1 <;> congr 2 <;> omega
  refine ⟨?_,?_,?_⟩
  · simp only [magnitude,piece,show k+0-(k-1)=1 by omega,show k+1-(k-1)=2 by omega,
      Nat.cast_one,Nat.cast_ofNat,one_pow,mul_one,Nat.cast_sub (show 1 ≤ k by omega)]
  · have e : (k:ℚ)^2 ≤ (3:ℚ)^(k-2) := h2.trans (by gcongr; norm_num)
    simp only [magnitude,piece,show k+0-(k-2)=2 by omega,show k+1-(k-2)=3 by omega,
      Nat.cast_sub (show 2 ≤ k by omega),Nat.cast_ofNat]
    calc
      _ ≤ 1/(((k:ℚ)-2)*k^2)+1/(((k:ℚ)-2)*k^2) := by gcongr
      _ ≤ _ := by field_simp; nlinarith
  · rw [mul_comm ((k:ℚ)^2)]
    gcongr
    exact h2.trans (by gcongr <;> norm_num)

private lemma large {k : ℕ} (hk : 10 ≤ k) : (-1:ℚ)^(k-1)/k < partialSum k (k-2) := by
  let s := (k-6)/2
  have hshape : k=2*s+6 ∨ k=2*s+7 := by dsimp [s];omega
  have pref := odd_prefix k s (by omega)
  have hp : magnitude k 2-magnitude k 3 ≤ partialSum k (2*s+3) := by
    linarith [magnitude_nonneg k 4,magnitude_nonneg k (2*s+4)]
  obtain ⟨hend,hbefore,htiny⟩ := tail_bounds hk
  have head := head_bound hk
  have hp0 : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hK : (10:ℚ) ≤ k := by exact_mod_cast hk
  have hp1 : 0 < (k:ℚ)-1 := by linarith
  have hd : 1/((k:ℚ)-1) - 1/(k:ℚ) = 1/(k*(k-1:ℚ)) := by field_simp;ring
  have neg3 : (-1:ℚ)^(2*s+3) = -1 := by rw [pow_add,pow_mul];norm_num
  have pos4 : (-1:ℚ)^(2*s+4) = 1 := by rw [pow_add,pow_mul];norm_num
  rcases hshape with he|he
  · have hsign : (-1:ℚ)^(k-1) = -1 := by rw [show k-1=2*s+5 by omega,pow_add,pow_mul];norm_num
    rw [show k-2=(2*s+3)+1 by omega,partialSum_succ,neg3,show 2*s+3+2=k-1 by omega,hend,
      hsign]
    simp only [neg_one_mul]
    rw [neg_div]
    linarith only [hd,htiny,head,hp]
  · have hsign : (-1:ℚ)^(k-1) = 1 := by rw [show k-1=2*s+6 by omega,pow_add,pow_mul];norm_num
    rw [show k-2=(2*s+4)+1 by omega,partialSum_succ,pos4,
      show 2*s+4+2=k-1 by omega,hend,show 2*s+4=(2*s+3)+1 by omega,partialSum_succ,neg3,
      show 2*s+3+2=k-2 by omega,hsign]
    simp only [neg_one_mul,one_mul]
    have hn : 0 ≤ 1/((k:ℚ)^2*(k-1)) := by positivity
    have hnt : 0 ≤ 1/(((k:ℚ)-1)*(2:ℚ)^(k-1)) := by positivity
    linarith only [hd,hnt,hbefore,head,hp,hn,hK,hp0,hp1,
      show 0 < 1/((k:ℚ)*(k-1)) by positivity]

private lemma all_k (k : ℕ) (hk : 4 ≤ k) : (-1:ℚ)^(k-1)/k < partialSum k (k-2) := by
  by_cases h : 10 ≤ k
  · exact large h
  · interval_cases k <;> norm_num [partialSum,magnitude,piece,Finset.sum_range_succ]

end OMA.S_mo_495575
open OMA.S_mo_495575 Finset
theorem OMA.solution : type_of% @OMA.S_mo_495575.main := by
  intro k hk
  apply (all_k k hk).trans_le
  apply le_of_eq
  rw [sum_Ico_eq_sum_range,partialSum]
  apply sum_congr rfl
  intro l hl
  have h := mem_range.mp hl
  have h₂ : 2+l=l+2 := by omega
  rw [h₂,pow_add (-1:ℚ) l 2]
  norm_num only [neg_one_sq,mul_one]
  unfold magnitude piece
  rw [show k+0-(l+2)=k-(l+2) by omega,show k+1-(l+2)=k-(l+2)+1 by omega]
  ring
