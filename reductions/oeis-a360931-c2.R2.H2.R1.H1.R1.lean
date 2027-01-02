import OMAReductions.R_oeis_a360931_c2_R2_H2_R1

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931
-- The parent charging argument uses the orbit of @PythonProgrammer77
-- and @samyycX. The counting arguments here need only the prefix set.

/-!
A terminal interval test for the static estimate of A360931.

Write S for the first T = 2n labels, r for the number at most T, and
q for the number in (r,T]. The arithmetic input H1 concerns an arbitrary
finite set. A long enough interval with very few occupied positions
limits the number of composite labels with a completely occupied residue
class modulo their least prime factor. No ordering assumption is involved.

The three sequence inputs use only counts of labels in intervals.
H2 is a lower bound for T-r, H3 bounds q, and H4 bounds the distant tail.
In particular none of them tests a residue class or counts even labels.
The last theorem uses the fact that there are exactly q omissions in
[1,r] to control the contribution to the parity discrepancy.
-/

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1
open Finset OMA.S_oeis_a360931_c2

/-- A sieve estimate for arbitrary finite sets with a sparsely
occupied terminal interval. The two sets may be unrelated. -/
def H1 : Prop :=
  ∀ a k : ℕ, 1 ≤ a → 1 ≤ k →
    ∃ b : ℕ, ∀ N ≥ b, ∀ L : ℕ, 1 ≤ L →
      (N:ℝ) ≤ a*((N-L:ℕ):ℝ)*Real.log (N+1:ℕ) →
      ∀ S C : Finset ℕ,
        ((Ioc L N ∩ S).card:ℝ)*Real.log (N+1:ℕ)^2 ≤ a*(N:ℝ) →
        (∀ x ∈ C, 2 ≤ x ∧ x ≤ a*N ∧ ¬ x.Prime ∧
          ∃ u < x.minFac, ∀ m ∈ Icc 2 N, m % x.minFac = u → m ∈ S) →
        (k:ℝ)*C.card * Real.log (N+1:ℕ) ≤ N

/-- A deficit at the scale of the prime count. -/
def H2 : Prop :=
  ∃ A b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let S := (range T).image (fun i => a (i+1))
    let r := (S.filter fun x => x ≤ T).card
    (T:ℝ) ≤ A*((T-r:ℕ):ℝ)*Real.log (T+1:ℕ)

/-- Few early labels occupy the interval between the rank r and T. -/
def H3 : Prop :=
  ∃ A b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let S := (range T).image (fun i => a (i+1))
    let r := (S.filter fun x => x ≤ T).card
    ((Ioc r T ∩ S).card:ℝ)*Real.log (T+1:ℕ)^2 ≤ A*(T:ℝ)

/-- A bound on labels above some fixed multiple of the prefix length. -/
def H4 : Prop :=
  ∃ A b : ℕ, ∀ n ≥ b,
    let T := 2*n
    let S := (range T).image (fun i => a (i+1))
    2048*((S.filter fun x => A*T < x).card:ℝ)*Real.log (T+1:ℕ) ≤ T

theorem pair_budget (W : Finset ℕ) (pred : ℕ → Prop) [DecidablePred pred]
    (j : ℕ) (hj : j ≤ 1) (h : ∀ i, pred (2*i+j+1)) :
    W.card ≤ 2 * (W.filter pred).card + 2*(W \ Icc 1 W.card).card + 1 := by
  let U := (range (W.card/2)).image (fun i => 2*i+j+1)
  have uc : U.card = W.card/2 := by
    unfold U
    rw [card_image_of_injective _ (by intro x y he; dsimp only at he; omega),card_range]
  have sub : U ⊆ (W.filter pred) ∪ (Icc 1 W.card \ W) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases he : 2*i+j+1 ∈ W
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h i⟩)
    have := mem_range.mp hi
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have ce : (Icc 1 W.card \ W).card = (W \ Icc 1 W.card).card := by
    rw [card_sdiff,card_sdiff,inter_comm]
    simp
  omega

theorem log_start (z : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ N ≥ n, z < Real.log (N+1:ℕ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp z)
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  intro N hn
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  exact hm.trans_le (by exact_mod_cast (show m ≤ N+1 by omega))

/-- The two logarithm conventions used by the sieve and the parent. -/
theorem compare_logs {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1:ℕ):ℝ) ≤ 2 * Real.log (2*n+1:ℕ) := by
  let m := Nat.log 2 n + 1
  have hm : 2^m ≤ 2*n+1 := by
    rw [show m = Nat.log 2 n + 1 from rfl, pow_succ]
    have h := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    omega
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^m)
    (by exact_mod_cast hm : (2:ℝ)^m ≤ ((2*n+1:ℕ):ℝ))
  rw [Real.log_pow] at hl
  have ht : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    linarith
  change (m:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)]

theorem log_square (N : ℕ) :
    Real.log (N+1:ℕ)^2 ≤ 4*(N:ℝ) := by
  let x := ((N+1:ℕ):ℝ)
  have h : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ N+1 by omega)
  have hx : 0 < x := by linarith
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hs
  have hs' := Real.sq_sqrt hx.le
  have hsq : (Real.log x/2+1)^2 ≤ Real.sqrt x ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg h]) (by linarith) 2
  change Real.log x ^ 2 ≤ _
  have he : x = (N:ℝ)+1 := by simp [x]
  nlinarith [Real.log_nonneg h]

theorem small_window {N A q : ℕ} (l : ℝ)
    (hl : 2048*(2*(A:ℝ)+4) ≤ l) (hl' : l^2 ≤ 4*(N:ℝ))
    (hq : (q:ℝ)*l^2 ≤ A*(N:ℝ)) :
    2048*((2*q+1:ℕ):ℝ)*l ≤ N := by
  have hpos : 0 < l := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ hpos
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

theorem allowance {n b c d : ℕ} (hn : 1 ≤ n) (l : ℝ)
    (he : l = Real.log (2*n+1:ℕ))
    (hb : 2048*(b:ℝ)*l ≤ ((2*n:ℕ):ℝ))
    (hc : 2048*(c:ℝ)*l ≤ ((2*n:ℕ):ℝ))
    (hd : 2048*(d:ℝ)*l ≤ ((2*n:ℕ):ℝ)) :
    b+c+d ≤ n / (128*(Nat.log 2 n + 1)) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  suffices h : ((b+c+d:ℕ):ℝ) * (128*((Nat.log 2 n + 1:ℕ):ℝ)) ≤ (n:ℝ) by
    exact_mod_cast h
  have hm := compare_logs hn
  rw [← he] at hm
  have hl := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (b+c+d))
  push_cast at hb hc hd hl ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) n]

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a360931_c2_R2_H2_R1.H1 := by
  rintro hsieve ⟨A₂,b₂,h₂⟩ ⟨A₃,b₃,h₃⟩ ⟨A₄,b₄,h₄⟩
  let A := A₂+A₃+A₄+1
  obtain ⟨b₀,hb⟩ := hsieve A 2048 (by unfold A; omega) (by norm_num)
  obtain ⟨b₁,_,hl⟩ := log_start (2048*(2*(A:ℝ)+4))
  obtain ⟨_,pos,_,_,h0,_⟩ := OMA.R_oeis_a360931_c2_R2_H2_R1.orbit_facts
  refine ⟨b₀+b₁+b₂+b₃+b₄+1,?_⟩
  intro n hn f T S W C
  let l := Real.log (T+1:ℕ)
  let q := (Ioc W.card T ∩ S).card
  let U := C.filter fun x => x ≤ A*T
  let V := S.filter fun x => A₄*T < x
  have ht : 2 ≤ T := by unfold T; omega
  have hw : 1 ≤ W.card := by
    have hi : f 0 ∈ W := mem_filter.mpr
      ⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩,h0.le.trans ht⟩
    exact card_pos.mpr ⟨_,hi⟩
  have hs : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pos i
  have hlog : 2048*(2*(A:ℝ)+4) ≤ l := (hl T (by unfold T; omega)).le
  have hp : 0 < l := lt_of_lt_of_le (by positivity) hlog
  have hgap : (T:ℝ) ≤ A*((T-W.card:ℕ):ℝ)*l := by
    have h : (T:ℝ) ≤ A₂*((T-W.card:ℕ):ℝ)*l := h₂ n (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show A₂ ≤ A by unfold A; omega))
        (by positivity)) hp.le)
  have hq : (q:ℝ)*l^2 ≤ A*(T:ℝ) := by
    have h : (q:ℝ)*l^2 ≤ A₃*(T:ℝ) := h₃ n (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show A₃ ≤ A by unfold A; omega)) (by positivity))
  have hv : 2048*(V.card:ℝ)*l ≤ T := h₄ n (by omega)
  have hu : 2048*(U.card:ℝ)*l ≤ T := by
    have h := hb T (by unfold T; omega) W.card hw hgap S U hq
    have h' : (↑(2048:ℕ):ℝ) * U.card * l ≤ T := by
      apply h
      intro x hx
      obtain ⟨hm,hx⟩ := mem_filter.mp hx
      obtain ⟨hS,hx'⟩ := mem_filter.mp hm
      exact ⟨hs x hS,hx,hx'⟩
    norm_num at h'
    exact h'
  have hsum : 2*q+1+U.card+V.card ≤ n / (128*(Nat.log 2 n + 1)) :=
    allowance (by omega) l rfl (small_window l hlog (log_square T) hq) hu hv
  have hC : C.card ≤ U.card + V.card := by
    refine (card_le_card (show C ⊆ U ∪ V from ?_)).trans (card_union_le _ _)
    intro x hx
    by_cases hx' : x ≤ A*T
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hx'⟩)
    have hle := Nat.mul_le_mul_right T (show A₄ ≤ A by unfold A; omega)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,by omega⟩)
  have he : Ioc W.card T ∩ S = W \ Icc 1 W.card := by
    ext x
    simp only [mem_sdiff,mem_inter,mem_Ioc,mem_Icc,W,mem_filter]
    constructor
    · rintro ⟨⟨hl,hu⟩,hm⟩
      exact ⟨⟨hm,hu⟩,fun h => (not_le.mpr hl) h.2⟩
    · rintro ⟨⟨hm,hu⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun h => hn ⟨Nat.le_of_succ_le (hs _ hm),h⟩),hu⟩,hm⟩
  have hpar := pair_budget W Even 1 le_rfl (fun i => ⟨i+1,by omega⟩)
  rw [← he] at hpar
  unfold q at hsum
  omega

end OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1
