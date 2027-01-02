import OMAStatements.S_oeis_a199837

open PowerSeries Finset
open Fin renaming cons → rowCons
open Fintype renaming piFinset → piF
open Finset renaming sum_congr → sumEq
namespace OMA.S_oeis_a199837


abbrev PSz := ℤ⟦X⟧

section ZeroSum


/-! ### Weighted chains -/

/-- Continuations of v of length L with R between consecutive entries, each entry u weighted by
f u. -/
def wch {α M : Type*} [CommSemiring M] (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (f : α → M) : ℕ → α → M
  | 0, _ => 1
  | L + 1, v => ∑ u ∈ s.filter (R v ·), f u * wch s R f L u

lemma sum_piFinset_cons {α M : Type*} [DecidableEq α] [AddCommMonoid M] (s : Finset α) {L : ℕ}
    (P : (Fin (L + 1) → α) → Prop) [DecidablePred P] (F : (Fin (L + 1) → α) → M) :
    ∑ x ∈ (piF λ _ : Fin (L + 1) ↦ s).filter P, F x =
      ∑ v ∈ s, ∑ y ∈ (piF λ _ : Fin L ↦ s).filter (λ y ↦ P (rowCons v y)),
        F (rowCons v y) := by
  simp_rw [sum_filter]
  rw [← sum_product']
  symm
  apply sum_nbij' (λ p : α × (Fin L → α) ↦ (rowCons p.1 p.2 : Fin (L+1) → α))
    (λ x ↦ (x 0,Fin.tail x))
  · rintro ⟨a,f⟩ h
    simpa [Fin.forall_fin_succ] using h
  · intro x h; simpa [Fin.forall_fin_succ,Fin.tail] using h
  · rintro ⟨a,f⟩ h; simp
  · intro x _; simp
  · intros; rfl

lemma chain_cons' {α : Type*} (R : α → α → Prop) {L : ℕ} (v : α) (y : Fin (L + 1) → α) :
    (∀ i : Fin (L + 1), R ((rowCons v y : Fin (L + 2) → α) i.castSucc)
      ((rowCons v y : Fin (L + 2) → α) i.succ)) ↔
      R v (y 0) ∧ ∀ i : Fin L, R (y i.castSucc) (y i.succ) := by
  simp [Fin.forall_fin_succ]

lemma prod_cons {α M : Type*} [CommMonoid M] (f : α → M) {L : ℕ} (v : α) (y : Fin L → α) :
    ∏ i, f ((rowCons v y : Fin (L + 1) → α) i) = f v * ∏ i, f (y i) := by
  simp [Fin.prod_univ_succ]

lemma wsum_from {α M : Type*} [DecidableEq α] [CommSemiring M] (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (f : α → M) :
    ∀ (L : ℕ) (v : α), ∑ y ∈ (piF λ _ : Fin L ↦ s).filter
      (λ y ↦ ∀ i : Fin L, R ((rowCons v y : Fin (L + 1) → α) i.castSucc)
        ((rowCons v y : Fin (L + 1) → α) i.succ)), ∏ i, f (y i) = wch s R f L v
  | 0, v => by
    rw [wch]
    simp
  | L + 1, v => by
    conv_rhs => rw [wch, sum_filter]
    rw [sum_piFinset_cons]
    refine sumEq rfl (λ w _ ↦ ?_)
    rw [filter_congr (λ z _ ↦ chain_cons' R v (rowCons w z))]
    simp only [Fin.cons_zero]
    rw [sumEq rfl (λ z _ ↦ prod_cons f w z)]
    by_cases hw : R v w <;> simp [hw,← wsum_from s R f L w,mul_sum]

lemma wsum_chain {α M : Type*} [DecidableEq α] [CommSemiring M] (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (f : α → M) (L : ℕ) :
    ∑ x ∈ (piF λ _ : Fin (L + 1) ↦ s).filter
      (λ x ↦ ∀ i : Fin L, R (x i.castSucc) (x i.succ)), ∏ i, f (x i) =
        ∑ v ∈ s, f v * wch s R f L v := by
  rw [sum_piFinset_cons]
  refine sumEq rfl (λ v _ ↦ ?_)
  rw [sumEq rfl (λ y _ ↦ prod_cons f v y), ← mul_sum, wsum_from]

/-! ### Classes: zero, positive, negative -/

/-! ### Counts as coefficients -/

lemma card_coeff {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) (w : ℤ → ℕ) (m : ℕ) :
    ((S.filter (λ x ↦ ∑ i, w (x i) = m)).card : ℤ) =
      coeff m (∑ x ∈ S, ∏ i, (X : PSz) ^ w (x i)) := by
  rw [card_filter, map_sum]
  push_cast
  refine sumEq rfl (λ x _ ↦ ?_)
  rw [prod_pow_eq_pow_sum, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

lemma zsum_iff {K n : ℕ} (x : Fin K → ℤ) (hx : ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n) :
    ∑ i, x i = 0 ↔ ∑ i, (x i + n).toNat = K * n := by
  have h : ((∑ i, (x i + n).toNat : ℕ) : ℤ) = ∑ i, x i + K * n := by
    push_cast
    rw [sumEq rfl (λ i _ ↦ Int.toNat_of_nonneg (by linarith [(hx i).1])),
      sum_add_distrib]
    simp
  lia

/-- The generating polynomial of 0..n-1. -/
noncomputable def Pn (n : ℕ) : PSz := ∑ j ∈ range n, X ^ j

/-! ### The coefficients -/

lemma coeff_Pn_pow (d n S : ℕ) :
    coeff S (Pn n ^ (d + 1)) = ∑ t ∈ range (d + 1 + 1), (-1) ^ t * ((d + 1).choose t : ℤ) *
      (if t * n ≤ S then ((d + (S - t * n)).choose d : ℤ) else 0) := by
  have hP : (1 - X) * Pn n = 1 - X ^ n := mul_neg_geom_sum X n
  have hG := mk_add_choose_mul_one_sub_pow_eq_one ℤ d
  have key : Pn n ^ (d + 1) =
      (mk λ k ↦ ((d + k).choose d : ℤ)) * (1 - X ^ n) ^ (d + 1) := by
    rw [← hP, mul_pow, ← mul_assoc, hG, one_mul]
  have hb : (1 - X ^ n : PSz) ^ (d + 1) =
      ∑ t ∈ range (d + 1 + 1), C ((-1) ^ t * ((d + 1).choose t : ℤ)) * X ^ (t * n) := by
    rw [sub_eq_neg_add, add_pow]
    refine sumEq rfl (λ t _ ↦ ?_)
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm n t, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [key, hb, mul_sum, map_sum]
  refine sumEq rfl (λ t _ ↦ ?_)
  rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow',coeff_mk]

lemma choose_div (N k : ℕ) :
    (N.choose k : ℚ) = (∏ i ∈ range k, ((N : ℚ) - i)) / k.factorial := by
  rw [eq_div_iff (by positivity), ← descPochhammer_eval_eq_prod_range,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,mul_comm]

/-! ### Conditions on the whole class pattern -/

/-! ### No two neighbors summing to zero -/

section
variable {M : Type*} [CommRing M]

/-- The constant part of the continuations of length L: alf 0 = 1, alf 1 = S, and
alf (L + 2) = alf (L + 1) S - alf L (m - 1) Y. -/
def alf (S Y m : M) : ℕ → M
  | 0 => 1
  | 1 => S
  | L + 2 => alf S Y m (L + 1) * S - alf S Y m L * (m - 1) * Y

/-- The coefficient of X^(n - v) in the continuations of length L from v. -/
def bet (S Y m : M) : ℕ → M
  | 0 => 0
  | L + 1 => -alf S Y m L

lemma alf_succ (S Y m : M) (L : ℕ) :
    alf S Y m (L + 1) = alf S Y m L * S + bet S Y m L * (m - 1) * Y := by
  cases L with
  | zero => simp [alf, bet]
  | succ L => rw [alf, bet]; ring

end

lemma sum_shift_Icc (n : ℕ) :
    ∑ u ∈ Icc (-(n : ℤ)) n, (X : PSz) ^ (u + n).toNat = Pn (2 * n + 1) := by
  rw [Pn]
  apply sum_nbij' (λ u : ℤ ↦ (u + n).toNat) (λ j : ℕ ↦ (j : ℤ) - n)
  all_goals intros; simp_all <;> lia

lemma pair_pow (n : ℕ) (u : ℤ) (hu : u ∈ Icc (-(n : ℤ)) n) :
    (X : PSz) ^ (u + n).toNat * X ^ (-u + n).toNat = X ^ (2 * n) := by
  rw [← pow_add]
  congr 1
  simp only [mem_Icc] at hu
  lia

/-- The continuations of length L from v with no two neighbors summing to zero. -/
lemma wch_ns (n : ℕ) : ∀ (L : ℕ) (v : ℤ), v ∈ Icc (-(n : ℤ)) n →
    wch (Icc (-(n : ℤ)) n) (λ v u ↦ v + u ≠ 0) (λ u ↦ (X : PSz) ^ (u + n).toNat) L v =
      alf (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) L +
        bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) L * X ^ (-v + n).toNat
  | 0, v, _ => by simp [wch, alf, bet]
  | L + 1, v, hv => by
    set S := Pn (2 * n + 1)
    set Y : PSz := X ^ (2 * n)
    set m : PSz := ((2 * n + 1 : ℕ) : PSz)
    have hmem : -v ∈ Icc (-(n : ℤ)) n := by
      simp only [mem_Icc] at hv ⊢
      lia
    have hfilter : (Icc (-(n : ℤ)) n).filter (λ u ↦ v + u ≠ 0) =
        (Icc (-(n : ℤ)) n).erase (-v) := by
      ext u
      simp only [mem_filter,mem_erase,mem_Icc]
      omega
    rw [wch, hfilter, sum_erase_eq_sub hmem]
    rw [sumEq rfl (λ u hu ↦ by rw [wch_ns n L u hu]), wch_ns n L (-v) hmem]
    have hP : ∑ u ∈ Icc (-(n : ℤ)) n, (X : PSz) ^ (u + n).toNat * X ^ (-u + n).toNat =
        m * Y := by
      rw [sumEq rfl (λ u hu ↦ pair_pow n u hu), sum_const, Int.card_Icc,
        nsmul_eq_mul]
      congr 1
      congr 1
      lia
    have hv2 : (X : PSz) ^ (-v + n).toNat * X ^ (- -v + n).toNat = Y := by
      rw [neg_neg, mul_comm]
      exact pair_pow n v hv
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [sum_shift_Icc, show ∑ u ∈ Icc (-(n : ℤ)) n,
        (X : PSz) ^ (u + n).toNat * (bet S Y m L * X ^ (-u + n).toNat) =
          bet S Y m L * (m * Y) by
      rw [← hP, mul_sum]
      refine sumEq rfl (λ u _ ↦ by ring)]
    rw [alf_succ, bet]
    linear_combination -(bet S Y m L) * hv2

/-- The zero-sum arrays in -n..n with no two neighbors summing to zero, as a coefficient. -/
lemma count_ns (K n : ℕ) :
    ((((piF λ _ : Fin (K + 1) ↦ Icc (-(n : ℤ)) n).filter
      (λ x ↦ ∀ i : Fin K, x i.castSucc + x i.succ ≠ 0)).filter
        (λ x ↦ ∑ i, (x i + (n : ℤ)).toNat = (K + 1) * n)).card : ℤ) =
      coeff ((K + 1) * n)
        (alf (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) K * Pn (2 * n + 1) +
          bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) K *
            ((2 * n + 1 : ℕ) : PSz) * X ^ (2 * n)) := by
  rw [card_coeff _ (λ u : ℤ ↦ (u + n).toNat),
    wsum_chain (Icc (-(n : ℤ)) n) (λ v u ↦ v + u ≠ 0)
      (λ u ↦ (X : PSz) ^ (u + n).toNat) K]
  rw [sumEq rfl (λ v hv ↦ by rw [wch_ns n K v hv])]
  congr 1
  have h2 : ∑ u ∈ Icc (-(n : ℤ)) n, (X : PSz) ^ (u + n).toNat *
      (bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) K * X ^ (-u + n).toNat) =
        bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) K *
          ((2 * n + 1 : ℕ) : PSz) * X ^ (2 * n) := by
    rw [sumEq rfl (λ u hu ↦ by rw [mul_left_comm, pair_pow n u hu]),
      sum_const, Int.card_Icc, nsmul_eq_mul,
      show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by lia]
    ring
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, sum_shift_Icc, h2]
  ring

lemma coeff_ns_mono (a b K n : ℕ) (h : a + 2 * b = K) :
    coeff (K * n) (Pn (2 * n + 1) ^ a * (X ^ (2 * n)) ^ b) = coeff (a * n) (Pn (2 * n + 1) ^ a) := by
  rw [← pow_mul, mul_comm (Pn (2 * n + 1) ^ a), coeff_X_pow_mul', if_pos (by rw [← h]; nlinarith)]
  rw [← h,add_mul,mul_right_comm 2 b n,Nat.add_sub_cancel]

lemma coeff_intCast_mul (k : ℕ) (c : ℤ) (F : PSz) :
    coeff k ((c : PSz) * F) = c * coeff k F := by
  rw [← map_intCast (C (R := ℤ)) c, coeff_C_mul, Int.cast_id]

/-- The zero-sum a-tuples in -n..n, by inclusion-exclusion. -/
lemma Nz_closed (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ((coeff (a * n) (Pn (2 * n + 1) ^ a) : ℤ) : ℚ) = ∑ t ∈ range ((a + 1) / 2),
      (-1) ^ t * (a.choose t : ℚ) * (((a - 2 * t) * n + (a - 1 - t)).choose (a - 1) : ℚ) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by lia⟩
  rw [coeff_Pn_pow d (2 * n + 1) _]
  have hsplit : range (d + 1 + 1) =
      range ((d + 1 + 1) / 2) ∪ Ico ((d + 1 + 1) / 2) (d + 1 + 1) := by
    rw [range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) (by lia)]
  have hdisj : Disjoint (range ((d + 1 + 1) / 2)) (Ico ((d + 1 + 1) / 2) (d + 1 + 1)) := by
    rw [range_eq_Ico]
    exact Ico_disjoint_Ico_consecutive 0 _ _
  rw [hsplit, sum_union hdisj]
  rw [sum_eq_zero (s := Ico ((d + 1 + 1) / 2) (d + 1 + 1)) (λ t ht ↦ by
    rw [mem_Ico] at ht
    have h1 : (d + 1) * n ≤ 2 * t * n := Nat.mul_le_mul_right n (by lia)
    rw [if_neg (by nlinarith), mul_zero])]
  push_cast
  rw [add_zero]
  refine sumEq rfl (λ t ht ↦ ?_)
  rw [mem_range] at ht
  have e1 : (d + 1 - 2 * t) * n = (d + 1) * n - 2 * t * n := Nat.sub_mul _ _ _
  have e2 : 2 * t * n ≤ (d + 1) * n := Nat.mul_le_mul_right n (by lia)
  have e3 : t * (2 * n + 1) = 2 * t * n + t := by ring
  by_cases h : t * (2 * n + 1) ≤ (d + 1) * n
  · rw [if_pos h, show d + ((d + 1) * n - t * (2 * n + 1)) = (d + 1 - 2 * t) * n + (d + 1 - 1 - t) by
      lia, show d + 1 - 1 = d by lia]
  · have hz : ((d + 1 - 2 * t) * n + (d - t)).choose d = 0 :=
      Nat.choose_eq_zero_of_lt (by lia)
    rw [if_neg h, hz]
    push_cast
    ring

end ZeroSum

/-- The count as a coefficient: S = 1 + X + ... + X^(2n), Y = X^(2n), m = 2n + 1. -/
lemma a_coeff (n : ℕ) :
    (a n : ℤ) = coeff ((7 + 1) * n) (alf (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) 7 * Pn (2 * n + 1) +
      bet (Pn (2 * n + 1)) (X ^ (2 * n)) ((2 * n + 1 : ℕ) : PSz) 7 * ((2 * n + 1 : ℕ) : PSz) * X ^ (2 * n)) := by
  rw [← count_ns 7 n]
  unfold a arrays
  congr 2
  ext x
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨hx, hs, hc⟩
    exact ⟨⟨hx, hc⟩, (zsum_iff x hx).1 hs⟩
  · rintro ⟨⟨hx, hc⟩, hs⟩
    exact ⟨hx, (zsum_iff x hx).2 hs, hc⟩

/-- The generating function as a polynomial in S, Y and m. -/
lemma pattern {M : Type*} [CommRing M] (S Y : M) (m : ℕ) : alf S Y m 7 * S
    + bet S Y m 7 * m * Y = ((-(m:ℤ) + 3*(m:ℤ)^2 - 3*(m:ℤ)^3 + (m:ℤ)^4 : ℤ) : M) * (S ^ 0 * Y ^ 4) +
    ((4 - 18*(m:ℤ) + 24*(m:ℤ)^2 - 10*(m:ℤ)^3 : ℤ) : M) * (S ^ 2 * Y ^ 3) +
    ((10 - 25*(m:ℤ) + 15*(m:ℤ)^2 : ℤ) : M) * (S ^ 4 * Y ^ 2) +
    ((6 - 7*(m:ℤ) : ℤ) : M) * (S ^ 6 * Y ^ 1) +
    ((1 : ℤ) : M) * (S ^ 8 * Y ^ 0) := by
  simp only [alf,bet]
  push_cast
  ring

lemma poly (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = 19328 / 315 * (n : ℚ) ^ 7
    - 1424 / 45 * (n : ℚ) ^ 6 + 704 / 45 * (n : ℚ) ^ 5 - 112 / 9 * (n : ℚ) ^ 4
    - 124 / 45 * (n : ℚ) ^ 3 + 229 / 45 * (n : ℚ) ^ 2 - 131 / 105 * (n : ℚ) := by
  have h := a_coeff n
  rw [pattern] at h
  simp only [map_add, coeff_intCast_mul] at h
  simp (disch := lia) only [coeff_ns_mono] at h
  simp only [zero_mul, pow_zero, coeff_one, if_true] at h
  rw [show (a n:ℚ) = ((a n:ℤ):ℚ) by norm_cast,h]
  push_cast
  simp (disch := lia) only [Nz_closed, sum_range_succ, sum_range_zero,
    zero_add, choose_div, prod_range_succ, prod_range_zero, Nat.factorial]
  push_cast
  ring

lemma recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  qify
  simp (disch := lia) only [poly,Nat.cast_sub,Nat.cast_ofNat]
  ring

end OMA.S_oeis_a199837

open OMA.S_oeis_a199837 in
theorem OMA.solution : type_of% @OMA.S_oeis_a199837.main := by
  refine ⟨?_,recurrence⟩
  have hp := poly
  have hr := recurrence
  generalize a = f at hp hr ⊢
  ring_nf
  ext n
  simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
      coeff_X_pow,coeff_X,coeff_mk]
  rcases Nat.lt_or_ge n 9 with hn|hn
  · interval_cases n <;> simp <;> qify <;>
      simp (disch := decide) only [hp] <;> norm_num
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := lia) only [if_pos,if_neg,coeff_succ_mul_X,coeff_mk]
    have h := hr (m+9) (by lia)
    rw [show m+9-1=m+8 by lia] at h
    linear_combination h
