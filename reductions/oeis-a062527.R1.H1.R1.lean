import OMAReductions.R_oeis_a062527_R1
import Mathlib

/-! Local separation for collisions in Pascal's triangle.

H1 sandwiches a secant between endpoint slopes using exact binomial ratios.
H2 uses integrality of the determinant of two successive secants. Together
they force a fourth-power separation for three distinct entries. H3 compares the
two exponential scales. H4 is the
remaining pairwise distance estimate in the interior, motivated by Proposition
1.9 of Matomäki, Radziwiłł, Shao, Tao and Teräväinen (arXiv:2106.03335). -/

open OMA.R_oeis_a062527_R1

namespace OMA.R_oeis_a062527_R1_H1_R1

def H1 : Prop := ∀ (r j n k : ℕ), 0 < j → j < k → 2*k ≤ n → n ≤ r → r.choose j = n.choose k →
    let A := fun (x y : ℕ) => Real.log (x : ℝ) - Real.log ((x-y : ℕ) : ℝ)
    let B := fun (x y : ℕ) => Real.log ((x-y : ℕ) : ℝ) - Real.log (y : ℝ)
    n < r ∧ ((r-n : ℕ) : ℝ) * A r j < ((k-j : ℕ) : ℝ) * B r j ∧
    ((k-j : ℕ) : ℝ) * B n k < ((r-n : ℕ) : ℝ) * A n k

def H2 : Prop := ∀ (d e f g j : ℕ) (A B : ℝ), 0 < e → 0 < g → 0 < A →
    1/2 ≤ A+B →
    let G : ℝ := d+e+f+g
    0 < d*A-e*B → 0 < g*B-f*A →
    (d*A-e*B)*j ≤ 2*G^2 → (g*B-f*A)*j ≤ 2*G^2 →
    (j : ℝ) ≤ 4*G^4

def H3 : Prop := ∀ x : ℝ, 8^20 ≤ x →
    Real.exp (x ^ ((7:ℝ)/10)) ≤ Real.exp (x ^ ((3:ℝ)/4)) ∧
    4 * (Real.exp (x ^ ((7:ℝ)/10)))^4 < Real.exp (x ^ ((3:ℝ)/4))

def H4 : Prop := ∃ R : ℕ, ∀ (r j n k : ℕ), R ≤ r → 5 ≤ j → j < k → 2*j ≤ r → 2*k ≤ n →
    n < r → r.choose j = n.choose k →
    let D := Real.exp (Real.log (r:ℝ) ^ ((7:ℝ)/10))
    D ≤ j → ((r-n+(k-j):ℕ):ℝ) ≤ D

open Real

lemma range_log (i x y : ℕ) (hi : 0 < i) (hx : i ≤ x) (hy : i ≤ y) :
    (log (x:ℝ) - log (y:ℝ)) * i ≤ ((x-y:ℕ) : ℝ) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hi.trans_le hx
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hi.trans_le hy
  rcases le_total y x with h | h
  · have hlog := log_le_sub_one_of_pos (div_pos hx' hy')
    rw [log_div hx'.ne' hy'.ne'] at hlog
    have ht := (le_div_iff₀ hy').mp (show log (x:ℝ) - log (y:ℝ) + 1 ≤ x / (y:ℝ) by linarith)
    rw [Nat.cast_sub h]
    have ha := log_le_log hy' (show (y:ℝ) ≤ x by exact_mod_cast h)
    linarith [mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ y by exact_mod_cast hy) (sub_nonneg.mpr ha)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (log_le_log hx' (by exact_mod_cast h))) (by positivity)

lemma vary (r j n k i : ℕ) (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) (hk : 2*k ≤ n)
    (hn : n ≤ r) (G : ℝ) (hG : ((r-n+(k-j):ℕ):ℝ) ≤ G) :
    ((log (n:ℝ) - log ((n-k:ℕ):ℝ)) - (log (r:ℝ) - log ((r-j:ℕ):ℝ))) * i ≤ 2*G ∧
    ((log ((r-j:ℕ):ℝ) - log (j:ℝ)) - (log ((n-k:ℕ):ℝ) - log (k:ℝ))) * i ≤ 2*G := by
  have h1 := range_log i n r hi (by omega) (by omega)
  have h2 := range_log i (r-j) (n-k) hi (by omega) (by omega)
  have h3 := range_log i k j hi (by omega) (by omega)
  rw [Nat.sub_eq_zero_of_le hn, Nat.cast_zero] at h1
  rw [show (r-j)-(n-k) = r-n+(k-j) by omega] at h2
  rw [Nat.cast_add] at h2 hG
  constructor <;> linarith [(show (0 : ℝ) ≤ ((r-n:ℕ):ℝ) by positivity),
    (show (0 : ℝ) ≤ ((k-j:ℕ):ℝ) by positivity)]

lemma err_bound (d e j : ℕ) (A B X Y G : ℝ) (hG : 0 ≤ G) (hs : (d:ℝ)+e ≤ G)
    (h : d*X < e*Y) (hA : (A-X)*j ≤ 2*G) (hB : (Y-B)*j ≤ 2*G) :
    (d*A-e*B)*j ≤ 2*G^2 := by
  linarith [mul_le_mul_of_nonneg_left hA (show (0:ℝ) ≤ d by positivity),
    mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ e by positivity),
    mul_le_mul_of_nonneg_right hs hG, mul_le_mul_of_nonneg_right h.le
      (show (0:ℝ) ≤ j by positivity)]

lemma rows {r j n k : ℕ} (hj : 0 < j) (hjr : 2*j ≤ r)
    (hjk : j < k) (hk : 2*k ≤ n) (he : r.choose j = n.choose k) : n ≤ r := by
  by_contra! h
  exact (increasing_row hj (by omega) h).not_ge
    ((row_monotone hjk.le (by omega)).trans he.ge)

set_option maxHeartbeats 900000 in
lemma triple_gap (hs : H1) (hd : H2) (r i n j t k : ℕ)
    (hi : 0 < i) (hir : 2*i ≤ r) (hij : i < j) (hjn : 2*j ≤ n) (hjk : j < k)
    (hkt : 2*k ≤ t) (he : r.choose i = n.choose j) (he' : n.choose j = t.choose k) :
    i ≤ 4 * (r-t+(k-i))^4 := by
  obtain ⟨hnr,hl,hu⟩ := hs r i n j hi hij hjn (rows hi hir hij hjn he) he
  obtain ⟨htn,hv,hw⟩ := hs n j t k (by omega) hjk hkt (rows (by omega) hjn hjk hkt he') he'
  let A := log (n:ℝ) - log ((n-j:ℕ):ℝ)
  let B := log ((n-j:ℕ):ℝ) - log (j:ℝ)
  let G : ℝ := ((r-n:ℕ):ℝ) + ((j-i:ℕ):ℝ) + ((n-t:ℕ):ℝ) + ((k-j:ℕ):ℝ)
  have hG : 0 ≤ G := by unfold G; positivity
  have hG1 : ((r-n:ℕ):ℝ)+((j-i:ℕ):ℝ) ≤ G := by
    unfold G
    linarith [(show (0:ℝ) ≤ ((n-t:ℕ):ℝ) by positivity),
      (show (0:ℝ) ≤ ((k-j:ℕ):ℝ) by positivity)]
  have hG2 : ((n-t:ℕ):ℝ)+((k-j:ℕ):ℝ) ≤ G := by
    unfold G
    linarith [(show (0:ℝ) ≤ ((r-n:ℕ):ℝ) by positivity),
      (show (0:ℝ) ≤ ((j-i:ℕ):ℝ) by positivity)]
  have v1 := vary r i n j i hi le_rfl hij.le hjn hnr.le G (by rw [Nat.cast_add]; exact hG1)
  have v2 := vary n j t k i hi hij.le hjk.le hkt htn.le G (by rw [Nat.cast_add]; exact hG2)
  have hj0 : 0 < j := by omega
  have hA : 0 < A := sub_pos.mpr (log_lt_log
    (by exact_mod_cast (show 0 < n-j by omega)) (by exact_mod_cast (show n-j < n by omega)))
  have hAB : 1/2 ≤ A+B := by
    have hx := log_le_log (show 0 < (2:ℝ)*j by positivity)
      (show (2:ℝ)*j ≤ n by exact_mod_cast hjn)
    rw [log_mul (by norm_num) (by positivity)] at hx
    unfold A B
    linarith [log_two_gt_d9]
  have hbound : (i:ℝ) ≤ 4*G^4 := hd (r-n) (j-i) (n-t) (k-j) i A B
    (by omega) (by omega) hA hAB (sub_pos.mpr hu) (sub_pos.mpr hv)
    (err_bound _ _ _ _ _ _ _ G hG hG1 hl v1.1 v1.2)
    (err_bound _ _ _ _ _ _ _ G hG (by rw [add_comm]; exact hG2) hw v2.2 v2.1)
  have htotal : G = ((r-t+(k-i):ℕ):ℝ) := by
    unfold G
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
  rw [htotal] at hbound
  exact_mod_cast hbound

lemma increasing_three (s : Finset ℕ) (h : 2 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, i < j ∧ j < k := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
  rcases lt_or_gt_of_ne hab with h | h
  · by_cases h' : b < c
    · exact ⟨a,ha,b,hb,c,hc,h,h'⟩
    by_cases h'' : a < c
    · exact ⟨a,ha,c,hc,b,hb,h'',by omega⟩
    exact ⟨c,hc,a,ha,b,hb,by omega,h⟩
  · by_cases h' : a < c
    · exact ⟨b,hb,a,ha,c,hc,h,h'⟩
    by_cases h'' : b < c
    · exact ⟨b,hb,c,hc,a,ha,h'',by omega⟩
    exact ⟨c,hc,b,hb,a,ha,by omega,h⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a062527_R1.H1 := by
  rintro h1 h2 h3 ⟨R,near⟩
  obtain ⟨T,hT⟩ := exists_nat_gt (Real.exp (8^20))
  let M := 2 ^ max T R
  refine ⟨max M 2, ?_⟩
  intro m hm _ s hs
  by_cases large : M ≤ m
  · apply le_trans _ (le_max_right M 2)
    by_contra! hc
    obtain ⟨i,hi,j,hj,k,hk,hij,hjk⟩ := increasing_three s hc
    obtain ⟨hi5,r,hir,ei,xi⟩ := hs i hi
    obtain ⟨_,n,hjn,ej,_⟩ := hs j hj
    obtain ⟨_,t,hkt,ek,_⟩ := hs k hk
    have hsep := triple_gap h1 h2 r i n j t k (by omega) hir hij hjn hjk hkt
      (ei.trans ej.symm) (ej.trans ek.symm)
    have hik := hij.trans hjk
    have ht := rows (by omega) hir hik hkt (ei.trans ek.symm)
    have htr := (h1 r i t k (by omega) hik hkt ht (ei.trans ek.symm)).1
    have hrow : max T R ≤ r := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact large.trans (ei.ge.trans (Nat.choose_le_two_pow r i))
    have hlog : (8:ℝ)^20 ≤ log (r:ℝ) := by
      have hT' : (T:ℝ) ≤ r := by exact_mod_cast (le_max_left T R).trans hrow
      have hlt := hT.trans_le hT'
      exact (lt_log_iff_exp_lt (by linarith [exp_pos ((8:ℝ)^20)])).mpr hlt |>.le
    obtain ⟨hsmall,hbig⟩ := h3 _ hlog
    have hnear := near r i t k (by omega) hi5 hik hir hkt htr (ei.trans ek.symm)
      (hsmall.trans xi)
    have hlow : (i:ℝ) ≤ 4 * (((r-t+(k-i):ℕ):ℝ))^4 := by exact_mod_cast hsep
    exact (lt_of_le_of_lt (hlow.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hnear 4) (by norm_num))) (hbig.trans_le xi)).false
  · have hsub : s ⊆ Finset.range M := by
      intro i hi
      obtain ⟨_,r,hir,ei,_⟩ := hs i hi
      have hr := (folded (by omega : i ≤ r) hm ei).2.2.2
      exact Finset.mem_range.mpr (by omega)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    exact hc.trans (le_max_left _ _)

end OMA.R_oeis_a062527_R1_H1_R1
