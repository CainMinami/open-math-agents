import OMAReductions.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Real Finset

/-- Downward-rounded Taylor coefficients at scale 10^80. -/
private def approx (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => approx d i + 10^80 / (d^(i+1)*(i+1))

private lemma floor_step {D : ℕ} (hD : 0 < D) :
    ((10^80 / D : ℕ) : ℝ) ≤ (10:ℝ)^80 / D ∧
    (10:ℝ)^80 / D ≤ ((10^80 / D : ℕ) : ℝ) + 1 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (10^80) D
  · have hh : 10^80 ≤ (10^80 / D + 1) * D := by
      have := Nat.mod_lt (10^80) hD
      have eq := Nat.div_add_mod (10^80) D
      rw [add_mul,mul_comm (10^80 / D),one_mul]
      omega
    exact_mod_cast hh

private lemma round_sum (d n : ℕ) (hd : 2 ≤ d) :
    let v := (10:ℝ)^80 * ∑ i ∈ range n, (1/(d:ℝ))^(i+1) / (i+1)
    (approx d n : ℝ) ≤ v ∧ v ≤ (approx d n : ℝ) + n := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    dsimp only at ih ⊢
    have h := floor_step (D := d^(n+1)*(n+1)) (by positivity)
    rw [sum_range_succ,mul_add,approx,Nat.cast_add]
    have he : (10:ℝ)^80 * ((1/(d:ℝ))^(n+1) / (n+1)) =
        (10:ℝ)^80 / (↑(d^(n+1)*(n+1) : ℕ) : ℝ) := by
      push_cast
      rw [div_pow,one_pow]
      field_simp
    rw [he,Nat.cast_succ]
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

private lemma bracket (d : ℕ) (hd : 2 ≤ d) :
    (approx d 280 : ℝ)-1 ≤ -(10:ℝ)^80 * log (1-1/(d:ℝ)) ∧
    -(10:ℝ)^80 * log (1-1/(d:ℝ)) ≤ (approx d 280 : ℝ)+281 := by
  have hu : (1:ℝ)/d ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  have hh : |(1:ℝ)/d| ≤ 1/2 := by rwa [abs_of_pos (by positivity)]
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)/d| < 1 by linarith) 280
  have he : |(1:ℝ)/d|^(280+1) / (1-|(1:ℝ)/d|) ≤ 1/10^80 := by
    refine le_trans (div_le_div₀ (by positivity : (0:ℝ) ≤ (1/2)^(280+1))
      (pow_le_pow_left₀ (abs_nonneg _) hh _) (by norm_num : (0:ℝ)<1/2)
      (show (1:ℝ)/2 ≤ 1-|(1:ℝ)/d| by linarith)) ?_
    rw [div_pow,one_pow,div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    have hlarge : (2:ℝ)*10^80 ≤ 2^(280+1) := by
      exact_mod_cast (by decide +kernel : (2:ℕ)*10^80 ≤ 2^(280+1))
    exact le_trans (by norm_num : (1:ℝ) ≤ 1/10^80 * (1/2) * (2*10^80))
      (mul_le_mul_of_nonneg_left hlarge (by positivity))
  have hb := (le_div_iff₀ (by norm_num : (0:ℝ)<10^80)).mp (h.trans he)
  rw [← abs_of_pos (by norm_num : (0:ℝ)<10^80),← abs_mul,abs_le] at hb
  obtain ⟨hl,hr⟩ := round_sum d 280 hd
  rw [show ((280:ℕ):ℝ)=280 by norm_num] at hr
  constructor <;> linarith only [hl,hr,hb.1,hb.2]

set_option maxRecDepth 4096 in
private lemma sums :
    approx 2 280 = 69314718055994530941723212145817656807550013436025525412068000949339362196969344 ∧
    approx 3 280 = 40546510810816438197801311546434913657199042346249419761401432414410067124891338 ∧
    approx 8 280 = 13353139262452262314634362093134997458941567349890457390264987854260100315701442 ∧
    approx 10 280 = 10536051565782630122750098083931279830612037298327407256393923369258402324013422 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private lemma convergent :
    |1154408265091348167881617700739405 * log 10 -
      1366005138376457794023243737608294 * log 7| ≤ (1:ℝ)/10^32 := by
  obtain ⟨e₂,e₃,e₈,e₁₀⟩ := sums
  have b₂ := bracket 2 (by decide)
  have b₃ := bracket 3 (by decide)
  have b₁₀ := bracket 10 (by decide)
  rw [e₂] at b₂
  rw [e₃] at b₃
  rw [e₁₀] at b₁₀
  have b₈ := bracket 8 (by decide)
  rw [e₈] at b₈
  push_cast at b₂ b₃ b₁₀ b₈
  have h2 : log (1-1/2) = -log 2 := by
    rw [show (1-1/2:ℝ)=2⁻¹ by norm_num,log_inv]
  have h7 : log (1-1/8) = log 7 - 3*log 2 := by
    rw [show (1-1/8:ℝ)=7/2^3 by norm_num,log_div (by norm_num) (by norm_num),log_pow]
    norm_num
  have h3 : log (1-1/2) + log (1-1/3) = - log 3 := by
    rw [← log_mul (by norm_num) (by norm_num),show (1-1/2:ℝ)*(1-1/3)=3⁻¹ by norm_num,log_inv]
  have h10 : log (1-1/10) = 2*log 3 - log 10 := by
    rw [show (1-1/10:ℝ)=3^2/10 by norm_num,log_div (by norm_num) (by norm_num),log_pow]
    norm_num
  rw [abs_le]
  constructor <;> linarith only [b₂.1,b₂.2,b₃.1,b₃.2,b₁₀.1,b₁₀.2,h3,h10,b₈.1,b₈.2,h2,h7]

private lemma determinant {a b k y : ℕ} (h : a.Coprime b) (hk : 0 < k) (hl : k < b) :
    1 ≤ |((a:ℝ)*k-(b:ℝ)*y)*log 7| := by
  have ne : a*k ≠ b*y := by
    intro eq
    have hb : b ∣ k := h.symm.dvd_of_dvd_mul_left ⟨y,eq⟩
    exact hl.not_ge (Nat.le_of_dvd hk hb)
  have hn : (1:ℝ) ≤ |(a:ℝ)*k-(b:ℝ)*y| := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · have hh : (a:ℝ)*k+1 ≤ (b:ℝ)*y := by exact_mod_cast Nat.succ_le_of_lt lt
      linarith [neg_le_abs ((a:ℝ)*k-(b:ℝ)*y)]
    · have hh : (b:ℝ)*y+1 ≤ (a:ℝ)*k := by exact_mod_cast Nat.succ_le_of_lt lt
      linarith [le_abs_self ((a:ℝ)*k-(b:ℝ)*y)]
  rw [abs_mul]
  exact one_le_mul_of_one_le_of_one_le hn (by linarith [Real.log_three_gt_d9,log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 7),le_abs_self (log 7)])


theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro k y hk hu
  have hd := determinant (y:=y) (a:=1366005138376457794023243737608294) (b:=1154408265091348167881617700739405)
    (by decide +kernel) hk (by omega)
  push_cast at hd
  let z := (k:ℝ)*log 10-(y:ℝ)*log 7
  let e := 1154408265091348167881617700739405 * log 10 - 1366005138376457794023243737608294 * log 7
  have he : |e| ≤ (1:ℝ)/10^32 := convergent
  have hl : (1:ℝ) ≤ |1154408265091348167881617700739405*z - k*e| := by
    unfold z e
    rw [show 1154408265091348167881617700739405 * ((k:ℝ)*log 10-(y:ℝ)*log 7) - k*
        (1154408265091348167881617700739405*log 10-1366005138376457794023243737608294*log 7) =
        (1366005138376457794023243737608294*(k:ℝ)-1154408265091348167881617700739405*(y:ℝ))*log 7 by ring]
    exact hd
  have ht := hl.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1154408265091348167881617700739405),
    abs_of_nonneg (show (0:ℝ) ≤ k by positivity)] at ht
  have hm := mul_le_mul (show (k:ℝ) ≤ 10^30 by exact_mod_cast hu) he
    (abs_nonneg e) (by norm_num)
  change 1 ≤ (10:ℝ)^40 * |z|
  linarith only [ht,hm,abs_nonneg z]
