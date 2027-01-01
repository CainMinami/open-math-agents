import OMAReductions.R_oeis_a122955_R2

/-!
# Proof of oeis-a122955.R2.H1

The decimal length of `5^k` is `⌊k * α⌋ + 1` where `α = log 5 / log 10` is irrational.
For any lag `h` with small fractional part `r = Int.fract (h * α) < ε`, the increment
difference `w (h + k) - w k` equals `c (k + 1) - c k` where `c k ∈ {0, 1}` indicates a
carry `Int.fract (k * α) ≥ 1 - r`. Choosing `ε` smaller than the minimum distance of
`j * α` to `ℤ` for `1 ≤ j ≤ K` forces consecutive carries to be separated by at least
`K + 1`, giving an elementary upper density bound `≤ 2 / (K + 1)`. Dirichlet pigeonhole
provides a step `q` with `‖q * α‖ < ε / 2`, which yields syndetic return times `h ∈ [H, H + L]`.
-/

namespace OMA.P_oeis_a122955_R2_H1

open Filter Finset

private noncomputable def α : ℝ := Real.log 5 / Real.log 10

private lemma α_pos : 0 < α :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private lemma α_irrational (q : ℕ) (hq : 0 < q) (p : ℤ) : (q : ℝ) * α ≠ (p : ℝ) := by
  intro heq
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (p : ℝ) := by
    rw [← heq]
    exact mul_pos (Nat.cast_pos.mpr hq) α_pos
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hpos
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp_pos.le
  have hm : 0 < m := by omega
  have hmul : (q : ℝ) * Real.log 5 = (m : ℝ) * Real.log 10 := by
    rw [α, ← mul_div_assoc] at heq
    exact (div_eq_iff hlog10.ne').mp heq
  have hpow : Real.log ((5 : ℝ) ^ q) = Real.log ((10 : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow, hmul]
  have heqR : (5 : ℝ) ^ q = (10 : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hpow
  have heqN : (5 : ℕ) ^ q = 10 ^ m := by exact_mod_cast heqR
  have hodd : (5 ^ q) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have heven : (10 ^ m) % 2 = 0 := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]; omega
  omega

private lemma fract_nat_mul_α_pos (q : ℕ) (hq : 0 < q) :
    0 < Int.fract ((q : ℝ) * α) := by
  have hne : Int.fract ((q : ℝ) * α) ≠ 0 := by
    intro h0
    rw [Int.fract_eq_zero_iff] at h0
    obtain ⟨p, hp⟩ := h0
    exact α_irrational q hq p hp.symm
  exact lt_of_le_of_ne (Int.fract_nonneg _) hne.symm

private lemma digits_len_eq_floor (k : ℕ) :
    ((Nat.digits 10 (5 ^ k)).length : ℝ) = (⌊(k : ℝ) * α⌋ : ℝ) + 1 := by
  have hb := OMA.R_oeis_a122955_R2.length_bounds k
  change (k : ℝ) * α < ((Nat.digits 10 (5 ^ k)).length : ℝ) ∧
    ((Nat.digits 10 (5 ^ k)).length : ℝ) ≤ (k : ℝ) * α + 1 at hb
  have hfl : ⌊(k : ℝ) * α⌋ = ((Nat.digits 10 (5 ^ k)).length : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hflR : (⌊(k : ℝ) * α⌋ : ℝ) = ((Nat.digits 10 (5 ^ k)).length : ℝ) - 1 := by
    exact_mod_cast hfl
  linarith

private lemma carry_eq_one_iff (x r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (⌊x + r⌋ : ℝ) - (⌊x⌋ : ℝ) = if 1 - r ≤ Int.fract x then 1 else 0 := by
  have hfr : Int.fract x = x - ⌊x⌋ := rfl
  by_cases h : 1 - r ≤ Int.fract x
  · rw [if_pos h]
    have hfl : ⌊x + r⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]
      have hlt : Int.fract x < 1 := Int.fract_lt_one x
      push_cast
      constructor <;> linarith
    rw [hfl]; push_cast; ring
  · rw [if_neg h]
    have hfl : ⌊x + r⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      have hge : 0 ≤ Int.fract x := Int.fract_nonneg x
      constructor <;> linarith
    rw [hfl]; ring

private lemma carry_diff_bound (h k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : r = Int.fract ((h : ℝ) * α)) :
    let g := fun k : ℕ => (Nat.digits 10 (5 ^ k)).length
    let w := fun k : ℕ => (g (k + 1) : ℝ) - g k
    let c := fun k : ℕ => if 1 - r ≤ Int.fract ((k : ℝ) * α) then (1 : ℝ) else 0
    |w (h + k) - w k| ≤ c (k + 1) + c k := by
  intro g w c
  have hw (n : ℕ) : w n = (⌊((n + 1 : ℕ) : ℝ) * α⌋ : ℝ) - (⌊(n : ℝ) * α⌋ : ℝ) := by
    dsimp only [w, g]
    rw [digits_len_eq_floor (n + 1), digits_len_eq_floor n]
    ring
  have hshift (n : ℕ) :
      (⌊((h + n : ℕ) : ℝ) * α⌋ : ℝ) = (⌊(n : ℝ) * α + r⌋ : ℝ) + (⌊(h : ℝ) * α⌋ : ℝ) := by
    have heq : ((h + n : ℕ) : ℝ) * α = (n : ℝ) * α + r + (⌊(h : ℝ) * α⌋ : ℝ) := by
      rw [hr, Int.fract]; push_cast; ring
    rw [heq, Int.floor_add_intCast]; push_cast; rfl
  have hc (n : ℕ) : (⌊(n : ℝ) * α + r⌋ : ℝ) - (⌊(n : ℝ) * α⌋ : ℝ) = c n :=
    carry_eq_one_iff ((n : ℝ) * α) r hr0 hr1
  have hdiff : w (h + k) - w k = c (k + 1) - c k := by
    rw [hw (h + k), hw k, show h + k + 1 = h + (k + 1) by omega, hshift (k + 1), hshift k]
    linarith [hc (k + 1), hc k]
  rw [hdiff]
  have hc0 : 0 ≤ c k := by dsimp [c]; split_ifs <;> norm_num
  have hc1 : 0 ≤ c (k + 1) := by dsimp [c]; split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> linarith

private lemma separated_card_bound (K M : ℕ) (S : Finset ℕ)
    (hsub : S ⊆ range M)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + K < y) :
    S.card * (K + 1) ≤ M + K := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun x => Ico x (x + K + 1)) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rw [mem_Ico] at hzx hzy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have := hsep x hx y hy hlt; omega
    · have := hsep y hy x hx hgt; omega
  have hcard : (S.biUnion fun x => Ico x (x + K + 1)).card = S.card * (K + 1) := by
    rw [Finset.card_biUnion hdisj]
    have hlen : ∀ x ∈ S, (Ico x (x + K + 1)).card = K + 1 := fun x _ => by
      rw [Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hlen, Finset.sum_const, smul_eq_mul]
  have hsub2 : (S.biUnion fun x => Ico x (x + K + 1)) ⊆ range (M + K) := by
    intro z hz
    rw [mem_biUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_Ico] at hzx
    have hxM : x < M := mem_range.mp (hsub hx)
    rw [mem_range]; omega
  rw [← hcard]
  exact (Finset.card_le_card hsub2).trans (by simp)

private lemma exists_small_step (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ (Int.fract ((q : ℝ) * α) < ε ∨ 1 - Int.fract ((q : ℝ) * α) < ε) := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQpos : 0 < Q := by
    by_contra h0
    have hQ0 : Q = 0 := by omega
    subst hQ0
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  let bin : ℕ → ℕ := fun i => ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋₊
  have hmaps : Set.MapsTo bin (range (Q + 1) : Set ℕ) (range Q : Set ℕ) := by
    intro i _
    rw [Finset.mem_coe, mem_range]
    have hlt : (Q : ℝ) * Int.fract ((i : ℝ) * α) < (Q : ℝ) := by
      have h1 : Int.fract ((i : ℝ) * α) < 1 := Int.fract_lt_one _
      nlinarith [show (0 : ℝ) < (Q : ℝ) by exact_mod_cast hQpos]
    exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))).mpr hlt
  have hcard : (range Q).card < (range (Q + 1)).card := by simp
  obtain ⟨i₁, hi₁, i₂, hi₂, hne, hbin⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact this i₂ hi₂ i₁ hi₁ hne.symm hbin.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨i₂ - i₁, Nat.sub_pos_of_lt hlt, ?_⟩
  have hb1 : (bin i₁ : ℝ) ≤ (Q : ℝ) * Int.fract ((i₁ : ℝ) * α) ∧
      (Q : ℝ) * Int.fract ((i₁ : ℝ) * α) < (bin i₁ : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have hb2 : (bin i₂ : ℝ) ≤ (Q : ℝ) * Int.fract ((i₂ : ℝ) * α) ∧
      (Q : ℝ) * Int.fract ((i₂ : ℝ) * α) < (bin i₂ : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  rw [hbin] at hb1
  have hdiff_lt : |Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α)| < ε := by
    have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQpos
    have h1 : |(Q : ℝ) * (Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α))| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hQposR] at h1
    have hQinv : 1 / (Q : ℝ) < ε := by
      rw [div_lt_iff₀ hQposR]
      have := (div_lt_iff₀ hε).mp hQ
      linarith
    have h2 : |Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α)| < 1 / (Q : ℝ) := by
      rw [lt_div_iff₀ hQposR]; linarith
    linarith
  have hsub_eq : ((i₂ - i₁ : ℕ) : ℝ) * α =
      ((⌊(i₂ : ℝ) * α⌋ - ⌊(i₁ : ℝ) * α⌋ : ℤ) : ℝ) +
        (Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α)) := by
    rw [Nat.cast_sub hlt.le]
    have e1 := Int.floor_add_fract ((i₁ : ℝ) * α)
    have e2 := Int.floor_add_fract ((i₂ : ℝ) * α)
    push_cast; linarith
  by_cases hle : Int.fract ((i₁ : ℝ) * α) ≤ Int.fract ((i₂ : ℝ) * α)
  · left
    have hd0 : 0 ≤ Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α) := by linarith
    have hd1 : Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α) < 1 := by
      have := Int.fract_lt_one ((i₂ : ℝ) * α)
      have := Int.fract_nonneg ((i₁ : ℝ) * α)
      linarith
    rw [hsub_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hd0, hd1⟩]
    rw [abs_of_nonneg hd0] at hdiff_lt
    exact hdiff_lt
  · right
    push Not at hle
    have hd0 : 0 ≤ 1 + (Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α)) := by
      have := Int.fract_nonneg ((i₂ : ℝ) * α)
      have := Int.fract_lt_one ((i₁ : ℝ) * α)
      linarith
    have hd1 : 1 + (Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α)) < 1 := by linarith
    have hsub2 : ((i₂ - i₁ : ℕ) : ℝ) * α =
        ((⌊(i₂ : ℝ) * α⌋ - ⌊(i₁ : ℝ) * α⌋ - 1 : ℤ) : ℝ) +
          (1 + (Int.fract ((i₂ : ℝ) * α) - Int.fract ((i₁ : ℝ) * α))) := by
      rw [hsub_eq]; push_cast; ring
    rw [hsub2, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hd0, hd1⟩]
    rw [abs_of_neg (by linarith)] at hdiff_lt
    linarith

private lemma syndetic_small_fract (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ H : ℕ, ∃ h : ℕ, H ≤ h ∧ h ≤ H + L ∧ Int.fract ((h : ℝ) * α) < ε := by
  have hε2 : 0 < min (ε / 2) (1 / 2) := by positivity
  obtain ⟨q, hq, hstep⟩ := exists_small_step (min (ε / 2) (1 / 2)) hε2
  rcases hstep with hpos | hneg
  · set s := Int.fract ((q : ℝ) * α)
    have hs0 : 0 < s := fract_nat_mul_α_pos q hq
    have hs_lt : s < ε / 2 := lt_of_lt_of_le hpos (min_le_left _ _)
    have hs_half : s < 1 / 2 := lt_of_lt_of_le hpos (min_le_right _ _)
    let M : ℕ := ⌈(1 : ℝ) / s⌉₊ + 1
    refine ⟨q * M, fun H => ?_⟩
    set x₀ := Int.fract ((H : ℝ) * α)
    have hx₀0 : 0 ≤ x₀ := Int.fract_nonneg _
    have hx₀1 : x₀ < 1 := Int.fract_lt_one _
    by_cases hnow : x₀ < ε
    · exact ⟨H, le_rfl, Nat.le_add_right _ _, hnow⟩
    · let j : ℕ := ⌈(1 - x₀) / s⌉₊
      have hj_le : j ≤ M := by
        have h1 : (1 - x₀) / s ≤ 1 / s := div_le_div_of_nonneg_right (by linarith) hs0.le
        exact le_trans (Nat.ceil_mono h1) (Nat.le_succ _)
      have hj_ge : 1 - x₀ ≤ (j : ℝ) * s := by
        have h1 : (1 - x₀) / s ≤ (j : ℝ) := Nat.le_ceil _
        exact (div_le_iff₀ hs0).mp h1
      have hj_lt : (j : ℝ) * s < (1 - x₀) + s := by
        have h1 : (j : ℝ) < (1 - x₀) / s + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hs0.le)
        have h2 : (j : ℝ) - 1 < (1 - x₀) / s := by linarith
        have := (lt_div_iff₀ hs0).mp h2
        linarith
      refine ⟨H + j * q, Nat.le_add_right _ _, by nlinarith, ?_⟩
      have hval : ((H + j * q : ℕ) : ℝ) * α =
          ((⌊(H : ℝ) * α⌋ + (j : ℤ) * ⌊(q : ℝ) * α⌋ + 1 : ℤ) : ℝ) + (x₀ + (j : ℝ) * s - 1) := by
        have eH := Int.floor_add_fract ((H : ℝ) * α)
        have eq := Int.floor_add_fract ((q : ℝ) * α)
        push_cast; nlinarith
      rw [hval, Int.fract_intCast_add,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
  · set s := 1 - Int.fract ((q : ℝ) * α)
    have hs0 : 0 < s := by linarith [Int.fract_lt_one ((q : ℝ) * α)]
    have hs_lt : s < ε / 2 := lt_of_lt_of_le hneg (min_le_left _ _)
    have hs_half : s < 1 / 2 := lt_of_lt_of_le hneg (min_le_right _ _)
    let M : ℕ := ⌈(1 : ℝ) / s⌉₊ + 1
    refine ⟨q * M, fun H => ?_⟩
    set x₀ := Int.fract ((H : ℝ) * α)
    have hx₀0 : 0 ≤ x₀ := Int.fract_nonneg _
    have hx₀1 : x₀ < 1 := Int.fract_lt_one _
    by_cases hnow : x₀ < ε
    · exact ⟨H, le_rfl, Nat.le_add_right _ _, hnow⟩
    · let j : ℕ := ⌊x₀ / s⌋₊
      have hj_le : j ≤ M := by
        have h1 : x₀ / s ≤ 1 / s := div_le_div_of_nonneg_right hx₀1.le hs0.le
        exact le_trans (Nat.floor_le_ceil _) (le_trans (Nat.ceil_mono h1) (Nat.le_succ _))
      have hj_le_x : (j : ℝ) * s ≤ x₀ := by
        have h1 : (j : ℝ) ≤ x₀ / s := Nat.floor_le (div_nonneg hx₀0 hs0.le)
        exact (le_div_iff₀ hs0).mp h1
      have hj_gt : x₀ - s < (j : ℝ) * s := by
        have h1 : x₀ / s < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hs0).mp h1
        linarith
      refine ⟨H + j * q, Nat.le_add_right _ _, by nlinarith, ?_⟩
      have hval : ((H + j * q : ℕ) : ℝ) * α =
          ((⌊(H : ℝ) * α⌋ + (j : ℤ) * (⌊(q : ℝ) * α⌋ + 1) : ℤ) : ℝ) + (x₀ - (j : ℝ) * s) := by
        have eH := Int.floor_add_fract ((H : ℝ) * α)
        have eq := Int.floor_add_fract ((q : ℝ) * α)
        push_cast; nlinarith
      rw [hval, Int.fract_intCast_add,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith

private theorem main_proof : OMA.R_oeis_a122955_R2.H1 := by
  intro δ hδ
  let g := fun k : ℕ => (Nat.digits 10 (5 ^ k)).length
  let w := fun k : ℕ => (g (k + 1) : ℝ) - g k
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / δ)
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    have : (0 : ℝ) < 4 / δ := by positivity
    linarith
  let distZ : ℕ → ℝ := fun j => min (Int.fract ((j : ℝ) * α)) (1 - Int.fract ((j : ℝ) * α))
  have hIcc : (Icc 1 K).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hKpos⟩⟩
  let d : ℝ := (Icc 1 K).inf' hIcc distZ
  have hd_pos : 0 < d := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    have hjpos : 0 < j := (mem_Icc.mp hj).1
    exact lt_min (fract_nat_mul_α_pos j hjpos) (by linarith [Int.fract_lt_one ((j : ℝ) * α)])
  let ε : ℝ := min (d / 2) (1 / 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_d : ε < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨L, hL⟩ := syndetic_small_fract ε hε_pos
  refine ⟨L, fun H => ?_⟩
  obtain ⟨h, hlo, hhi, hfr⟩ := hL H
  refine ⟨h, hlo, hhi, ?_⟩
  set r := Int.fract ((h : ℝ) * α)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := lt_trans hfr hε_lt_one
  let c : ℕ → ℝ := fun k => if 1 - r ≤ Int.fract ((k : ℝ) * α) then 1 else 0
  have hsep : ∀ k₁ k₂ : ℕ, 1 - r ≤ Int.fract ((k₁ : ℝ) * α) →
      1 - r ≤ Int.fract ((k₂ : ℝ) * α) → k₁ < k₂ → k₁ + K < k₂ := by
    intro k₁ k₂ hk₁ hk₂ hlt
    by_contra hle
    push Not at hle
    let j := k₂ - k₁
    have hj_mem : j ∈ Icc 1 K := mem_Icc.mpr ⟨by omega, by omega⟩
    have hdj : d ≤ distZ j := Finset.inf'_le distZ hj_mem
    have hdj1 : d ≤ Int.fract ((j : ℝ) * α) := le_trans hdj (min_le_left _ _)
    have hdj2 : d ≤ 1 - Int.fract ((j : ℝ) * α) := le_trans hdj (min_le_right _ _)
    have ha1_lt : Int.fract ((k₁ : ℝ) * α) < 1 := Int.fract_lt_one _
    have ha2_lt : Int.fract ((k₂ : ℝ) * α) < 1 := Int.fract_lt_one _
    have hsub_eq : ((j : ℕ) : ℝ) * α =
        ((⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ : ℤ) : ℝ) +
          (Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α)) := by
      dsimp only [j]
      rw [Nat.cast_sub hlt.le]
      have e1 := Int.floor_add_fract ((k₁ : ℝ) * α)
      have e2 := Int.floor_add_fract ((k₂ : ℝ) * α)
      push_cast; linarith
    by_cases hcmp : Int.fract ((k₁ : ℝ) * α) ≤ Int.fract ((k₂ : ℝ) * α)
    · have hfrj : Int.fract ((j : ℝ) * α) =
          Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α) := by
        rw [hsub_eq, Int.fract_intCast_add,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
    · push Not at hcmp
      have hsub2 : ((j : ℕ) : ℝ) * α =
          ((⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ - 1 : ℤ) : ℝ) +
            (1 + (Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α))) := by
        rw [hsub_eq]; push_cast; ring
      have hfrj : Int.fract ((j : ℝ) * α) =
          1 + (Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α)) := by
        rw [hsub2, Int.fract_intCast_add,
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
  filter_upwards [OMA.R_oeis_a122955_R2.small_tail 2 (δ / 2) (by positivity)] with N hN
  have hsum_abs : ∑ k ∈ range N, |w (h + k) - w k| ≤ 2 * ∑ k ∈ range (N + 1), c k := by
    have h1 : ∑ k ∈ range N, |w (h + k) - w k| ≤
        (∑ k ∈ range N, c (k + 1)) + ∑ k ∈ range N, c k := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun k _ => carry_diff_bound h k r hr0 hr1 rfl
    have hc_nn : ∀ k, 0 ≤ c k := fun k => by dsimp [c]; split_ifs <;> norm_num
    have h2 : ∑ k ∈ range N, c k ≤ ∑ k ∈ range (N + 1), c k := by
      rw [sum_range_succ]; linarith [hc_nn N]
    have h3 : ∑ k ∈ range N, c (k + 1) ≤ ∑ k ∈ range (N + 1), c k := by
      rw [sum_range_succ']; linarith [hc_nn 0]
    linarith
  let S : Finset ℕ := (range (N + 1)).filter (fun k : ℕ => 1 - r ≤ Int.fract ((k : ℝ) * α))
  have hsum_c : ∑ k ∈ range (N + 1), c k = (S.card : ℝ) := by
    simp only [c, S, Finset.sum_boole]
  have hcardN : S.card * (K + 1) ≤ N + 1 + K :=
    separated_card_bound K (N + 1) S (Finset.filter_subset _ _) fun x hx y hy hxy =>
      hsep x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have hcardR : (S.card : ℝ) * ((K : ℝ) + 1) ≤ (N : ℝ) + ((K : ℝ) + 1) := by
    have hcast : ((S.card * (K + 1) : ℕ) : ℝ) ≤ ((N + 1 + K : ℕ) : ℝ) := by
      exact_mod_cast hcardN
    push_cast at hcast
    linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hS_le : (S.card : ℝ) ≤ (N : ℝ) / ((K : ℝ) + 1) + 1 := by
    have h1 := (le_div_iff₀ hK1_pos).mpr hcardR
    have hdiv : ((N : ℝ) + ((K : ℝ) + 1)) / ((K : ℝ) + 1) = (N : ℝ) / ((K : ℝ) + 1) + 1 := by
      field_simp
    linarith
  have h2K : 2 / ((K : ℝ) + 1) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hK1_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : 4 < δ * (K : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hK]
    linarith
  have hbound : 2 * (S.card : ℝ) ≤ (δ / 2) * (N : ℝ) + 2 := by
    have hmul : 2 * ((N : ℝ) / ((K : ℝ) + 1)) = (2 / ((K : ℝ) + 1)) * (N : ℝ) := by ring
    have hle1 : (2 / ((K : ℝ) + 1)) * (N : ℝ) ≤ (δ / 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h2K (Nat.cast_nonneg N)
    linarith
  linarith [hsum_abs, hsum_c, hbound, hN]

end OMA.P_oeis_a122955_R2_H1

theorem OMA.solution : OMA.R_oeis_a122955_R2.H1 := OMA.P_oeis_a122955_R2_H1.main_proof
