import OMAStatements.S_oeis_a309815
import Mathlib

namespace Israel

open Real GenContFract OMA.S_oeis_a309815

theorem root_sq : √2 ^ 2 = 2 := sq_sqrt zero_le_two

theorem root_bounds : 1 < √2 ∧ √2 < 3 / 2 := ⟨one_lt_sqrt_two, sqrt_two_lt_three_halves⟩

def pair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => ((pair n).1 + 2 * (pair n).2, (pair n).1 + (pair n).2)

def num (n : ℕ) : ℤ := (pair n).1
def den (n : ℕ) : ℤ := (pair n).2

theorem num_step (n : ℕ) : num (n + 1) = num n + 2 * den n := rfl

theorem den_step (n : ℕ) : den (n + 1) = num n + den n := rfl

theorem pell_bounds (n : ℕ) : 0 < den n ∧ den n ≤ num n ∧ num n ≤ 2 * den n := by
  induction n with
  | zero => decide
  | succ n ih => rw [num_step, den_step]; omega

theorem den_mono : Monotone den := monotone_nat_of_le_succ fun n => by
  have := pell_bounds n
  rw [den_step]
  omega

theorem num_odd (n : ℕ) : num n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num_step]; omega

theorem pell_norm (n : ℕ) : num n ^ 2 - 2 * den n ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [num_step, den_step, pow_succ]
    linear_combination -ih

theorem floor_root : ⌊√2⌋ = 1 := Int.floor_eq_iff.2 (by
  push_cast; constructor <;> linarith [root_bounds.1, root_bounds.2])

theorem convs_w (n : ℕ) : (GenContFract.of (√2 + 1)).convs n = num n / den n + 1 := by
  induction n with
  | zero => norm_num [zeroth_conv_eq_h, of_h_eq_floor, floor_root, num, den, pair]
  | succ n ih =>
    have h : (Int.fract √2)⁻¹ = √2 + 1 := inv_eq_of_mul_eq_one_right (by
      rw [Int.fract, floor_root, Int.cast_one]; linear_combination root_sq)
    have h1 : (0 : ℝ) < den n := by exact_mod_cast (pell_bounds n).1
    have h2 : (den n : ℝ) ≤ num n := by exact_mod_cast (pell_bounds n).2.1
    have : (0 : ℝ) < num n + den n := by linarith
    rw [convs_succ, Int.fract_add_one, h, ih, Int.floor_add_one, floor_root, num_step, den_step]
    push_cast
    field_simp
    ring

theorem convs_eq (n : ℕ) : (GenContFract.of √2).convs (n + 1) = num (n + 1) / den (n + 1) := by
  have h := convs_w (n + 1)
  rw [convs_succ, Int.floor_add_one, Int.fract_add_one] at h
  push_cast at h
  rw [convs_succ]
  linarith

theorem even_denominator_best (n : ℕ) (k b : ℤ) (hb : 0 < b) (hbound : b ≤ den (n + 1)) :
    |(num (n + 1) : ℝ) / den (n + 1) - √2| ≤ |(k : ℝ) / (2 * b) - √2| := by
  let p := num (n + 1)
  let q := den (n + 1)
  let p₀ := num n
  let q₀ := den n
  have hD : (p * q₀ - q * p₀) ^ 2 = 1 := by
    have h := pell_norm n
    rw [pow_succ] at h
    rw [sq_eq_one_iff, show p * q₀ - q * p₀ = (-1) ^ n by
      simp only [p, q, p₀, q₀, num_step, den_step]; linear_combination -h]
    exact neg_one_pow_eq_or ℤ n
  obtain ⟨u, v, hk, ht⟩ : ∃ u v : ℤ, u * p + v * p₀ = k ∧ u * q + v * q₀ = 2 * b :=
    ⟨(k * q₀ - 2 * b * p₀) * (p * q₀ - q * p₀), (p * (2 * b) - q * k) * (p * q₀ - q * p₀),
      by linear_combination k * hD, by linear_combination 2 * b * hD⟩
  have hk' : (u : ℝ) * p + v * p₀ = k := by exact_mod_cast hk
  have ht' : (u : ℝ) * q + v * q₀ = 2 * b := by exact_mod_cast ht
  have hq₀ : 0 < q₀ := (pell_bounds n).1
  have hqle : q₀ ≤ q := den_mono n.le_succ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq₀.trans_le hqle
  have htR : (0 : ℝ) < 2 * b := by exact_mod_cast (by omega : 0 < 2 * b)
  have key : (2 * b : ℝ) ≤ q * |(u : ℝ) - (1 + √2) * v| := by
    have hs := root_bounds.1
    rcases le_or_gt v 0 with hv | hv
    · have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv
      have : (0 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hqR.le)
      nlinarith [mul_nonneg (neg_nonneg.2 hv') (show 0 ≤ q * (1 + √2) + q₀ by nlinarith)]
    · rw [abs_sub_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hqR.le)
      have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
      rcases le_or_gt u 0 with hu | hu
      · have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast hu
        have : (q₀ : ℝ) ≤ q := by exact_mod_cast hqle
        nlinarith [mul_le_mul_of_nonneg_left (show (q₀ : ℝ) ≤ q * (1 + √2) by nlinarith)
          (show (0 : ℝ) ≤ v by linarith), mul_nonpos_of_nonpos_of_nonneg hu' hqR.le]
      · obtain rfl : u = 1 := by
          have : u < 2 := by
            by_contra! h
            nlinarith [mul_pos hv hq₀, mul_le_mul_of_nonneg_right h (hq₀.trans_le hqle).le]
          omega
        obtain rfl | hv2 : v = 1 ∨ 2 ≤ v := by omega
        · have : q = p₀ + q₀ := rfl
          have : p₀ % 2 = 1 := num_odd n
          omega
        · have : (2 : ℝ) ≤ v := by exact_mod_cast hv2
          have : (b : ℝ) ≤ q := by exact_mod_cast hbound
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ (1 + √2) * v - 1 by nlinarith) hqR.le]
  have hP : (p₀ : ℝ) - √2 * q₀ = -(1 + √2) * (p - √2 * q) := by
    simp only [p, q, p₀, q₀, num_step, den_step]
    push_cast
    linear_combination -((num n : ℝ) + den n) * root_sq
  have hE : (k : ℝ) - √2 * (2 * b) = (u - (1 + √2) * v) * (p - √2 * q) := by
    linear_combination -hk' + √2 * ht' + v * hP
  change |(p : ℝ) / q - √2| ≤ _
  rw [show (p : ℝ) / q - √2 = (p - √2 * q) / q by field_simp,
    show (k : ℝ) / (2 * b) - √2 = (k - √2 * (2 * b)) / (2 * b) by field_simp,
    hE, abs_div, abs_div, abs_mul, abs_of_pos hqR, abs_of_pos htR, div_le_div_iff₀ hqR htR]
  nlinarith [mul_le_mul_of_nonneg_left key (abs_nonneg ((p : ℝ) - √2 * q))]

noncomputable def nearest (a : ℕ) : ℤ := round (√2 + √a)

def IsRecord (a : ℕ) : Prop := 0 < a ∧ ∀ x < a, 0 < x → d a < d x

noncomputable def approximation (a : ℕ) : ℝ := ((nearest a : ℝ) ^ 2 + 2 - a) / (2 * nearest a)

noncomputable def factor (a : ℕ) : ℝ := (nearest a - √2 + √a) / (2 * nearest a)

theorem d_eq (x : ℕ) : d x = |√2 + √x - nearest x| := (abs_sub_round_eq_min _).symm

theorem nearest_mono : Monotone nearest := fun x y h => by
  simp only [nearest, round_eq]
  gcongr

theorem nearest_lower {a : ℕ} (ha : 0 < a) : 2 ≤ nearest a := by
  rw [nearest, round_eq, Int.le_floor]
  push_cast
  linarith [root_bounds.1, one_le_sqrt.2 (show (1 : ℝ) ≤ a by exact_mod_cast ha)]

theorem approx_error {a : ℕ} (ha : 0 < a) :
    |approximation a - √2| = d a * factor a ∧ 0 ≤ factor a := by
  have hb : (2 : ℝ) ≤ nearest a := by exact_mod_cast nearest_lower ha
  have h : 0 ≤ factor a :=
    div_nonneg (by linarith [root_bounds.2, sqrt_nonneg (a : ℝ)]) (by linarith)
  refine ⟨?_, h⟩
  rw [d_eq, ← abs_of_nonneg h, ← abs_mul, abs_sub_comm, approximation, factor]
  congr 1
  field_simp
  linear_combination root_sq - sq_sqrt a.cast_nonneg

theorem nearer_factor {a x : ℕ} (hx : x < a) (hx0 : 0 < x)
    (hsmall : (nearest a : ℝ) * d a < 1) (hClose : d x ≤ d a) : factor x < factor a := by
  have hb : (2 : ℝ) ≤ nearest x := by exact_mod_cast nearest_lower hx0
  unfold factor
  rcases (nearest_mono hx.le).eq_or_lt with h | h
  · rw [h]
    exact div_lt_div_of_pos_right (by gcongr) (by rw [h] at hb; linarith)
  · have h1 : (nearest x : ℝ) + 1 ≤ nearest a := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((d_eq x).ge.trans hClose))
      (show (0 : ℝ) ≤ nearest a by linarith)
    have h3 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (d_eq a).ge)
      (show (0 : ℝ) ≤ nearest x by linarith)
    have h4 := mul_le_mul_of_nonneg_right (show (nearest x : ℝ) ≤ nearest a by linarith)
      ((abs_nonneg _).trans (d_eq a).ge)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [root_bounds.1, mul_le_mul_of_nonneg_left h1 (sqrt_nonneg 2)]

theorem large_record (j : ℕ) (hj : 1 ≤ j) :
    ∃ a : ℕ, IsRecord a ∧ approximation a = num (j + 1) / den (j + 1) := by
  let p := num (j + 1)
  let q := den (j + 1)
  have hq : 5 ≤ q := den_mono (Nat.succ_le_succ hj)
  have hpb : q ≤ p ∧ p ≤ 2 * q := (pell_bounds (j + 1)).2
  obtain ⟨a, haZ⟩ : ∃ a : ℕ, (a : ℤ) = q ^ 2 + 2 - 2 * p :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have ha : 0 < a := by zify; nlinarith
  have haR : (a : ℝ) = q ^ 2 + 2 - 2 * p := by exact_mod_cast haZ
  have hqr : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hpr : (q : ℝ) ≤ p := by exact_mod_cast hpb.1
  have hF : 1 < q - √2 + √a := by linarith [root_bounds.2, sqrt_nonneg (a : ℝ)]
  have hbs : 2 * (q : ℝ) ≤ p + √2 * q := by nlinarith [root_bounds.1]
  have hn : |(p : ℝ) - √2 * q| * (p + √2 * q) = 1 := by
    have h : (p : ℝ) ^ 2 - 2 * q ^ 2 = (-1) ^ (j + 1 + 1) := by exact_mod_cast pell_norm (j + 1)
    rw [← abs_of_nonneg (show 0 ≤ (p : ℝ) + √2 * q by linarith), ← abs_mul,
      show ((p : ℝ) - √2 * q) * (p + √2 * q) = (-1) ^ (j + 1 + 1) by
        linear_combination h - (q : ℝ) ^ 2 * root_sq, abs_neg_one_pow]
  have hErr : |√2 + √a - q| * (q - √2 + √a) = 2 * |p - √2 * q| := by
    rw [← abs_of_pos (one_pos.trans hF), ← abs_mul,
      show (√2 + √a - q) * (q - √2 + √a) = -2 * (p - √2 * q) by
        linear_combination sq_sqrt a.cast_nonneg + haR - root_sq,
      abs_mul, abs_neg, abs_two]
  have hx : 0 < |(p : ℝ) - √2 * q| := abs_pos.2 fun h => by simp [h] at hn
  have hE : 0 < |√2 + √a - q| :=
    pos_of_mul_pos_left (by rw [hErr]; linarith) (one_pos.trans hF).le
  have hsmall : q * |√2 + √a - q| < 1 :=
    (lt_mul_of_one_lt_right (mul_pos (by linarith) hE) hF).trans_le (by
      rw [mul_assoc, hErr, ← hn]; linarith [mul_le_mul_of_nonneg_left hbs hx.le])
  have hAq : nearest a = q := by
    have := mul_le_mul_of_nonneg_right hqr hE.le
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |√2 + √a - q| < 1 / 2 by linarith)
    exact round_eq_iff.2 (by constructor <;> linarith)
  have hApp : approximation a = p / q := by
    rw [approximation, hAq, haR]; field_simp; ring
  refine ⟨a, ⟨ha, fun x hx hx0 => ?_⟩, hApp⟩
  by_contra! hCheat
  have hb := nearest_lower hx0
  have hBest := even_denominator_best j (nearest x ^ 2 + 2 - x) (nearest x) (by omega)
    ((nearest_mono hx.le).trans_eq hAq)
  push_cast at hBest
  replace hBest : |approximation a - √2| ≤ |approximation x - √2| := by
    rw [hApp]; exact hBest
  rw [(approx_error ha).1, (approx_error hx0).1] at hBest
  have hda : d a = |√2 + √a - q| := by rw [d_eq, hAq]
  have hf := nearer_factor hx hx0 (by rw [hAq, hda]; exact hsmall) hCheat
  exact hBest.not_gt (mul_lt_mul' hCheat hf (approx_error hx0).2 (hE.trans_eq hda.symm))

theorem first_record : IsRecord 2 ∧ approximation 2 = num 1 / den 1 := by
  have hlo : 7 / 5 < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have hhi := root_bounds.2
  have h₁ : nearest 1 = 2 := round_eq_iff.2 (by constructor <;> norm_num <;> linarith)
  have h₂ : nearest 2 = 3 := round_eq_iff.2 (by constructor <;> norm_num <;> linarith)
  refine ⟨⟨two_pos, fun x hx hx0 => ?_⟩, by norm_num [approximation, h₂, num, den, pair]⟩
  obtain rfl : x = 1 := by omega
  rw [d_eq, d_eq, h₁, h₂]
  norm_num
  rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
  linarith

theorem record_in_L {x : ℕ} (hx : IsRecord x) : x ∈ L x := by
  by_contra h
  have key : ∀ n, x ∉ L n → (L n).Nodup ∧ ∀ y ∈ L n, 0 < y ∧ y < x := by
    intro n h
    induction n with
    | zero => simp [L]
    | succ n ih =>
      rw [L, List.mem_append, List.mem_singleton, not_or] at h
      obtain ⟨hn, H⟩ := ih h.1
      have hc : x ∈ {z : ℕ | 0 < z ∧ ∀ y ∈ L n, d z < d y} :=
        ⟨hx.1, fun y hy => hx.2 y (H y hy).2 (H y hy).1⟩
      have hm : next (L n) ∈ {z : ℕ | 0 < z ∧ ∀ y ∈ L n, d z < d y} := Nat.sInf_mem ⟨x, hc⟩
      rw [L]
      refine ⟨hn.append (List.nodup_singleton _)
        (List.disjoint_singleton.2 fun hy => lt_irrefl _ (hm.2 _ hy)), fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact H y hy
      · rw [List.mem_singleton.1 hy]
        exact ⟨hm.1, (Nat.sInf_le hc).lt_of_ne (Ne.symm h.2)⟩
  obtain ⟨hn, H⟩ := key x h
  have := (hn.subperm (l₂ := List.range' 1 (x - 1)) fun y hy =>
    List.mem_range'_1.2 (by have := H y hy; omega)).length_le
  have hl : ∀ n, (L n).length = n := fun n => by induction n <;> simp [L, *]
  rw [hl, List.length_range'] at this
  have := hx.1
  omega

theorem term_of_mem {x n : ℕ} (h : x ∈ L n) : ∃ k, 1 ≤ k ∧ a k = x := by
  induction n with
  | zero => simp [L] at h
  | succ n ih =>
    rw [L, List.mem_append, List.mem_singleton] at h
    exact h.elim ih fun h => ⟨n + 1, n.succ_pos, h.symm⟩

theorem all_convergents : type_of% @OMA.S_oeis_a309815.main := by
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨x, hRec, hApprox⟩ : ∃ x, IsRecord x ∧ approximation x = num (j + 1) / den (j + 1) := by
    cases j with
    | zero => exact ⟨2, first_record⟩
    | succ j => exact large_record (j + 1) j.succ_pos
  obtain ⟨n, hn, rfl⟩ := term_of_mem (record_in_L hRec)
  exact ⟨n, hn, hApprox.trans (convs_eq j).symm⟩

end Israel

theorem OMA.solution : type_of% @OMA.S_oeis_a309815.main := Israel.all_convergents
