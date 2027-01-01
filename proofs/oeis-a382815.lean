import OMAStatements.S_oeis_a382815
import Mathlib

open OMA.S_oeis_a382815

theorem OMA.P_succ2 (m : ℕ) : P (m + 2) = c m * P (m + 1) + P m := rfl

theorem OMA.Q_succ2 (m : ℕ) : Q (m + 2) = c m * Q (m + 1) + Q m := rfl

theorem OMA.irr (m : ℕ) : Irrational (x m) := by
  induction m with
  | zero =>
    have h : Irrational (Real.pi / ((2 : ℕ) : ℝ)) := irrational_pi.div_natCast (by norm_num)
    simpa [x] using h
  | succ m ih =>
    have h : Irrational (x m - ((⌊x m⌋ : ℤ) : ℝ)) := ih.sub_intCast _
    have h2 : Irrational (Int.fract (x m))⁻¹ := h.inv
    simpa [x] using h2

theorem OMA.one_le_x (m : ℕ) : 1 ≤ x m := by
  cases m with
  | zero =>
    show 1 ≤ Real.pi / 2
    have := Real.pi_gt_three
    linarith
  | succ m =>
    show 1 ≤ (Int.fract (x m))⁻¹
    have h0 : 0 < Int.fract (x m) := Int.fract_pos.mpr ((OMA.irr m).ne_int _)
    have h1 : Int.fract (x m) ≤ 1 := (Int.fract_lt_one _).le
    exact (one_le_inv₀ h0).mpr h1

theorem OMA.one_le_c (m : ℕ) : 1 ≤ c m := by
  have h := OMA.one_le_x m
  show 1 ≤ ⌊x m⌋₊
  exact Nat.le_floor (by simpa using h)

theorem OMA.c_cast (m : ℕ) : (c m : ℝ) = x m - Int.fract (x m) := by
  have h0 : 0 ≤ x m := le_trans zero_le_one (OMA.one_le_x m)
  have h1 : ((⌊x m⌋₊ : ℕ) : ℝ) = ((⌊x m⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor h0
  have h2 := Int.self_sub_floor (x m)
  show ((⌊x m⌋₊ : ℕ) : ℝ) = _
  rw [h1]
  linarith

noncomputable def OMA.D (m : ℕ) : ℝ :=
  (-1) ^ (m + 1) * ((P m : ℝ) - (Q m : ℝ) * (Real.pi / 2))

theorem OMA.D_rec (m : ℕ) : OMA.D (m + 2) = OMA.D m - c m * OMA.D (m + 1) := by
  unfold OMA.D
  rw [OMA.P_succ2, OMA.Q_succ2]
  push_cast
  ring

theorem OMA.D_inv (m : ℕ) : 0 < OMA.D (m + 1) ∧ OMA.D m = x m * OMA.D (m + 1) := by
  induction m with
  | zero =>
    constructor
    · norm_num [OMA.D, P, Q]
    · norm_num [OMA.D, P, Q, x]
  | succ m ih =>
    obtain ⟨hpos, heq⟩ := ih
    have hf : 0 < Int.fract (x m) := Int.fract_pos.mpr ((OMA.irr m).ne_int _)
    have hD2 : OMA.D (m + 2) = Int.fract (x m) * OMA.D (m + 1) := by
      rw [OMA.D_rec, heq, OMA.c_cast]
      ring
    constructor
    · rw [hD2]
      exact mul_pos hf hpos
    · rw [hD2]
      show OMA.D (m + 1) = (Int.fract (x m))⁻¹ * (Int.fract (x m) * OMA.D (m + 1))
      field_simp

theorem OMA.D_nonneg (m : ℕ) : 0 ≤ OMA.D m := by
  rw [(OMA.D_inv m).2]
  exact mul_nonneg (zero_le_one.trans (OMA.one_le_x m)) (OMA.D_inv m).1.le

theorem OMA.D_le (m : ℕ) : (c m : ℝ) * OMA.D (m + 1) ≤ OMA.D m := by
  have h := OMA.D_nonneg (m + 2)
  rw [OMA.D_rec] at h
  linarith

theorem OMA.abs_eq (m a b : ℕ) :
    |((a * P m + b * P (m + 1) : ℕ) : ℝ) - ((a * Q m + b * Q (m + 1) : ℕ) : ℝ) * (Real.pi / 2)|
      = |(a : ℝ) * OMA.D m - b * OMA.D (m + 1)| := by
  have h2 : (-1 : ℝ) ^ (m + 1 + 1) = (-1) ^ (m + 1) * (-1) := pow_succ _ _
  push_cast
  unfold OMA.D
  rw [h2]
  rcases neg_one_pow_eq_or ℝ (m + 1) with h | h
  · rw [h]
    congr 1
    ring
  · rw [h, ← abs_neg]
    congr 1
    ring

def OMA.Good (p q : ℕ) : Prop :=
  ∃ m i : ℕ, 1 ≤ i ∧ i ≤ c m ∧ Odd (Q m + i * Q (m + 1)) ∧ P m + i * P (m + 1) ≤ p ∧
    |((P m + i * P (m + 1) : ℕ) : ℝ) - ((Q m + i * Q (m + 1) : ℕ) : ℝ) * (Real.pi / 2)|
      ≤ |(p : ℝ) - (q : ℝ) * (Real.pi / 2)|

theorem OMA.L1 (m a b i : ℕ) (ha : 1 ≤ a) (hi1 : 1 ≤ i) (hi2 : i ≤ c m) (hib : i ≤ b)
    (hb : b + c m ≤ i + a * c m) (hodd : Odd (Q m + i * Q (m + 1))) :
    OMA.Good (a * P m + b * P (m + 1)) (a * Q m + b * Q (m + 1)) := by
  refine ⟨m, i, hi1, hi2, hodd, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.le_mul_of_pos_left _ ha) (Nat.mul_le_mul_right _ hib)
  · have e1 := OMA.abs_eq m 1 i
    have e2 := OMA.abs_eq m a b
    simp only [one_mul, Nat.cast_one] at e1
    rw [e1, e2]
    have hD := OMA.D_le m
    have hD0 := OMA.D_nonneg (m + 1)
    have hi2' : (i : ℝ) ≤ c m := by exact_mod_cast hi2
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b : ℝ) + c m ≤ i + a * c m := by exact_mod_cast hb
    have h1 : 0 ≤ OMA.D m - i * OMA.D (m + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi2') hD0]
    rw [abs_of_nonneg h1]
    calc OMA.D m - i * OMA.D (m + 1) ≤ a * OMA.D m - b * OMA.D (m + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right hb' hD0,
            mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr ha')]
      _ ≤ |(a : ℝ) * OMA.D m - b * OMA.D (m + 1)| := le_abs_self _

theorem OMA.L2 (m a b : ℕ) (hb1 : 1 ≤ b) (hb : b + 1 ≤ a * c (m + 1))
    (hodd : Odd (Q (m + 1 + 1))) :
    OMA.Good (a * P (m + 1) + b * P (m + 1 + 1)) (a * Q (m + 1) + b * Q (m + 1 + 1)) := by
  have eP : P m + c m * P (m + 1) = 0 * P (m + 1) + 1 * P (m + 1 + 1) := by
    rw [OMA.P_succ2 m]
    ring
  have eQ : Q m + c m * Q (m + 1) = 0 * Q (m + 1) + 1 * Q (m + 1 + 1) := by
    rw [OMA.Q_succ2 m]
    ring
  refine ⟨m, c m, OMA.one_le_c m, le_rfl, ?_, ?_, ?_⟩
  · rw [eQ]
    simpa using hodd
  · rw [eP]
    have h1 : 1 * P (m + 1 + 1) ≤ b * P (m + 1 + 1) := Nat.mul_le_mul_right _ hb1
    omega
  · rw [eP, eQ, OMA.abs_eq (m + 1) 0 1, OMA.abs_eq (m + 1) a b]
    have hD := OMA.D_le (m + 1)
    have hD2 : 0 ≤ OMA.D (m + 1 + 1) := OMA.D_nonneg (m + 2)
    have hb' : (b : ℝ) + 1 ≤ a * c (m + 1) := by exact_mod_cast hb
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_sub, abs_neg,
      abs_of_nonneg hD2]
    calc OMA.D (m + 1 + 1) ≤ a * OMA.D (m + 1) - b * OMA.D (m + 1 + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right hb' hD2]
      _ ≤ |(a : ℝ) * OMA.D (m + 1) - b * OMA.D (m + 1 + 1)| := le_abs_self _

theorem OMA.descent (n : ℕ) : ∀ m a b : ℕ, a + b ≤ n → 1 ≤ a → 1 ≤ b →
    Odd (a * Q m + b * Q (m + 1)) →
    OMA.Good (a * P m + b * P (m + 1)) (a * Q m + b * Q (m + 1)) := by
  induction n with
  | zero =>
    intro m a b h ha hb
    omega
  | succ n ih =>
    intro m a b h ha hb hodd
    have hc := OMA.one_le_c m
    have hCM : c m ≤ a * c m := Nat.le_mul_of_pos_left _ ha
    by_cases hlt : a * c m < b
    · obtain ⟨d, hd⟩ : ∃ d, b = a * c m + d + 1 := ⟨b - a * c m - 1, by omega⟩
      have eP : (d + 1) * P (m + 1) + a * P (m + 1 + 1) = a * P m + b * P (m + 1) := by
        rw [OMA.P_succ2 m, hd]
        ring
      have eQ : (d + 1) * Q (m + 1) + a * Q (m + 1 + 1) = a * Q m + b * Q (m + 1) := by
        rw [OMA.Q_succ2 m, hd]
        ring
      have key := ih (m + 1) (d + 1) a (by omega) (by omega) ha (by rw [eQ]; exact hodd)
      rw [eP, eQ] at key
      exact key
    · rw [Nat.not_lt] at hlt
      -- Start at the largest admissible index. When its denominator
      -- is even we have slack in the bound and can take one step back.
      let i := min b (c m)
      have hi : 1 ≤ i := le_min hb hc
      have hib : i ≤ b := min_le_left _ _
      have hic : i ≤ c m := min_le_right _ _
      rcases Nat.even_or_odd (Q m + i * Q (m + 1)) with he | ho
      · have hB : Odd (Q (m+1)) := by
          by_contra hn
          have hq := Nat.not_odd_iff_even.mp hn
          have hm := (Nat.even_add.mp he).mpr (hq.mul_left i)
          exact Nat.not_even_iff_odd.mpr hodd ((hm.mul_left a).add (hq.mul_left b))
        have gap : b + c m < i + a * c m := by
          rcases le_total b (c m) with h | h
          · have ha' : 1 < a := by
              by_contra! le
              have heq : a = 1 := by omega
              rw [heq, one_mul] at hodd
              rw [show i = b from min_eq_left h] at he
              exact Nat.not_even_iff_odd.mpr hodd he
            have hh := Nat.mul_lt_mul_of_pos_right ha' hc
            rw [show i = b from min_eq_left h]
            omega
          · rw [show i = c m from min_eq_right h] at he ⊢
            have hn : b ≠ a * c m := by
              intro e
              rw [e, mul_assoc, ← mul_add] at hodd
              exact Nat.not_even_iff_odd.mpr hodd (he.mul_left a)
            omega
        by_cases hi' : 1 < i
        · refine OMA.L1 m a b (i-1) ha (by omega) (by omega) (by omega) (by omega) ?_
          by_contra hn
          have h := (Nat.not_odd_iff_even.mp hn).add_odd hB
          rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi] at h
          exact Nat.not_even_iff_odd.mpr h he
        · cases m with
          | zero => exact absurd hB (by change ¬Odd 0; simp)
          | succ m => exact OMA.L2 m a b hb (by omega) hB
      · exact OMA.L1 m a b i ha hi hic hib (by unfold i; omega) ho

theorem OMA.P_pos (m : ℕ) : 1 ≤ P (m + 1) ∧ 1 ≤ P (m + 1 + 1) := by
  induction m with
  | zero =>
    have h1 : P (0 + 1) = 1 := rfl
    have h2 : P (0 + 1 + 1) = c 0 * P (0 + 1) + P 0 := rfl
    have h3 := OMA.one_le_c 0
    rw [h2, h1]
    omega
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [OMA.P_succ2 (m + 1)]
    exact le_trans ih.1 (Nat.le_add_left _ _)

theorem OMA.abs_sin_eq (y : ℝ) (q : ℕ) (hq : Odd q) :
    |Real.sin y| = |Real.cos (y - (q : ℝ) * (Real.pi / 2))| := by
  obtain ⟨r, rfl⟩ := hq
  have e : y = (y - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)) + r * Real.pi + Real.pi / 2 := by
    push_cast
    ring
  rw [congrArg Real.sin e, Real.sin_add_pi_div_two, Real.cos_add_nat_mul_pi, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem OMA.cos_abs_le (u v : ℝ) (h1 : |u| ≤ |v|) (h2 : |v| ≤ Real.pi / 2) :
    |Real.cos v| ≤ |Real.cos u| := by
  have hpi := Real.pi_pos
  have hv0 : 0 ≤ Real.cos |v| :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg v]) h2
  have hle : Real.cos |v| ≤ Real.cos |u| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u) (by linarith) h1
  simp only [Real.cos_abs] at hv0 hle
  rw [abs_of_nonneg hv0, abs_of_nonneg (le_trans hv0 hle)]
  exact hle

theorem OMA.solution : type_of% @OMA.S_oeis_a382815.main := by
  intro k hk
  obtain ⟨hk1, hrec⟩ := hk
  have hpi := Real.pi_pos
  have hr1 : ((⌊(k : ℝ) / Real.pi⌋₊ : ℕ) : ℝ) * Real.pi ≤ k :=
    (le_div_iff₀ hpi).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hpi.le))
  have hr2 : (k : ℝ) < (((⌊(k : ℝ) / Real.pi⌋₊ : ℕ) : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one ((k : ℝ) / Real.pi))
  generalize ⌊(k : ℝ) / Real.pi⌋₊ = r at hr1 hr2
  have hg := OMA.descent ((2 * r + 1) + k) 0 (2 * r + 1) k le_rfl (by omega) hk1
    ⟨r, by simp [Q]⟩
  simp only [Q, P, mul_zero, mul_one, zero_add, add_zero] at hg
  obtain ⟨m, i, hi1, hi2, hodd, hle, habs⟩ := hg
  rcases hle.eq_or_lt with heq | hlt
  · exact ⟨m, i, hi1, hi2, heq.symm, hodd⟩
  · exfalso
    have hN1 : 1 ≤ P m + i * P (m + 1) := by
      have h := (OMA.P_pos m).1
      have h' : 1 * P (m + 1) ≤ i * P (m + 1) := Nat.mul_le_mul_right _ hi1
      omega
    have hlt' := hrec _ hN1 hlt
    have hv : |(k : ℝ) - ((2 * r + 1 : ℕ) : ℝ) * (Real.pi / 2)| ≤ Real.pi / 2 := by
      rw [abs_le]
      push_cast
      constructor <;> nlinarith
    apply not_lt_of_ge _ hlt'
    refine (pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hlt.le).trans
      (pow_le_pow_left₀ (abs_nonneg _) ?_ _)
    rw [OMA.abs_sin_eq _ _ (show Odd (2*r+1) from ⟨r, rfl⟩), OMA.abs_sin_eq _ _ hodd]
    exact OMA.cos_abs_le _ _ habs hv
