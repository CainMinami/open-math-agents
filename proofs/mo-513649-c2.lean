import OMAStatements.S_mo_513649_c2
import Mathlib

namespace HullProof
open OMA.S_mo_513649_c2 Finset

variable {n : ℕ}

abbrev W (n : ℕ) := Fin n → ZMod 2

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma wt_sum (w : W n) : wt w = ∑ j, (w j).val := by
  unfold wt
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases z2_cases (w j) with h | h <;> rw [h] <;> decide

lemma wt_add (u v : W n) : wt (u + v) + 2 * wt (u * v) = wt u + wt v := by
  simp only [wt_sum, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  generalize u j = a
  generalize v j = b
  revert a b
  decide

lemma wt_cast (w : W n) : ((wt w : ℕ) : ZMod 2) = ∑ j, w j := by
  rw [wt_sum]; push_cast
  exact sum_congr rfl fun j _ => ZMod.natCast_zmod_val _

lemma wt_mul_even {u v : W n} (h : u ⬝ᵥ v = 0) : Even (wt (u * v)) := by
  rw [← ZMod.natCast_eq_zero_iff_even, wt_cast]; exact h

lemma wt_mul_odd {u v : W n} (h : u ⬝ᵥ v ≠ 0) : Odd (wt (u * v)) := by
  rw [← ZMod.natCast_eq_one_iff_odd, wt_cast]; exact (z2_cases _).resolve_left h

lemma add_self (h : W n) : h + h = 0 := by
  funext j; simp only [Pi.add_apply, Pi.zero_apply]; generalize h j = a; revert a; decide

lemma add_cancel (a h : W n) : a + h + h = a := by rw [add_assoc, add_self, add_zero]

lemma I_add (u v : W n) : Complex.I ^ wt (u + v) = Complex.I ^ wt u * Complex.I ^ wt v * (-1) ^ wt (u * v) := by
  have h2 : ((-1 : ℂ) ^ wt (u * v)) * (-1) ^ wt (u * v) = 1 := by rw [← mul_pow]; norm_num
  have h : Complex.I ^ wt (u + v) * (-1) ^ wt (u * v) = Complex.I ^ wt u * Complex.I ^ wt v := by
    rw [← Complex.I_sq, ← pow_mul, ← pow_add, ← pow_add, wt_add]
  rw [← h, mul_assoc, h2, mul_one]

lemma shift (S : Finset (W n)) (h : W n) (hS : ∀ a ∈ S, a + h ∈ S) (f : W n → ℂ) :
    ∑ a ∈ S, f (a + h) = ∑ a ∈ S, f a :=
  sum_nbij' (· + h) (· + h) hS hS (fun a _ => add_cancel a h) (fun a _ => add_cancel a h) (fun _ _ => rfl)

lemma zero_of_neg {S : ℂ} (h : S = -S) : S = 0 := self_eq_neg.1 h

variable (C : Submodule (ZMod 2) (Fin n → ZMod 2))

lemma mem_words {w : W n} : w ∈ words C ↔ w ∈ C := by simp [words]

lemma mem_hull {w : W n} : w ∈ hull C ↔ w ∈ C ∧ ∀ d ∈ C, w ⬝ᵥ d = 0 := by simp [hull, mem_words]

lemma words_shift {h : W n} (hh : h ∈ C) : ∀ a ∈ words C, a + h ∈ words C := fun a ha =>
  (mem_words C).2 (C.add_mem ((mem_words C).1 ha) hh)

/-- Orthogonality of characters on the code. -/
lemma inner_sum (w : W n) (hw : w ∈ words C) :
    ∑ v ∈ words C, (-1 : ℂ) ^ wt (w * v) = if w ∈ hull C then ((words C).card : ℂ) else 0 := by
  split_ifs with h
  · rw [sum_congr rfl (g := fun _ => (1 : ℂ))]
    · simp
    · intro v hv
      exact (wt_mul_even (((mem_hull C).1 h).2 v ((mem_words C).1 hv))).neg_one_pow
  · have : ∃ d ∈ C, w ⬝ᵥ d ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h ((mem_hull C).2 ⟨(mem_words C).1 hw, hcon⟩)
    obtain ⟨d, hd, hne⟩ := this
    apply zero_of_neg
    conv_lhs => rw [← shift _ d (words_shift C hd)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    have h1 := wt_add (w * v) (w * d)
    have h2 := wt_mul_odd hne
    rw [mul_add]
    have h3 : (-1 : ℂ) ^ wt (w * v + w * d) = (-1) ^ (wt (w * v) + wt (w * d)) := by
      rw [← h1, pow_add, pow_mul]; norm_num
    rw [h3, pow_add, h2.neg_one_pow]; ring

lemma sq_eq : ((‖p C Complex.I‖ ^ 2 : ℝ) : ℂ) = (words C).card * ∑ w ∈ hull C, Complex.I ^ wt w := by
  have h1 : ((‖p C Complex.I‖ ^ 2 : ℝ) : ℂ) = p C Complex.I * (starRingEnd ℂ) (p C Complex.I) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hunit : ∀ k : ℕ, Complex.I ^ k * (starRingEnd ℂ) (Complex.I ^ k) = 1 := by
    intro k
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  rw [h1]
  unfold p
  rw [map_sum, mul_sum]
  have h2 : ∀ v ∈ words C, (∑ u ∈ words C, Complex.I ^ wt u) * (starRingEnd ℂ) (Complex.I ^ wt v) =
      ∑ w ∈ words C, Complex.I ^ wt w * (-1) ^ wt (w * v) := by
    intro v hv
    rw [← shift _ v (words_shift C ((mem_words C).1 hv)) (fun u => Complex.I ^ wt u), sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [I_add]
    linear_combination (Complex.I ^ wt w * (-1) ^ wt (w * v)) * hunit (wt v)
  rw [sum_congr rfl h2, sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr rfl (fun w hw => by rw [inner_sum C w hw]), mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  have h3 : (words C).filter (fun w => w ∈ hull C) = hull C := by
    ext w
    simp only [mem_filter, mem_words, mem_hull]; tauto
  rw [h3]
  exact sum_congr rfl fun w _ => mul_comm _ _

lemma hull_even {h : W n} (hh : h ∈ hull C) : Even (wt h) := by
  have h1 := ((mem_hull C).1 hh)
  have h2 := wt_mul_even (h1.2 h h1.1)
  have h3 : h * h = h := by
    funext j; simp only [Pi.mul_apply]; generalize h j = a; revert a; decide
  rwa [h3] at h2

lemma four {h : W n} (hh : h ∈ hull C) : 4 ∣ wt h ∨ wt h % 4 = 2 := by
  obtain ⟨k, hk⟩ := hull_even C hh
  omega

lemma good (hall : ∀ h ∈ hull C, 4 ∣ wt h) :
    ‖p C Complex.I‖ ^ 2 = (words C).card * (hull C).card := by
  have h := sq_eq C
  rw [sum_congr rfl (g := fun _ => (1 : ℂ))] at h
  · simp only [sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  · intro w hw
    obtain ⟨k, hk⟩ := hall w hw
    rw [hk, pow_mul, Complex.I_pow_four, one_pow]

lemma bad {h : W n} (hh : h ∈ hull C) (h2 : wt h % 4 = 2) : p C Complex.I = 0 := by
  have hm := (mem_hull C).1 hh
  have hI : Complex.I ^ wt h = -1 := by
    rw [← Nat.div_add_mod (wt h) 4, h2, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_sq]
  have h0 : ∑ w ∈ hull C, Complex.I ^ wt w = 0 := by
    apply zero_of_neg
    conv_lhs => rw [← shift (hull C) h (fun a ha => (mem_hull C).2 ⟨C.add_mem ((mem_hull C).1 ha).1 hm.1,
      fun d hd => by rw [add_dotProduct, ((mem_hull C).1 ha).2 d hd, hm.2 d hd, add_zero]⟩)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [I_add, hI, (wt_mul_even (((mem_hull C).1 hw).2 h hm.1)).neg_one_pow]; ring
  have h3 := sq_eq C
  rw [h0, mul_zero] at h3
  have h4 : ‖p C Complex.I‖ ^ 2 = 0 := by exact_mod_cast h3
  simpa using h4

lemma zero_mem_words : (0 : W n) ∈ words C := (mem_words C).2 C.zero_mem

lemma card_words_pos : 0 < (words C).card := card_pos.2 ⟨0, zero_mem_words C⟩

lemma card_hull_pos : 0 < (hull C).card := card_pos.2 ⟨0, (mem_hull C).2 ⟨C.zero_mem, fun d _ => zero_dotProduct d⟩⟩

lemma zero_iff : p C Complex.I = 0 ↔ ∃ h ∈ hull C, wt h % 4 = 2 := by
  constructor
  · intro h0
    by_contra hcon
    push Not at hcon
    have h := good C (fun h hh => (four C hh).resolve_right (hcon h hh))
    rw [h0] at h
    have h1 : (0 : ℝ) < (words C).card := by exact_mod_cast card_words_pos C
    have h2 : (0 : ℝ) < (hull C).card := by exact_mod_cast card_hull_pos C
    have := mul_pos h1 h2
    simp at h
    rcases h with h | h
    · rw [h] at h1; simp at h1
    · rw [h] at h2; simp at h2
  · rintro ⟨h, hh, h2⟩; exact bad C hh h2

lemma big (h0 : p C Complex.I ≠ 0) : Real.sqrt (words C).card ≤ ‖p C Complex.I‖ := by
  have hg := good C (fun h hh => (four C hh).resolve_right (fun h2 => h0 (bad C hh h2)))
  apply Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [hg]
  have h2 : (1 : ℝ) ≤ (hull C).card := by exact_mod_cast card_hull_pos C
  have h3 : (0 : ℝ) ≤ ((words C).card : ℝ) := by positivity
  exact le_mul_of_one_le_right h3 h2

lemma wt_le (w : W n) : wt w ≤ n := by
  unfold wt; exact (card_filter_le _ _).trans (by simp)

lemma pow_diff (x : ℂ) (k : ℕ) :
    ‖x ^ k - Complex.I ^ k‖ ≤ k * ‖x - Complex.I‖ * (1 + ‖x - Complex.I‖) ^ k := by
  set r := ‖x - Complex.I‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hx : ‖x‖ ≤ 1 + r := by
    have := norm_add_le Complex.I (x - Complex.I)
    rw [add_sub_cancel, Complex.norm_I] at this
    exact this
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - Complex.I ^ (k + 1) = x * (x ^ k - Complex.I ^ k) + Complex.I ^ k * (x - Complex.I) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, ← hr]
    have h1 : ‖x‖ * ‖x ^ k - Complex.I ^ k‖ ≤ (1 + r) * (k * r * (1 + r) ^ k) :=
      mul_le_mul hx ih (norm_nonneg _) (by linarith)
    have h2 : r ≤ r * (1 + r) ^ (k + 1) := le_mul_of_one_le_right hr0 (one_le_pow₀ (by linarith))
    push_cast
    calc _ ≤ (1 + r) * (k * r * (1 + r) ^ k) + r * (1 + r) ^ (k + 1) := add_le_add h1 h2
      _ = _ := by ring

lemma no_root (h0 : p C Complex.I ≠ 0) (x : ℂ)
    (hx : 3 * n * Real.sqrt (words C).card * ‖x - Complex.I‖ < 1) : p C x ≠ 0 := by
  intro hp
  have hb := big C h0
  set r := ‖x - Complex.I‖ with hr
  set N : ℝ := ((words C).card : ℝ) with hN
  have hr0 : 0 ≤ r := norm_nonneg _
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast card_words_pos C
  have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  have hnr : 0 ≤ (n : ℝ) * r := by positivity
  have hnr1 : (n : ℝ) * r ≤ 1 := by nlinarith
  have hexp : (1 + r) ^ n < 3 := by
    calc (1 + r) ^ n ≤ (Real.exp r) ^ n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) n
      _ = Real.exp (n * r) := (Real.exp_nat_mul r n).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 hnr1
      _ < 3 := by linarith [Real.exp_one_lt_d9]
  have hdiff : ‖p C x - p C Complex.I‖ ≤ N * (n * r * 3) := by
    unfold p
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [hN, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w _ => (pow_diff x (wt w)).trans ?_
    rw [← hr]
    have h1 : (wt w : ℝ) ≤ n := by exact_mod_cast wt_le w
    have h2 : (1 + r) ^ wt w ≤ 3 := (pow_le_pow_right₀ (by linarith) (wt_le w)).trans hexp.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hr0) h2 (by positivity) hnr
  rw [hp, zero_sub, norm_neg] at hdiff
  have h3 : Real.sqrt N ≤ Real.sqrt N * (3 * n * Real.sqrt N * r) := by
    refine (hb.trans hdiff).trans (le_of_eq ?_)
    linear_combination (-(3 * n * r : ℝ)) * hss
  nlinarith

end HullProof

theorem OMA.solution : type_of% @OMA.S_mo_513649_c2.main := fun _ C =>
  ⟨HullProof.good C, HullProof.zero_iff C, fun h0 => ⟨HullProof.big C h0, HullProof.no_root C h0⟩⟩
