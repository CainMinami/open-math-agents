import OMAStatements.S_oeis_a285517
import Mathlib

/-!
Proof of the golden ratio limit for A285517. The iterates of 0 -> 11, 1 -> 0011 are doublings
of the iterates h k of f : 0 -> 11, 1 -> 0101 applied to the word 1. With phi the golden ratio
and mu = 2 - 2 phi, the weight w(l) = (number of 1s) - phi (number of 0s) satisfies
w(f l) = mu w(l). A prefix of f(l) of length n is f of a prefix of l of length at most n/2 plus
at most 4 letters, which bounds |w| of a prefix of length n < 2^j by 32 ((5/4)^j - 1), as
|mu| <= 5/4. Hence the number of 1s among the first n letters is n phi/(1+phi) + o(n), and the
n-th 1 sits at n (1+phi)/phi + o(n) = n phi + o(n).
-/

namespace OMA.P_oeis_a285517

open OMA.S_oeis_a285517 Filter Topology Real goldenRatio

/-- The morphism 0 -> 11, 1 -> 0101. -/
def f : ℕ → List ℕ
  | 0 => [1, 1]
  | _ => [0, 1, 0, 1]

/-- Iterates of f on the word 1. -/
def h : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (h k).flatMap f

/-- Doubling of every letter. -/
def dbl (l : List ℕ) : List ℕ := l.flatMap (fun x => [x, x])

theorem sub_dbl (l : List ℕ) : (dbl l).flatMap sub = dbl (l.flatMap f) := by
  simp only [dbl, List.flatMap_assoc]
  congr; funext x; cases x <;> rfl

theorem iter_dbl : ∀ k, iter (k + 1) = dbl (h k)
  | 0 => rfl
  | k + 1 => (congrArg (·.flatMap sub) (iter_dbl k)).trans (sub_dbl _)

theorem collapse_dbl : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 1) → collapse (dbl l) = l
  | [], _ => rfl
  | x :: l, hl => by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 (hl x (.head _))
    all_goals exact congrArg _ (collapse_dbl l fun y hy => hl y (.tail _ hy))

theorem h_letters : ∀ k, ∀ x ∈ h k, x ≤ 1
  | 0 => by decide
  | _ + 1 => List.forall_mem_flatMap.2 fun y _ => by cases y <;> simp [f]

theorem take_dbl : ∀ (l : List ℕ) (n), (dbl l).take (2 * n) = dbl (l.take n)
  | [], _ => by simp [dbl]
  | _ :: _, 0 => rfl
  | x :: l, n + 1 => congrArg (x :: x :: ·) (take_dbl l n)

theorem len_dbl (l : List ℕ) : (dbl l).length = 2 * l.length := by
  simp [dbl, mul_comm]

theorem len_flatMap_f (l : List ℕ) : 2 * l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp [f] at ih ⊢ <;> omega

theorem len_h (k : ℕ) : k < (h k).length := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    have := len_flatMap_f (h k)
    show _ < ((h k).flatMap f).length
    omega

theorem h_step : ∀ k, h k <+: h (k + 2)
  | 0 => by decide
  | k + 1 => (h_step k).flatMap f

theorem h_chain (k : ℕ) : ∀ d, h k <+: h (k + 2 * d)
  | 0 => List.prefix_rfl
  | d + 1 => (h_chain k d).trans (h_step _)

theorem c_form (m n : ℕ) (hm : m < n) : (h (4 * n - 1))[m]? = some (c (m + 1)) := by
  have hl := len_h (4 * n - 1)
  have e : (List.range (2 * (m + 1))).map (fun i => b (i + 1)) =
      (dbl (h (4 * n - 1))).take (2 * (m + 1)) := by
    apply List.ext_getElem
    · simp [len_dbl]; omega
    · intro i h1 _
      simp at h1
      have hp : dbl (h (2 * i + 1)) <+: dbl (h (4 * n - 1)) := by
        rw [show 4 * n - 1 = 2 * i + 1 + 2 * (2 * n - i - 1) by omega]
        exact (h_chain _ _).flatMap _
      have hi : i < (dbl (h (2 * i + 1))).length := by
        have := len_h (2 * i + 1); rw [len_dbl]; omega
      rw [List.getElem_map, List.getElem_range, List.getElem_take, ← hp.getElem hi, b,
        show 2 * (i + 1) = 2 * i + 1 + 1 by ring, iter_dbl, Nat.add_sub_cancel,
        List.getD_eq_getElem _ _ hi]
  unfold c
  rw [e, take_dbl, collapse_dbl _ fun x hx => h_letters _ x (List.mem_of_mem_take hx)]
  simp [List.getD_eq_getElem?_getD, show m < (h (4 * n - 1)).length by omega]

/-- The weight: number of 1s minus phi times number of 0s. -/
noncomputable def w (l : List ℕ) : ℝ := (l.map (fun x => if x = 0 then -φ else 1)).sum

theorem w_append (l1 l2 : List ℕ) : w (l1 ++ l2) = w l1 + w l2 := by
  simp [w]

theorem w_le (l : List ℕ) (hl : l.length ≤ 4) : |w l| ≤ 8 := by
  have := goldenRatio_pos
  have := goldenRatio_lt_two
  have : |w l| ≤ 2 * l.length := by
    clear hl
    induction l with
    | nil => simp [w]
    | cons x l ih =>
      simp only [w, List.map_cons, List.sum_cons, List.length_cons, abs_le] at ih ⊢
      push_cast
      split_ifs <;> constructor <;> linarith [ih.1, ih.2]
  have : (l.length : ℝ) ≤ 4 := by exact_mod_cast hl
  linarith

theorem w_f (x : ℕ) : w (f x) = (2 - 2 * φ) * w [x] := by
  cases x <;> simp [w, f] <;> nlinarith [goldenRatio_sq]

theorem step (l : List ℕ) (n : ℕ) :
    ∃ m, 2 * m ≤ n ∧ |w ((l.flatMap f).take n) - (2 - 2 * φ) * w (l.take m)| ≤ 8 := by
  induction l generalizing n with
  | nil => exact ⟨0, by omega, by simp [w]⟩
  | cons x l ih =>
    have h2 : 2 ≤ (f x).length ∧ (f x).length ≤ 4 := by cases x <;> simp [f]
    rw [List.flatMap_cons, List.take_append]
    by_cases hn : n ≤ (f x).length
    · refine ⟨0, by omega, ?_⟩
      have h1 := w_le ((f x).take n) ((List.length_take_le' _ _).trans h2.2)
      simpa [Nat.sub_eq_zero_of_le hn, show w [] = 0 from rfl] using h1
    · obtain ⟨m, hm, hb⟩ := ih (n - (f x).length)
      refine ⟨m + 1, by omega, ?_⟩
      rw [List.take_of_length_le (by omega), w_append, List.take_succ_cons,
        show w (x :: l.take m) = w [x] + w (l.take m) from w_append [x] _, mul_add, ← w_f,
        add_sub_add_left_eq_sub]
      exact hb

theorem bound : ∀ j k n : ℕ, n < 2 ^ j → |w ((h k).take n)| ≤ 32 * (5 / 4) ^ j - 32
  | 0, _, n, hn => by simp [show n = 0 by simpa using hn, w]
  | j + 1, k, n, hn => by
    have : (1 : ℝ) ≤ (5 / 4) ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    cases k with
    | zero =>
      have := w_le ((h 0).take n) ((List.length_take_le' _ _).trans (by decide))
      linarith
    | succ k =>
      obtain ⟨m, hm, hb⟩ := step (h k) n
      have hi := bound j k m (by rw [pow_succ] at hn; omega)
      have e : |(2 - 2 * φ) * w ((h k).take m)| ≤ 5 / 4 * (32 * (5 / 4) ^ j - 32) := by
        rw [abs_mul]
        refine mul_le_mul (abs_le.2 ?_) hi (abs_nonneg _) (by norm_num)
        constructor <;> nlinarith [goldenRatio_sq, one_lt_goldenRatio]
      have := abs_sub_abs_le_abs_sub (w (((h k).flatMap f).take n)) ((2 - 2 * φ) * w ((h k).take m))
      show |w (((h k).flatMap f).take n)| ≤ _
      linarith

/-- The predicate of A285517. -/
abbrev p (m : ℕ) : Prop := 0 < m ∧ c m = 1

/-- Number of 1s among c 1, ..., c n. -/
noncomputable def N1 (n : ℕ) : ℕ := Nat.count p (n + 1)

theorem cnt (n : ℕ) : ∀ m ≤ n, w ((h (4 * n - 1)).take m) = (1 + φ) * N1 m - φ * m
  | 0, _ => by simp [w, N1, p, Nat.count_succ]
  | m + 1, hm => by
    have hc := c_form m n hm
    have e : N1 (m + 1) = N1 m + if c (m + 1) = 1 then 1 else 0 := by
      unfold N1; rw [Nat.count_succ _ (m + 1)]; simp [p]
    rw [List.take_add_one, w_append, cnt n m (by omega), hc, e]
    have := h_letters _ _ (List.mem_of_getElem? hc)
    obtain h | h : c (m + 1) = 0 ∨ c (m + 1) = 1 := by omega
    all_goals simp [w, h]; ring

theorem disc (n : ℕ) : |(1 + φ) * N1 n - φ * n| ≤ 40 * (5 / 4) ^ Nat.log 2 n := by
  rw [← cnt n n le_rfl]
  refine (bound (Nat.log 2 n + 1) _ n (Nat.lt_pow_succ_log_self one_lt_two n)).trans ?_
  rw [pow_succ]
  linarith

theorem N1_lim : Tendsto (fun n : ℕ => (N1 n : ℝ) / n) atTop (𝓝 (φ / (1 + φ))) := by
  have := goldenRatio_pos
  have hD : Tendsto (fun n : ℕ => ((1 + φ) * N1 n - φ * n) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => 40 * (5 / 8) ^ Nat.log 2 n) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [norm_div, Real.norm_natCast, div_le_iff₀ (by positivity)]
      calc _ ≤ 40 * (5 / 4 : ℝ) ^ Nat.log 2 n := disc n
        _ = 40 * (5 / 8) ^ Nat.log 2 n * 2 ^ Nat.log 2 n := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ _ := by gcongr; exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5 / 8 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_atTop_atTop_of_monotone (fun _ _ => Nat.log_mono_right)
        fun k => ⟨2 ^ k, (Nat.log_pow one_lt_two k).ge⟩)).const_mul 40
  have := (hD.add_const φ).div_const (1 + φ)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem p_inf : (Set.ofPred p).Infinite := fun hf => by
  have := goldenRatio_pos
  refine (show 0 < φ / (1 + φ) by positivity).not_ge <| le_of_tendsto_of_tendsto' N1_lim
    (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card : ℝ)) fun n => ?_
  gcongr
  exact Nat.count_le_card hf _

theorem final : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  have := goldenRatio_pos
  have hat : Tendsto a atTop atTop :=
    (Nat.nth_strictMono p_inf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have hlim := (N1_lim.comp hat).inv₀ (ne_of_gt (by positivity))
  rw [inv_div, show (1 + φ) / φ = φ by
    rw [div_eq_iff goldenRatio_ne_zero]; nlinarith [goldenRatio_sq]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : N1 (a n) = n := by
    unfold N1 a
    rw [Nat.count_succ, Nat.count_nth_of_infinite p_inf, if_pos (Nat.nth_mem_of_infinite p_inf _)]
    omega
  simp [hN]

end OMA.P_oeis_a285517

theorem OMA.solution : type_of% @OMA.S_oeis_a285517.main := OMA.P_oeis_a285517.final
