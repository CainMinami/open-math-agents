import OMAStatements.S_oeis_a286058
import Mathlib

/-!
# A286058: positions of 1 in the fixed point of 00 -> 001, 1 -> 010

**Tokens.** Cut the word after its leading 00 before every 1. The pieces are A = 10, B = 100 and
C = 1000. A pass maps A, B, C (each followed by a 1, or at the end) to 0100, 010001 and 0100010.
Moving one 0 from the end of each image to its front turns these into 1000 = C, 100010 = CA and
1000100 = CB. So `scan (00 w) ++ 0 = 00 10 w'`, where the tokens of w' are the images of the
tokens of w under τ : A ↦ C, B ↦ CA, C ↦ CB. Each token holds exactly one 1. Hence
`a(n) = 3 + |flat(s_{<n-1})|` for the token sequence s = A τ(A) τ²(A) ….

**Discrepancy.** Let λ = 1.83928… be the tribonacci root and m = λ². Put
`g(s) = |flat s| - m |s|`. The sequence `G(j) = g(τʲ C)` satisfies the tribonacci recurrence and
has no λ-component, so `G(j+2) = (1-λ) G(j+1) - (1/λ) G(j)`. The quadratic form
`G(j+1)² + (λ-1) G(j+1) G(j) + (1/λ) G(j)²` scales by `1/λ`, which gives `|G(j)| ≤ 1.025 · 0.7374^j`.
Every proper prefix of τ(x) is [] or [C]. So the prefixes of τʲ(x) have `|g| ≤ 5.4`, and those
of s have `|g| ≤ 10.8`. Hence `|a(n) - m n| ≤ 11.5`, which gives the limit and, for n ≥ 12, the
band. The first eleven terms are computed.
-/

namespace OMA.P286058

open OMA.S_oeis_a286058 Filter Topology

/-! ### One pass -/

lemma scan_mono : ∀ (u t : List Bool), scan u <+: scan (u ++ t)
  | [], _ => List.nil_prefix
  | [false], t => by rcases t with _ | ⟨_ | _, t⟩ <;> simp [scan]
  | false :: false :: l, t => by simpa [scan] using scan_mono l t
  | false :: true :: l, t => by simpa [scan] using scan_mono (true :: l) t
  | true :: l, t => by simpa [scan] using scan_mono l t

lemma scan_length (u : List Bool) : u.length ≤ (scan u).length := by
  induction u using scan.induct <;> simp [scan, *] <;> omega

lemma word_head (n : ℕ) : ∃ l, word n = false :: false :: l := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    simp [word, hl, scan]

lemma word_length (n : ℕ) : n + 2 ≤ (word n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨l, hl⟩ := word_head n
    have := scan_length l
    simp [word, hl, scan] at ih ⊢
    omega

/-! ### Tokens -/

/-- The tokens A = 10, B = 100, C = 1000 (codes 0, 1, 2). -/
def tok : ℕ → List Bool
  | 0 => [true, false]
  | 1 => [true, false, false]
  | _ => [true, false, false, false]

/-- The token morphism τ : A ↦ C, B ↦ CA, C ↦ CB. -/
def tauT : ℕ → List ℕ
  | 0 => [2]
  | 1 => [2, 0]
  | _ => [2, 1]

def flat (s : List ℕ) : List Bool := s.flatMap tok

def tau (s : List ℕ) : List ℕ := s.flatMap tauT

lemma flat_append (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma tau_single (k : ℕ) : tau [k] = tauT k := by
  simp [tau]

lemma shift (s : List ℕ) : scan (flat s) ++ [false] = false :: flat (tau s) ∧
    scan (false :: flat s) = false :: scan (flat s) := by
  induction s with
  | nil => simp [flat, tau, scan]
  | cons k s ih => rcases k with _ | _ | k <;> simp_all [flat, tau, tok, tauT, scan]

lemma count_flat (s : List ℕ) : (flat s).count true = s.length := by
  have h (k) : (tok k).count true = 1 := by rcases k with _ | _ | k <;> rfl
  simp [flat, List.count_flatMap, Function.comp_def, h]

lemma tau_length_ge (s : List ℕ) : s.length ≤ (tau s).length := by
  induction s with
  | nil => simp
  | cons k s ih => rcases k with _ | _ | k <;> simp [tau, tauT] at ih ⊢ <;> omega

lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, tau_append, ih]

/-! ### The iterates -/

/-- R k: the tokens A τ(A) … τ^(k-1)(A). -/
def R : ℕ → List ℕ
  | 0 => []
  | k + 1 => 0 :: tau (R k)

/-- V k: 00 followed by the word of the tokens R k. -/
def V (k : ℕ) : List Bool := false :: false :: flat (R k)

lemma V_succ (k : ℕ) : scan (V k) ++ [false] = V (k + 1) :=
  congrArg (fun l => false :: false :: true :: l) (shift (R k)).1

lemma word_prefix_V (k : ℕ) : word k <+: V k := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [← V_succ, ← ht]
    exact (scan_mono _ t).trans (List.prefix_append _ _)

lemma R_succ' (k : ℕ) : R (k + 1) = R k ++ tau^[k] [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 0 :: tau (R (k + 1)) = 0 :: tau (R k) ++ _
    rw [Function.iterate_succ_apply', List.cons_append, ← tau_append, ← ih]

lemma V_prefix {k k' : ℕ} (h : k ≤ k') : V k <+: V k' :=
  Nat.rel_of_forall_rel_succ_of_le (· <+: ·)
    (fun k => ⟨flat (tau^[k] [0]), by simp [V, R_succ', flat]⟩) h

lemma R_length (k : ℕ) : k ≤ (R k).length := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.succ_le_succ (ih.trans (tau_length_ge _))

lemma getD_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i false = l₂.getD i false := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq (k i : ℕ) (hi : i < (V k).length) : W i = (V k).getD i false := by
  have hl : i < (word (i + 1)).length := by have := word_length (i + 1); omega
  exact (getD_prefix ((word_prefix_V _).trans (V_prefix (le_max_left _ k))) hl).trans
    (getD_prefix (V_prefix (le_max_right (i + 1) _)) hi).symm

lemma count_W (k N : ℕ) (hN : N ≤ (V k).length) :
    Nat.count (fun i => W i = true) N = ((V k).take N).count true := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.count_append, W_eq k N hN]
    simp [List.getElem?_eq_getElem hN, List.count_singleton]

lemma nth_eq (k j : ℕ) (hj : j < (R k).length) :
    Nat.nth (fun i => W i = true) j = (false :: false :: flat ((R k).take j)).length := by
  set P := false :: false :: flat ((R k).take j) with hP
  obtain ⟨z, hz⟩ : ∃ z, V k = P ++ true :: z := by
    have h : ∀ y l, ∃ z, flat (y :: l) = true :: z := by
      rintro (_ | _ | y) l <;> exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := h (R k)[j] ((R k).drop (j + 1))
    refine ⟨z, ?_⟩
    rw [← hz, ← List.drop_eq_getElem_cons hj]
    simp [V, hP, ← flat_append]
  have hlen : P.length < (V k).length := by simp [hz]
  have hWp : W P.length = true := by
    rw [W_eq k _ hlen, hz, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  have hcount : Nat.count (fun i => W i = true) P.length = j := by
    rw [count_W k _ hlen.le, hz, List.take_left]
    simp [hP, count_flat, hj.le]
  rw [← Nat.nth_count (p := fun i => W i = true) hWp, hcount]

lemma a_eq (n k : ℕ) (hk : n - 1 < (R k).length) :
    a n = (flat ((R k).take (n - 1))).length + 3 := by
  simp [a, nth_eq k _ hk]

/-! ### The tribonacci root -/

lemma lam_exists : ∃ x : ℝ, 1.839286 ≤ x ∧ x ≤ 1.839287 ∧ x ^ 3 - x ^ 2 - x - 1 = 0 := by
  obtain ⟨x, ⟨h1, h2⟩, h⟩ := intermediate_value_Icc (f := fun x : ℝ => x ^ 3 - x ^ 2 - x - 1)
    (a := 1.839286) (b := 1.839287) (by norm_num) (by fun_prop)
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨x, h1, h2, h⟩

/-- The tribonacci root 1.83928…, the growth rate of the token morphism. -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 1.839286 ≤ lam ∧ lam ≤ 1.839287 ∧ lam ^ 3 - lam ^ 2 - lam - 1 = 0 :=
  Classical.choose_spec lam_exists

/-- The limit, λ² = 3.38297… -/
noncomputable def mm : ℝ := lam ^ 2

lemma mm_bounds : 3.382 ≤ mm ∧ mm ≤ 3.383 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold mm
  constructor <;> nlinarith

/-! ### Discrepancy -/

/-- The discrepancy of a list of tokens. -/
noncomputable def g (s : List ℕ) : ℝ := ((flat s).length : ℝ) - mm * s.length

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, flat_append, List.length_append]
  push_cast
  ring

lemma g_nil : g [] = 0 := by simp [g, flat]

/-- `G x j = g (τʲ [x])`. -/
noncomputable def G (x j : ℕ) : ℝ := g (tau^[j] [x])

lemma G_succ (x y j : ℕ) (h : tauT x = [2] ++ [y]) : G x (j + 1) = G 2 j + G y j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single, h, tauIter_append, g_append]

lemma G2_rec (j : ℕ) : G 2 (j + 3) = G 2 (j + 2) + G 2 (j + 1) + G 2 j := by
  have : G 0 (j + 1) = G 2 j := rfl
  linear_combination G_succ 2 1 (j + 2) rfl + G_succ 1 0 (j + 1) rfl + this

/-- `p = λ - 1` and `q = λ² - λ - 1 = 1/λ`. -/
noncomputable def pp : ℝ := lam - 1
noncomputable def qq : ℝ := lam ^ 2 - lam - 1

/-- The λ-component of `G 2` vanishes. -/
lemma G2_rec2 (j : ℕ) : G 2 (j + 2) = -pp * G 2 (j + 1) - qq * G 2 j := by
  have hE := lam_spec.2.2
  unfold pp qq
  induction j with
  | zero =>
    norm_num [G, g, flat, tau, tauT, tok, mm]
    linear_combination (-lam - 2) * hE
  | succ j ih =>
    rw [G2_rec]
    linear_combination lam * ih - G 2 j * hE

/-- The quadratic form, which scales by `q = 1/λ`. -/
noncomputable def QF (j : ℕ) : ℝ :=
  G 2 (j + 1) ^ 2 + pp * G 2 (j + 1) * G 2 j + qq * G 2 j ^ 2

lemma QF_succ (j : ℕ) : QF (j + 1) = qq * QF j := by
  unfold QF
  rw [show j + 1 + 1 = j + 2 from rfl, G2_rec2]
  ring

lemma QF_zero : QF 0 = lam ^ 2 - 3 := by
  have hE := lam_spec.2.2
  norm_num [QF, pp, qq, G, g, flat, tau, tauT, tok, mm]
  linear_combination (lam ^ 3 + 2 * lam ^ 2 - 4 * lam - 8) * hE

lemma G2_bound (j : ℕ) : |G 2 j| ≤ 1.025 * 0.7374 ^ j := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  have hq0 : 0 ≤ qq := by unfold qq; nlinarith
  have hq1 : qq ≤ 0.7374 ^ 2 := by unfold qq; nlinarith
  have hd : 0.3675 ≤ qq - pp ^ 2 / 4 := by unfold qq pp; nlinarith
  have e : QF j = qq ^ j * QF 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [QF_succ, ih, pow_succ]; ring
  have hQ : (qq - pp ^ 2 / 4) * G 2 j ^ 2 ≤ QF j := by
    unfold QF; nlinarith [sq_nonneg (G 2 (j + 1) + pp / 2 * G 2 j)]
  have hQj : QF j ≤ (0.7374 ^ 2) ^ j * 0.383 := by
    rw [e, QF_zero]
    exact mul_le_mul (pow_le_pow_left₀ hq0 hq1 j) (by nlinarith) (by nlinarith) (by positivity)
  have hP : (0 : ℝ) ≤ (0.7374 ^ 2) ^ j := by positivity
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (G 2 j))]

/-! ### Prefixes -/

lemma prefix_append_cases {p U V : List ℕ} (h : p <+: U ++ V) :
    p <+: U ∨ ∃ p', p = U ++ p' ∧ p' <+: V := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append U V) with h1 | h1
  · exact Or.inl h1
  · obtain ⟨p', rfl⟩ := h1
    exact Or.inr ⟨p', rfl, (List.prefix_append_right_inj U).1 h⟩

lemma tok_g_bound (x : ℕ) : |((tok x).length : ℝ) - mm| ≤ 1.4 := by
  obtain ⟨h1, h2⟩ := mm_bounds
  rw [abs_le]
  rcases x with _ | _ | x <;> norm_num [tok] <;> constructor <;> linarith

lemma pre_bound (j : ℕ) : ∀ (x : ℕ) (p : List ℕ), p <+: tau^[j] [x] →
    |g p| ≤ 5.4 - 4 * 0.7374 ^ j := by
  induction j with
  | zero =>
    intro x p hp
    rcases List.prefix_cons_iff.1 hp with rfl | ⟨t, rfl, ht⟩
    · norm_num [g_nil]
    · norm_num [List.prefix_nil.1 ht, g, flat]
      exact (tok_g_bound x).trans (by norm_num)
  | succ j ih =>
    intro x p hp
    rw [Function.iterate_succ_apply, tau_single] at hp
    have h0 : (0 : ℝ) ≤ 0.7374 ^ j := by positivity
    have two : ∀ y, p <+: tau^[j] ([2] ++ [y]) → |g p| ≤ 5.4 - 4 * 0.7374 ^ (j + 1) := by
      intro y hy
      rw [tauIter_append] at hy
      rw [pow_succ]
      rcases prefix_append_cases hy with h1 | ⟨p', rfl, h2⟩
      · linarith [ih 2 p h1]
      · rw [g_append]
        show |G 2 j + g p'| ≤ _
        linarith [abs_add_le (G 2 j) (g p'), G2_bound j, ih y p' h2]
    rcases x with _ | _ | x
    · rw [pow_succ]; linarith [ih 2 p hp]
    · exact two 0 hp
    · exact two 1 hp

lemma R_bound (k : ℕ) : |g (R k)| ≤ 5.4 - 5.4 * 0.7374 ^ k := by
  induction k with
  | zero => simp [R, g_nil]
  | succ k ih =>
    have h : |G 0 k| ≤ 1.4 * 0.7374 ^ k := by
      rcases k with _ | k
      · simpa [G, g, flat] using tok_g_bound 0
      · rw [show G 0 (k + 1) = G 2 k from rfl, pow_succ]
        nlinarith [G2_bound k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 0.7374) k]
    have : (0 : ℝ) ≤ 0.7374 ^ k := by positivity
    rw [R_succ', g_append, pow_succ]
    show |g (R k) + G 0 k| ≤ _
    linarith [abs_add_le (g (R k)) (G 0 k)]

lemma R_pre_bound (k : ℕ) : ∀ p, p <+: R k → |g p| ≤ 10.8 := by
  induction k with
  | zero =>
    intro p hp
    norm_num [List.prefix_nil.1 hp, g_nil]
  | succ k ih =>
    intro p hp
    rw [R_succ'] at hp
    rcases prefix_append_cases hp with h1 | ⟨p', rfl, h2⟩
    · exact ih p h1
    · rw [g_append]
      have : (0 : ℝ) ≤ 0.7374 ^ k := by positivity
      linarith [abs_add_le (g (R k)) (g p'), R_bound k, pre_bound k 0 p' h2]

/-! ### The conjecture -/

lemma key (n : ℕ) (hn : 1 ≤ n) : |(a n : ℝ) - mm * n| ≤ 11.5 := by
  have hk : n - 1 < (R n).length := by have := R_length n; omega
  rw [a_eq n n hk]
  have hb := R_pre_bound n _ (List.take_prefix (n - 1) (R n))
  have hlen : ((R n).take (n - 1)).length = n - 1 := by
    rw [List.length_take]; omega
  obtain ⟨h1, h2⟩ := mm_bounds
  simp only [g, hlen, Nat.cast_sub hn, Nat.cast_one] at hb
  push_cast
  rw [abs_le] at hb ⊢
  constructor <;> linarith

theorem main' : ∃ m : ℝ, (3.38 ≤ m ∧ m < 3.39) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by
  obtain ⟨hm1, hm2⟩ := mm_bounds
  have hdiv : ∀ n : ℕ, 1 ≤ n → |(a n : ℝ) / n - mm| ≤ 11.5 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', mul_comm]
    exact div_le_div_of_nonneg_right (key n hn) hn'.le
  refine ⟨mm, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (eventually_atTop.2 ⟨1, hdiv⟩)
      (tendsto_const_div_atTop_nhds_zero_nat _))
  · intro n hn
    rcases le_or_gt n 11 with hs | hl
    · have : 10 < (R 5).length := by decide
      rw [a_eq n 5 (by omega)]
      interval_cases n <;> norm_num [R, tau, tauT, flat, tok] <;> constructor <;> linarith
    · have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hl
      exact abs_lt.1 ((hdiv n hn).trans_lt (by rw [div_lt_one] <;> linarith))

end OMA.P286058

theorem OMA.solution : type_of% @OMA.S_oeis_a286058.main := OMA.P286058.main'
