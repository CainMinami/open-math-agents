import OMAStatements.S_arxiv_1807_02388_c2
import Mathlib

/-!
Proof of arxiv-1807.02388-c2. Source of the argument: the classification of the numerical solutions of the
reflection equation is due to A. Mudrov, Characters of the U_q(gl(n)) reflection equation algebra,
Lett. Math. Phys. 60 (2002), https://arxiv.org/abs/math/0204296; the matching with generalized Satake diagrams
is described by V. Regelskis and B. Vlaar, https://arxiv.org/abs/1807.02388, before Conjecture 1.
The proof below is a new one for invertible solutions: the entries of the reflection equation give a list of
quadratic relations; they force an invertible solution with zero first diagonal entry to split off the
outermost antidiagonal 2 x 2 block, and the inner block solves the same equations (induction on the size).
The matching with diagrams is checked on the generators of the coideal subalgebra.
-/

namespace RE
variable {F : Type} [Field F]

def T (k : ℕ → ℕ → F) (lo m x y : ℕ) : F := ∑ e ∈ Finset.Ico lo m, k x e * k e y

def EntryEq (q : F) (k : ℕ → ℕ → F) (lo a b c d : ℕ) : Prop :=
  (if a = b then q else 1) * ((if a = d then q else 1) * (k b d * k a c)
      + if a = d then (q - q⁻¹) * T k lo a b c else 0)
    + (if a < b then (q - q⁻¹) * ((if b = d then q else 1) * (k a d * k b c)
      + if b = d then (q - q⁻¹) * T k lo b a c else 0) else 0)
  = (if c = d then q else 1) * ((if b = c then q else 1) * (k a c * k b d)
      + if b = c then (q - q⁻¹) * T k lo b a d else 0)
    + (if c < d then (q - q⁻¹) * ((if b = d then q else 1) * (k a d * k b c)
      + if b = d then (q - q⁻¹) * T k lo b a c else 0) else 0)

structure Rel (q : F) (k : ℕ → ℕ → F) (lo hi : ℕ) : Prop where
  row : ∀ a c d, lo ≤ a → a < hi → lo ≤ c → c < hi → lo ≤ d → d < hi → a ≠ c → a ≠ d → c ≠ d →
    k a c * k a d = 0
  col : ∀ a b c, lo ≤ a → a < hi → lo ≤ b → b < hi → lo ≤ c → c < hi → a ≠ c → b ≠ c → a ≠ b →
    k a c * k b c = 0
  anti : ∀ a b c d, lo ≤ a → b < hi → lo ≤ d → c < hi → a < b → d < c → a ≠ d → b ≠ c → b ≠ d →
    k a d * k b c = 0
  anti2 : ∀ a b c d, lo ≤ b → a < hi → lo ≤ c → d < hi → b < a → c < d → a ≠ d → b ≠ c → b ≠ d →
    k a d * k b c = 0
  e1 : ∀ a b c, lo ≤ a → a < hi → lo ≤ c → c < hi → (a < b ∧ b < c ∨ c < b ∧ b < a) →
    q * (k a b * k b c) + (q - q⁻¹) * T k lo b a c = 0
  e2 : ∀ a b c, lo ≤ a → a < hi → lo ≤ b → b < hi → lo ≤ c → c < hi → a ≠ b → a ≠ c → b ≠ c →
    (q - 1) * (k b a * k a c) + (q - q⁻¹) * T k lo a b c
      + ((if a < b then 1 else 0) - (if c < a then 1 else 0)) * (q - q⁻¹) * (k a a * k b c) = 0
  e3 : ∀ a b, lo ≤ a → a < b → b < hi → T k lo a b b + k a a * k b b = T k lo b a a
  e4 : ∀ a c, lo ≤ a → a < c → c < hi → k a a * k a c + T k lo a a c = 0
  e5 : ∀ a c, lo ≤ c → c < a → a < hi → T k lo a a c = 0
  e4' : ∀ a b, lo ≤ a → a < b → b < hi → k b a * k a a + T k lo a b a = 0
  e5' : ∀ a b, lo ≤ b → b < a → a < hi → T k lo a b a = 0

lemma omega_ne {q : F} (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq
  have : q * (q - q⁻¹) = 0 := by rw [h]; ring
  rw [mul_sub, mul_inv_cancel₀ hq0] at this
  linear_combination this

lemma q_ne_one {q : F} (hq : q ^ 2 ≠ 1) : q - 1 ≠ 0 := by
  intro h
  apply hq
  have : q = 1 := by linear_combination h
  rw [this]; ring

lemma rel_of_entry {q : F} (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1) {k : ℕ → ℕ → F} {lo hi : ℕ}
    (h : ∀ a b c d, lo ≤ a → a < hi → lo ≤ b → b < hi → lo ≤ c → c < hi → lo ≤ d → d < hi →
      EntryEq q k lo a b c d) : Rel q k lo hi := by
  have hw := omega_ne hq0 hq
  have h1 := q_ne_one hq
  have hi1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  have h1' : q⁻¹ - 1 ≠ 0 := by
    intro h0
    apply h1
    have : q * (q⁻¹ - 1) = 0 := by rw [h0]; ring
    linear_combination hi1 - this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c d ha ha' hc hc' hd hd' hac had hcd
    have e := h a a c d ha ha' ha ha' hc hc' hd hd'
    simp only [EntryEq, if_neg had, if_neg hac, if_neg hcd, lt_irrefl, if_true, if_false] at e
    split_ifs at e
    · apply (mul_eq_zero.1 (_ : (q⁻¹ - 1) * (k a c * k a d) = 0)).resolve_left h1'
      linear_combination e
    · apply (mul_eq_zero.1 (_ : (q - 1) * (k a c * k a d) = 0)).resolve_left h1
      linear_combination e
  · intro a b c ha ha' hb hb' hc hc' hac hbc hab
    have e := h a b c c ha ha' hb hb' hc hc' hc hc'
    simp only [EntryEq, if_neg hac, if_neg hbc, if_neg hab, lt_irrefl, if_true, if_false] at e
    split_ifs at e
    · apply (mul_eq_zero.1 (_ : (q⁻¹ - 1) * (k a c * k b c) = 0)).resolve_left h1'
      linear_combination -e
    · apply (mul_eq_zero.1 (_ : (q - 1) * (k a c * k b c) = 0)).resolve_left h1
      linear_combination -e
  · intro a b c d ha hb hd hc hab hdc had hbc hbd
    have e := h a b c d ha (by omega) (by omega) hb (by omega) hc hd (by omega)
    simp only [EntryEq, if_neg had, if_neg hbc, if_neg hbd, if_pos hab, if_neg (show ¬ a = b by omega),
      if_neg (show ¬ c = d by omega), if_neg (show ¬ c < d by omega)] at e
    apply (mul_eq_zero.1 (_ : (q - q⁻¹) * (k a d * k b c) = 0)).resolve_left hw
    linear_combination e
  · intro a b c d hb ha hc hd hab hdc had hbc hbd
    have e := h a b c d (by omega) ha hb (by omega) hc (by omega) (by omega) hd
    simp only [EntryEq, if_neg had, if_neg hbc, if_neg hbd, if_neg (show ¬ a < b by omega),
      if_neg (show ¬ a = b by omega), if_neg (show ¬ c = d by omega), if_pos hdc] at e
    apply (mul_eq_zero.1 (_ : (q - q⁻¹) * (k a d * k b c) = 0)).resolve_left hw
    linear_combination -e
  · intro a b c ha ha' hc hc' hh
    have e := h a b c b ha ha' (by omega) (by omega) hc hc' (by omega) (by omega)
    rcases hh with hh | hh
    · simp only [EntryEq, if_neg (show ¬ a = b by omega), if_neg (show ¬ b = c by omega),
        if_neg (show ¬ c = b by omega), if_pos hh.1, if_neg (show ¬ c < b by omega), if_true] at e
      apply (mul_eq_zero.1 (_ : (q - q⁻¹) * (q * (k a b * k b c) + (q - q⁻¹) * T k lo b a c) = 0)).resolve_left hw
      linear_combination e
    · simp only [EntryEq, if_neg (show ¬ a = b by omega), if_neg (show ¬ b = c by omega),
        if_neg (show ¬ c = b by omega), if_pos hh.1, if_neg (show ¬ a < b by omega), if_true] at e
      apply (mul_eq_zero.1 (_ : (q - q⁻¹) * (q * (k a b * k b c) + (q - q⁻¹) * T k lo b a c) = 0)).resolve_left hw
      linear_combination -e
  · intro a b c ha ha' hb hb' hc hc' hab hac hbc
    have e := h a b c a ha ha' hb hb' hc hc' ha ha'
    simp only [EntryEq, if_neg hab, if_neg hbc, if_neg (show ¬ b = a by omega),
      if_neg (show ¬ c = a by omega), if_true] at e
    split_ifs at e ⊢ <;> linear_combination e
  · intro a b ha hab hb
    have e := h a b b a ha (by omega) (by omega) hb (by omega) hb ha (by omega)
    simp only [EntryEq, if_neg (show ¬ a = b by omega), if_neg (show ¬ b = a by omega), if_pos hab,
      if_neg (show ¬ b < a by omega), if_true] at e
    apply mul_left_cancel₀ hw
    linear_combination e
  · intro a c ha hac hc
    have e := h a a c a ha (by omega) ha (by omega) (by omega) hc ha (by omega)
    simp only [EntryEq, if_neg (show ¬ a = c by omega), if_neg (show ¬ c = a by omega),
      if_neg (show ¬ c < a by omega), lt_irrefl, if_true, if_false] at e
    apply (mul_eq_zero.1 (_ : (q * (q - q⁻¹)) * (k a a * k a c + T k lo a a c) = 0)).resolve_left
      (mul_ne_zero hq0 hw)
    linear_combination e - (k a a * k a c) * hi1
  · intro a c hc hac ha
    have e := h a a c a (by omega) ha (by omega) ha hc (by omega) (by omega) ha
    simp only [EntryEq, if_neg (show ¬ a = c by omega), if_neg (show ¬ c = a by omega),
      if_pos hac, lt_irrefl, if_true, if_false] at e
    apply (mul_eq_zero.1 (_ : ((q - q⁻¹) * q⁻¹) * T k lo a a c = 0)).resolve_left
      (mul_ne_zero hw (inv_ne_zero hq0))
    linear_combination e - (k a a * k a c) * hi1
  · intro a b ha hab hb
    have e := h a b a a ha (by omega) (by omega) hb ha (by omega) ha (by omega)
    simp only [EntryEq, if_neg (show ¬ a = b by omega), if_neg (show ¬ b = a by omega), if_pos hab,
      lt_irrefl, if_true, if_false] at e
    apply (mul_eq_zero.1 (_ : (q - q⁻¹) * (k b a * k a a + T k lo a b a) = 0)).resolve_left hw
    linear_combination e
  · intro a b hb hab ha
    have e := h a b a a (by omega) ha hb (by omega) (by omega) ha (by omega) ha
    simp only [EntryEq, if_neg (show ¬ a = b by omega), if_neg (show ¬ b = a by omega),
      if_neg (show ¬ a < b by omega), lt_irrefl, if_true, if_false] at e
    apply (mul_eq_zero.1 (_ : (q - q⁻¹) * T k lo a b a = 0)).resolve_left hw
    linear_combination e

lemma entry_of_rel {q : F} (hq0 : q ≠ 0) {k : ℕ → ℕ → F} {lo hi : ℕ} (h : Rel q k lo hi)
    (a b c d : ℕ) (ha : lo ≤ a) (ha' : a < hi) (hb : lo ≤ b) (hb' : b < hi) (hc : lo ≤ c) (hc' : c < hi)
    (hd : lo ≤ d) (hd' : d < hi) : EntryEq q k lo a b c d := by
  have hi1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  unfold EntryEq
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      simp only [lt_irrefl, if_true, if_false]
    · by_cases had : a = d
      · subst had
        simp only [if_neg hcd, if_neg (show ¬ a = c by omega), lt_irrefl, if_true, if_false]
        rcases lt_or_gt_of_ne hcd with h1 | h1
        · rw [if_pos h1, h.e5 a c hc h1 ha']; linear_combination (k a a * k a c) * hi1
        · rw [if_neg (by omega)]
          linear_combination q * (q - q⁻¹) * h.e4 a c ha h1 hc' + (k a a * k a c) * hi1
      · by_cases hac : a = c
        · subst hac
          simp only [if_neg had, lt_irrefl, if_true, if_false]
          rcases lt_or_gt_of_ne hcd with h1 | h1
          · rw [if_pos h1]; linear_combination -(q - q⁻¹) * h.e4 a d ha h1 hd'
          · rw [if_neg (by omega), h.e5 a d hd h1 ha']; ring
        · have e := h.row a c d ha ha' hc hc' hd hd' hac had hcd
          simp only [if_neg had, if_neg hac, if_neg hcd, lt_irrefl, if_true, if_false]
          split_ifs
          · linear_combination (q⁻¹ - 1) * e
          · linear_combination (q - 1) * e
  · by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        simp only [if_neg hab, if_neg (show ¬ b = a by omega), lt_irrefl, if_true, if_false]
        rcases lt_or_gt_of_ne hab with h1 | h1
        · rw [if_pos h1]; linear_combination (q - q⁻¹) * h.e4' a b ha h1 hb'
        · rw [if_neg (by omega), h.e5' a b hb h1 ha']; ring
      · by_cases hbc : b = c
        · subst hbc
          simp only [if_neg hab, lt_irrefl, if_true, if_false]
          rcases lt_or_gt_of_ne hab with h1 | h1
          · rw [if_pos h1, h.e5' b a ha h1 hb']; linear_combination -(k a b * k b b) * hi1
          · rw [if_neg (by omega)]
            linear_combination -q * (q - q⁻¹) * h.e4' b a hb h1 ha' - (k a b * k b b) * hi1
        · have e := h.col a b c ha ha' hb hb' hc hc' hac hbc hab
          simp only [if_neg hab, if_neg hac, if_neg hbc, lt_irrefl, if_true, if_false]
          split_ifs
          · linear_combination -(q⁻¹ - 1) * e
          · linear_combination -(q - 1) * e
    · by_cases had : a = d
      · subst had
        by_cases hbc : b = c
        · subst hbc
          simp only [if_neg hab, if_neg hcd, if_true]
          rcases lt_or_gt_of_ne hab with h1 | h1
          · rw [if_pos h1, if_neg (by omega)]; linear_combination (q - q⁻¹) * h.e3 a b ha h1 hb'
          · rw [if_neg (by omega), if_pos h1]; linear_combination -(q - q⁻¹) * h.e3 b a hb h1 ha'
        · have e := h.e2 a b c ha ha' hb hb' hc hc' hab (by omega) hbc
          simp only [if_neg hab, if_neg hbc, if_neg hcd, if_neg (show ¬ b = a by omega), if_true]
          split_ifs at e ⊢ <;> linear_combination e
      · by_cases hbc : b = c
        · subst hbc
          have e := h.e2 b a d hb hb' ha ha' hd hd' (by omega) hcd had
          simp only [if_neg hab, if_neg had, if_neg hcd, if_true]
          split_ifs at e ⊢ <;> first | (exfalso; omega) | linear_combination -e
        · by_cases hbd : b = d
          · subst hbd
            simp only [if_neg hab, if_neg hbc, if_neg hcd, if_true]
            by_cases h1 : a < b
            · by_cases h2 : c < b
              · rw [if_pos h1, if_pos h2]; ring
              · rw [if_pos h1, if_neg h2]
                linear_combination (q - q⁻¹) * h.e1 a b c ha ha' hc hc' (by omega)
            · by_cases h2 : c < b
              · rw [if_neg h1, if_pos h2]
                linear_combination -(q - q⁻¹) * h.e1 a b c ha ha' hc hc' (by omega)
              · rw [if_neg h1, if_neg h2]; ring
          · simp only [if_neg hab, if_neg had, if_neg hbc, if_neg hcd, if_neg hbd]
            by_cases h1 : a < b
            · by_cases h2 : c < d
              · rw [if_pos h1, if_pos h2]; ring
              · rw [if_pos h1, if_neg h2]
                linear_combination (q - q⁻¹) * h.anti a b c d ha hb' hd hc' h1 (by omega) had hbc hbd
            · by_cases h2 : c < d
              · rw [if_neg h1, if_pos h2]
                linear_combination -(q - q⁻¹) * h.anti2 a b c d hb ha' hc hd' (by omega) h2 had hbc hbd
              · rw [if_neg h1, if_neg h2]; ring

structure Std (lo hi l : ℕ) (lam mu : F) (k : ℕ → ℕ → F) : Prop where
  le : lo + 2 * l ≤ hi
  diag : ∀ x, lo ≤ x → x < hi → k x x = if x < lo + l then 0 else if x + l < hi then lam else lam + mu
  prod : ∀ x y, lo ≤ x → x < hi → lo ≤ y → y < hi → x ≠ y → x + y + 1 = lo + hi →
    (y < lo + l ∨ hi ≤ y + l) → k x y * k y x = -(lam * mu)
  off : ∀ x y, lo ≤ x → x < hi → lo ≤ y → y < hi → x ≠ y →
    ¬(x + y + 1 = lo + hi ∧ (y < lo + l ∨ hi ≤ y + l)) → k x y = 0

lemma T_self (k : ℕ → ℕ → F) (lo x y : ℕ) : T k lo lo x y = 0 := by simp [T]

lemma T_single (k : ℕ → ℕ → F) (lo m x y e : ℕ) (he : lo ≤ e) (he' : e < m)
    (h : ∀ i, lo ≤ i → i < m → i ≠ e → k x i * k i y = 0) : T k lo m x y = k x e * k e y := by
  unfold T
  apply Finset.sum_eq_single e
  · intro i hi hne
    rw [Finset.mem_Ico] at hi
    exact h i hi.1 hi.2 hne
  · intro hn
    exact absurd (Finset.mem_Ico.2 ⟨he, he'⟩) hn

lemma T_zero (k : ℕ → ℕ → F) (lo m x y : ℕ)
    (h : ∀ i, lo ≤ i → i < m → k x i * k i y = 0) : T k lo m x y = 0 := by
  unfold T
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact h i hi.1 hi.2

lemma T_two (k : ℕ → ℕ → F) (lo m x y e f : ℕ) (he : lo ≤ e) (he' : e < m) (hf : lo ≤ f) (hf' : f < m)
    (hef : e ≠ f) (h : ∀ i, lo ≤ i → i < m → i ≠ e → i ≠ f → k x i * k i y = 0) :
    T k lo m x y = k x e * k e y + k x f * k f y := by
  unfold T
  apply Finset.sum_eq_add_of_mem e f (Finset.mem_Ico.2 ⟨he, he'⟩) (Finset.mem_Ico.2 ⟨hf, hf'⟩) hef
  intro i hi hne
  rw [Finset.mem_Ico] at hi
  exact h i hi.1 hi.2 hne.1 hne.2

lemma T_shift (k : ℕ → ℕ → F) (lo m x y : ℕ) (h : k x lo = 0) : T k lo m x y = T k (lo + 1) m x y := by
  unfold T
  rcases Nat.lt_or_ge lo m with h1 | h1
  · rw [Finset.sum_eq_sum_Ico_succ_bot h1, h]; ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]

/-- The scalar case: the first diagonal entry is nonzero. -/
lemma std_scalar {q : F} {k : ℕ → ℕ → F} {lo hi : ℕ} (hlt : lo < hi) (h : Rel q k lo hi)
    (h0 : k lo lo ≠ 0) : Std lo hi 0 (k lo lo) 1 k := by
  have hr : ∀ c, lo < c → c < hi → k lo c = 0 := by
    intro c hc hc'
    have e := h.e4 lo c le_rfl hc hc'
    rw [T_self, add_zero] at e
    exact (mul_eq_zero.1 e).resolve_left h0
  have hd : ∀ b, lo ≤ b → b < hi → k b b = k lo lo := by
    intro b hb hb'
    rcases Nat.eq_or_lt_of_le hb with h1 | h1
    · rw [← h1]
    have e := h.e3 lo b le_rfl h1 hb'
    rw [T_self, zero_add, T_single k lo b lo lo lo le_rfl h1] at e
    · exact mul_left_cancel₀ h0 e
    · intro i hi1 hi2 hi3
      rw [hr i (by omega) (by omega), zero_mul]
  have ho : ∀ a, lo ≤ a → a < hi → ∀ c, lo ≤ c → c < hi → a ≠ c → k a c = 0 ∧ k c a = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha ha' c hc hc' hac
      rcases Nat.lt_or_ge c a with h1 | h1
      · have := ih c h1 hc hc' a ha ha' (by omega)
        exact ⟨this.2, this.1⟩
      · have hlt : a < c := by omega
        have e1 := h.e4 a c ha hlt hc'
        have e2 := h.e4' a c ha hlt hc'
        rw [T_zero, add_zero] at e1 e2
        · rw [hd a ha ha'] at e1 e2
          exact ⟨(mul_eq_zero.1 e1).resolve_left h0, (mul_eq_zero.1 e2).resolve_right h0⟩
        · intro i hi1 hi2
          rw [(ih i hi2 hi1 (by omega) a ha ha' (by omega)).1, mul_zero]
        · intro i hi1 hi2
          rw [(ih i hi2 hi1 (by omega) a ha ha' (by omega)).2, zero_mul]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x hx hx'
    rw [if_neg (by omega), if_pos (by omega), hd x hx hx']
  · intro x y hx hx' hy hy' hxy h1 h2
    omega
  · intro x y hx hx' hy hy' hxy _
    exact (ho x hx hx' y hy hy' hxy).1

/-- Adding one outer layer. -/
lemma std_extend {k : ℕ → ℕ → F} {lo hi l : ℕ} {lam mu : F} (hlt : lo + 1 < hi)
    (hin : Std (lo + 1) (hi - 1) l lam mu k) (h00 : k lo lo = 0)
    (hr : ∀ y, lo < y → y + 1 < hi → k lo y = 0) (hc : ∀ x, lo < x → x + 1 < hi → k x lo = 0)
    (hr' : ∀ y, lo < y → y + 1 < hi → k (hi - 1) y = 0)
    (hc' : ∀ x, lo < x → x + 1 < hi → k x (hi - 1) = 0)
    (ht : k (hi - 1) (hi - 1) = lam + mu) (hp : k lo (hi - 1) * k (hi - 1) lo = -(lam * mu)) :
    Std lo hi (l + 1) lam mu k := by
  have hle := hin.le
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x hx hx'
    by_cases h1 : x = lo
    · rw [if_pos (by omega), h1, h00]
    by_cases h2 : x = hi - 1
    · rw [if_neg (by omega), if_neg (by omega), h2, ht]
    rw [hin.diag x (by omega) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro x y hx hx' hy hy' hxy h1 h2
    by_cases h3 : x = lo
    · have : y = hi - 1 := by omega
      rw [h3, this, hp]
    by_cases h4 : y = lo
    · have : x = hi - 1 := by omega
      rw [h4, this, mul_comm, hp]
    exact hin.prod x y (by omega) (by omega) (by omega) (by omega) hxy (by omega) (by omega)
  · intro x y hx hx' hy hy' hxy h1
    by_cases h3 : x = lo
    · rw [h3]; exact hr y (by omega) (by omega)
    by_cases h4 : y = lo
    · rw [h4]; exact hc x (by omega) (by omega)
    by_cases h5 : x = hi - 1
    · rw [h5]; exact hr' y (by omega) (by omega)
    by_cases h6 : y = hi - 1
    · rw [h6]; exact hc' x (by omega) (by omega)
    exact hin.off x y (by omega) (by omega) (by omega) (by omega) hxy (by omega)

theorem classify [CharZero F] (hF : ∀ a : F, IsSquare a) {q : F} (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1)
    (k : ℕ → ℕ → F) : ∀ m lo hi : ℕ, hi - lo ≤ m → lo ≤ hi → Rel q k lo hi →
    (∀ x, lo ≤ x → x < hi → ∃ y, lo ≤ y ∧ y < hi ∧ k x y ≠ 0) →
    (∀ y, lo ≤ y → y < hi → ∃ x, lo ≤ x ∧ x < hi ∧ k x y ≠ 0) →
    ∃ (l : ℕ) (lam mu : F), lam ≠ 0 ∧ mu ≠ 0 ∧ Std lo hi l lam mu k := by
  have hw := omega_ne hq0 hq
  have h1 := q_ne_one hq
  intro m
  induction m with
  | zero =>
    intro lo hi hm hle h _ _
    exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, by omega, fun x _ _ => by omega, fun x _ _ _ => by omega,
      fun x _ _ _ => by omega⟩
  | succ m ih =>
    intro lo hi hm hle h hrow hcol
    rcases Nat.eq_or_lt_of_le hle with hlt | hlt
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, by omega, fun x _ _ => by omega,
        fun x _ _ _ => by omega, fun x _ _ _ => by omega⟩
    by_cases h00 : k lo lo = 0
    swap
    · exact ⟨0, k lo lo, 1, h00, one_ne_zero, std_scalar hlt h h00⟩
    obtain ⟨p, hp, hp', hkp⟩ := hrow lo le_rfl hlt
    obtain ⟨r, hr, hr', hkr⟩ := hcol lo le_rfl hlt
    have hplo : p ≠ lo := by rintro rfl; exact hkp h00
    have hrlo : r ≠ lo := by rintro rfl; exact hkr h00
    have hrp : r = p := by
      by_contra hne
      have e := h.e2 lo r p le_rfl hlt hr hr' hp hp' (Ne.symm hrlo) (Ne.symm hplo) hne
      rw [T_self, h00] at e
      have e' : (q - 1) * (k r lo * k lo p) = 0 := by linear_combination e
      exact mul_ne_zero h1 (mul_ne_zero hkr hkp) e'
    subst hrp
    have hR : ∀ y, lo ≤ y → y < hi → y ≠ r → k lo y = 0 := by
      intro y hy hy' hne
      by_cases hy0 : y = lo
      · rw [hy0, h00]
      exact (mul_eq_zero.1 (h.row lo r y le_rfl hlt hr hr' hy hy' (Ne.symm hrlo) (Ne.symm hy0)
        (Ne.symm hne))).resolve_left hkp
    have hC : ∀ x, lo ≤ x → x < hi → x ≠ r → k x lo = 0 := by
      intro x hx hx' hne
      by_cases hx0 : x = lo
      · rw [hx0, h00]
      exact (mul_eq_zero.1 (h.col r x lo hr hr' hx hx' le_rfl hlt hrlo hx0
        (Ne.symm hne))).resolve_left hkr
    have hR' : ∀ y, lo < y → y < hi → y ≠ r → k r y = 0 := by
      intro y hy hy' hne
      exact (mul_eq_zero.1 (h.row r lo y hr hr' le_rfl hlt (by omega) hy' hrlo (Ne.symm hne)
        (by omega))).resolve_left hkr
    have hC' : ∀ x, lo < x → x < hi → x ≠ r → k x r = 0 := by
      intro x hx hx' hne
      exact (mul_eq_zero.1 (h.col lo x r le_rfl hlt (by omega) hx' hr hr' (Ne.symm hrlo) hne
        (by omega))).resolve_left hkp
    have hlast : r + 1 = hi := by
      by_contra hne
      obtain ⟨c, hc, hc'⟩ : ∃ c, r < c ∧ c < hi := ⟨r + 1, by omega, by omega⟩
      have hcc : k c c = k r r := by
        have e := h.e2 c lo r (by omega) hc' le_rfl hlt hr hr' (by omega) (by omega) (Ne.symm hrlo)
        rw [hR c (by omega) hc' (by omega), T_single k lo c lo r r hr hc, if_neg (by omega),
          if_pos hc] at e
        · have e' : ((q - q⁻¹) * k lo r) * (k c c - k r r) = 0 := by linear_combination -e
          exact sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_left (mul_ne_zero hw hkp))
        · intro i hi1 hi2 hi3
          rw [hR i hi1 (by omega) hi3, zero_mul]
      have e := h.e3 r c hr hc hc'
      rw [T_zero k lo r c c, T_two k lo c r r lo r le_rfl (by omega) hr hc (Ne.symm hrlo), hcc] at e
      · have : k r lo * k lo r = 0 := by linear_combination -e
        exact mul_ne_zero hkr hkp this
      · intro i hi1 hi2 hi3 hi4
        rw [hC' i (by omega) (by omega) hi4, mul_zero]
      · intro i hi1 hi2
        by_cases hi3 : i = lo
        · rw [hi3, hR c (by omega) hc' (by omega), mul_zero]
        · rw [(mul_eq_zero.1 (h.anti lo i c r le_rfl (by omega) hr hc' (by omega) hc (Ne.symm hrlo)
            (by omega) (by omega))).resolve_left hkp, mul_zero]
    have hrL : r = hi - 1 := by omega
    have hrel : Rel q k (lo + 1) (hi - 1) := by
      have hT : ∀ m x y, lo + 1 ≤ x → x < hi - 1 → T k (lo + 1) m x y = T k lo m x y := by
        intro m x y hx hx'
        exact (T_shift k lo m x y (hC x (by omega) (by omega) (by omega))).symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c d _ _ _ _ _ _
        exact h.row a c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro a b c _ _ _ _ _ _
        exact h.col a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro a b c d _ _ _ _
        exact h.anti a b c d (by omega) (by omega) (by omega) (by omega)
      · intro a b c d _ _ _ _
        exact h.anti2 a b c d (by omega) (by omega) (by omega) (by omega)
      · intro a b c _ _ _ _
        rw [hT _ _ _ (by omega) (by omega)]
        exact h.e1 a b c (by omega) (by omega) (by omega) (by omega)
      · intro a b c _ _ _ _ _ _
        rw [hT _ _ _ (by omega) (by omega)]
        exact h.e2 a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro a b _ _ _
        rw [hT _ _ _ (by omega) (by omega), hT _ _ _ (by omega) (by omega)]
        exact h.e3 a b (by omega) (by omega) (by omega)
      · intro a b _ _ _
        rw [hT _ _ _ (by omega) (by omega)]
        exact h.e4 a b (by omega) (by omega) (by omega)
      · intro a b _ _ _
        rw [hT _ _ _ (by omega) (by omega)]
        exact h.e5 a b (by omega) (by omega) (by omega)
      · intro a b _ _ _
        rw [hT _ _ _ (by omega) (by omega)]
        exact h.e4' a b (by omega) (by omega) (by omega)
      · intro a b _ _ _
        rw [hT _ _ _ (by omega) (by omega)]
        exact h.e5' a b (by omega) (by omega) (by omega)
    obtain ⟨l, lam, mu, hlam, hmu, hstd⟩ := ih (lo + 1) (hi - 1) (by omega) (by omega) hrel
      (by
        intro x hx hx'
        obtain ⟨y, hy, hy', hxy⟩ := hrow x (by omega) (by omega)
        refine ⟨y, ?_, ?_, hxy⟩
        · by_contra hh
          have : y = lo := by omega
          rw [this, hC x (by omega) (by omega) (by omega)] at hxy
          exact hxy rfl
        · by_contra hh
          have : y = r := by omega
          rw [this, hC' x (by omega) (by omega) (by omega)] at hxy
          exact hxy rfl)
      (by
        intro y hy hy'
        obtain ⟨x, hx, hx', hxy⟩ := hcol y (by omega) (by omega)
        refine ⟨x, ?_, ?_, hxy⟩
        · by_contra hh
          have : x = lo := by omega
          rw [this, hR y (by omega) (by omega) (by omega)] at hxy
          exact hxy rfl
        · by_contra hh
          have : x = r := by omega
          rw [this, hR' y (by omega) (by omega) (by omega)] at hxy
          exact hxy rfl)
    have hext : ∀ (l' : ℕ) (lam' mu' : F), Std (lo + 1) (hi - 1) l' lam' mu' k → k r r = lam' + mu' →
        k lo r * k r lo = -(lam' * mu') → lam' ≠ 0 ∧ mu' ≠ 0 ∧ Std lo hi (l' + 1) lam' mu' k := by
      intro l' lam' mu' hs ht hc
      have hne : lam' * mu' ≠ 0 := by
        intro h0
        rw [h0, neg_zero] at hc
        exact mul_ne_zero hkp hkr hc
      refine ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, ?_⟩
      apply std_extend (by omega) hs h00
      · intro y _ _; exact hR y (by omega) (by omega) (by omega)
      · intro y _ _; exact hC y (by omega) (by omega) (by omega)
      · intro y _ _; rw [← hrL]; exact hR' y (by omega) (by omega) (by omega)
      · intro y _ _; rw [← hrL]; exact hC' y (by omega) (by omega) (by omega)
      · rw [← hrL]; exact ht
      · rw [← hrL]; exact hc
    have hT3 : ∀ x, lo < x → x < r → k r lo * k lo r + k x x * k r r = T k lo r x x := by
      intro x hx hx'
      have e := h.e3 x r (by omega) hx' hr'
      rw [T_single k lo x r r lo le_rfl hx] at e
      · exact e
      · intro i hi1 hi2 hi3
        rw [hR' i (by omega) (by omega) (by omega), zero_mul]
    rcases Nat.eq_or_lt_of_le (show lo + 2 ≤ hi by omega) with hsz | hsz
    · -- empty inner block
      obtain ⟨s, hs⟩ := hF (k r r ^ 2 + 4 * (k lo r * k r lo))
      obtain ⟨a1, a2, a3⟩ := hext 0 ((k r r + s) / 2) ((k r r - s) / 2)
        ⟨by omega, fun x _ _ => by omega, fun x _ _ _ => by omega, fun x _ _ _ => by omega⟩
        (by ring) (by field_simp; linear_combination hs)
      exact ⟨_, _, _, a1, a2, a3⟩
    rcases Nat.eq_zero_or_pos l with hl | hl
    · -- scalar inner block
      subst hl
      have hd : ∀ x, lo < x → x < r → k x x = lam := by
        intro x hx hx'
        rw [hstd.diag x (by omega) (by omega), if_neg (by omega), if_pos (by omega)]
      have e := hT3 (lo + 1) (by omega) (by omega)
      rw [T_single k lo r (lo + 1) (lo + 1) (lo + 1) (by omega) (by omega),
        hd (lo + 1) (by omega) (by omega)] at e
      · obtain ⟨a1, a2, a3⟩ := hext 0 lam (k r r - lam)
          ⟨by omega, fun x hx hx' => by rw [hd x (by omega) (by omega), if_neg (by omega), if_pos (by omega)],
            fun x y _ _ _ _ _ _ _ => by omega, fun x y a b c d e f => hstd.off x y a b c d e (by omega)⟩
          (by ring) (by linear_combination e)
        exact ⟨_, _, _, a1, a2, a3⟩
      · intro i hi1 hi2 hi3
        by_cases hi4 : i = lo
        · rw [hi4, hC (lo + 1) (by omega) (by omega) (by omega), zero_mul]
        · rw [hstd.off (lo + 1) i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul]
    · -- the inner block already has an outer layer
      have hle' := hstd.le
      have hx0 : k (lo + 1) (lo + 1) = 0 := by
        rw [hstd.diag _ (by omega) (by omega), if_pos (by omega)]
      have hxx := hstd.prod (lo + 1) (hi - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have hx1 : k (hi - 2) (hi - 2) = lam + mu := by
        rw [hstd.diag _ (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      have hz : ∀ i, lo ≤ i → i < r → i ≠ hi - 2 → k (lo + 1) i = 0 := by
        intro i hi1 hi2 hi3
        by_cases hi4 : i = lo
        · rw [hi4, hC (lo + 1) (by omega) (by omega) (by omega)]
        by_cases hi5 : i = lo + 1
        · rw [hi5, hx0]
        · exact hstd.off (lo + 1) i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have e := hT3 (lo + 1) (by omega) (by omega)
      rw [T_single k lo r (lo + 1) (lo + 1) (hi - 2) (by omega) (by omega), hxx, hx0] at e
      · have e2 := h.e2 r (lo + 1) (hi - 2) hr hr' (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        rw [hC' (lo + 1) (by omega) (by omega) (by omega), if_neg (by omega), if_pos (by omega),
          T_single k lo r (lo + 1) (hi - 2) (hi - 2) (by omega) (by omega), hx1] at e2
        · have hne : k (lo + 1) (hi - 2) ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hxx
            exact mul_ne_zero hlam hmu (by linear_combination hxx)
          have e3 : ((q - q⁻¹) * k (lo + 1) (hi - 2)) * (k r r - (lam + mu)) = 0 := by
            linear_combination -e2
          have ht := sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left (mul_ne_zero hw hne))
          obtain ⟨a1, a2, a3⟩ := hext l lam mu hstd ht (by linear_combination e)
          exact ⟨_, _, _, a1, a2, a3⟩
        · intro i hi1 hi2 hi3
          rw [hz i hi1 hi2 hi3, zero_mul]
      · intro i hi1 hi2 hi3
        rw [hz i hi1 hi2 hi3, zero_mul]

section Converse
variable {k : ℕ → ℕ → F} {N l : ℕ} {lam mu : F}

lemma Std.T_eq (h : Std 0 N l lam mu k) (m x x' y : ℕ) (hx : x + x' + 1 = N) (hm : m ≤ N) (hxx : x ≠ x') :
    T k 0 m x y = (if x < m then k x x * k x y else 0) + (if x' < m then k x x' * k x' y else 0) := by
  have hz : ∀ i, i < m → i ≠ x → i ≠ x' → k x i * k i y = 0 := by
    intro i h1 h2 h3
    rw [h.off x i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul]
  split_ifs with h1 h2 h2
  · exact T_two k 0 m x y x x' (by omega) h1 (by omega) h2 hxx (fun i _ hi => hz i hi)
  · rw [add_zero]
    exact T_single k 0 m x y x (by omega) h1 (fun i _ hi hi' => hz i hi hi' (by omega))
  · rw [zero_add]
    exact T_single k 0 m x y x' (by omega) h2 (fun i _ hi hi' => hz i hi (by omega) hi')
  · rw [add_zero]
    exact T_zero k 0 m x y (fun i _ hi => hz i hi (by omega) (by omega))

lemma Std.T_eq' (h : Std 0 N l lam mu k) (m x y : ℕ) (hx : x + x + 1 = N) (hm : m ≤ N) :
    T k 0 m x y = (if x < m then k x x * k x y else 0) := by
  have hz : ∀ i, i < m → i ≠ x → k x i * k i y = 0 := by
    intro i h1 h2
    rw [h.off x i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul]
  split_ifs with h1
  · exact T_single k 0 m x y x (by omega) h1 (fun i _ hi hi' => hz i hi hi')
  · exact T_zero k 0 m x y (fun i _ hi => hz i hi (by omega))

/-- Off the diagonal and the outer antidiagonal the entries vanish. -/
lemma Std.zero (h : Std 0 N l lam mu k) {x y : ℕ} (hx : x < N) (hy : y < N) (hxy : x ≠ y)
    (h1 : x + y + 1 ≠ N) : k x y = 0 :=
  h.off x y (by omega) hx (by omega) hy hxy (by omega)

lemma Std.zero' (h : Std 0 N l lam mu k) {x y : ℕ} (hx : x < N) (hy : y < N) (hxy : x ≠ y)
    (h1 : l ≤ y) (h2 : y + l < N) : k x y = 0 :=
  h.off x y (by omega) hx (by omega) hy hxy (by omega)

lemma Std.d0 (h : Std 0 N l lam mu k) {x : ℕ} (hx : x < l) : k x x = 0 := by
  have := h.le
  rw [h.diag x (by omega) (by omega), if_pos (by omega)]

lemma Std.d1 (h : Std 0 N l lam mu k) {x : ℕ} (hx : l ≤ x) (hx' : x + l < N) : k x x = lam := by
  rw [h.diag x (by omega) (by omega), if_neg (by omega), if_pos (by omega)]

lemma Std.d2 (h : Std 0 N l lam mu k) {x : ℕ} (hx : x < N) (hx' : N ≤ x + l) : k x x = lam + mu := by
  have := h.le
  rw [h.diag x (by omega) (by omega), if_neg (by omega), if_neg (by omega)]

lemma rel_of_std (q : F) (h : Std 0 N l lam mu k) : Rel q k 0 N := by
  have hle := h.le
  have hT : ∀ m x y, x < N → m ≤ N → T k 0 m x y = (if x < m then k x x * k x y else 0) +
      (if N - 1 - x < m ∧ x ≠ N - 1 - x then k x (N - 1 - x) * k (N - 1 - x) y else 0) := by
    intro m x y hx hm
    by_cases hxx : x = N - 1 - x
    · rw [h.T_eq' m x y (by omega) hm, if_neg (show ¬(N - 1 - x < m ∧ x ≠ N - 1 - x) by omega), add_zero]
    · rw [h.T_eq m x (N - 1 - x) y (by omega) hm hxx]
      congr 1
      split_ifs <;> first | rfl | (exfalso; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c d _ ha _ hc _ hd hac had hcd
    by_cases h1 : a + c + 1 = N
    · rw [h.zero ha hd had (by omega), mul_zero]
    · rw [h.zero ha hc hac h1, zero_mul]
  · intro a b c _ ha _ hb _ hc hac hbc hab
    by_cases h1 : a + c + 1 = N
    · rw [h.zero hb hc hbc (by omega), mul_zero]
    · rw [h.zero ha hc hac h1, zero_mul]
  · intro a b c d _ hb _ hc hab hdc had hbc hbd
    by_cases h1 : a + d + 1 = N
    · rw [h.zero hb hc hbc (by omega), mul_zero]
    · rw [h.zero (by omega) (by omega) had h1, zero_mul]
  · intro a b c d _ ha _ hd hab hdc had hbc hbd
    by_cases h1 : a + d + 1 = N
    · rw [h.zero (by omega) (by omega) hbc (by omega), mul_zero]
    · rw [h.zero (by omega) (by omega) had h1, zero_mul]
  · intro a b c _ ha _ hc hh
    have h1 : k a b * k b c = 0 := by
      by_cases h1 : a + b + 1 = N
      · rw [h.zero (by omega) hc (by omega) (by omega), mul_zero]
      · rw [h.zero ha (by omega) (by omega) h1, zero_mul]
    have h2 : T k 0 b a c = 0 := by
      rw [hT b a c ha (by omega)]
      by_cases h3 : a + c + 1 = N
      · by_cases h4 : a < l
        · rw [h.d0 h4, if_neg (show ¬(N - 1 - a < b ∧ a ≠ N - 1 - a) by omega)]; simp
        · rcases Nat.lt_or_ge (a + l) N with h5 | h5
          · rw [h.zero' (x := a) (y := c) ha hc (by omega) (by omega) (by omega),
              h.zero' (x := a) (y := N - 1 - a) ha (by omega) (by omega) (by omega) (by omega)]
            simp
          · have : N - 1 - a = c := by omega
            rw [this, h.d0 (show c < l by omega), if_neg (by omega)]; simp
      · rw [h.zero ha hc (by omega) h3]
        by_cases h4 : N - 1 - a = c
        · omega
        · rw [h.zero (x := N - 1 - a) (by omega) hc h4 (by omega)]; simp
    rw [h1, h2]; ring
  · intro a b c _ ha _ hb _ hc hab hac hbc
    have h1 : k b a * k a c = 0 := by
      by_cases h1 : b + a + 1 = N
      · rw [h.zero ha hc hac (by omega), mul_zero]
      · rw [h.zero hb ha (by omega) h1, zero_mul]
    have h2 : T k 0 a b c + ((if a < b then 1 else 0) - (if c < a then 1 else 0)) * (k a a * k b c) = 0 := by
      rw [hT a b c hb (by omega)]
      by_cases h3 : b + c + 1 = N
      · have h6 : N - 1 - b = c := by omega
        rw [h6]
        by_cases h4 : l ≤ c ∧ c + l < N
        · rw [h.zero' hb hc hbc h4.1 h4.2]; simp
        rcases Nat.lt_or_ge b c with h5 | h5
        · rw [h.d0 (show b < l by omega), h.d2 (show c < N by omega) (by omega)]
          rcases Nat.lt_or_ge a b with h7 | h7
          · rw [h.d0 (show a < l by omega), if_neg (show ¬ (c < a ∧ b ≠ c) by omega)]; simp
          · rcases Nat.lt_or_ge a c with h8 | h8
            · rw [if_neg (show ¬ (c < a ∧ b ≠ c) by omega), if_neg (show ¬ a < b by omega),
                if_neg (show ¬ c < a by omega)]; simp
            · rw [if_pos (show c < a ∧ b ≠ c by omega), if_neg (show ¬ a < b by omega),
                if_pos (show c < a by omega), h.d2 ha (by omega)]
              split_ifs <;> ring
        · rw [h.d0 (show c < l by omega), h.d2 hb (by omega)]
          rcases Nat.lt_or_ge a c with h7 | h7
          · rw [h.d0 (show a < l by omega), if_neg (show ¬ b < a by omega)]; simp
          · rcases Nat.lt_or_ge a b with h8 | h8
            · rw [if_pos h8, if_neg (show ¬ b < a by omega), if_pos (show c < a by omega)]; simp
            · rw [if_neg (show ¬ a < b by omega), if_pos (show b < a by omega),
                if_pos (show c < a by omega), h.d2 ha (by omega)]
              simp
      · rw [h.zero hb hc hbc h3]
        by_cases h4 : N - 1 - b = c
        · omega
        · rw [h.zero (x := N - 1 - b) (by omega) hc h4 (by omega)]; simp
    rw [h1]
    linear_combination (q - q⁻¹) * h2
  · intro a b _ hab hb
    rw [hT a b b hb (by omega), hT b a a (by omega) (by omega), if_neg (show ¬ b < a by omega), if_pos hab,
      zero_add]
    have hpr : ∀ x, x < N → x ≠ N - 1 - x → (x < l ∨ N ≤ x + l) →
        k x (N - 1 - x) * k (N - 1 - x) x = -(lam * mu) := by
      intro x hx h1 h2
      exact h.prod x (N - 1 - x) (by omega) hx (by omega) (by omega) h1 (by omega) (by omega)
    have hpz : ∀ x, x < N → l ≤ x → x + l < N → x ≠ N - 1 - x → k x (N - 1 - x) = 0 := by
      intro x hx h1 h2 h3
      exact h.zero' hx (by omega) h3 (by omega) (by omega)
    rcases Nat.lt_or_ge a l with h1 | h1
    · rw [h.d0 h1]
      by_cases h3 : N - 1 - a < b
      · rw [if_pos (show N - 1 - b < a ∧ b ≠ N - 1 - b by omega), if_pos (show N - 1 - a < b ∧ a ≠ N - 1 - a by omega),
          hpr b hb (by omega) (by omega), hpr a (by omega) (by omega) (by omega)]
        ring
      · rw [if_neg (show ¬(N - 1 - b < a ∧ b ≠ N - 1 - b) by omega),
          if_neg (show ¬(N - 1 - a < b ∧ a ≠ N - 1 - a) by omega)]
        ring
    · rcases Nat.lt_or_ge (a + l) N with h2 | h2
      · rw [h.d1 h1 h2]
        have h4 : (if N - 1 - a < b ∧ a ≠ N - 1 - a then k a (N - 1 - a) * k (N - 1 - a) a else 0) = 0 := by
          split_ifs with h5
          · rw [hpz a (by omega) h1 h2 h5.2, zero_mul]
          · rfl
        rw [h4]
        rcases Nat.lt_or_ge (b + l) N with h3 | h3
        · rw [h.d1 (by omega) h3]
          have h4 : (if N - 1 - b < a ∧ b ≠ N - 1 - b then k b (N - 1 - b) * k (N - 1 - b) b else 0) = 0 := by
            split_ifs with h5
            · rw [hpz b (by omega) (by omega) h3 h5.2, zero_mul]
            · rfl
          rw [h4]; ring
        · rw [h.d2 hb h3, if_pos (show N - 1 - b < a ∧ b ≠ N - 1 - b by omega), hpr b hb (by omega) (by omega)]
          ring
      · rw [h.d2 (by omega) h2, h.d2 hb (by omega), if_pos (show N - 1 - b < a ∧ b ≠ N - 1 - b by omega),
          if_pos (show N - 1 - a < b ∧ a ≠ N - 1 - a by omega), hpr b hb (by omega) (by omega),
          hpr a (by omega) (by omega) (by omega)]
        ring
  · intro a c _ hac hc
    have h1 : k a a * k a c = 0 := by
      by_cases h1 : a + c + 1 = N
      · rcases Nat.lt_or_ge a l with h2 | h2
        · rw [h.d0 h2, zero_mul]
        · rw [h.zero' (x := a) (y := c) (by omega) hc (by omega) (by omega) (by omega), mul_zero]
      · rw [h.zero (by omega) hc (by omega) h1, mul_zero]
    rw [hT a a c (by omega) (by omega), h1, if_neg (lt_irrefl a)]
    split_ifs with h2
    · rw [h.zero (x := N - 1 - a) (by omega) hc (by omega) (by omega)]; ring
    · ring
  · intro a c _ hca ha
    rw [hT a a c (by omega) (by omega), if_neg (lt_irrefl a)]
    split_ifs with h2
    · by_cases h3 : N - 1 - a = c
      · rw [h3]
        rcases Nat.lt_or_ge c l with h4 | h4
        · rw [h.d0 h4]; ring
        · rw [h.zero' (x := a) (y := c) (by omega) (by omega) (by omega) (by omega) (by omega)]; ring
      · rw [h.zero (x := N - 1 - a) (by omega) (by omega) h3 (by omega)]; ring
    · ring
  · intro a b _ hab hb
    have h1 : k b a * k a a = 0 := by
      by_cases h1 : b + a + 1 = N
      · rcases Nat.lt_or_ge a l with h2 | h2
        · rw [h.d0 h2, mul_zero]
        · rw [h.zero' (x := b) (y := a) (by omega) (by omega) (by omega) (by omega) (by omega), zero_mul]
      · rw [h.zero hb (by omega) (by omega) h1, zero_mul]
    rw [hT a b a (by omega) (by omega), h1, if_neg (show ¬ b < a by omega)]
    split_ifs with h2
    · by_cases h3 : N - 1 - b = a
      · omega
      · rw [h.zero (x := N - 1 - b) (by omega) (by omega) h3 (by omega)]; ring
    · ring
  · intro a b _ hba ha
    rw [hT a b a (by omega) (by omega), if_pos hba]
    have h1 : k b b * k b a = 0 := by
      by_cases h1 : b + a + 1 = N
      · rcases Nat.lt_or_ge b l with h2 | h2
        · rw [h.d0 h2, zero_mul]
        · rw [h.zero' (x := b) (y := a) (by omega) (by omega) (by omega) (by omega) (by omega), mul_zero]
      · rw [h.zero (by omega) (by omega) (by omega) h1, mul_zero]
    rw [h1]
    split_ifs with h2
    · by_cases h3 : N - 1 - b = a
      · omega
      · rw [h.zero (x := N - 1 - b) (by omega) (by omega) h3 (by omega)]; ring
    · ring
end Converse

/-! The reflection equation in matrix form and its entries. -/

section MatrixForm
open OMA.S_arxiv_1807_02388_c2

/-- The entries of a matrix as a function on pairs of natural numbers. -/
def ent {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (x y : ℕ) : F :=
  if h : x < N ∧ y < N then K ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

lemma ent_val {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (a b : Fin N) : ent K a b = K a b := by
  unfold ent
  rw [dif_pos ⟨a.2, b.2⟩]

lemma T_ent {N : ℕ} (K : Matrix (Fin N) (Fin N) F) (m x y : Fin N) :
    T (ent K) 0 m x y = ∑ e : Fin N, if e < m then K x e * K e y else 0 := by
  have h1 : (∑ e : Fin N, if e < m then K x e * K e y else 0)
      = ∑ e : Fin N, (fun i : ℕ => if i < (m : ℕ) then ent K x i * ent K i y else 0) (e : ℕ) := by
    apply Finset.sum_congr rfl
    intro e _
    simp only [ent_val, Fin.lt_def]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < (m : ℕ) then ent K x i * ent K i y else 0) N]
  unfold T
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  have := m.2
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

lemma r21_mul {N : ℕ} (q : F) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (a b : Fin N) (c : Fin N × Fin N) :
    ((rMatrix q N).submatrix Prod.swap Prod.swap * M) (a, b) c =
      (if a = b then q else 1) * M (a, b) c + (if a < b then (q - q⁻¹) * M (b, a) c else 0) := by
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single (a, a)]
    · simp [rMatrix]
    · rintro ⟨x, y⟩ _ hne
      have : ¬((a, a) = (y, x)) := by
        rintro h; simp only [Prod.mk.injEq] at h; exact hne (by rw [h.1, ← h.2, h.1])
      have h2 : ¬((a, a) = (x, y)) := fun h => hne h.symm
      simp [rMatrix, this, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_add_of_mem (a, b) (b, a) (Finset.mem_univ _) (Finset.mem_univ _)
      (by intro h; simp only [Prod.mk.injEq] at h; exact hab h.1)]
    · have h1 : ¬((b, a) = (a, b)) := by intro h; simp only [Prod.mk.injEq] at h; exact hab h.2
      have h2 : ¬ b = a := fun h => hab h.symm
      simp only [rMatrix, Matrix.submatrix_apply, Prod.swap_prod_mk, if_true, if_neg h2, if_neg hab,
        true_and, h1, eq_self_iff_true, if_false]
      split_ifs <;> ring
    · rintro ⟨x, y⟩ _ ⟨h1, h2⟩
      have h3 : ¬((b, a) = (y, x)) := by
        rintro h; simp only [Prod.mk.injEq] at h; exact h1 (by rw [h.1, h.2])
      have h4 : ¬((b, a) = (x, y)) := by
        rintro h; exact h2 h.symm
      simp [rMatrix, h3, h4]

lemma mul_r {N : ℕ} (q : F) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (p : Fin N × Fin N) (c d : Fin N) :
    (M * rMatrix q N) p (c, d) =
      (if c = d then q else 1) * M p (c, d) + (if c < d then (q - q⁻¹) * M p (d, c) else 0) := by
  rw [Matrix.mul_apply]
  by_cases hab : c = d
  · subst hab
    rw [Finset.sum_eq_single (c, c)]
    · simp [rMatrix]; ring
    · rintro ⟨x, y⟩ _ hne
      simp [rMatrix, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_add_of_mem (c, d) (d, c) (Finset.mem_univ _) (Finset.mem_univ _)
      (by intro h; simp only [Prod.mk.injEq] at h; exact hab h.1)]
    · have h1 : ¬((d, c) = (c, d)) := by intro h; simp only [Prod.mk.injEq] at h; exact hab h.2
      simp only [rMatrix, Prod.swap_prod_mk, if_true, if_neg hab, h1, if_false, true_and]
      split_ifs <;> ring
    · rintro ⟨x, y⟩ _ ⟨h1, h2⟩
      simp [rMatrix, h1, h2]

lemma mul_r21 {N : ℕ} (q : F) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (p : Fin N × Fin N) (c d : Fin N) :
    (M * (rMatrix q N).submatrix Prod.swap Prod.swap) p (c, d) =
      (if c = d then q else 1) * M p (c, d) + (if d < c then (q - q⁻¹) * M p (d, c) else 0) := by
  have h := mul_r q (M.submatrix id Prod.swap) p d c
  have h2 : (M.submatrix id Prod.swap * rMatrix q N) p (d, c)
      = (M * (rMatrix q N).submatrix Prod.swap Prod.swap) p (c, d) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => by simp)
  rw [← h2, h]
  simp only [Matrix.submatrix_apply, id, Prod.swap_prod_mk, eq_comm]

lemma yEntry {N : ℕ} (q : F) (K : Matrix (Fin N) (Fin N) F) (a b c d : Fin N) :
    (Matrix.kronecker 1 K * rMatrix q N * Matrix.kronecker K 1 : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (a, b) (c, d) =
      (if a = d then q else 1) * (K b d * K a c) + if a = d then (q - q⁻¹) * T (ent K) 0 a b c else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_r, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, T_ent]
  have h1 : ∀ x : Fin N, (∑ y : Fin N, ((if x = y then q else 1) * ((if a = x then (1 : F) else 0) * K b y) +
      if x < y then (q - q⁻¹) * ((if a = y then (1 : F) else 0) * K b x) else 0) * (K x c * if y = d then 1 else 0))
      = (if a = x then (if a = d then q else 1) * (K b d * K a c) else 0) +
        (if a = d then (q - q⁻¹) * (if x < a then K b x * K x c else 0) else 0) := by
    intro x
    rw [Finset.sum_eq_single d]
    · by_cases h1 : a = x
      · subst h1
        by_cases h2 : a = d
        · subst h2; simp; try ring
        · simp [h2]; try ring
      · by_cases h2 : a = d
        · subst h2
          simp only [h1, if_true, if_false]
          split_ifs <;> ring
        · simp [h1, h2]
    · intro y _ hy
      simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  congr 1
  by_cases h2 : a = d
  · simp only [h2, if_true, Finset.mul_sum]
  · simp [h2]

lemma zEntry {N : ℕ} (q : F) (K : Matrix (Fin N) (Fin N) F) (a b c d : Fin N) :
    (Matrix.kronecker K 1 * (rMatrix q N).submatrix Prod.swap Prod.swap * Matrix.kronecker 1 K : Matrix (Fin N × Fin N) (Fin N × Fin N) F) (a, b) (c, d) =
      (if b = c then q else 1) * (K a c * K b d) + if b = c then (q - q⁻¹) * T (ent K) 0 b a d else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mul_r21, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, T_ent]
  rw [Finset.sum_eq_single c]
  · have h1 : ∀ y : Fin N, ((if c = y then q else 1) * (K a c * if b = y then (1 : F) else 0) +
        if y < c then (q - q⁻¹) * (K a y * if b = c then (1 : F) else 0) else 0) * ((if c = c then (1 : F) else 0) * K y d)
        = (if b = y then (if b = c then q else 1) * (K a c * K b d) else 0) +
        (if b = c then (q - q⁻¹) * (if y < b then K a y * K y d else 0) else 0) := by
      intro y
      by_cases h1 : b = y
      · subst h1
        by_cases h2 : b = c
        · subst h2; simp; try ring
        · simp [h2, Ne.symm h2]; try ring
      · by_cases h2 : b = c
        · subst h2
          simp only [h1, if_true, if_false]
          split_ifs <;> ring
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    congr 1
    by_cases h2 : b = c
    · simp only [h2, if_true, Finset.mul_sum]
    · simp [h2]
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem reflection_iff {N : ℕ} (q : F) (K : Matrix (Fin N) (Fin N) F) :
    ReflectionEquation q K ↔ ∀ a b c d, 0 ≤ a → a < N → 0 ≤ b → b < N → 0 ≤ c → c < N → 0 ≤ d → d < N →
      EntryEq q (ent K) 0 a b c d := by
  have key : ∀ a b c d : Fin N,
      (((rMatrix q N).submatrix Prod.swap Prod.swap * Matrix.kronecker 1 K * rMatrix q N * Matrix.kronecker K 1 : Matrix (Fin N × Fin N) (Fin N × Fin N) F)
        (a, b) (c, d) =
      (Matrix.kronecker K 1 * (rMatrix q N).submatrix Prod.swap Prod.swap * Matrix.kronecker 1 K * rMatrix q N : Matrix (Fin N × Fin N) (Fin N × Fin N) F)
        (a, b) (c, d)) ↔ EntryEq q (ent K) 0 a b c d := by
    intro a b c d
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.kronecker 1 K), r21_mul, mul_r, yEntry,
      yEntry, zEntry, zEntry]
    unfold EntryEq
    simp only [ent_val, Fin.ext_iff, Fin.lt_def]
  constructor
  · intro h a b c d _ ha _ hb _ hc _ hd
    exact (key ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).1 (by rw [ReflectionEquation] at h; rw [h])
  · intro h
    unfold ReflectionEquation
    ext ⟨a, b⟩ ⟨c, d⟩
    exact (key a b c d).2 (h a b c d (by omega) a.2 (by omega) b.2 (by omega) c.2 (by omega) d.2)
end MatrixForm

section Diagram
open OMA.S_arxiv_1807_02388_c2
variable {n : ℕ}

/-- The middle interval of nodes. -/
def mid (n l : ℕ) : Set (Fin n) := {i | l ≤ (i : ℕ) ∧ (i : ℕ) + l < n}

lemma swap_mem (l : ℕ) : ∀ (m : ℕ) (a b : Fin (n + 1)), (b : ℕ) = a + m + 1 → l ≤ (a : ℕ) → (b : ℕ) + l < n + 1 →
    Equiv.swap a b ∈ parabolic (mid n l) := by
  intro m
  induction m with
  | zero =>
    intro a b hab ha hb
    apply Subgroup.subset_closure
    refine ⟨⟨a, by omega⟩, ⟨ha, by simp only; omega⟩, ?_⟩
    congr 1
    ext; simp; omega
  | succ m ih =>
    intro a b hab ha hb
    obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), (c : ℕ) = a + m + 1 := ⟨⟨a + m + 1, by omega⟩, rfl⟩
    have h1 := ih a c hc ha (by omega)
    have h2 : Equiv.swap c b ∈ parabolic (mid n l) := by
      apply Subgroup.subset_closure
      refine ⟨⟨c, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
      congr 1
      ext; simp; omega
    have hac : a ≠ c := by rintro rfl; omega
    have hab' : a ≠ b := by rintro rfl; omega
    have h3 := Equiv.swap_mul_swap_mul_swap hac hab'
    rw [Equiv.swap_comm a b, ← h3]
    exact mul_mem (mul_mem h2 h1) h2

/-- The reversal of the middle interval of basis indices. -/
def wMid (n l : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun a := if l ≤ (a : ℕ) ∧ (a : ℕ) + l < n + 1 then a.rev else a
  invFun a := if l ≤ (a : ℕ) ∧ (a : ℕ) + l < n + 1 then a.rev else a
  left_inv a := by
    have := a.2
    by_cases h : l ≤ (a : ℕ) ∧ (a : ℕ) + l < n + 1
    · simp only [if_pos h, Fin.val_rev]
      rw [if_pos (by omega), Fin.rev_rev]
    · simp only [if_neg h]
  right_inv a := by
    have := a.2
    by_cases h : l ≤ (a : ℕ) ∧ (a : ℕ) + l < n + 1
    · simp only [if_pos h, Fin.val_rev]
      rw [if_pos (by omega), Fin.rev_rev]
    · simp only [if_neg h]

lemma wMid_val (l : ℕ) (a : Fin (n + 1)) :
    ((wMid n l a : Fin (n + 1)) : ℕ) = if l ≤ (a : ℕ) ∧ (a : ℕ) + l < n + 1 then n - a else a := by
  have := a.2
  change ((if l ≤ (a : ℕ) ∧ (a : ℕ) + l < n + 1 then a.rev else a : Fin (n + 1)) : ℕ) = _
  split_ifs
  · rw [Fin.val_rev]; omega
  · rfl

lemma parabolic_mono {X Y : Set (Fin n)} (h : X ⊆ Y) : parabolic X ≤ parabolic Y := by
  apply Subgroup.closure_mono
  rintro s ⟨i, hi, rfl⟩
  exact ⟨i, h hi, rfl⟩

lemma wMid_mem : ∀ (m l : ℕ), 2 * l ≤ n + 1 → n + 1 - 2 * l ≤ m → wMid n l ∈ parabolic (mid n l) := by
  intro m
  induction m with
  | zero =>
    intro l hl hm
    have : wMid n l = 1 := by
      ext a
      have := a.2
      rw [wMid_val, if_neg (by omega)]; rfl
    rw [this]; exact one_mem _
  | succ m ih =>
    intro l hl hm
    by_cases h1 : n ≤ 2 * l
    · have : wMid n l = 1 := by
        ext a
        have := a.2
        rw [wMid_val, Equiv.Perm.one_apply]
        split_ifs <;> omega
      rw [this]; exact one_mem _
    have h2 := parabolic_mono (X := mid n (l + 1)) (Y := mid n l)
      (by rintro i ⟨h3, h4⟩; exact ⟨by omega, by omega⟩) (ih (l + 1) (by omega) (by omega))
    have h3 := swap_mem (n := n) l (n - 2 * l - 1) ⟨l, by omega⟩ ⟨n - l, by omega⟩ (by simp only; omega) le_rfl
      (by simp only; omega)
    have h4 : wMid n l = Equiv.swap ⟨l, by omega⟩ ⟨n - l, by omega⟩ * wMid n (l + 1) := by
      ext a
      have := a.2
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      simp only [Fin.ext_iff, wMid_val]
      split_ifs <;> simp only [wMid_val] <;> (try split_ifs) <;> omega
    rw [h4]
    exact mul_mem h3 h2

lemma weylAct_simpleRoot (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    weylAct w (simpleRoot i) = Pi.single (w i.castSucc) 1 - Pi.single (w i.succ) 1 := by
  funext a
  simp only [weylAct, simpleRoot, Pi.sub_apply, Pi.single_apply, Equiv.symm_apply_eq]

lemma coroot_theta (τ : Equiv.Perm (Fin n)) (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    coroot i (theta τ w i) =
      -((if (i : ℕ) = w (τ i).castSucc then 1 else 0) - (if (i : ℕ) = w (τ i).succ then 1 else 0)) +
      ((if (i : ℕ) + 1 = w (τ i).castSucc then 1 else 0) - (if (i : ℕ) + 1 = w (τ i).succ then 1 else 0)) := by
  simp only [coroot, theta, weylAct_simpleRoot, Pi.neg_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  ring

lemma coroot_mid (l : ℕ) (hl : 2 * l ≤ n + 1) (i : Fin n) :
    coroot i (theta Fin.revPerm (wMid n l) i) =
      if l ≤ (i : ℕ) ∧ (i : ℕ) + l < n then 2 else
      if (i : ℕ) + 1 = l ∨ (i : ℕ) + l = n then (if 2 * l = n + 1 then -2 else 1) else 0 := by
  have := i.2
  rw [coroot_theta]
  simp only [wMid_val, Fin.revPerm_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
  split_ifs <;> omega

theorem gsat_mid (l : ℕ) (hl : 2 * l ≤ n + 1) : IsGeneralizedSatake (mid n l) Fin.revPerm (wMid n l) := by
  refine ⟨⟨?_, ?_, ?_, ⟨wMid_mem _ l hl le_rfl, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    have := i.2
    have := j.2
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega
  · intro i; simp
  · intro i
    have := i.2
    simp only [mid, Set.mem_ofPred_eq, Fin.revPerm_apply, Fin.val_rev]
    omega
  · rintro i ⟨h1, h2⟩
    have := i.2
    rw [Fin.lt_def, wMid_val, wMid_val]
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [if_pos (by omega), if_pos (by omega)]
    omega
  · rintro i ⟨h1, h2⟩
    have := i.2
    rw [weylAct_simpleRoot, simpleRoot, neg_sub]
    have e1 : wMid n l i.succ = (Fin.revPerm i).castSucc := by
      ext; rw [wMid_val]
      simp only [Fin.revPerm_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
      rw [if_pos (by omega)]
    have e2 : wMid n l i.castSucc = (Fin.revPerm i).succ := by
      ext; rw [wMid_val]
      simp only [Fin.revPerm_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
      rw [if_pos (by omega)]; try omega
    rw [e1, e2]
  · intro i
    rw [coroot_mid l hl]
    split_ifs <;> norm_num

lemma ncard_lt (m : ℕ) (hm : m ≤ n) : Set.ncard {i : Fin n | (i : ℕ) < m} = m := by
  rw [← Set.ncard_image_of_injective _ Fin.val_injective]
  have : (Fin.val '' {i : Fin n | (i : ℕ) < m}) = (↑(Finset.range m) : Set ℕ) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [this, Set.ncard_coe_finset, Finset.card_range]

lemma whiteOrbits_mid (l : ℕ) (hl : 2 * l ≤ n + 1) : whiteOrbits (mid n l) Fin.revPerm = l := by
  unfold whiteOrbits
  have : {i : Fin n | i ∉ mid n l ∧ i ≤ Fin.revPerm i} = {i : Fin n | (i : ℕ) < l} := by
    ext i
    have := i.2
    simp only [mid, Set.mem_ofPred_eq, Fin.revPerm_apply, Fin.le_def, Fin.val_rev]
    omega
  rw [this]
  exact ncard_lt l (by omega)

lemma whiteOrbits_le (X : Set (Fin n)) : 2 * whiteOrbits X Fin.revPerm ≤ n + 1 := by
  have h1 : whiteOrbits X Fin.revPerm ≤ (n + 1) / 2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      unfold whiteOrbits
      have : {i : Fin 0 | i ∉ X ∧ i ≤ Fin.revPerm i} = ∅ := by
        ext i; exact i.elim0
      rw [this, Set.ncard_empty]; try omega
    rw [← ncard_lt (n := n) ((n + 1) / 2) (by omega)]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro i ⟨_, h2⟩
    have := i.2
    simp only [Fin.revPerm_apply, Fin.le_def, Fin.val_rev] at h2
    simp only [Set.mem_ofPred_eq]
    omega
  omega

/-- Elements of `W_X` preserve the initial segments cut at nodes outside `X`. -/
lemma preserve {X : Set (Fin n)} {w : Equiv.Perm (Fin (n + 1))} (hw : w ∈ parabolic X) (j : Fin n) (hj : j ∉ X) :
    ∀ a : Fin (n + 1), ((w a : ℕ) ≤ j ↔ (a : ℕ) ≤ j) := by
  unfold parabolic at hw
  induction hw using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨i, hi, rfl⟩ := hs
    intro a
    have hij : (i : ℕ) ≠ j := by
      intro h; exact hj (by rwa [← Fin.ext h])
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · rw [h2]; simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · rfl
  | one => intro a; rfl
  | mul x y _ _ hx hy => intro a; rw [Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    intro a
    have := hx (x⁻¹ a)
    rw [show x (x⁻¹ a) = a by simp] at this
    exact this.symm
end Diagram

section Intertwine
open OMA.S_arxiv_1807_02388_c2
variable {n : ℕ}

lemma mul_single_entry {N : ℕ} (M : Matrix (Fin N) (Fin N) F) (b c : Fin N) (x : F) (i j : Fin N) :
    (M * Matrix.single b c x) i j = if j = c then M i b * x else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [Matrix.single_apply, eq_comm]
  · intro k _ hk; simp [Matrix.single_apply, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma single_mul_entry {N : ℕ} (M : Matrix (Fin N) (Fin N) F) (b c : Fin N) (x : F) (i j : Fin N) :
    (Matrix.single b c x * M) i j = if i = b then x * M c j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [Matrix.single_apply, eq_comm]
  · intro k _ hk; simp [Matrix.single_apply, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {l : ℕ} {lam mu : F} {z : Fin (n + 1) → F}

lemma colL (hl : 2 * l ≤ n + 1) (i b : Fin (n + 1)) (hb : (b : ℕ) < l) :
    kMatrix l lam mu z i b = if i = b.rev then z b else 0 := by
  have := i.2; have := b.2
  simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma colI (i b : Fin (n + 1)) (hb : l ≤ (b : ℕ)) (hb' : (b : ℕ) + l < n + 1) :
    kMatrix l lam mu z i b = if i = b then lam else 0 := by
  have := i.2; have := b.2
  simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma colR (hl : 2 * l ≤ n + 1) (i b : Fin (n + 1)) (hb : n + 1 ≤ (b : ℕ) + l) :
    kMatrix l lam mu z i b = if i = b then lam + mu else if i = b.rev then z b else 0 := by
  have := i.2; have := b.2
  simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma rowL (hl : 2 * l ≤ n + 1) (i b : Fin (n + 1)) (hb : (i : ℕ) < l) :
    kMatrix l lam mu z i b = if b = i.rev then z i.rev else 0 := by
  have := i.2; have := b.2
  by_cases h : b = i.rev
  · rw [h]
    simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [Fin.ext_iff, Fin.val_rev] at h
    simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega)

lemma rowI (i b : Fin (n + 1)) (hb : l ≤ (i : ℕ)) (hb' : (i : ℕ) + l < n + 1) :
    kMatrix l lam mu z i b = if b = i then lam else 0 := by
  have := i.2; have := b.2
  simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma rowR (hl : 2 * l ≤ n + 1) (i b : Fin (n + 1)) (hb : n + 1 ≤ (i : ℕ) + l) :
    kMatrix l lam mu z i b = if b = i then lam + mu else if b = i.rev then z i.rev else 0 := by
  have := i.2; have := b.2
  by_cases h : b = i.rev
  · rw [h]
    simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [Fin.ext_iff, Fin.val_rev] at h
    simp only [kMatrix, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega)

lemma comm_diag (d : Fin (n + 1) → F) (h : ∀ b : Fin (n + 1), ((b : ℕ) < l ∨ n + 1 ≤ (b : ℕ) + l) → d b.rev = d b) :
    kMatrix l lam mu z * Matrix.diagonal d = Matrix.diagonal d * kMatrix l lam mu z := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold kMatrix
  split_ifs with h1 h2 h3 h4
  · ring
  · rw [h1]; ring
  · rw [h1]; ring
  · rw [h4.1, h y h4.2]; ring
  · ring

/-- Entrywise criterion for commutation with `B_i`. -/
lemma comm_rhoB (q : F) (w : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) (γ σ : Fin n → F) (i : Fin n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (p r : Fin (n + 1)) (hp : w (τ i).castSucc = p)
    (hr : w (τ i).succ = r) (d : Fin (n + 1) → F)
    (hd : d = fun a => if a = i.castSucc then q⁻¹ else if a = i.succ then q else 1) :
    M * rhoB q τ w γ σ i = rhoB q τ w γ σ i * M ↔ ∀ x y,
      (if y = i.castSucc then M x i.succ else 0) - γ i * (if y = r then M x p * d r else 0) + σ i * (M x y * d y) =
      (if x = i.succ then M i.castSucc y else 0) - γ i * (if x = p then d r * M r y else 0) + σ i * (d x * M x y) := by
  have h1 : rhoK q⁻¹ i = Matrix.diagonal d := by
    unfold rhoK; rw [hd]; simp only [inv_inv]
  have h2 : Matrix.single p r (1 : F) * Matrix.diagonal d = Matrix.single p r (d r) := by
    ext x y
    rw [Matrix.mul_diagonal]
    simp only [Matrix.single_apply]
    split_ifs with h
    · rw [h.2]; ring
    · ring
  rw [← Matrix.ext_iff]
  apply forall_congr'; intro x
  apply forall_congr'; intro y
  unfold rhoB rhoF
  rw [hp, hr, h1, h2, mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_single_entry,
    single_mul_entry, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_one, one_mul]

/-- The parameters `γ` matching a given K-matrix. -/
noncomputable def gam (q : F) (l : ℕ) (lam mu : F) (z : Fin (n + 1) → F) (i : Fin n) : F :=
  if (i : ℕ) + 1 < l then -z i.succ / z i.castSucc
  else if (i : ℕ) + 1 = l then (if 2 * l = n + 1 then -z i.succ / (q * z i.castSucc) else -lam / z i.castSucc)
  else if (i : ℕ) + l = n then q * mu / z i.succ.rev
  else -z i.castSucc.rev / z i.succ.rev

/-- The parameters `σ` matching a given K-matrix. -/
noncomputable def sig (q : F) (l : ℕ) (lam mu : F) (z : Fin (n + 1) → F) (i : Fin n) : F :=
  if (i : ℕ) + 1 = l ∧ 2 * l = n + 1 then (lam + mu) / ((q - q⁻¹) * z i.castSucc) else 0

set_option maxHeartbeats 4000000 in
theorem intertwines_mid {q : F} (hq0 : q ≠ 0) (hw : q - q⁻¹ ≠ 0) (hl : 2 * l ≤ n + 1) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) :
    Intertwines q (mid n l) Fin.revPerm (kMatrix l lam mu z) := by
  have hlm : lam * mu ≠ 0 := mul_ne_zero hlam hmu
  have hzL : ∀ a : Fin (n + 1), (a : ℕ) < l → z a ≠ 0 := by
    intro a ha h0
    have := hz a ha
    rw [h0, zero_mul] at this
    exact hlm (by linear_combination this)
  have hzR : ∀ a : Fin (n + 1), (a : ℕ) < l → z a.rev ≠ 0 := by
    intro a ha h0
    have := hz a ha
    rw [h0, mul_zero] at this
    exact hlm (by linear_combination this)
  have hzR' : ∀ a : Fin (n + 1), n + 1 ≤ (a : ℕ) + l → z a ≠ 0 := by
    intro a ha
    have := hzR a.rev (by rw [Fin.val_rev]; omega)
    rwa [Fin.rev_rev] at this
  refine ⟨wMid n l, gam q l lam mu z, sig q l lam mu z, gsat_mid l hl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hi2 := i.2
    simp only [mid, Set.mem_ofPred_eq] at hi
    unfold gam
    split_ifs with h1 h2 h3 h4
    · exact div_ne_zero (neg_ne_zero.2 (hzL _ (by simp only [Fin.val_succ]; omega)))
        (hzL _ (by simp only [Fin.val_castSucc]; omega))
    · exact div_ne_zero (neg_ne_zero.2 (hzR' _ (by simp only [Fin.val_succ]; omega)))
        (mul_ne_zero hq0 (hzL _ (by simp only [Fin.val_castSucc]; omega)))
    · exact div_ne_zero (neg_ne_zero.2 hlam) (hzL _ (by simp only [Fin.val_castSucc]; omega))
    · exact div_ne_zero (mul_ne_zero hq0 hmu) (hzL _ (by simp only [Fin.val_rev, Fin.val_succ]; omega))
    · exact div_ne_zero (neg_ne_zero.2 (hzL _ (by simp only [Fin.val_rev, Fin.val_castSucc]; omega)))
        (hzL _ (by simp only [Fin.val_rev, Fin.val_succ]; omega))
  · intro i hi _ hc
    have hi2 := i.2
    simp only [mid, Set.mem_ofPred_eq] at hi
    rw [coroot_mid l hl, if_neg hi] at hc
    have h1 : ¬((i : ℕ) + 1 = l ∨ (i : ℕ) + l = n) := by
      intro h1
      rw [if_pos h1] at hc
      split_ifs at hc <;> norm_num at hc
    have e1 : (Fin.revPerm i).castSucc.rev = i.succ := by
      ext; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have e2 : (Fin.revPerm i).succ.rev = i.castSucc := by
      ext; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have e3 : (Fin.revPerm i).succ = i.castSucc.rev := by rw [← e2, Fin.rev_rev]
    have e4 : (Fin.revPerm i).castSucc = i.succ.rev := by rw [← e1, Fin.rev_rev]
    have e5 : ((Fin.revPerm i : Fin n) : ℕ) = n - (i + 1) := by rw [Fin.revPerm_apply, Fin.val_rev]
    unfold gam
    rw [e1, e2, e3, e4, e5]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi hc
    have hi2 := i.2
    simp only [mid, Set.mem_ofPred_eq] at hi
    unfold sig
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hc
    constructor
    · rw [coroot_mid l hl, if_neg hi, if_pos (Or.inl h1), if_pos h2]
    · intro j hj
      have hj2 := j.2
      have : j = i := by
        rw [coroot_mid l hl] at hj
        ext
        by_contra hne
        rw [if_neg (by omega), if_neg (by omega)] at hj
        norm_num at hj
      rw [this]
      simp only [CartanMatrix.A, Matrix.of_apply, if_true]
      exact even_two
  · have hsub : coidealImage q (mid n l) Fin.revPerm (wMid n l) (gam q l lam mu z) (sig q l lam mu z) ≤
        Subalgebra.centralizer F {kMatrix l lam mu z} := by
      unfold coidealImage
      apply Algebra.adjoin_le
      rintro b ((⟨i, ⟨hi1, hi2⟩, hb⟩ | ⟨i, hi, hb⟩) | ⟨i, hi, hb⟩)
      · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
        rintro g rfl
        have hi3 := i.2
        rcases hb with hb | hb | hb | hb
        · rw [hb]; unfold rhoE
          ext x y
          rw [mul_single_entry, single_mul_entry, colI _ _ (by simpa using hi1) (by simp only [Fin.val_castSucc]; omega),
            rowI _ _ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)]
          split_ifs <;> ring
        · rw [hb]; unfold rhoF
          ext x y
          rw [mul_single_entry, single_mul_entry, colI _ _ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega),
            rowI _ _ (by simpa using hi1) (by simp only [Fin.val_castSucc]; omega)]
          split_ifs <;> ring
        · rw [hb]; unfold rhoK
          apply comm_diag
          intro b hb'
          have := b.2
          simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | (exfalso; omega)
        · rw [hb]; unfold rhoK
          apply comm_diag
          intro b hb'
          have := b.2
          simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | rfl | (exfalso; omega)
      · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
        rintro g rfl
        have hi3 := i.2
        rw [hb]; unfold rhoK
        rw [Matrix.diagonal_mul_diagonal]
        apply comm_diag
        intro b hb'
        have := b.2
        simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Fin.revPerm_apply, inv_inv]
        split_ifs <;> first | rfl | (exfalso; omega) | (field_simp) | (simp [hq0])
      · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
        rintro g rfl
        have hi3 := i.2
        simp only [mid, Set.mem_ofPred_eq] at hi
        rw [hb]
        by_cases c1 : (i : ℕ) + 1 < l
        · have hp : wMid n l (Fin.revPerm i).castSucc = i.succ.rev := by
            ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            rw [if_neg (by omega)]; try omega
          have hr : wMid n l (Fin.revPerm i).succ = i.castSucc.rev := by
            ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            rw [if_neg (by omega)]; omega
          have hg : gam q l lam mu z i = -z i.succ / z i.castSucc := by unfold gam; rw [if_pos c1]
          have hs : sig q l lam mu z i = 0 := by unfold sig; rw [if_neg (by omega)]
          have z1 := hz i.castSucc (by simp only [Fin.val_castSucc]; omega)
          have z2 := hz i.succ (by simp only [Fin.val_succ]; omega)
          have n1 := hzL i.castSucc (by simp only [Fin.val_castSucc]; omega)
          have g1 : z i.succ = -gam q l lam mu z i * z i.castSucc := by rw [hg]; field_simp
          have g2 : z i.castSucc.rev = -gam q l lam mu z i * z i.succ.rev := by
            rw [hg]; field_simp; linear_combination z1 - z2
          rw [comm_rhoB q _ _ _ _ i _ _ _ hp hr _ rfl]
          intro x y
          rw [hs, colL hl x i.succ (by simp only [Fin.val_succ]; omega),
            colR hl x i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega),
            rowL hl i.castSucc y (by simp only [Fin.val_castSucc]; omega),
            rowR hl i.castSucc.rev y (by simp only [Fin.val_castSucc, Fin.val_rev]; omega),
            if_neg (show ¬ i.castSucc.rev = i.castSucc by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc]; omega),
            if_neg (show ¬ i.castSucc.rev = i.succ by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega),
            Fin.rev_rev, Fin.rev_rev]
          generalize gam q l lam mu z i = g at *
          simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination g1 | linear_combination g2 |
            linear_combination -g1 | linear_combination -g2
        by_cases c2 : (i : ℕ) + 1 = l
        · by_cases c3 : 2 * l = n + 1
          · have hp : wMid n l (Fin.revPerm i).castSucc = i.castSucc := by
              ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
              rw [if_neg (by omega)]; omega
            have hr : wMid n l (Fin.revPerm i).succ = i.succ := by
              ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
              rw [if_neg (by omega)]; omega
            have hrev : i.castSucc.rev = i.succ := by
              ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
            have hrev' : i.succ.rev = i.castSucc := by rw [← hrev, Fin.rev_rev]
            have n1 := hzL i.castSucc (by simp only [Fin.val_castSucc]; omega)
            have g1 : z i.succ = -gam q l lam mu z i * q * z i.castSucc := by
              unfold gam; rw [if_neg c1, if_pos c2, if_pos c3]; field_simp
            have g2 : lam + mu = sig q l lam mu z i * (q - q⁻¹) * z i.castSucc := by
              unfold sig; rw [if_pos ⟨c2, c3⟩, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hw n1)]
            rw [comm_rhoB q _ _ _ _ i _ _ _ hp hr _ rfl]
            have hne : ¬ i.succ = i.castSucc := by rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
            have hne' : ¬ i.castSucc = i.succ := fun h => hne h.symm
            have A1 : ∀ x, kMatrix l lam mu z x i.succ = if x = i.succ then lam + mu else if x = i.castSucc then z i.succ else 0 := by
              intro x; rw [colR hl x i.succ (by simp only [Fin.val_succ]; omega), hrev']
            have A2 : ∀ x, kMatrix l lam mu z x i.castSucc = if x = i.succ then z i.castSucc else 0 := by
              intro x; rw [colL hl x i.castSucc (by simp only [Fin.val_castSucc]; omega), hrev]
            have A3 : ∀ y, kMatrix l lam mu z i.castSucc y = if y = i.succ then z i.succ else 0 := by
              intro x; rw [rowL hl i.castSucc x (by simp only [Fin.val_castSucc]; omega), hrev]
            have A4 : ∀ y, kMatrix l lam mu z i.succ y = if y = i.succ then lam + mu else if y = i.castSucc then z i.castSucc else 0 := by
              intro x; rw [rowR hl i.succ x (by simp only [Fin.val_succ]; omega), hrev']
            generalize gam q l lam mu z i = g at *
            generalize sig q l lam mu z i = s at *
            intro x y
            by_cases x1 : x = i.castSucc
            · subst x1
              rw [A1, A2, A3, A4]
              by_cases y1 : y = i.castSucc
              · subst y1
                simp only [if_true, if_neg hne, if_neg hne']
                linear_combination g1
              by_cases y2 : y = i.succ
              · subst y2
                simp only [if_true, if_neg hne, if_neg hne']
                linear_combination (s * (q - q⁻¹)) * g1 + g * q * g2
              · simp only [if_true, if_neg hne, if_neg hne', if_neg y1, if_neg y2]
                ring
            by_cases x2 : x = i.succ
            · subst x2
              rw [A1, A2, A3, A4]
              by_cases y1 : y = i.castSucc
              · subst y1
                simp only [if_true, if_neg hne, if_neg hne']
                linear_combination g2
              by_cases y2 : y = i.succ
              · subst y2
                simp only [if_true, if_neg hne, if_neg hne']
                linear_combination -g1
              · simp only [if_true, if_neg hne, if_neg hne', if_neg y1, if_neg y2]
                ring
            · rw [A1, A2]
              by_cases y1 : y = i.castSucc
              · subst y1
                rw [A2]
                simp only [if_neg hne, if_neg hne', if_neg x1, if_neg x2, if_true]
                ring
              by_cases y2 : y = i.succ
              · subst y2
                rw [A1]
                simp only [if_neg hne, if_neg hne', if_neg x1, if_neg x2, if_true]
                ring
              · simp only [if_neg x1, if_neg x2, if_neg y1, if_neg y2]
                ring
          · have hp : wMid n l (Fin.revPerm i).castSucc = i.succ := by
              ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
              rw [if_pos (by omega)]; omega
            have hr : wMid n l (Fin.revPerm i).succ = i.castSucc.rev := by
              ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
              rw [if_neg (by omega)]; omega
            have hg : gam q l lam mu z i = -lam / z i.castSucc := by
              unfold gam; rw [if_neg c1, if_pos c2, if_neg c3]
            have hs : sig q l lam mu z i = 0 := by unfold sig; rw [if_neg (by omega)]
            have z1 := hz i.castSucc (by simp only [Fin.val_castSucc]; omega)
            have n1 := hzL i.castSucc (by simp only [Fin.val_castSucc]; omega)
            have g1 : lam = -gam q l lam mu z i * z i.castSucc := by rw [hg]; field_simp
            have g2 : z i.castSucc.rev = gam q l lam mu z i * mu := by
              rw [hg]; field_simp; linear_combination z1
            rw [comm_rhoB q _ _ _ _ i _ _ _ hp hr _ rfl]
            intro x y
            rw [hs, colI x i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega),
              rowL hl i.castSucc y (by simp only [Fin.val_castSucc]; omega),
              rowR hl i.castSucc.rev y (by simp only [Fin.val_castSucc, Fin.val_rev]; omega),
              if_neg (show ¬ i.castSucc.rev = i.castSucc by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc]; omega),
              if_neg (show ¬ i.castSucc.rev = i.succ by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega),
              Fin.rev_rev]
            generalize gam q l lam mu z i = g at *
            simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination g1 | linear_combination g2 |
              linear_combination -g1 | linear_combination -g2
        by_cases c3 : (i : ℕ) + l = n
        · have hp : wMid n l (Fin.revPerm i).castSucc = i.succ.rev := by
            ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            rw [if_neg (by omega)]; try omega
          have hr : wMid n l (Fin.revPerm i).succ = i.castSucc := by
            ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            rw [if_pos (by omega)]; omega
          have hg : gam q l lam mu z i = q * mu / z i.succ.rev := by
            unfold gam; rw [if_neg c1, if_neg c2, if_pos c3]
          have hs : sig q l lam mu z i = 0 := by unfold sig; rw [if_neg (by omega)]
          have z1 := hz i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega)
          rw [Fin.rev_rev] at z1
          have n1 := hzL i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega)
          have g1 : mu = gam q l lam mu z i * q⁻¹ * z i.succ.rev := by rw [hg]; field_simp
          have g2 : z i.succ = -gam q l lam mu z i * q⁻¹ * lam := by
            rw [hg]; field_simp; linear_combination z1
          rw [comm_rhoB q _ _ _ _ i _ _ _ hp hr _ rfl]
          intro x y
          rw [hs, colR hl x i.succ (by simp only [Fin.val_succ]; omega),
            colL hl x i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega),
            rowI i.castSucc y (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega),
            if_pos (show i.castSucc = i.castSucc from rfl), Fin.rev_rev]
          generalize gam q l lam mu z i = g at *
          simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination g1 | linear_combination g2 |
            linear_combination -g1 | linear_combination -g2
        · have hp : wMid n l (Fin.revPerm i).castSucc = i.succ.rev := by
            ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            rw [if_neg (by omega)]; try omega
          have hr : wMid n l (Fin.revPerm i).succ = i.castSucc.rev := by
            ext; rw [wMid_val]; simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
            rw [if_neg (by omega)]; omega
          have hg : gam q l lam mu z i = -z i.castSucc.rev / z i.succ.rev := by
            unfold gam; rw [if_neg c1, if_neg c2, if_neg c3]
          have hs : sig q l lam mu z i = 0 := by unfold sig; rw [if_neg (by omega)]
          have z1 := hz i.castSucc.rev (by simp only [Fin.val_castSucc, Fin.val_rev]; omega)
          have z2 := hz i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega)
          rw [Fin.rev_rev] at z1 z2
          have n1 := hzL i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega)
          have g1 : z i.castSucc.rev = -gam q l lam mu z i * z i.succ.rev := by rw [hg]; field_simp
          have g2 : z i.succ = -gam q l lam mu z i * z i.castSucc := by
            rw [hg]; field_simp; linear_combination z2 - z1
          rw [comm_rhoB q _ _ _ _ i _ _ _ hp hr _ rfl]
          intro x y
          rw [hs, colR hl x i.succ (by simp only [Fin.val_succ]; omega),
            colL hl x i.succ.rev (by simp only [Fin.val_succ, Fin.val_rev]; omega),
            rowR hl i.castSucc y (by simp only [Fin.val_castSucc]; omega),
            rowL hl i.castSucc.rev y (by simp only [Fin.val_castSucc, Fin.val_rev]; omega),
            if_neg (show ¬ i.castSucc.rev = i.castSucc by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc]; omega),
            if_neg (show ¬ i.castSucc.rev = i.succ by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega),
            Fin.rev_rev, Fin.rev_rev]
          generalize gam q l lam mu z i = g at *
          simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination g1 | linear_combination g2 |
            linear_combination -g1 | linear_combination -g2
    intro b hb
    exact (Subalgebra.mem_centralizer_iff F).1 (hsub hb) _ rfl

/-- The diagram is determined by the intertwining property. -/
theorem unique_diagram {q : F} (hq0 : q ≠ 0) (hl : 2 * l ≤ n + 1) (hl0 : 0 < l) (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) (X : Set (Fin n))
    (h : Intertwines q X Fin.revPerm (kMatrix l lam mu z)) : X = mid n l := by
  have hlm : lam * mu ≠ 0 := mul_ne_zero hlam hmu
  have hzL : ∀ a : Fin (n + 1), (a : ℕ) < l → z a ≠ 0 := by
    intro a ha h0
    have := hz a ha
    rw [h0, zero_mul] at this
    exact hlm (by linear_combination this)
  have hzR' : ∀ a : Fin (n + 1), n + 1 ≤ (a : ℕ) + l → z a ≠ 0 := by
    intro a ha h0
    have := hz a.rev (by rw [Fin.val_rev]; omega)
    rw [Fin.rev_rev, h0, mul_zero] at this
    exact hlm (by linear_combination this)
  obtain ⟨w, γ, σ, hG, -, hcomm⟩ := h
  have hwX := hG.1.2.2.2.1.1
  have hsub : X ⊆ mid n l := by
    intro i hi
    have hi2 := i.2
    have hE := hcomm (rhoE F i) (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, hi, Or.inl rfl⟩)))
    unfold rhoE at hE
    constructor
    · by_contra hlt
      have e := congrFun (congrFun hE i.castSucc.rev) i.succ
      rw [mul_single_entry, single_mul_entry, if_pos rfl,
        if_neg (by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc]; omega),
        colL hl _ _ (by simp only [Fin.val_castSucc]; omega), if_pos rfl, mul_one] at e
      exact hzL _ (by simp only [Fin.val_castSucc]; omega) e
    · by_contra hlt
      have e := congrFun (congrFun hE i.castSucc) i.succ.rev
      rw [mul_single_entry, single_mul_entry, if_pos rfl] at e
      have hlast : n + 1 ≤ ((i.succ : Fin (n + 1)) : ℕ) + l := by simp only [Fin.val_succ]; omega
      have hne : ¬ i.succ.rev = i.succ := by
        rw [Fin.ext_iff, Fin.val_rev, Fin.val_succ]; omega
      rw [if_neg hne, rowR hl _ _ hlast, if_neg hne, if_pos rfl, one_mul] at e
      exact hzL i.succ.rev (by simp only [Fin.val_rev, Fin.val_succ]; omega) e.symm
  apply Set.Subset.antisymm hsub
  intro j hj
  by_contra hjX
  obtain ⟨hj1, hj2⟩ := hj
  have hjn := j.2
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) = l - 1 := ⟨⟨l - 1, by omega⟩, rfl⟩
  have hiX : i ∉ X := by
    intro h; have := (hsub h).1; omega
  obtain ⟨t, ht⟩ : ∃ t : Fin n, (t : ℕ) = n - l := ⟨⟨n - l, by omega⟩, rfl⟩
  have htX : t ∉ X := by
    intro h; have := (hsub h).2; omega
  have hrev : ((Fin.revPerm i : Fin n) : ℕ) = n - l := by
    rw [Fin.revPerm_apply, Fin.val_rev]; omega
  have hB := hcomm (rhoB q Fin.revPerm w γ σ i) (Algebra.subset_adjoin (Or.inr ⟨i, hiX, rfl⟩))
  have hr1 : n - l < ((w (Fin.revPerm i).succ : Fin (n + 1)) : ℕ) := by
    by_contra hh
    have := (preserve hwX t htX (Fin.revPerm i).succ).1 (by omega)
    rw [Fin.val_succ] at this; omega
  have hp1 : (j : ℕ) < ((w (Fin.revPerm i).castSucc : Fin (n + 1)) : ℕ) := by
    by_contra hh
    have := (preserve hwX j hjX (Fin.revPerm i).castSucc).1 (by omega)
    rw [Fin.val_castSucc] at this; omega
  have e := (comm_rhoB q _ _ _ _ i _ _ _ rfl rfl _ rfl).1 hB i.succ i.castSucc
  rw [if_pos rfl, if_pos rfl, if_neg (by rw [Fin.ext_iff, Fin.val_castSucc]; omega),
    if_neg (show ¬ i.succ = w (Fin.revPerm i).castSucc by rw [Fin.ext_iff, Fin.val_succ]; omega),
    colI _ _ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega), if_pos rfl,
    colL hl _ i.castSucc (by rw [Fin.val_castSucc]; omega),
    colL hl _ i.castSucc (by rw [Fin.val_castSucc]; omega),
    if_neg (show ¬ i.succ = i.castSucc.rev by rw [Fin.ext_iff, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega),
    if_neg (show ¬ i.castSucc = i.castSucc.rev by rw [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc]; omega)] at e
  apply hlam
  simpa using e

lemma std_of_kMatrix (hl : 2 * l ≤ n + 1)
    (hz : ∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) :
    Std 0 (n + 1) l lam mu (ent (kMatrix l lam mu z)) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro x _ hx
    rw [show ent (kMatrix l lam mu z) x x = kMatrix l lam mu z ⟨x, hx⟩ ⟨x, hx⟩ from ent_val _ ⟨x, hx⟩ ⟨x, hx⟩]
    simp only [kMatrix, if_true, zero_add]
  · intro x y _ hx _ hy hxy h1 h2
    rw [show ent (kMatrix l lam mu z) x y = kMatrix l lam mu z ⟨x, hx⟩ ⟨y, hy⟩ from ent_val _ ⟨x, hx⟩ ⟨y, hy⟩,
      show ent (kMatrix l lam mu z) y x = kMatrix l lam mu z ⟨y, hy⟩ ⟨x, hx⟩ from ent_val _ ⟨y, hy⟩ ⟨x, hx⟩]
    have e1 : (⟨x, hx⟩ : Fin (n + 1)) = Fin.rev ⟨y, hy⟩ := by ext; rw [Fin.val_rev]; simp only; omega
    have e2 : (⟨y, hy⟩ : Fin (n + 1)) = Fin.rev ⟨x, hx⟩ := by ext; rw [Fin.val_rev]; simp only; omega
    have n1 : ¬ (⟨x, hx⟩ : Fin (n + 1)) = ⟨y, hy⟩ := by rw [Fin.ext_iff]; exact hxy
    have n2 : ¬ (⟨y, hy⟩ : Fin (n + 1)) = ⟨x, hx⟩ := by rw [Fin.ext_iff]; exact Ne.symm hxy
    unfold kMatrix
    rw [if_neg n1, if_neg n2, if_pos ⟨e1, by simp only; omega⟩, if_pos ⟨e2, by simp only; omega⟩]
    rcases Nat.lt_or_ge y l with h3 | h3
    · have := hz ⟨y, hy⟩ h3
      rw [← e1] at this; exact this
    · have := hz ⟨x, hx⟩ (by simp only; omega)
      rw [← e2] at this; rw [mul_comm]; exact this
  · intro x y _ hx _ hy hxy h1
    rw [show ent (kMatrix l lam mu z) x y = kMatrix l lam mu z ⟨x, hx⟩ ⟨y, hy⟩ from ent_val _ ⟨x, hx⟩ ⟨y, hy⟩]
    unfold kMatrix
    rw [if_neg (by rw [Fin.ext_iff]; exact hxy), if_neg]
    rintro ⟨h2, h3⟩
    rw [Fin.ext_iff, Fin.val_rev] at h2
    simp only at h2 h3
    omega

lemma kMatrix_of_std {K : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (h : Std 0 (n + 1) l lam mu (ent K)) :
    (∀ a : Fin (n + 1), (a : ℕ) < l → (fun b : Fin (n + 1) => K b.rev b) a * (fun b : Fin (n + 1) => K b.rev b) a.rev
      = -(lam * mu)) ∧ K = kMatrix l lam mu (fun b => K b.rev b) := by
  have hle := h.le
  constructor
  · intro a ha
    have := a.2
    have e := h.prod a.rev a (by omega) a.rev.2 (by omega) a.2 (by rw [Fin.val_rev]; omega)
      (by rw [Fin.val_rev]; omega) (by omega)
    rw [ent_val, ent_val] at e
    simp only [Fin.rev_rev]
    exact e
  · ext a b
    have := a.2; have := b.2
    unfold kMatrix
    by_cases h1 : a = b
    · subst h1
      have e := h.diag a (by omega) a.2
      rw [ent_val, zero_add] at e
      rw [if_pos rfl]; exact e
    · rw [if_neg h1]
      by_cases h2 : a = b.rev ∧ ((b : ℕ) < l ∨ n + 1 ≤ (b : ℕ) + l)
      · rw [if_pos h2]
        show K a b = K b.rev b
        rw [← h2.1]
      · rw [if_neg h2, ← ent_val K]
        apply h.off a b (by omega) a.2 (by omega) b.2 (by rwa [Ne, ← Fin.ext_iff])
        rintro ⟨h3, h4⟩
        apply h2
        exact ⟨by rw [Fin.ext_iff, Fin.val_rev]; omega, by omega⟩

theorem main_aux [CharZero F] (hF : ∀ a : F, IsSquare a) (q : F) (hq0 : q ≠ 0) (hq : q ^ 2 ≠ 1)
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hK : IsUnit K.det) :
    (ReflectionEquation q K ↔ ∃ (X : Set (Fin n)) (w : Equiv.Perm (Fin (n + 1))),
      IsGeneralizedSatake X Fin.revPerm w ∧ IsStandardKMatrix X Fin.revPerm K) ∧
    (ReflectionEquation q K → (¬∃ c : F, K = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) →
      ∃ X : Set (Fin n), Intertwines q X Fin.revPerm K ∧ IsStandardKMatrix X Fin.revPerm K ∧
        ∀ X' : Set (Fin n), Intertwines q X' Fin.revPerm K → X' = X) := by
  have hfwd : ReflectionEquation q K → ∃ (l : ℕ) (lam mu : F) (z : Fin (n + 1) → F), 2 * l ≤ n + 1 ∧
      lam ≠ 0 ∧ mu ≠ 0 ∧ (∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) ∧
      K = kMatrix l lam mu z := by
    intro h
    have hrel := rel_of_entry hq0 hq ((reflection_iff q K).1 h)
    obtain ⟨l, lam, mu, h1, h2, h3⟩ := classify hF hq0 hq (ent K) (n + 1) 0 (n + 1) (by omega) (by omega) hrel
      (by
        intro x _ hx
        by_contra hh
        push Not at hh
        apply hK.ne_zero
        apply Matrix.det_eq_zero_of_row_eq_zero ⟨x, hx⟩
        intro j
        rw [← ent_val K]
        exact hh j (by omega) j.2)
      (by
        intro x _ hx
        by_contra hh
        push Not at hh
        apply hK.ne_zero
        apply Matrix.det_eq_zero_of_column_eq_zero ⟨x, hx⟩
        intro j
        rw [← ent_val K]
        exact hh j (by omega) j.2)
    obtain ⟨h4, h5⟩ := kMatrix_of_std h3
    have := h3.le
    exact ⟨l, lam, mu, _, by omega, h1, h2, h4, h5⟩
  have hstd : ∀ (l : ℕ) (lam mu : F) (z : Fin (n + 1) → F), 2 * l ≤ n + 1 → lam ≠ 0 → mu ≠ 0 →
      (∀ a : Fin (n + 1), (a : ℕ) < l → z a * z a.rev = -(lam * mu)) → K = kMatrix l lam mu z →
      IsStandardKMatrix (mid n l) Fin.revPerm K := by
    intro l lam mu z h1 h2 h3 h4 h5
    refine ⟨lam, mu, z, h2, h3, ?_, ?_⟩
    · rw [whiteOrbits_mid l h1]; exact h4
    · rw [whiteOrbits_mid l h1]; exact h5
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨l, lam, mu, z, h1, h2, h3, h4, h5⟩ := hfwd h
    exact ⟨mid n l, wMid n l, gsat_mid l h1, hstd l lam mu z h1 h2 h3 h4 h5⟩
  · rintro ⟨X, w, -, lam, mu, z, h2, h3, h4, h5⟩
    rw [reflection_iff]
    intro a b c d ha ha' hb hb' hc hc' hd hd'
    rw [h5]
    exact entry_of_rel hq0 (rel_of_std q (std_of_kMatrix (whiteOrbits_le X) h4)) a b c d ha ha' hb hb' hc hc' hd hd'
  · intro h hns
    obtain ⟨l, lam, mu, z, h1, h2, h3, h4, h5⟩ := hfwd h
    have hl0 : 0 < l := by
      rcases Nat.eq_zero_or_pos l with h6 | h6
      · exfalso
        apply hns
        refine ⟨lam, ?_⟩
        rw [h5, h6]
        ext a b
        have := a.2
        rw [rowI a b (by omega) (by omega), Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h7 : a = b
        · rw [if_pos h7, if_pos h7.symm, mul_one]
        · rw [if_neg h7, if_neg (Ne.symm h7), mul_zero]
      · exact h6
    refine ⟨mid n l, ?_, hstd l lam mu z h1 h2 h3 h4 h5, ?_⟩
    · rw [h5]; exact intertwines_mid hq0 (omega_ne hq0 hq) h1 h2 h3 h4
    · intro X' hX'
      rw [h5] at hX'
      exact unique_diagram hq0 h1 hl0 h2 h3 h4 X' hX'
end Intertwine

end RE

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02388_c2.main := by
  intro F _ _ hF q hq0 hq n K hK
  exact RE.main_aux hF q hq0 hq K hK
