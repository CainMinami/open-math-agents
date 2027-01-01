import OMAStatements.S_mo_478245_c2
import Mathlib

namespace W478245
open OMA.S_mo_478245_c2 Matrix

private def f (a b c x y : ℤ) : ℤ := a * x ^ 2 + 2 * b * x * y + c * y ^ 2

private lemma quad (a b c x y : ℤ) : (![x, y] : Fin 2 → ℤ) ⬝ᵥ (formMatrix (a, b, c) *ᵥ ![x, y]) = f a b c x y := by
  simp [formMatrix, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma low {a b c : ℤ} (h0 : 0 ≤ b) (h1 : 2 * b ≤ a) (h2 : a ≤ c) (ha : 0 < a) (x y : ℤ) :
    (y ≠ 0 → c ≤ f a b c x y) ∧ (x ≠ 0 ∨ y ≠ 0 → a ≤ f a b c x y) := by
  have key : y ≠ 0 → c ≤ f a b c x y := by
    intro hy
    have hy1 : 1 ≤ |y| := Int.one_le_abs hy
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have e1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have e2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    have e3 : -(|x| * |y|) ≤ x * y := by rw [← abs_mul]; exact neg_abs_le _
    unfold f
    generalize |x| = X at *
    generalize |y| = Y at *
    have h3 : a * X ^ 2 - a * (X * Y) + c * Y ^ 2 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
      rw [e1, e2]
      have t1 : 2 * b * -(X * Y) ≤ 2 * b * (x * y) := mul_le_mul_of_nonneg_left e3 (by omega)
      have t2 : 2 * b * (X * Y) ≤ a * (X * Y) := mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith
    refine le_trans ?_ h3
    have hc : 0 < c := by omega
    have hY2 : 1 ≤ Y ^ 2 := by nlinarith
    rcases le_total Y X with h | h
    · have t1 : 0 ≤ a * (X * (X - Y)) := mul_nonneg ha.le (mul_nonneg hx0 (by omega))
      have t2 : c * 1 ≤ c * Y ^ 2 := mul_le_mul_of_nonneg_left hY2 hc.le
      nlinarith
    · rcases h.eq_or_lt with h | h
      · subst h
        have t2 : c * 1 ≤ c * X ^ 2 := mul_le_mul_of_nonneg_left hY2 hc.le
        nlinarith
      · have t1 : a * (X * Y) ≤ c * (X * Y) := mul_le_mul_of_nonneg_right h2 (by positivity)
        have t2 : c * 1 ≤ c * (Y * (Y - X)) := mul_le_mul_of_nonneg_left (by nlinarith) hc.le
        have t3 : 0 ≤ a * X ^ 2 := by positivity
        nlinarith
  refine ⟨key, fun h => ?_⟩
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by simpa using h
    have : 1 ≤ x ^ 2 := by have : 0 < x ^ 2 := by positivity
                           omega
    unfold f; nlinarith
  · exact h2.trans (key hy)

private lemma mem_cat (d a b c : ℤ) :
    (a, b, c) ∈ catalog d ↔ 0 < a ∧ 0 ≤ b ∧ 2 * b ≤ a ∧ a ≤ c ∧ a * c - b ^ 2 = d := by
  unfold catalog
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩, _, _⟩, h3, h4, h5⟩
    exact ⟨by omega, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h6 : 4 * b ^ 2 ≤ a * c := by nlinarith
    have h7 : c ≤ a * c := by nlinarith
    have h8 : a * c ≤ 2 * d := by nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, ⟨h2, by omega⟩, by omega, by omega⟩, h3, h4, h5⟩

private lemma vec_eta (v : Fin 2 → ℤ) : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl

private lemma good (d : ℤ) (p : ℤ × ℤ × ℤ) (hp : p ∈ catalog d) :
    PositiveDefinite (formMatrix p) ∧ (formMatrix p).det = d := by
  obtain ⟨a, b, c⟩ := p
  rw [mem_cat] at hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  refine ⟨⟨?_, fun v hv => ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [vec_eta v, quad]
    refine h1.trans_le ((low h2 h3 h4 h1 _ _).2 ?_)
    by_contra hc
    push Not at hc
    apply hv
    rw [vec_eta v, hc.1, hc.2]; ext i; fin_cases i <;> rfl
  · rw [formMatrix, det_fin_two_of]; linarith

private lemma conj (a b c p q r s : ℤ) :
    !![p, q; r, s] * formMatrix (a, b, c) * (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℤ).transpose =
      formMatrix (f a b c p q, a * p * r + b * (p * s + q * r) + c * q * s, f a b c r s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [formMatrix, f, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma eq_refl (g : Matrix (Fin 2) (Fin 2) ℤ) : Equivalent g g := ⟨1, by simp, by simp⟩

private lemma eq_symm {g h : Matrix (Fin 2) (Fin 2) ℤ} (H : Equivalent g h) : Equivalent h g := by
  obtain ⟨U, hU, rfl⟩ := H
  refine ⟨U⁻¹, by rw [det_nonsing_inv]; exact (isUnit_ringInverse).mpr hU, ?_⟩
  have h1 : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have h2 : U.transpose * U⁻¹.transpose = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc h = 1 * h * 1 := by simp
    _ = U⁻¹ * U * h * (U.transpose * U⁻¹.transpose) := by rw [h1, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma eq_trans {g h k : Matrix (Fin 2) (Fin 2) ℤ} (H : Equivalent g h) (K : Equivalent h k) :
    Equivalent g k := by
  obtain ⟨U, hU, rfl⟩ := H
  obtain ⟨W, hW, rfl⟩ := K
  exact ⟨U * W, by rw [det_mul]; exact hU.mul hW, by rw [transpose_mul]; simp only [Matrix.mul_assoc]⟩

private lemma eq_det {g h : Matrix (Fin 2) (Fin 2) ℤ} (H : Equivalent g h) : g.det = h.det := by
  obtain ⟨U, hU, rfl⟩ := H
  rw [det_mul, det_mul, det_transpose]
  have : U.det * U.det = 1 := Int.isUnit_mul_self hU
  linear_combination h.det * this

private lemma step (a b c p q r s : ℤ) (h : IsUnit (p * s - q * r)) :
    Equivalent (formMatrix (f a b c p q, a * p * r + b * (p * s + q * r) + c * q * s, f a b c r s)) (formMatrix (a, b, c)) :=
  ⟨!![p, q; r, s], by rw [det_fin_two_of]; exact h, (conj a b c p q r s).symm⟩

private lemma step' (a b c p q r s a' b' c' : ℤ) (h : IsUnit (p * s - q * r)) (ha : a' = f a b c p q)
    (hb : b' = a * p * r + b * (p * s + q * r) + c * q * s) (hc : c' = f a b c r s) :
    Equivalent (formMatrix (a, b, c)) (formMatrix (a', b', c')) := by
  subst ha hb hc; exact eq_symm (step a b c p q r s h)

/-- reduction: descent on the trace -/
private lemma reduce (n : ℕ) : ∀ a b c : ℤ, 0 < a → 0 < c → b ^ 2 < a * c → a + c ≤ n →
    ∃ a' b' c', (0 < a' ∧ 0 ≤ b' ∧ 2 * b' ≤ a' ∧ a' ≤ c') ∧ Equivalent (formMatrix (a, b, c)) (formMatrix (a', b', c')) := by
  induction n with
  | zero => intro a b c h1 h2 _ h4; exfalso; push_cast at h4; omega
  | succ n ih =>
    intro a b c ha hc hd hn
    push_cast at hn
    have u1 : IsUnit (1 : ℤ) := isUnit_one
    -- first make b nonnegative
    wlog hb : 0 ≤ b generalizing b
    · obtain ⟨a', b', c', h, h'⟩ := this (-b) (by rw [neg_sq]; exact hd) (by omega)
      exact ⟨a', b', c', h, eq_trans (step' a b c 1 0 0 (-1) a (-b) c (by norm_num)
        (by unfold f; ring) (by ring) (by unfold f; ring)) h'⟩
    by_cases h1 : a < 2 * b
    · obtain ⟨a', b', c', h, h'⟩ := ih a (b - a) (a - 2 * b + c) ha
        (by by_contra hcon; push Not at hcon; nlinarith [sq_nonneg (a - b), sq_nonneg (a - c)])
        (by nlinarith) (by omega)
      exact ⟨a', b', c', h, eq_trans (step' a b c 1 0 (-1) 1 _ _ _ (by norm_num)
        (by unfold f; ring) (by ring) (by unfold f; ring)) h'⟩
    by_cases h2 : c < 2 * b
    · obtain ⟨a', b', c', h, h'⟩ := ih (a - 2 * b + c) (b - c) c
        (by by_contra hcon; push Not at hcon; nlinarith [sq_nonneg (a - b), sq_nonneg (a - c)]) hc
        (by nlinarith) (by omega)
      exact ⟨a', b', c', h, eq_trans (step' a b c 1 (-1) 0 1 _ _ _ (by norm_num)
        (by unfold f; ring) (by ring) (by unfold f; ring)) h'⟩
    push Not at h1 h2
    rcases le_total a c with h | h
    · exact ⟨a, b, c, ⟨ha, hb, h1, h⟩, eq_refl _⟩
    · exact ⟨c, b, a, ⟨hc, hb, h2, h⟩, step' a b c 0 1 1 0 _ _ _ (by norm_num)
        (by unfold f; ring) (by ring) (by unfold f; ring)⟩

private lemma le_of_eq {a b c a' b' c' : ℤ} (h1 : 0 < a) (h2 : 0 ≤ b) (h3 : 2 * b ≤ a) (h4 : a ≤ c)
    (h4' : a' ≤ c') (H : Equivalent (formMatrix (a', b', c')) (formMatrix (a, b, c))) : a ≤ a' ∧ c ≤ c' := by
  obtain ⟨U, hU, h⟩ := H
  rw [eta_fin_two U, conj] at h
  rw [det_fin_two] at hU
  have e1 : a' = f a b c (U 0 0) (U 0 1) := congrFun (congrFun h 0) 0
  have e2 : c' = f a b c (U 1 0) (U 1 1) := congrFun (congrFun h 1) 1
  have l1 := low h2 h3 h4 h1 (U 0 0) (U 0 1)
  have l2 := low h2 h3 h4 h1 (U 1 0) (U 1 1)
  rw [← e1] at l1
  rw [← e2] at l2
  refine ⟨l1.2 ?_, ?_⟩
  · by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hU; simp at hU
  · by_cases h : U 1 1 = 0
    · have : U 0 1 ≠ 0 := by
        intro h'; rw [h, h'] at hU; simp at hU
      exact (l1.1 this).trans h4'
    · exact l2.1 h

private lemma uniq {d a b c a' b' c' : ℤ} (h : (a, b, c) ∈ catalog d) (h' : (a', b', c') ∈ catalog d)
    (H : Equivalent (formMatrix (a', b', c')) (formMatrix (a, b, c))) : (a', b', c') = (a, b, c) := by
  rw [mem_cat] at h h'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  obtain ⟨t1, t2⟩ := le_of_eq h1 h2 h3 h4 h4' H
  obtain ⟨t1', t2'⟩ := le_of_eq h1' h2' h3' h4' h4 (eq_symm H)
  obtain rfl := le_antisymm t1 t1'
  obtain rfl := le_antisymm t2 t2'
  have : b' ^ 2 = b ^ 2 := by linarith
  have := (sq_eq_sq₀ h2' h2).mp this
  rw [this]

private lemma exU (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : PositiveDefinite g) :
    ∃! p, p ∈ catalog g.det ∧ Equivalent g (formMatrix p) := by
  obtain ⟨hs, hpos⟩ := hg
  have e : g = formMatrix (g 0 0, g 0 1, g 1 1) := by
    have : g 1 0 = g 0 1 := hs.apply 0 1
    conv_lhs => rw [eta_fin_two g, this]
    rfl
  generalize g 0 0 = a at e
  generalize g 0 1 = b at e
  generalize g 1 1 = c at e
  subst e
  have q : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < f a b c x y := by
    intro x y hxy
    rw [← quad]
    apply hpos
    intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp at h1 h2
    rcases hxy with h | h
    · exact h h1
    · exact h h2
  have ha : 0 < a := by have := q 1 0 (by simp); simpa [f] using this
  have hc : 0 < c := by have := q 0 1 (by simp); simpa [f] using this
  have hd : b ^ 2 < a * c := by
    have := q (-b) a (Or.inr ha.ne')
    have e : f a b c (-b) a = a * (a * c - b ^ 2) := by unfold f; ring
    rw [e] at this
    have := pos_of_mul_pos_right this ha.le
    linarith
  obtain ⟨a', b', c', ⟨h1, h2, h3, h4⟩, h⟩ := reduce (a + c).toNat a b c ha hc hd (by omega)
  have hmem : (a', b', c') ∈ catalog (formMatrix (a, b, c)).det := by
    rw [mem_cat]
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [eq_det h, formMatrix, det_fin_two_of]; ring
  refine ⟨(a', b', c'), ⟨hmem, h⟩, ?_⟩
  rintro ⟨x, y, z⟩ ⟨k1, k2⟩
  exact uniq hmem k1 (eq_trans (eq_symm k2) h)

private lemma even_of {g h : Matrix (Fin 2) (Fin 2) ℤ} {p : ℤ × ℤ × ℤ} (H : Equivalent g h) (hh : h = formMatrix p)
    (h1 : ∀ i, Even (h i i)) : ∀ i, Even (g i i) := by
  subst hh
  obtain ⟨a, b, c⟩ := p
  have ha : Even a := h1 0
  have hc : Even c := h1 1
  obtain ⟨U, -, rfl⟩ := H
  rw [eta_fin_two U, conj]
  have hf : ∀ x y, Even (f a b c x y) := fun x y => by
    unfold f
    exact ((ha.mul_right _).add (by rw [mul_assoc, mul_assoc]; exact even_two_mul _)).add (hc.mul_right _)
  intro i; fin_cases i
  · exact hf _ _
  · exact hf _ _

private lemma parity (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ × ℤ) (H : Equivalent g (formMatrix p)) :
    (∀ i, Even (g i i)) ↔ Even p.1 ∧ Even p.2.2 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := p
    obtain ⟨q, hq⟩ : ∃ q, g = formMatrix q := by
      obtain ⟨U, -, rfl⟩ := H
      rw [eta_fin_two U, conj]; exact ⟨_, rfl⟩
    have := even_of (eq_symm H) hq h
    exact ⟨this 0, this 1⟩
  · intro h
    exact even_of H rfl (by intro i; fin_cases i; exacts [h.1, h.2])

end W478245

open W478245 in
theorem OMA.solution : type_of% @OMA.S_mo_478245_c2.main := by
  refine ⟨good, exU, parity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
