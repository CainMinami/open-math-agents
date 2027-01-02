import OMAStatements.S_mo_191932_c2

open OMA.S_mo_191932_c2

private theorem independentForms (m x y : ℚ)
    (h : ∀ a b w t : ℚ, x * quadric₁ m a b w t + y * quadric₂ m a b t = 0) :
    x = 0 ∧ y = 0 := by
  have hw := h 0 0 1 0
  norm_num [quadric₁, quadric₂, H, D, V] at hw
  have hx : x = 0 := by linarith
  subst x
  refine ⟨rfl, ?_⟩
  by_contra hy
  have hz (a b t : ℚ) : quadric₂ m a b t = 0 := by
    have he := h a b 0 t
    rw [zero_mul, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left hy
  have ha := hz 1 0 0
  have hb := hz 0 1 0
  norm_num [quadric₂, D, V] at ha hb
  have hm : m = 0 := by linarith
  have ht := hz 0 0 1
  norm_num [quadric₂, hm] at ht

private theorem decomposition (a b c d t m : ℚ) (h : c * d = 2 * a * b) :
    3 * (Q c d t - Q a b (2 * t)) =
      V a b t * quadric₂ m a b t -
      (H a b (c + d) t + D a b + m * V a b t) * quadric₁ m a b (c + d) t := by
  have hs : H a b (c + d) t = 3 * (c ^ 2 + d ^ 2) + 5 * t ^ 2 := by
    unfold H
    linear_combination 6 * h
  unfold quadric₁ quadric₂
  rw [hs]
  unfold Q D V
  have hp : (c * d) ^ 2 = (2 * a * b) ^ 2 := congrArg (fun z : ℚ => z ^ 2) h
  linear_combination -12 * hp

private theorem splitQuartic (a b c d t : ℚ) (h : c * d = 2 * a * b) :
    Q a b (2 * t) = Q c d t ↔ ∃ m : ℚ, onBoth m a b (c + d) t := by
  constructor
  · intro he
    by_cases hv : V a b t = 0
    · unfold V at hv
      have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg t]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg t]
      have ht : t = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst a b t
      have hi := decomposition 0 0 c d 0 0 h
      rw [he] at hi
      norm_num [D, V, quadric₁, quadric₂] at hi
      refine ⟨0, ?_⟩
      simp [onBoth, quadric₁, quadric₂, D, hi]
    · let m := (H a b (c + d) t - D a b) / V a b t
      have h₁ : quadric₁ m a b (c + d) t = 0 := by
        unfold quadric₁ m
        rw [div_mul_cancel₀ _ hv, sub_self]
      refine ⟨m, h₁, ?_⟩
      have hi := decomposition a b c d t m h
      rw [he, sub_self, mul_zero, h₁, mul_zero, sub_zero] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left hv
  · rintro ⟨m, h₁, h₂⟩
    have hi := decomposition a b c d t m h
    rw [h₁, h₂, mul_zero, mul_zero, sub_zero] at hi
    linarith

private theorem factorCoords (a b c d : ℚ) (h : c * d = 2 * a * b) :
    ∃ p q r s : ℚ, p * q = a ∧ r * s = b ∧ 2 * p * s = c ∧ q * r = d := by
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero, zero_mul, mul_eq_zero] at h
    rcases h with hc | hd
    · exact ⟨0, d, 1, b, by simp [hc]⟩
    · exact ⟨c / 2, 0, b, 1, by simp [hd]; ring⟩
  · refine ⟨a, 1, d, c / (2 * a), mul_one _, ?_, ?_, one_mul _⟩
    · field_simp
      linear_combination h
    · field_simp

theorem OMA.solution : type_of% @OMA.S_mo_191932_c2.main := by
  refine ⟨independentForms, decomposition, ?_, ?_⟩
  · intro p q r s t
    exact splitQuartic (p * q) (r * s) (2 * p * s) (q * r) t (by ring)
  · intro a b w t
    constructor
    · rintro ⟨p, q, r, s, rfl, rfl, rfl, he⟩
      exact ⟨(splitQuartic _ _ _ _ _ (by ring)).mp he, 2 * p * s - q * r, by ring⟩
    · rintro ⟨hm, v, hv⟩
      let c := (w + v) / 2
      let d := (w - v) / 2
      have hsum : c + d = w := by unfold c d; ring
      have hprod : c * d = 2 * a * b := by
        unfold c d
        linear_combination -hv / 4
      obtain ⟨p, q, r, s, hp, hr, hc, hd⟩ := factorCoords a b c d hprod
      refine ⟨p, q, r, s, hp, hr, by rw [hc, hd, hsum], ?_⟩
      rw [hc, hd, splitQuartic a b c d t hprod, hsum]
      exact hm
