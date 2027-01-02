import OMAStatements.S_mo_88967_c2

namespace OMA.S_mo_88967_c2

open Complex

private lemma scale_line {a : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (x : ℂ) :
    algLine (a * x) = algLine x := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b * a, hb.mul ha, (mul_assoc _ _ _).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b * a⁻¹, hb.mul ha.inv, by field_simp⟩

private lemma exp_diff {s t : ℂ} (h : algLine (exp s) = algLine (exp t)) :
    IsAlgebraic ℚ (exp (s - t)) := by
  have hm : exp s ∈ algLine (exp t) := by
    rw [← h]
    exact ⟨1, isAlgebraic_one, (one_mul _).symm⟩
  obtain ⟨a, ha, he⟩ := hm
  rwa [exp_sub, he, mul_div_cancel_right₀ _ (exp_ne_zero t)]

private lemma int_exp_alg {s : ℂ} (hs : IsAlgebraic ℚ (exp s)) (m : ℤ) :
    IsAlgebraic ℚ (exp ((m : ℂ) * s)) := by
  cases m with
  | ofNat n => simpa [exp_nat_mul] using hs.pow n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, exp_neg, exp_nat_mul]
    exact (hs.pow (n + 1)).inv

private lemma int_exp_zero {s : ℂ} (hs : Transcendental ℚ (exp s)) {m : ℤ}
    (h : IsAlgebraic ℚ (exp ((m : ℂ) * s))) : m = 0 := by
  cases m with
  | ofNat n =>
    by_cases hn : n = 0
    · simp [hn]
    · exfalso
      apply hs.pow (Nat.pos_of_ne_zero hn)
      simpa [exp_nat_mul] using h
  | negSucc n =>
    exfalso
    apply hs.pow (Nat.succ_pos n)
    rw [Int.cast_negSucc, neg_mul, exp_neg, exp_nat_mul] at h
    exact IsAlgebraic.inv_iff.mp h

private lemma pow_lines {s : ℂ} (hs : Transcendental ℚ (exp s)) :
    Function.Injective (fun i : ℕ => algLine (exp s ^ i)) := by
  intro i j h
  change algLine (exp s ^ i) = algLine (exp s ^ j) at h
  rw [← exp_nat_mul, ← exp_nat_mul] at h
  have h0 := exp_diff h
  rw [← sub_mul, ← Int.cast_natCast (R := ℂ) i, ← Int.cast_natCast (R := ℂ) j,
    ← Int.cast_sub] at h0
  exact_mod_cast sub_eq_zero.mp (int_exp_zero hs h0)

private lemma linear_growth {s a : ℂ} (hs : Transcendental ℚ (exp s))
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (N : ℕ) :
    gridCount (exp s) (exp s * a) N = 2 * N + 1 := by
  classical
  have step (i j : ℕ) :
      algLine (exp s ^ i * (exp s * a) ^ j) = algLine (exp s ^ (i + j)) := by
    rw [mul_pow, pow_add, show exp s ^ i * (exp s ^ j * a ^ j) =
      a ^ j * (exp s ^ i * exp s ^ j) by ring]
    exact scale_line (ha.pow j) (pow_ne_zero j ha0) _
  unfold gridCount
  have eq : ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
      (fun p : ℕ × ℕ => algLine (exp s ^ p.1 * (exp s * a) ^ p.2)) =
      (Finset.range (2 * N + 1)).image (fun i => algLine (exp s ^ i)) := by
    ext l
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨i,j⟩, ⟨hi,hj⟩, rfl⟩
      exact ⟨i+j, by dsimp at hi hj; omega, (step i j).symm⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(min N k, k - min N k), ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      exact (step _ _).trans (by rw [show min N k + (k - min N k) = k by omega])
  rw [eq, Finset.card_image_of_injective _ (pow_lines hs), Finset.card_range]

private lemma full_growth {z L u v : ℂ} (hI : IsTypeI z L) (hu : Sample L u)
    (hv : Sample L v) (hi : Independent u v) (N : ℕ) :
    gridCount (exp (u * L)) (exp (v * L)) N = (N + 1) ^ 2 := by
  classical
  have inj : Function.Injective (fun p : ℕ × ℕ =>
      algLine (exp (u * L) ^ p.1 * exp (v * L) ^ p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change algLine (exp (u * L) ^ i * exp (v * L) ^ j) =
      algLine (exp (u * L) ^ k * exp (v * L) ^ l) at h
    simp only [← exp_nat_mul, ← exp_add] at h
    have ha := exp_diff h
    let m : ℤ := (i : ℤ) - k
    let n : ℤ := (j : ℤ) - l
    have he : (i : ℂ) * (u * L) + (j : ℂ) * (v * L) -
        ((k : ℂ) * (u * L) + (l : ℂ) * (v * L)) =
        ((m : ℂ) * u + (n : ℂ) * v) * L := by
      dsimp [m, n]
      push_cast
      ring
    rw [he] at ha
    have hzero : (m : ℂ) * u + (n : ℂ) * v = 0 := by
      by_contra hne
      exact hI.2 _ hne (((isAlgebraic_intCast m).mul hu.1).add
        ((isAlgebraic_intCast n).mul hv.1)) ha
    obtain ⟨hm, hn⟩ := hi m n hzero
    dsimp [m, n] at hm hn
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  unfold gridCount
  rw [Finset.card_image_of_injective _ inj, Finset.card_product, Finset.card_range, sq]

private lemma typeII_growth {z L u : ℂ} (hII : IsTypeII z L) (hu : Sample L u) :
    ∃ v : ℂ, Sample L v ∧ Independent u v ∧
      ∀ N : ℕ, gridCount (exp (u * L)) (exp (v * L)) N = 2 * N + 1 := by
  obtain ⟨b, hb0, hb, ha⟩ := hII.2
  refine ⟨u + b, ⟨hu.1.add hb, ?_⟩, ?_, ?_⟩
  · rw [add_mul, exp_add]
    intro h
    have ht := h.mul ha.inv
    rw [mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), mul_one] at ht
    exact hu.2 ht
  · intro m n h
    have he : (((m + n : ℤ) : ℂ)) * (u * L) = ((-n : ℤ) : ℂ) * (b * L) := by
      push_cast
      linear_combination L * h
    have hm : m + n = 0 := int_exp_zero hu.2 (by rw [he]; exact int_exp_alg ha (-n))
    have hn : n = 0 := by
      have he' : (m : ℂ) + (n : ℂ) = 0 := by exact_mod_cast hm
      have hnb : (n : ℂ) * b = 0 := by linear_combination h - u * he'
      exact_mod_cast (mul_eq_zero.mp hnb).resolve_right hb0
    exact ⟨by omega, hn⟩
  · rw [add_mul, exp_add]
    exact linear_growth hu.2 ha (exp_ne_zero _)

end OMA.S_mo_88967_c2

open OMA.S_mo_88967_c2

theorem OMA.solution : type_of% @OMA.S_mo_88967_c2.main := by
  intro z L hL hz
  have first : Sample L 1 := ⟨isAlgebraic_one, by simpa only [one_mul, hL] using hz⟩
  have dichotomy : IsTypeI z L ∨ IsTypeII z L := by
    by_cases h : ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℚ b ∧ IsAlgebraic ℚ (Complex.exp (b * L))
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, fun b hb ha he => h ⟨b, hb, ha, he⟩⟩
  constructor
  · constructor
    · exact fun h _ _ hu hv hi => full_growth h hu hv hi
    · intro h
      rcases dichotomy with hI | hII
      · exact hI
      obtain ⟨v, hv, hi, hl⟩ := typeII_growth hII first
      have he := (h 1 v first hv hi 1).symm.trans (hl 1)
      norm_num at he
  · constructor
    · exact fun h _ hu => typeII_growth h hu
    · intro h
      rcases dichotomy with hI | hII
      · obtain ⟨v, hv, hi, hl⟩ := h 1 first
        have he := (full_growth hI first hv hi 1).symm.trans (hl 1)
        norm_num at he
      · exact hII
