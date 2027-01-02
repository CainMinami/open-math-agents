import OMAStatements.S_mo_452461_c2

open OMA.S_mo_452461_c2

private lemma rad_eq (r : ℚ) (hr : 0 ≤ r) :
    (radius r : ℚ) = r * (r.den : ℚ) ^ 2 := by
  have e : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)]
  unfold radius
  rw [Nat.cast_mul, e, sq, ← mul_assoc, Rat.mul_den_eq_num]

private lemma cancel_sq (n d : ℕ) (hd : d ≠ 0) (h : Good (n * d ^ 2)) : Good n := by
  intro p hp hm
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have he := h p (Nat.primeFactors_mono (dvd_mul_right n (d ^ 2))
    (mul_ne_zero hn (pow_ne_zero 2 hd)) hp) hm
  rw [padicValNat.mul hn (pow_ne_zero 2 hd), padicValNat.pow, Nat.even_add] at he
  exact he.mpr (even_two_mul _)

private lemma necessary (r y z : ℚ) (hr : 0 ≤ r) (e : y ^ 2 + z ^ 2 = r) :
    Good (radius r) := by
  apply cancel_sq _ (y.den * z.den) (mul_ne_zero y.den_ne_zero z.den_ne_zero)
  apply Nat.eq_sq_add_sq_iff.mp
  let u : ℤ := y.num * z.den * r.den
  let v : ℤ := z.num * y.den * r.den
  refine ⟨u.natAbs, v.natAbs, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
  apply Int.cast_injective (α := ℚ)
  dsimp [u, v]
  push_cast
  rw [rad_eq r hr, ← Rat.mul_den_eq_num y, ← Rat.mul_den_eq_num z]
  linear_combination -(r.den : ℚ)^2 * y.den^2 * z.den^2 * e

private lemma seed_eq (r : ℚ) (hr : 0 ≤ r) (h : Good (radius r)) :
    (seed r h).1 ^ 2 + (seed r h).2 ^ 2 = r := by
  have aux (n : ℕ) (hn : Good n) :
      n = (firstPair n hn).1 ^ 2 + (firstPair n hn).2 ^ 2 := by
    unfold firstPair
    exact Nat.find_spec (p := fun i : ℕ => n = i.unpair.1 ^ 2 + i.unpair.2 ^ 2) _
  have e := congrArg (Nat.cast : ℕ → ℚ) (aux _ h)
  push_cast at e
  rw [rad_eq r hr] at e
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  simp only [seed, div_pow, ← add_div, ← e, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd)]

private lemma norm_chord (s : ℚ × ℚ) (a b : ℚ) :
    (chord s a b).1 ^ 2 + (chord s a b).2 ^ 2 = s.1 ^ 2 + s.2 ^ 2 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · simp [chord, h]
  dsimp [chord]
  field_simp
  ring

private lemma circle (r y z : ℚ) : y ^ 2 + z ^ 2 = r ↔ generates r y z := by
  constructor
  · intro e
    have hr : 0 ≤ r := e ▸ add_nonneg (sq_nonneg y) (sq_nonneg z)
    have h := necessary r y z hr e
    let s := seed r h
    have hs : s.1 ^ 2 + s.2 ^ 2 = r := seed_eq r hr h
    refine ⟨hr, h, s.1 - y, s.2 - z, ?_⟩
    change chord s _ _ = _
    by_cases hd : (s.1 - y)^2 + (s.2 - z)^2 = 0
    · have hy : s.1 = y := by nlinarith [sq_nonneg (s.2 - z)]
      have hz : s.2 = z := by nlinarith [sq_nonneg (s.1 - y)]
      simp [chord, hy, hz]
    have ht : 2 * (s.1 * (s.1 - y) + s.2 * (s.2 - z)) /
        ((s.1 - y)^2 + (s.2 - z)^2) = 1 := by
      apply (div_eq_iff hd).mpr
      linear_combination hs - e
    simp [chord, ht]
  · rintro ⟨hr, h, a, b, he⟩
    have eq := (norm_chord (seed r h) a b).trans (seed_eq r hr h)
    rw [he] at eq
    exact eq

theorem OMA.solution : type_of% @OMA.S_mo_452461_c2.main := by
  refine ⟨fun _ _ _ => circle _ _ _, fun _ _ _ => circle _ _ _, ?_⟩
  intro x y z
  rw [← circle]
  constructor <;> intro h <;> linear_combination h
