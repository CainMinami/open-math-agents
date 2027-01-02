import OMAStatements.S_oeis_a354414

section
open OMA.S_oeis_a354414 Nat

theorem luc_eq (x y : ℕ) : ∀ i, luc x y (i + 1) = fib i * x + fib (i + 1) * y
  | 0 => by simp [luc]
  | 1 => by simp [luc]
  | i + 2 => by
    rw [luc, luc_eq x y i, luc_eq x y (i + 1)]
    simp only [fib_add_two]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a354414.main := by
  intro n k h1 h2
  rcases k with _ | r
  · obtain rfl : n = 0 := by simpa using h2
    have h : ¬ Occurs 0 1 := fun ⟨x, y, h⟩ => by omega
    exact le_antisymm (Nat.sInf_le ⟨one_pos, h⟩) (le_csInf ⟨1, one_pos, h⟩ fun _ h => h.1)
  have hR : fib (r + 2) = fib r + fib (r + 1) := fib_add_two
  have hP : 0 < fib (r + 1) := fib_pos.2 r.succ_pos
  obtain ⟨d, hd⟩ : ∃ d, n + 1 = fib (r + 1) + d := ⟨n + 1 - fib (r + 1), by omega⟩
  rw [show (n + 1) * fib (r + 1 + 2) - fib (r + 1) * fib (r + 1 + 1)
      = fib (r + 1) * (n + 1) + fib (r + 2) * d from
    Nat.sub_eq_of_eq_add (by rw [hd, fib_add_two]; ring)]
  have hB : fib (r + 1) * (n + 1) + fib (r + 2) * d ≤ fib (r + 2) * (n + 1) := by
    have := Nat.mul_le_mul_left (fib (r + 1)) (show n + 1 ≤ fib (r + 2) from h2)
    rw [hd] at this ⊢
    linarith
  have key : ∀ e x y, 0 < x → 0 < y → y ≤ x + max n x → x ≤ n ∨ x < y →
      fib (r + e) * x + fib (r + e + 1) * y ≠ fib (r + 1) * (n + 1) + fib (r + 2) * d := by
    intro e
    induction e with
    | zero =>
      intro x y _ _ hxy hxn h
      change fib r * x + fib (r + 1) * y = _ at h
      rw [hR] at hB h
      rcases le_or_gt x d with c | c
      · have := Nat.mul_le_mul_left (fib r) c
        have := Nat.mul_le_mul_left (fib (r + 1)) (show y ≤ n + d by omega)
        linarith
      obtain ⟨s, rfl⟩ : ∃ s, x = d + s := ⟨x - d, by omega⟩
      have : fib (r + 1) ∣ s := (fib_coprime_fib_succ r).symm.dvd_of_dvd_mul_left <|
        (Nat.dvd_add_iff_left (dvd_mul_right _ y)).2 ⟨n + 1 + d, by linarith⟩
      have := Nat.le_of_dvd (by omega) this
      have := Nat.mul_le_mul_left (fib r) (show n + 1 ≤ d + s by omega)
      have := Nat.mul_le_mul_left (fib (r + 1)) (show n + 2 ≤ y by omega)
      linarith
    | succ e ih =>
      intro x y hx hy hxy hxn h
      refine ih y (x + y) hy (by omega) (by omega) (by omega) ?_
      rw [← h, ← Nat.add_assoc, fib_add_two (n := r + e)]
      ring
  have hmem : fib (r + 1) * (n + 1) + fib (r + 2) * d ∈ {N | 0 < N ∧ ¬ Occurs n N} := by
    refine ⟨by positivity, fun ⟨x, y, hy, hyx, hxn, i, h⟩ => ?_⟩
    rcases i with _ | j
    · change x = _ at h
      have := Nat.le_mul_of_pos_left (n + 1) hP
      omega
    rw [luc_eq] at h
    rcases lt_or_ge j r with c | c
    · have := Nat.mul_le_mul_left (fib j) hxn
      have := Nat.mul_le_mul_left (fib (j + 1)) (hyx.trans hxn)
      have := Nat.mul_le_mul_right n (fib_mono (show j + 2 ≤ r + 1 by omega))
      rw [fib_add_two] at this
      linarith [(fib (r + 2) * d).zero_le]
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le c
    exact key e x y (by omega) hy (by omega) (.inl hxn) h
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun N ⟨hN, hNo⟩ => ?_)
  by_contra hc
  apply hNo
  suffices ∀ y t x, 0 < y → 0 < x → x ≤ fib (t + 1) → fib t * x + fib (t + 1) * y = N → Occurs n N from
    this N 0 1 hN one_pos le_rfl (by simp)
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro t x hy hx hxt h
    rcases lt_or_ge x y with c | c
    · obtain ⟨u, q, hu, rfl⟩ : ∃ u q, u < fib (t + 2) ∧ y = x + (u + fib (t + 2) * q + 1) := by
        refine ⟨_, (y - x - 1) / fib (t + 2), Nat.mod_lt (y - x - 1) (fib_pos.2 (by omega)), ?_⟩
        rw [Nat.mod_add_div]
        omega
      have : fib (t + 1) * q ≤ fib (t + 2) * q := Nat.mul_le_mul_right q fib_le_fib_succ
      refine ih (x + fib (t + 1) * q) (by omega) (t + 1) (u + 1) (by omega) u.succ_pos hu ?_
      rw [← h, fib_add_two]
      ring
    by_cases hxn : x ≤ n
    · exact ⟨x, y, hy, c, hxn, t + 1, by rw [luc_eq, h]⟩
    obtain rfl : t = r + 1 := by
      rcases lt_trichotomy t (r + 1) with c | c | c
      · have := fib_mono (show t + 1 ≤ r + 1 by omega)
        omega
      · exact c
      have := Nat.mul_le_mul (fib_mono (show r + 2 ≤ t by omega)) (show n + 1 ≤ x by omega)
      have := Nat.mul_le_mul (fib_mono (show r + 2 ≤ t + 1 by omega)) hy
      have : 0 < fib (r + 2) := fib_pos.2 (by omega)
      omega
    change fib (r + 1) * x + fib (r + 2) * y = N at h
    have : y < d := by
      by_contra
      have := Nat.mul_le_mul_left (fib (r + 2)) (show d ≤ y by omega)
      have := Nat.mul_le_mul_left (fib (r + 1)) (show n + 1 ≤ x by omega)
      omega
    have : fib r ≤ fib (r + 1) := fib_le_fib_succ
    obtain ⟨w, rfl⟩ : ∃ w, x = fib r + w := ⟨x - fib r, by omega⟩
    change _ ≤ fib (r + 2) at hxt
    refine ⟨y + fib (r + 1), w + y, by omega, by omega, by omega, r + 1, ?_⟩
    rw [luc_eq, ← h, hR]
    ring

end
