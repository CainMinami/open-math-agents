import OMAStatements.S_oeis_a005555_c2

open OMA.S_oeis_a005555_c2 PowerSeries

private def w (m x : ℕ) := (walks m x).card

private theorem prepend (b : Bool) : Function.Injective (List.cons b) := by
  intro u v h
  exact (List.cons.inj h).2

private theorem boundary (m : ℕ) : w (m + 1) 0 = w m 1 := by
  unfold w
  rw [walks, Finset.card_image_of_injective _ (prepend false)]

private theorem step (m x : ℕ) :
    w (m + 1) (x + 1) = w m x + w m (x + 2) := by
  unfold w
  rw [walks, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (prepend true),
    Finset.card_image_of_injective _ (prepend false)]
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨v, _, h⟩ := Finset.mem_image.mp hr
  cases h

private theorem beyond (m x : ℕ) (h : m < x) : w m x = 0 := by
  induction m generalizing x with
  | zero =>
    cases x with
    | zero => omega
    | succ x => simp [w, walks]
  | succ m ih =>
    cases x with
    | zero => omega
    | succ x => rw [step, ih x (by omega), ih (x + 2) (by omega)]

private theorem diag (n : ℕ) : w n n = 1 := by
  induction n with
  | zero => simp [w, walks]
  | succ n ih => rw [step, ih, beyond n (n + 2) (by omega)]

private theorem two (n : ℕ) : w (n + 2) n = n + 1 := by
  induction n with
  | zero => rw [boundary 1, diag]
  | succ n ih =>
    rw [step (n + 2) n, ih, diag]

private theorem four (n : ℕ) : 2 * w (n + 4) n = (n + 1) * (n + 4) := by
  induction n with
  | zero => rw [boundary 3, two 1]
  | succ n ih =>
    rw [step (n + 4) n, mul_add, ih, two (n + 2)]
    ring

private theorem six (n : ℕ) :
    6 * w (n + 6) n = (n + 1) * (n + 5) * (n + 6) := by
  induction n with
  | zero =>
    rw [boundary 5]
    have h : 2 * w 5 1 = 10 := four 1
    change 6 * w 5 1 = 30
    omega
  | succ n ih =>
    rw [step (n + 6) n, mul_add, ih]
    rw [show 6 * w (n + 6) (n + 2) = 3 * (2 * w (n + 6) (n + 2)) by ring,
      four (n + 2)]
    ring

private theorem difference (f g : ℕ → ℚ) (a : ℚ) (h0 : f 0 = a)
    (hs : ∀ n, f (n + 1) - f n = g n) :
    mk f * (1 - X) = C a + mk g * X := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, h0]
  | succ n =>
    simp only [map_sub, map_add, coeff_succ_mul_X, coeff_mk, coeff_C,
      Nat.succ_ne_zero, if_false, zero_add, hs]

private theorem generating :
    mk (fun n => (w (n + 6) n : ℚ)) * (X - 1) ^ 4 = 5 - 6 * X + 2 * X ^ 2 := by
  let f : ℕ → ℚ := fun n => w (n + 6) n
  let g : ℕ → ℚ := fun n => (n + 3 : ℚ) * (n + 6) / 2
  let h : ℕ → ℚ := fun n => n + 5
  let u : ℕ → ℚ := fun _ => 1
  have formula (n : ℕ) : f n = (n + 1 : ℚ) * (n + 5) * (n + 6) / 6 := by
    apply (eq_div_iff (by norm_num : (6 : ℚ) ≠ 0)).mpr
    rw [mul_comm]
    unfold f
    exact_mod_cast six n
  have hf := difference f g 5 (by rw [formula]; norm_num) (by
    intro n
    rw [formula, formula]
    unfold g
    push_cast
    ring)
  have hg := difference g h 9 (by norm_num [g]) (by
    intro n
    unfold g h
    push_cast
    ring)
  have hh := difference h u 5 (by norm_num [h]) (by
    intro n
    unfold h u
    push_cast
    ring)
  have hu : mk u * (1 - X) = 1 := by
    rw [mul_sub, mul_one]
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, u]
    | succ n => simp [coeff_succ_mul_X, u]
  have c5 : C (5 : ℚ) = 5 := by simpa using (map_natCast (C : ℚ →+* PowerSeries ℚ) 5)
  have c9 : C (9 : ℚ) = 9 := by simpa using (map_natCast (C : ℚ →+* PowerSeries ℚ) 9)
  rw [c5] at hf hh
  rw [c9] at hg
  change mk f * (X - 1) ^ 4 = _
  linear_combination (1 - X)^3 * hf + X * (1 - X)^2 * hg + X^2 * (1 - X) * hh + X^3 * hu

private theorem compare_all :
    ∀ i : Fin 63, 6 * e8 i < (i.val + 1) * (i.val + 5) * (i.val + 6) := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a005555_c2.main := by
  refine ⟨generating, ?_⟩
  intro F hF i
  have hn : (X : PowerSeries ℚ) - 1 ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num at this
  have he := mul_right_cancel₀ (pow_ne_zero 4 hn) (hF.trans generating.symm)
  rw [he, coeff_mk]
  have hi := compare_all i
  rw [← six i.val] at hi
  exact_mod_cast (show e8 i < w (i.val + 6) i.val by omega)
