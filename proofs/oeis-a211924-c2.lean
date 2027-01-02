import OMAStatements.S_oeis_a211924_c2
open OMA.S_oeis_a211924_c2 Finset

namespace A211924

private lemma append_eq {a b : List ℕ} {x y : ℕ} (h : a ++ [x] = b ++ [y]) :
    x = y ∧ a = b := by
  simpa using congrArg List.reverse h

private lemma bound {s : Schedule} {k x : ℕ} {a : List ℕ}
    (ha : a ∈ arrays s k) (hx : x ∈ a) : x < k := by
  induction s generalizing k a with
  | nil =>
    simp [arrays] at ha
    split at ha <;> simp_all
  | cons b s ih =>
    cases k with
    | zero => simp [arrays] at ha
    | succ k =>
      rw [arrays, mem_union] at ha
      rcases ha with ha | ha
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
        simp at hx
        rcases hx with hx | rfl
        · exact Nat.lt_succ_of_lt (ih hd hx)
        · omega
      · obtain ⟨⟨d,i⟩,hd,rfl⟩ := mem_image.mp ha
        obtain ⟨hd,hi⟩ := mem_product.mp (mem_filter.mp hd).1
        simp at hx
        rcases hx with hx | rfl
        · exact ih hd hx
        · exact mem_range.mp hi

private structure Counts (s : Schedule) (m : ℕ) (e : ℤ) : Prop where
  empty : m = 0 → e = 0
  above : ∀ k, m < k → arrays s k = ∅
  full : arrays s m = {List.range m}
  near : 0 < m → 2 * ((arrays s (m-1)).card : ℤ) = (m : ℤ) * (m-1) - 2*e

private lemma step {s : Schedule} {m : ℕ} {e : ℤ} (h : Counts s m e)
    (b : Finset ℕ) (hb : b ⊆ range m) : Counts (b :: s) (m+1) (e+b.card) := by
  constructor
  · omega
  · rintro (_|k) hk
    · omega
    simp [arrays, h.above k (by omega), h.above (k+1) (by omega)]
  · simp [arrays, h.full, h.above (m+1) (by omega), List.range_succ]
  · intro _
    cases m with
    | zero =>
      have : b = ∅ := by simpa using hb
      simp [this, arrays, h.empty rfl]
      -- empty prefix
    | succ k =>
      have hf : forbidden (List.range (k+1)) b = b := by
        unfold forbidden
        convert image_id (s := b) using 1
        apply image_congr
        intro i hi
        have hi' := mem_range.mp (hb hi)
        simp [hi']
      have hr :
          (({List.range (k+1)} : Finset (List ℕ)) ×ˢ range (k+1)).filter
            (fun p => p.2 ∉ forbidden p.1 b) =
          {List.range (k+1)} ×ˢ (range (k+1) \ b) := by
        ext ⟨a,i⟩
        simp only [mem_filter, mem_product, mem_singleton, mem_sdiff]
        by_cases ha : a = List.range (k+1) <;> simp [ha, hf]
      have hd : Disjoint ((arrays s k).image fun a => a ++ [k])
          (({List.range (k+1)} ×ˢ (range (k+1) \ b)).image
            fun p => p.1 ++ [p.2]) := by
        rw [disjoint_left]
        intro l hl hl'
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
        obtain ⟨⟨d,i⟩, hi, he⟩ := mem_image.mp hl'
        have had := (append_eq he).2
        have hd' : d = List.range (k+1) := mem_singleton.mp (mem_product.mp hi).1
        exact (lt_irrefl k) (bound ha (by rw [← had, hd']; simp))
      have hn := h.near (by omega)
      simp only [Nat.add_sub_cancel] at hn ⊢
      rw [arrays, h.full, hr, card_union_of_disjoint hd,
        card_image_of_injective _ (fun _ _ he => (append_eq he).2),
        card_image_of_injective _ (fun _ _ he =>
          Prod.ext (append_eq he).2 (append_eq he).1),
        card_product, card_singleton, one_mul, card_sdiff_of_subset hb, card_range]
      rw [Nat.cast_add, Nat.cast_sub (show b.card ≤ k+1 by
        simpa using card_le_card hb)]
      push_cast at *
      linarith

private lemma tri_succ (r : ℕ) : tri (r+1) = tri r + r + 1 := by
  unfold tri
  rw [show (r+1)*(r+1+1) = r*(r+1)+2*(r+1) by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

private def edges (r c : ℕ) : ℤ :=
  ↑(c-1 : ℕ) + ↑(min c r) + ↑(min c (r-1))

private lemma nb (r c : ℕ) :
    neighbors (r+1) c ⊆ range (tri (r+1)+c) ∧
    edges (r+1) (c+1) = edges (r+1) c + (neighbors (r+1) c).card := by
  unfold neighbors edges
  rw [tri_succ, Nat.add_sub_cancel]
  constructor
  · intro i hi
    rw [mem_range]
    split_ifs at hi <;> simp at hi <;> omega
  · rw [card_union_of_disjoint, card_union_of_disjoint]
    · split_ifs <;> simp <;> omega
    all_goals
      rw [disjoint_left]
      intro i
      split_ifs <;> simp <;> omega

private lemma extend {s : Schedule} {e : ℤ} (r : ℕ)
    (h : Counts s (tri (r+1)) e) (c : ℕ) :
    Counts (row (r+1) s c) (tri (r+1)+c) (e + edges (r+1) c) := by
  induction c with
  | zero => simpa [row, edges] using h
  | succ c ih =>
    rw [row, (nb r c).2, ← add_assoc e]
    exact step ih _ (nb r c).1

private lemma total (r : ℕ) :
    ∃ e : ℤ, Counts (triangle (r+1)) (tri (r+1)) e ∧
      2*e = 3*(r : ℤ)^2 + r := by
  induction r with
  | zero =>
    have h : Counts [] 0 0 := by
      constructor
      · simp
      · intro k hk
        simp [arrays, Nat.ne_of_gt hk]
      · simp [arrays]
      · omega
    exact ⟨0, step h ∅ (by simp), by norm_num⟩
  | succ r ih =>
    obtain ⟨e,h,he⟩ := ih
    refine ⟨e + edges (r+1) (r+1+1), ?_, ?_⟩
    · rw [triangle, tri_succ (r+1), add_assoc]
      exact extend r h (r+1+1)
    · simp [edges]
      rw [min_eq_right (by omega)]
      linarith

private def poly (n : ℤ) := n^4 + 2*n^3 - 13*n^2 + 18*n

private lemma formula (n : ℕ) (hn : 2 ≤ n) : 8 * sequence n = poly n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨e,h,he⟩ := total r
  have ht : 2 ≤ tri (r+1) := by rw [tri_succ]; omega
  have ht' : 2 * (tri (r+1) : ℤ) = (r+1 : ℤ)*(r+2) := by
    have h₂ : 2 * tri (r+1) = (r+1)*(r+2) := by
      have hd : 2 ∣ (r+1)*(r+2) := by
        rcases Nat.even_or_odd (r+1) with h₁ | h₁
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h₁) _
        · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h₁.add_one) _
      exact Nat.mul_div_cancel' hd
    exact_mod_cast h₂
  have hi : Ioc (tri (r+1)-2) (tri (r+1)) = {tri (r+1)-1, tri (r+1)} := by
    ext i
    simp
    omega
  rw [OMA.S_oeis_a211924_c2.sequence, if_neg (Nat.not_lt.mpr ht), hi, sum_insert (by rw [mem_singleton]; omega),
    sum_singleton, h.full, card_singleton]
  have ha := h.near (by omega)
  unfold poly
  push_cast
  linear_combination 4*ha - 4*he + (2 * (tri (r+1) : ℤ) + (r+1)*(r+2) - 2)*ht'

private lemma first : sequence 1 = 0 := by simp [OMA.S_oeis_a211924_c2.sequence, tri]
private lemma initial : sequence 0 = 0 := by simp [OMA.S_oeis_a211924_c2.sequence, tri]

private lemma values : sequence 2 = 2 ∧ sequence 3 = 9 ∧ sequence 4 = 31 ∧
    sequence 5 = 80 ∧ sequence 6 = 171 ∧ sequence 7 = 322 := by
  have h2 := formula 2 (by decide)
  have h3 := formula 3 (by decide)
  have h4 := formula 4 (by decide)
  have h5 := formula 5 (by decide)
  have h6 := formula 6 (by decide)
  have h7 := formula 7 (by decide)
  norm_num [poly] at *
  omega

theorem generating (n : ℕ) :
    lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n := by
  by_cases hn : n ≤ 6
  · obtain ⟨h2,h3,h4,h5,h6,h7⟩ := values
    interval_cases n <;> norm_num [lag, numerator, initial, first, h2,h3,h4,h5,h6]
  have a := formula n (by omega)
  have b := formula (n-1) (by omega)
  have c := formula (n-2) (by omega)
  have d := formula (n-3) (by omega)
  have e := formula (n-4) (by omega)
  have f := formula (n-5) (by omega)
  simp only [lag, numerator, if_pos (show 0 ≤ n by omega), Nat.sub_zero,
    if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
    if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_pos (show 5 ≤ n by omega), if_neg (show n ≠ 2 by omega),
    if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
    if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega)]
  unfold poly at *
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
    Nat.cast_sub (by omega : 5 ≤ n)] at *
  linarith only [a,b,c,d,e,f]

end A211924

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a211924_c2.main) := by
  intro h
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := A211924.values
  have hrec := h.2 0
  norm_num [A211924.first,h2,h3,h4,h5,h6,h7] at hrec
