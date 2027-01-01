import OMAStatements.S_oeis_a096121_c2
open Finset OMA.S_oeis_a096121_c2
namespace RookCount

-- Divide out the factorial of the number c of untouched columns.
-- x and y count columns with just one remaining square in each row.
private def f : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => if y = 0 then x.factorial else 0
  | c+1, 0, y => f c 0 (y+1) + f c y 0
  | c+1, x+1, y => (x+1) * f (c+1) x y + f c (x+1) (y+1) + f c y (x+1)
termination_by c x _ => (c,x)

private def prev : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | c+1, x, y => f c x y

private theorem step (c x y : ℕ) :
    f c (x+1) y = (x+1)*f c x y + prev c (x+1) (y+1) + prev c y (x+1) := by
  cases c with
  | zero => by_cases h : y = 0 <;> simp [f, prev, h, Nat.factorial_succ]
  | succ c => rw [f, prev, prev]

private theorem shift (c x y : ℕ) :
    f c x (y+1) + prev c y (x+1) = (c+y)*f c x y := by
  induction c generalizing x y with
  | zero =>
    cases y <;> simp [f, prev]
  | succ c ih =>
    have aux (a : ℕ) :
        f c a (y+1+1) + f c (y+1) a + f c y (a+1) =
        (c+1+y)*(f c a (y+1) + f c y a) + a*f c y a := by
      rw [step c y a]
      have u := ih a (y+1)
      have v := ih y a
      zify at u v ⊢
      linear_combination u + v
    rw [prev]
    induction x with
    | zero =>
      rw [f.eq_2, f.eq_2]
      simpa using aux 0
    | succ x hx =>
      rw [step (c+1) x (y+1), step (c+1) x y]
      simp only [prev]
      have w := aux (x+1)
      zify at hx w ⊢
      linear_combination (↑x+1) * hx + w

private theorem diag (n : ℕ) : f n 0 0 = continuant n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [f, continuant]
  | one => simp [f, continuant]
  | more n h k =>
    have s := shift (n+1) 0 0
    simp only [prev, Nat.add_zero] at s
    have e : f (n+1) 0 0 = f n 0 1 + f n 0 0 := by rw [f]
    rw [continuant, ← h, ← k, f.eq_2]
    simp only [Nat.zero_add] at s ⊢
    omega

private def g (c x y : ℕ) := c.factorial * f c x y

private theorem splitCount (c x y : ℕ) (h : 0 < c+x+y) :
    c * (g (c-1) x (y+1) + g (c-1) y x) + x * g c (x-1) y = g c x y := by
  unfold g
  cases c with
  | zero =>
    cases x with
    | zero =>
      have : y ≠ 0 := by omega
      simp [f, this]
    | succ x => by_cases e : y = 0 <;> simp [f, e, Nat.factorial_succ]
  | succ c =>
    cases x with
    | zero =>
      rw [f.eq_2, Nat.factorial_succ, Nat.add_sub_cancel]
      ring
    | succ x =>
      rw [f.eq_3, Nat.factorial_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring

private theorem count {n : ℕ} (t : ℕ) (A B : Finset (Fin n)) (c x y : ℕ)
    (ha : A.card = c+x) (hb : B.card = c+y) (hi : (A ∩ B).card = c)
    (ht : A.card + B.card ≤ t) :
    walks t A B = g c x y := by
  induction t generalizing A B c x y with
  | zero =>
    have ea : A = ∅ := card_eq_zero.mp (by omega)
    have eb : B = ∅ := card_eq_zero.mp (by omega)
    have ec : c = 0 := by omega
    have ex : x = 0 := by omega
    have ey : y = 0 := by omega
    simp [walks, ea, eb, ec, ex, ey, g, f]
  | succ t ih =>
    rw [walks]
    split
    · next h =>
        obtain ⟨rfl, rfl⟩ := h
        simp only [card_empty] at ha hb
        have ec : c = 0 := by omega
        have ex : x = 0 := by omega
        have ey : y = 0 := by omega
        simp [ec, ex, ey, g, f]
    · next h =>
        have pos : 0 < c+x+y := by
          by_contra! hn
          exact h ⟨card_eq_zero.mp (by omega), card_eq_zero.mp (by omega)⟩
        rw [← splitCount c x y pos, ← sum_filter_add_sum_filter_not A (fun i => i ∈ B),
          filter_mem_eq_inter, filter_notMem_eq_sdiff]
        have hd : (A \ B).card = x := by
          have := card_sdiff_add_card_inter A B
          omega
        congr 1
        · refine Eq.trans (sum_congr rfl (g := fun _ => g (c-1) x (y+1) + g (c-1) y x) ?_) ?_
          · intro i hi'
            obtain ⟨ia, ib⟩ := mem_inter.mp hi'
            have u := card_erase_add_one ia
            have v := card_erase_add_one ib
            have w := card_erase_add_one hi'
            rw [if_pos ib, ih (A.erase i) B (c-1) x (y+1) (by omega) (by omega)
              (by rw [erase_inter]; omega) (by omega),
              ih (B.erase i) (A.erase i) (c-1) y x (by omega) (by omega)
              (by rw [erase_inter, inter_erase, erase_idem, inter_comm B A]; omega) (by omega)]
          · simp [hi]
        · refine Eq.trans (sum_congr rfl (g := fun _ => g c (x-1) y) ?_) ?_
          · intro i hi'
            obtain ⟨ia, ib⟩ := mem_sdiff.mp hi'
            have u := card_erase_add_one ia
            have v := card_erase_add_one hi'
            have w : i ∉ A ∩ B := fun e => ib (mem_inter.mp e).2
            rw [if_neg ib, add_zero, ih (A.erase i) B c (x-1) y (by omega) hb
              (by rw [erase_inter, erase_eq_of_notMem w, hi]) (by omega)]
          · simp [hd]

end RookCount

theorem OMA.solution : type_of% @OMA.S_oeis_a096121_c2.main := by
  intro n _
  rw [RookCount.count (2*n) univ univ n 0 0 (by simp) (by simp) (by simp)
    (by simp [two_mul]), RookCount.g, RookCount.diag, mul_assoc]
