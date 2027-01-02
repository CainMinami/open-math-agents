import OMAStatements.S_oeis_a270751_c2

open OMA.S_oeis_a270751_c2
open Real (goldenRatio)

private lemma irrSub {x : ℝ} (h : Irrational x) (q : ℚ) :
    Irrational (x - q) := by
  rintro ⟨p, hp⟩
  apply h.ne_rat (p + q)
  rw [Rat.cast_add, hp]
  ring

private lemma leastChoice (s : ℝ) (n d : ℕ) (hd : 0 < d)
    (ok : s + r n / d < 1)
    (least : ∀ m : ℕ, 0 < m → s + r n / m < 1 → d ≤ m) :
    choice s n = d := by
  let T := {m : ℕ | 0 < m ∧ s + r n / m < 1}
  have hd' : d ∈ T := ⟨hd, ok⟩
  have hm := Nat.sInf_mem (show T.Nonempty from ⟨d, hd'⟩)
  exact le_antisymm (Nat.sInf_le hd') (least _ hm.1 hm.2)

private lemma gp : 0 < goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio

private def RemainderInv (k : ℕ) : Prop :=
  0 < f k ∧ Irrational (f k) ∧ goldenRatio * (1 - S (k + 1)) = f k

private lemma step (k : ℕ) (ih : RemainderInv k) :
    a (k + 2) = b (k + 1) ∧ RemainderInv (k + 1) := by
  obtain ⟨hf, hi, hs⟩ := ih
  let x : ℝ := w (k + 1)
  let d := ⌈x / f k⌉₊
  have hx : 0 < x := by unfold x w; positivity
  have hd : 0 < d := Nat.ceil_pos.mpr (div_pos hx hf)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hir : Irrational (f k - x / d) := by
    simpa [x] using irrSub hi (w (k + 1) / (d : ℚ))
  have hlt : x / d < f k := by
    have hle : x ≤ (d : ℝ) * f k := (div_le_iff₀ hf).mp (Nat.le_ceil _)
    refine lt_of_le_of_ne ((div_le_iff₀ hd').mpr (by rwa [mul_comm])) ?_
    intro he
    apply hir.ne_rat 0
    rw [he, sub_self, Rat.cast_zero]
  have scale (m : ℕ) :
      goldenRatio * (1 - (S (k + 1) + r (k + 2) / m)) = f k - x / m := by
    rw [← sub_sub, mul_sub, hs, ← mul_div_assoc]
    have hr : goldenRatio * r (k + 2) = x := by
      unfold x w r
      push_cast
      have h := gp.ne'
      field_simp
      ring
    rw [hr]
  have hc : choice (S (k + 1)) (k + 2) = d := by
    apply leastChoice _ _ _ hd
    · exact sub_pos.mp (pos_of_mul_pos_right ((scale d).symm ▸ sub_pos.mpr hlt) gp.le)
    · intro m hm h
      have hp := mul_pos gp (sub_pos.mpr h)
      rw [scale] at hp
      have he := (div_lt_iff₀ (show (0 : ℝ) < m by exact_mod_cast hm)).mp (sub_pos.mp hp)
      exact Nat.ceil_le.mpr ((div_le_iff₀ hf).mpr (by rw [mul_comm]; exact he.le))
  refine ⟨hc, ?_⟩
  unfold RemainderInv
  rw [S, hc, scale]
  exact ⟨sub_pos.mpr hlt, hir, rfl⟩

private lemma invariant (k : ℕ) : RemainderInv k := by
  induction k with
  | zero =>
    have hc : choice 0 1 = 1 := by
      apply leastChoice _ _ _ Nat.one_pos
      · simpa [r] using (div_lt_one gp).mpr Real.one_lt_goldenRatio
      · exact fun _ hm _ => hm
    refine ⟨sub_pos.mpr Real.one_lt_goldenRatio, ?_, ?_⟩
    · simpa [f] using irrSub Real.goldenRatio_irrational 1
    · simp only [S, hc, f, r, Nat.cast_one, one_mul, div_one, zero_add, mul_sub, mul_one, one_div, mul_inv_cancel₀ gp.ne']
  | succ k ih => exact (step k ih).2

theorem OMA.solution : type_of% @OMA.S_oeis_a270751_c2.main := by
  refine ⟨?_, invariant⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n from hn)
  rw [Nat.add_comm]
  exact (step k (invariant k)).1
