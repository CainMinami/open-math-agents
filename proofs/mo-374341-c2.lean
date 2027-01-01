import OMAStatements.S_mo_374341_c2

namespace Construction
open OMA.S_mo_374341_c2
noncomputable section

variable {D : ℝ} {k a b : ℕ}

def drop (x : Fin (k+1) → ℕ) : Fin k → ℕ := fun i => x i.castSucc

def q (n : ℕ) : ℝ := (1/2)^(n-1)

def step (D : ℝ) (k n : ℕ) (z : ℝ) : ℝ :=
  if n = 0 then z else k+1 + (k+1 - q n * (k+1 - z/D))/D

def F (D : ℝ) : {k : ℕ} → (Fin k → ℕ) → ℝ
  | 0, _ => 0
  | k+1, x => step D k (x (Fin.last k)) (F D (drop x))

lemma qp (a : ℕ) : 0 < q a := by unfold q; positivity

lemma half (ha : 0 < a) (hab : a < b) : q b ≤ q a * (1/2) := by
  unfold q
  rw [← pow_succ]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma dp (h : (k:ℝ)+2 ≤ D) : 0 < D := h.trans_lt' (by positivity)

lemma room (h : (k:ℝ)+2 ≤ D) {z : ℝ} (hz : z < k+1) : z/D < 1 ∧ z/D < (k+1)/2 := by
  have := dp h
  have := k.cast_nonneg (α := ℝ)
  rw [div_lt_one, div_lt_iff₀] <;> try assumption
  constructor <;> nlinarith

lemma band (h : (k:ℝ)+2 ≤ D) {z : ℝ} (hz : 0 ≤ z ∧ z < k+1) (ha : a ≠ 0) :
    k+1 ≤ step D k a z ∧ step D k a z < k+1+1 := by
  have hD := dp h
  have := (room h hz.2).1
  have := div_nonneg hz.1 hD.le
  have := k.cast_nonneg (α := ℝ)
  have hu : 0 < (k:ℝ)+1 - z/D := by linarith
  have := mul_pos (qp a) hu
  have := mul_le_of_le_one_left hu.le (show q a ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))
  rw [step, if_neg ha]
  exact ⟨le_add_of_nonneg_right (div_nonneg (by linarith) hD.le),
    add_lt_add_right ((div_lt_one hD).2 (by linarith)) _⟩

lemma bounds (h : (k:ℝ)+2 ≤ D) (x : Fin k → ℕ) :
    (0 ≤ F D x ∧ F D x < k+1) ∧ mx x ≤ F D x ∧ F D x < mx x + 1 := by
  induction k with
  | zero => simp [F, mx]
  | succ k ih =>
    push_cast at h ⊢
    have hk : (k:ℝ)+2 ≤ D := by linarith
    obtain ⟨h₁,h₂⟩ := ih hk (drop x)
    rw [F, mx]
    split_ifs with e
    · rw [step, if_pos e]
      exact ⟨⟨h₁.1, by linarith [h₁.2]⟩, h₂⟩
    · have H := band hk h₁ e
      push_cast
      exact ⟨⟨le_trans (by positivity) H.1, H.2⟩, H⟩

lemma separate (h : (k:ℝ)+2 ≤ D) {z w : ℝ} (hz : 0 ≤ z ∧ z < k+1) (hw : 0 ≤ w ∧ w < k+1)
    (hab : a < b) : step D k a z < step D k b w := by
  rcases a.eq_zero_or_pos with rfl | ha
  · exact hz.2.trans_le (band h hw hab.ne').1
  have := dp h
  have H := mul_le_mul_of_nonneg_right (half ha hab) (show 0 ≤ (k:ℝ)+1 by positivity)
  have L := mul_lt_mul_of_pos_left (room h hz.2).2 (qp a)
  have R := mul_nonneg (qp b).le (div_nonneg hw.1 this.le)
  simp only [step, if_neg ha.ne', if_neg (ha.trans hab).ne']
  gcongr _ + (_ - ?_)/_
  linarith

def scale (D : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else q n / D / D

lemma scaleBounds (h : (k:ℝ)+2 ≤ D) (n : ℕ) : 0 < scale D n ∧ scale D n ≤ 1 := by
  have hd : 1 ≤ D := by linarith [k.cast_nonneg (α := ℝ)]
  have := dp h
  have := qp n
  unfold scale
  split
  · norm_num
  · exact ⟨by positivity, (div_le_self (by positivity) hd).trans
      ((div_le_self this.le hd).trans (pow_le_one₀ (by norm_num) (by norm_num)))⟩

lemma diff (D : ℝ) (k n : ℕ) (u v : ℝ) : step D k n u - step D k n v = scale D n * (u-v) := by
  unfold step scale
  split <;> ring

lemma ordered (h : (k:ℝ)+2 ≤ D) (x y : Fin k → ℕ) (s : Succ x y) : F D y < F D x := by
  induction k with
  | zero => exact s.choose.elim0
  | succ k ih =>
    push_cast at h
    have hk : (k:ℝ)+2 ≤ D := by linarith
    obtain ⟨i, hi, he⟩ := s
    cases i using Fin.lastCases with
    | last => exact separate hk (bounds hk (drop y)).1 (bounds hk (drop x)).1 hi
    | cast i =>
      rw [F, F, he _ (Fin.castSucc_lt_last i), ← sub_pos, diff]
      exact mul_pos (scaleBounds hk _).1
        (sub_pos.2 (ih hk _ _ ⟨i, hi, fun j hj => he j.castSucc hj⟩))

lemma low (x : Fin (k+1) → ℕ) (i : Fin k) (n : ℕ) :
    F D (addAt x i.castSucc n) = step D k (x (Fin.last k)) (F D (addAt (drop x) i n)) := by
  rw [F]
  congr 2 <;> simp [funext_iff, drop, addAt, (Fin.castSucc_lt_last i).ne']

lemma high (x : Fin (k+1) → ℕ) (n : ℕ) (e : x (Fin.last k) = 0) :
    F D (addAt x (Fin.last k) n) = step D k n (F D (drop x)) := by
  rw [F]
  congr 2 <;> simp [funext_iff, drop, addAt, e, Fin.castSucc_ne_last]

lemma origin (D : ℝ) : ∀ k, F D (fun _ : Fin k => 0) = 0
  | 0 => rfl
  | k+1 => origin D k

lemma unitVal (D : ℝ) (i : Fin k) : F D (addAt 0 i 1) = i.val + 1 := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [high _ _ rfl]
      simp [step, q]
      exact .inl (origin D k)
    | cast i =>
      rw [low]
      exact ih i

lemma jump (ha : 0 < a) (hab : a < b) (D : ℝ) (k : ℕ) (z : ℝ) :
    step D k b z - step D k a z = (q a - q b) * (k+1-z/D) / D := by
  simp only [step, if_neg ha.ne', if_neg (ha.trans hab).ne']
  ring

lemma lines (h : (k:ℝ)+2 ≤ D) (x : Fin k → ℕ) (i : Fin k) (hi : x i = 0) (ha : 0 < a) (hab : a < b) :
    F D (addAt x i b) - F D (addAt x i a) ≤ (q a - q b) * k / D ∧ ∀ j, i < j → x j = 0 →
      F D (addAt x i b) - F D (addAt x i a) ≤ F D (addAt x j b) - F D (addAt x j a) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    push_cast at h ⊢
    have hk : (k:ℝ)+2 ≤ D := by linarith
    have hd := dp hk
    have hg : 0 ≤ q a - q b := by linarith [half ha hab, qp a]
    have hz := (bounds hk (drop x)).1
    cases i using Fin.lastCases with
    | last =>
      refine ⟨?_, fun j hj => absurd hj j.le_last.not_gt⟩
      rw [high x _ hi, high x _ hi, jump ha hab]
      have := div_nonneg hz.1 hd.le
      gcongr
      linarith
    | cast i =>
      obtain ⟨hu, hc⟩ := ih hk (drop x) i hi
      obtain ⟨hs, ht⟩ := scaleBounds hk (x (Fin.last k))
      refine ⟨?_, fun j hj hxj => ?_⟩
      · rw [low, low, diff]
        refine (mul_le_mul_of_nonneg_left hu hs.le).trans
          ((mul_le_of_le_one_left (by positivity) ht).trans ?_)
        gcongr
        linarith
      · cases j using Fin.lastCases with
        | last =>
          rw [low, low, hxj, high x _ hxj, high x _ hxj, jump ha hab]
          have := (room hk hz.2).1
          refine hu.trans ?_
          gcongr
          linarith
        | cast j =>
          rw [low, low, low, low, diff, diff]
          exact mul_le_mul_of_nonneg_left (hc j hj hxj) hs.le

lemma common (h : (k:ℝ)+2 ≤ D) (x : Fin k → ℕ) (i j : Fin k) (ij : i < j)
    (d : ℕ) (hd : 0 < d) : F D (addAt x i d) < F D (addAt x j d) :=
  ordered h _ _ ⟨j, by simp [addAt, ij.ne', hd], fun l hl => by simp [addAt, hl.ne', (ij.trans hl).ne']⟩

end
end Construction

open Construction OMA.S_mo_374341_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_374341_c2.main := by
  intro K
  refine ⟨F (K+2), fun x => (bounds le_rfl x).1, origin _ K, fun x => (bounds le_rfl x).2,
    unitVal _, ordered le_rfl, fun x i j ij d hd => sub_lt_sub_right (common le_rfl x i j ij d hd) _,
    fun x i j ij hi hj a b hab => ?_⟩
  rcases a.eq_zero_or_pos with rfl | ha
  · have : addAt x i 0 = addAt x j 0 := by ext; simp [addAt]
    rw [this]
    exact sub_le_sub_right (common le_rfl x i j ij b hab).le _
  exact (lines le_rfl x i hi ha hab).2 j ij hj
