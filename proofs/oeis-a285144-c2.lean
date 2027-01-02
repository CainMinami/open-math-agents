import OMAStatements.S_oeis_a285144_c2
open OMA.S_oeis_a285144_c2
namespace Bounds
private noncomputable def d (p : List Bool) : ℝ :=
  p.count true * (1 + Real.sqrt 3) - (p.length : ℝ)

private lemma sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma low : 1 < Real.sqrt 3 := by
  nlinarith [sq, Real.sqrt_nonneg 3]
private lemma high : Real.sqrt 3 < 1.8 := by nlinarith [sq]

private lemma sizes (w : List Bool) :
    (subst w).count true = w.length ∧
    (subst w).length = 2 * w.length + 2 * w.count true := by
  induction w with
  | nil => simp [subst]
  | cons b w ih =>
    unfold subst at *
    cases b <;> simp [ih.1, ih.2] <;> omega

private lemma scale (w : List Bool) :
    d (subst w) = (1 - Real.sqrt 3) * d w := by
  unfold d
  rw [(sizes w).1, (sizes w).2]
  push_cast
  linear_combination (w.count true : ℝ) * sq

private lemma addD (p q : List Bool) : d (p ++ q) = d p + d q := by
  simp [d, List.count_append]
  ring

private lemma splitP (x y p : List Bool) (h : p <+: x ++ y) :
    p <+: x ∨ ∃ q, q <+: y ∧ p = x ++ q := by
  induction x generalizing p with
  | nil => exact Or.inr ⟨p, h, rfl⟩
  | cons b x ih =>
    obtain ⟨t, ht⟩ := h
    cases p with
    | nil => exact Or.inl ⟨_, rfl⟩
    | cons a p =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      rcases ih p ⟨t, ht⟩ with ⟨u, hu⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨u, by simp only [List.cons_append, hu]⟩
      · exact Or.inr ⟨q, hq, rfl⟩

private lemma decomp (w p : List Bool) (h : p <+: subst w) :
    ∃ q t, q <+: w ∧ p = subst q ++ t ∧ t.length ≤ 4 := by
  induction w generalizing p with
  | nil => exact ⟨[], p, ⟨[], rfl⟩, rfl, h.length_le.trans (by decide)⟩
  | cons b w ih =>
    have h : p <+: subst [b] ++ subst w := by simpa [subst] using h
    rcases splitP _ _ _ h with hp | ⟨u, hu, rfl⟩
    · exact ⟨[], p, ⟨_, rfl⟩, rfl, hp.length_le.trans (by cases b <;> decide)⟩
    obtain ⟨q,t,⟨s,hs⟩,rfl,ht⟩ := ih u hu
    refine ⟨b :: q,t,⟨s, by simp only [List.cons_append, hs]⟩, ?_,ht⟩
    simp [subst]

private lemma small (p : List Bool) (h : p.length ≤ 4) : |d p| ≤ 12 := by
  have hc : (p.count true : ℝ) ≤ p.length := by exact_mod_cast List.count_le_length
  have hl : (p.length : ℝ) ≤ 4 := by exact_mod_cast h
  unfold d
  rw [abs_le]
  constructor <;> nlinarith [low, high, Nat.cast_nonneg (α := ℝ) (p.count true)]

private def good (w : List Bool) := ∀ p : List Bool, p <+: w → |d p| ≤ 60

private lemma preserve (w : List Bool) (hw : good w) : good (subst w) := by
  intro p hp
  obtain ⟨q,t,hq,rfl,ht⟩ := decomp w p hp
  rw [addD, scale]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_neg (sub_neg.mpr low)]
  nlinarith [hw q hq, small t ht, high, abs_nonneg (d q)]

private lemma bounded (k : ℕ) : good (word k) := by
  induction k with
  | zero =>
    intro p hp
    exact (small p (hp.length_le.trans (by decide))).trans (by norm_num)
  | succ k ih => exact preserve _ (preserve _ ih)

private lemma witness (k : ℕ) :
    ∃ p : List Bool, (p ++ [true]) <+: word (k+1) ∧ k ≤ p.count true ∧
      p.count true < p.length ∧ 0 < d p := by
  induction k with
  | zero =>
    refine ⟨[true,false], ⟨(word 1).drop 3, by decide⟩, by decide, by decide, ?_⟩
    simp [d]
    linarith [low]
  | succ k ih =>
    obtain ⟨p,⟨t,ht⟩,hc,hl,hd⟩ := ih
    refine ⟨subst (subst p), ?_, ?_, ?_, ?_⟩
    · rw [word, ← ht]
      refine ⟨(subst (subst [true])).drop 1 ++ subst (subst t), ?_⟩
      simp [subst]
    · have := sizes p
      rw [(sizes _).1]
      omega
    · have := sizes p
      rw [(sizes _).1, (sizes (subst p)).2]
      omega
    · rw [scale, scale]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr low)
        (mul_neg_of_neg_of_pos (sub_neg.mpr low) hd)

end Bounds
open Bounds

theorem OMA.solution : type_of% @OMA.S_oeis_a285144_c2.main := by
  constructor
  · intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (62 / ε)
    refine ⟨N, ?_⟩
    rintro n a hn ⟨k,p,hp,rfl,rfl⟩
    have hb := bounded k p ((List.prefix_append p [true]).trans hp)
    have hn' : (N : ℝ) ≤ ((p.count true + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have H := (div_lt_iff₀ he).mp (hN.trans_le hn')
    have pos : (0 : ℝ) < ((p.count true + 1 : ℕ) : ℝ) := by positivity
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_lt_iff₀ pos, abs_lt]
    rw [abs_le] at hb
    unfold d at hb
    push_cast at H ⊢
    constructor <;> nlinarith [low, high]
  · intro N
    obtain ⟨p,hp,hc,_,hd⟩ := witness N
    refine ⟨_, _, hc.trans (Nat.le_succ _), ⟨N+1,p,hp,rfl,rfl⟩, ?_⟩
    unfold d at hd
    push_cast
    intro h
    linarith [h.2]
