import OMAStatements.S_oeis_a285138_c2
open OMA.S_oeis_a285138_c2
namespace A285138
abbrev W := List Bool

lemma app (u v : W) : step (u ++ v) = step u ++ step v := by simp [step]

lemma cnt (u : W) : (step u).count true = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (sigma b ++ step u).count true = _
    rw [List.count_append, ih]
    cases b <;> simp [sigma, Nat.add_comm]

lemma len (u : W) : (step u).length = 2*u.length + 2*u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (sigma b ++ step u).length = _
    rw [List.length_append, ih]
    cases b <;> simp [sigma] <;> omega

lemma nested (i j : ℕ) (h : i ≤ j) : word i <+: word j := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step j _ ih =>
    apply ih.trans
    clear * - j
    induction j with
    | zero => exact ⟨(word 1).drop 2, by rfl⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨step (step t), by
        conv_rhs => rw [word]
        change step (step (word j)) ++ _ = step (step (word j.succ))
        rw [← ht, app, app]⟩

lemma splitOne (w : W) (m : ℕ) (h : m < w.count true) :
    ∃ u v : W, w = u ++ true :: v ∧ u.count true = m := by
  induction w generalizing m with
  | nil => simp at h
  | cons b w ih =>
    by_cases e : b = true ∧ m = 0
    · exact ⟨[], w, by simp [e.1, e.2]⟩
    rw [List.count_cons] at h
    obtain ⟨u,v,hu,hc⟩ := ih (m - if b == true then 1 else 0) (by
      cases b <;> simp_all; omega)
    exact ⟨b :: u,v, by simp [hu], by rw [List.count_cons,hc]; cases b <;> simp_all; omega⟩

lemma uniqueLen (u v x y : W) (h : u ++ true :: v = x ++ true :: y)
    (e : u.count true = x.count true) : u.length = x.length := by
  induction u generalizing x with
  | nil =>
    cases x with
    | nil => rfl
    | cons b x => simp at h; simp [← h.1] at e
  | cons a u ih =>
    cases x with
    | nil => simp at h; simp [h.1] at e
    | cons b x =>
      simp at h
      obtain ⟨rfl, htail⟩ := h
      simp only [List.count_cons, Nat.add_right_cancel_iff] at e
      simp [ih x htail e]

lemma growth (k : ℕ) : k + 1 ≤ (word k).count true := by
  induction k with
  | zero => decide
  | succ k ih => rw [word,cnt,len]; omega

lemma total (n : ℕ) (hn : 1 ≤ n) : ∃! p, Position n p := by
  obtain ⟨u,v,hu,he⟩ := splitOne (word n) (n-1) (by have := growth n; omega)
  refine ⟨u.length+1, ⟨n,u,v,hu,by omega,rfl⟩, ?_⟩
  rintro _ ⟨k,x,y,hx,hc,rfl⟩
  obtain ⟨a,ha⟩ := nested k (max k n) (le_max_left ..)
  obtain ⟨b,hb⟩ := nested n (max k n) (le_max_right ..)
  have h := ha.trans hb.symm
  rw [hx,hu] at h
  simp only [List.append_assoc,List.cons_append] at h
  rw [uniqueLen _ _ _ _ h (by omega)]

noncomputable def D (w : W) : ℝ := w.count true * r - w.length

lemma scale (w : W) : D (step w) = (Real.sqrt 3 - 1) * (-D w) := by
  unfold D r
  rw [cnt,len]
  push_cast
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linear_combination (w.count true : ℝ) * h

lemma decomp (w u : W) (h : u <+: step w) :
    ∃ x t : W, x <+: w ∧ u = step x ++ t ∧ t.length ≤ 4 := by
  induction w generalizing u with
  | nil =>
    change u <+: [] at h
    simp at h
    exact ⟨[],[],by simp [h,step]⟩
  | cons b w ih =>
    change u <+: sigma b ++ step w at h
    rcases List.prefix_or_prefix_of_prefix h (show sigma b <+: sigma b ++ step w from ⟨_,rfl⟩) with e|e
    · exact ⟨[],u,by simp,rfl,e.length_le.trans (by cases b <;> decide)⟩
    obtain ⟨z,rfl⟩ := e
    obtain ⟨x,t,hx,ht,hl⟩ := ih z (by
      obtain ⟨v,hv⟩ := h
      rw [List.append_assoc] at hv
      exact ⟨v,List.append_cancel_left hv⟩)
    exact ⟨b::x,t, by obtain ⟨a,ha⟩ := hx; exact ⟨a,by simp [ha]⟩, by simp [ht,step], hl⟩

lemma roots : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 7/4 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

lemma small (t : W) (h : t.length ≤ 4) : |D t| ≤ 12 := by
  have hc : (t.count true : ℝ) ≤ 4 := by exact_mod_cast List.count_le_length.trans h
  have hl : (t.length : ℝ) ≤ 4 := by exact_mod_cast h
  unfold D r
  rw [abs_le]
  constructor
  · have hp : 0 ≤ (t.count true : ℝ) * (1 + Real.sqrt 3) := by positivity
    linarith
  · nlinarith [roots.2, Nat.cast_nonneg (α := ℝ) t.length]

def Good (w : W) := ∀ u : W, u <+: w → |D u| ≤ 48

lemma goodStep (w : W) (hw : Good w) : Good (step w) := by
  intro u h
  obtain ⟨x,t,hx,rfl,ht⟩ := decomp w u h
  have e : D (step x ++ t) = D (step x) + D t := by
    simp only [D,List.count_append,List.length_append,Nat.cast_add]
    ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [scale,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr roots.1)]
  nlinarith [hw x hx, small t ht, roots.2,abs_nonneg (D x)]

lemma goodWord (k : ℕ) : Good (word k) := by
  induction k with
  | zero =>
    intro u h
    exact (small u (h.length_le.trans (by decide))).trans (by norm_num)
  | succ k ih => exact goodStep _ (goodStep _ ih)

lemma witness (k : ℕ) : 0 < D (word k) ∧ ∃ v, word (k+1) = word k ++ true :: v := by
  induction k with
  | zero =>
    constructor
    · change 0 < (↑(1:ℕ) : ℝ) * r - ↑(2:ℕ)
      unfold r
      push_cast
      linarith [roots.1]
    · exact ⟨(word 1).drop 3,rfl⟩
  | succ k ih =>
    obtain ⟨hd,v,hv⟩ := ih
    constructor
    · rw [word,scale,scale]
      have := sub_pos.mpr roots.1
      simp only [mul_neg,neg_neg]
      positivity
    · refine ⟨(step (step (true :: v))).tail, ?_⟩
      conv_lhs => rw [word,hv,app,app]
      rfl

end A285138
open A285138

theorem OMA.solution : type_of% @OMA.S_oeis_a285138_c2.main := by
  refine ⟨total, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (50 / ε)
    refine ⟨N, ?_⟩
    rintro n p hn ⟨k,u,v,hw,rfl,rfl⟩
    have hb := goodWord k (u ++ [true]) (by exact ⟨v,by simp [hw]⟩)
    have he : D (u ++ [true]) =
        (↑(u.count true + 1 : ℕ) : ℝ) * r - ↑(u.length + 1 : ℕ) := by
      simp [D]
    rw [he] at hb
    have hp : (0:ℝ) < ↑(u.count true + 1 : ℕ) := by positivity
    have hlt := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_sub_comm]
    apply lt_of_le_of_lt _ (show (48:ℝ) < ε * ↑(u.count true + 1 : ℕ) by linarith)
    exact hb
  · rintro ⟨N,hN⟩
    obtain ⟨hd,v,hv⟩ := witness N
    have hp : Position ((word N).count true + 1) ((word N).length + 1) :=
      ⟨N+1,word N,v,hv,rfl,rfl⟩
    have hu := (hN _ _ (by have := growth N; omega) hp).2
    unfold D at hd
    unfold r at hd hu
    push_cast at hu
    linarith
