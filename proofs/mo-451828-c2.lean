import OMAStatements.S_mo_451828_c2

open OMA.S_mo_451828_c2

namespace GoldenCount

inductive Path : ℕ → List ℕ → ℕ → Prop
  | nil {a : ℕ} (ha : a ≤ 1) : Path a [] a
  | step {a b c d : ℕ} {l : List ℕ} (ha : a ≤ 1) (hd : a + d ≤ 1 + b)
      (h : Path b l c) : Path a (d :: l) c

variable {a b c : ℕ} {l r : List ℕ}

lemma join (h : Path a l b) (g : Path b r c) : Path a (l ++ r) c := by
  induction h with
  | nil => exact g
  | step ha hd _ ih => exact .step ha hd (ih g)

lemma cut (l : List ℕ) (h : Path a (l ++ r) c) : ∃ i, Path a l i ∧ Path i r c := by
  induction l generalizing a with
  | nil =>
    have ha : a ≤ 1 := by cases h <;> assumption
    exact ⟨a, .nil ha, h⟩
  | cons d l ih =>
    cases h with
    | step ha hd h =>
      obtain ⟨i, u, v⟩ := ih h
      exact ⟨i, .step ha hd u, v⟩

lemma bound (h : Path a l b) : a + l.sum ≤ l.length + b ∧ b ≤ 1 := by
  induction h with
  | nil ha => simp [ha]
  | step ha hd h ih =>
    simp only [List.sum_cons, List.length_cons]
    omega

lemma block (h : Path a l b) (x y z : List ℕ) (e : l = x ++ y ++ z) :
    y.sum ≤ y.length + 1 := by
  rw [e, List.append_assoc] at h
  obtain ⟨_, _, u⟩ := cut x h
  obtain ⟨_, v, _⟩ := cut y u
  have := bound v
  omega

noncomputable def B : ℝ := (1 + Real.sqrt 5) / 2 + 1
noncomputable def T (k : ℕ) := B ^ k + (B⁻¹) ^ k

lemma basic : B + B⁻¹ = 3 := by
  have h : 0 < B := by unfold B; positivity
  field_simp
  unfold B
  nlinarith [Real.sq_sqrt (show (5 : ℝ) ≥ 0 by norm_num)]

lemma recT (k : ℕ) : T (k+2) + T k = 3 * T (k+1) := by
  have h : B * B⁻¹ = 1 := mul_inv_cancel₀ (by unfold B; positivity)
  unfold T
  rw [← basic]
  simp only [pow_succ]
  linear_combination -(B ^ k + (B⁻¹) ^ k) * h

def Rep (k n p q : ℕ) : Prop :=
  ∃ (w : List ℕ) (u : ℕ), w.length = k ∧ (n : ℝ) = paired B w + u ∧
    Path p (w ++ [u] ++ w.reverse) q

lemma wrap {k n p q i j W : ℕ} (d : ℕ) (hw : (W : ℝ) = T (k+1))
    (h : Rep k n i j) (hp : p ≤ 1) (hq : q ≤ 1) (hj : j ≤ 1)
    (hl : p + d ≤ 1 + i) (hr : j + d ≤ 1 + q) :
    Rep (k+1) (d*W+n) p q := by
  obtain ⟨w,u,rfl,e,g⟩ := h
  refine ⟨d :: w, u, rfl, ?_, ?_⟩
  · push_cast
    rw [e, paired, hw, T]
    ring
  · simp only [List.reverse_cons, List.cons_append, ← List.append_assoc]
    exact .step hp hl (join g (.step hj hr (.nil hq)))

-- W counts all values at radius k. D counts those that can still
-- be enclosed between two digits 2 without violating a block bound.
lemma cover (k : ℕ) : ∃ W D : ℕ, k < W ∧ (W : ℝ) = T (k+1) ∧
    (D : ℝ) + T k = W ∧ (∀ n < W, Rep k n 0 1) ∧ (∀ n < D, Rep k n 1 0) := by
  induction k with
  | zero =>
    refine ⟨3,1,by decide,?_,?_,?_,?_⟩
    · simpa [T] using basic.symm
    · norm_num [T]
    · intro n hn
      exact ⟨[],n,rfl,by simp [paired],.step (by decide) (by omega) (.nil (by decide))⟩
    · intro n hn
      exact ⟨[],n,rfl,by simp [paired],.step (by decide) (by omega) (.nil (by decide))⟩
  | succ k ih =>
    obtain ⟨W,D,hk,hw,hd,f,g⟩ := ih
    refine ⟨2*W+D,W+D,by omega,?_,?_,?_,?_⟩
    · push_cast
      linarith [recT k]
    · push_cast
      linarith
    · intro n hn
      by_cases h : n < W
      · simpa using (wrap (p:=0) (q:=1) 0 hw (f n h) (by decide) (by decide)
          (by decide) (by decide) (by decide))
      by_cases h' : n < 2*W
      · have t := wrap (p:=0) (q:=1) 1 hw (f (n-W) (by omega)) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rwa [show 1*W+(n-W) = n by omega] at t
      · have t := wrap (p:=0) (q:=1) 2 hw (g (n-2*W) (by omega)) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rwa [show 2*W+(n-2*W) = n by omega] at t
    · intro n hn
      by_cases h : n < W
      · simpa using (wrap (p:=1) (q:=0) 0 hw (f n h) (by decide) (by decide)
          (by decide) (by decide) (by decide))
      · have t := wrap (p:=1) (q:=0) 1 hw (g (n-W) (by omega)) (by decide)
          (by decide) (by decide) (by decide) (by decide)
        rwa [show 1*W+(n-W) = n by omega] at t

lemma trim (w : List ℕ) (u : ℕ) (h : Path a (w ++ [u] ++ w.reverse) b) :
    ∃ (v : List ℕ) (i j : ℕ), (v = [] ∨ v.head? ≠ some 0) ∧
      paired B w = paired B v ∧ Path i (v ++ [u] ++ v.reverse) j := by
  induction w generalizing a b with
  | nil => exact ⟨[],a,b,.inl rfl,rfl,h⟩
  | cons d w ih =>
    by_cases hd : d = 0
    · subst d
      simp only [List.reverse_cons, List.cons_append, ← List.append_assoc] at h
      cases h with
      | step _ _ t =>
        obtain ⟨_,s,_⟩ := cut (w ++ [u] ++ w.reverse) t
        simpa only [paired, Nat.cast_zero, zero_mul, zero_add] using ih s
    · exact ⟨d :: w,a,b,.inr (by simp [hd]),rfl,h⟩

end GoldenCount

open GoldenCount

theorem OMA.solution : type_of% @OMA.S_mo_451828_c2.main := by
  intro base n
  obtain ⟨_,_,hn,_,_,f,_⟩ := cover n
  obtain ⟨w,u,_,e,h⟩ := f n hn
  obtain ⟨v,i,j,hv,he,g⟩ := trim w u h
  rw [he] at e
  refine ⟨v,u,hv,e,?_,block g⟩
  intro d hd
  obtain ⟨x,z,hz⟩ := List.append_of_mem hd
  have t := block g x [d] z (by simpa using hz)
  simpa using t
