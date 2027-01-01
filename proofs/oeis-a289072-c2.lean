import OMAStatements.S_oeis_a289072_c2
open OMA.S_oeis_a289072_c2 Filter Topology

namespace Check289
abbrev Z (w : List Bool) := w.count false
def Good (w : List Bool) := ∀ i : ℕ, w[i]? = some true → w[i+1]? = some false

lemma joinGood {w b : List Bool} (h : Good w) (g : Good b) : Good (w ++ b) := by
  intro i hi
  by_cases e : i < w.length
  · rw [List.getElem?_append_left e] at hi
    have t := h i hi
    have u : i+1 < w.length := by
      by_contra! v
      rw [List.getElem?_eq_none v] at t
      contradiction
    rwa [List.getElem?_append_left u]
  · rw [List.getElem?_append_right (by omega)] at hi ⊢
    rw [show i+1-w.length = i-w.length+1 by omega]
    exact g _ hi

lemma smallGood (b : List Bool) (l : b.length ≤ 4)
    (h : ∀ i : Fin 4, b[i.val]? = some true → b[i.val+1]? = some false) : Good b := by
  intro i hi
  by_cases e : i < 4
  · exact h ⟨i,e⟩ hi
  rw [List.getElem?_eq_none (by omega)] at hi
  contradiction

lemma rules (x y : Bool) (h : x = true → y = false) :
    Good (block x y) ∧ (block x y).length = 2 + Z [x,y] ∧
    Z (block x y) = 1 + Z [x,y] ∧ 1 ≤ Z [x,y] ∧
    ∀ j : Fin 5, j.val ≤ (block x y).length →
      j.val ≤ Z ((block x y).take j.val) + 1 := by
  cases x <;> cases y <;> simp only [Bool.false_eq_true, false_implies, true_implies] at h
  all_goals first | contradiction | (constructor; exact smallGood _ (by decide) (by decide); decide)

noncomputable abbrev s := Real.sqrt 2
lemma sq : s^2 = 2 := Real.sq_sqrt (by norm_num)
lemma rangeS : 1 < s ∧ s < 3/2 := by
  have := Real.sqrt_nonneg (2 : ℝ)
  unfold s
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

def Bound (m z : ℕ) := |(m : ℝ) - s * z| < 3

lemma extend (k z j c : ℕ) (h : Bound (2*k) z)
    (a : c ≤ j) (b : j ≤ c+1) (d : j ≤ 4) :
    Bound (2*k+z+j) (k+z+c) := by
  unfold Bound at *
  rw [abs_lt] at h ⊢
  push_cast at *
  obtain ⟨u,v⟩ := rangeS
  have r : 0 < 2-s := by linarith
  have t : (2-s)*(2*(k:ℝ)-s*z) = 2*(2*k+z-s*(k+z)) := by
    linear_combination (z : ℝ) * sq
  have A : (c:ℝ) ≤ j := by exact_mod_cast a
  have B : (j:ℝ) ≤ c+1 := by exact_mod_cast b
  have D : (j:ℝ) ≤ 4 := by exact_mod_cast d
  have L : -(3:ℝ)/2 < 2*k+z-s*(k+z) := by nlinarith [mul_lt_mul_of_pos_left h.1 r]
  have U : 2*(k:ℝ)+z-s*(k+z) < 3/2 := by nlinarith [mul_lt_mul_of_pos_left h.2 r]
  have f : (c:ℝ) ≤ 3 ∨ (c:ℝ) = 4 := by
    rcases show c ≤ 3 ∨ c = 4 by omega with e|e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  constructor
  · rcases f with f|f
    · nlinarith [mul_le_mul_of_nonneg_right v.le (Nat.cast_nonneg (α := ℝ) c)]
    · have g : 4/3 < s := by nlinarith [sq]
      nlinarith [mul_lt_mul_of_pos_left h.1 r, congrArg (fun x : ℝ => s*x) f]
  · nlinarith [mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg (α := ℝ) c)]

structure Inv (k : ℕ) (w : List Bool) : Prop where
  good : Good w
  large : 2*k+2 ≤ w.length
  len : w.length = 2*k + Z (w.take (2*k))
  cnt : Z w = k + Z (w.take (2*k))
  seed : w.take 3 = [false,false,true]
  err : ∀ m ≤ w.length, Bound m (Z (w.take m))

lemma inv (k : ℕ) : Inv (k+1) (word (k+1)) := by
  induction k with
  | zero =>
    refine ⟨(rules false false (by decide)).1, by decide, by decide, by decide, by decide, ?_⟩
    intro m hm
    change m ≤ 4 at hm
    have H := (rules false false (by decide)).2.2.2.2 ⟨m,by omega⟩ hm
    have C : Z ((word 1).take m) ≤ m :=
      List.count_le_length.trans (by simp)
    simpa using extend 0 0 m (Z ((word 1).take m)) (by norm_num [Bound]) C H hm
  | succ k ih =>
    let p := k+1
    let w := word p
    change Inv p w at ih
    let x := w.getD (2*p) false
    let y := w.getD (2*p+1) false
    let b := block x y
    change Inv (p+1) (w ++ b)
    have l := ih.large
    have X : x = w[2*p]'(by omega) := by simp [x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show 2*p < w.length by omega)]
    have Y : y = w[2*p+1]'(by omega) := by simp [y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show 2*p+1 < w.length by omega)]
    have ok : x = true → y = false := by
      intro e
      have t := ih.good (2*p) (by rw [List.getElem?_eq_getElem (by omega), ← X,e])
      rw [List.getElem?_eq_getElem (by omega), ← Y] at t
      exact Option.some.inj t
    obtain ⟨gb,lb,cb,pos,jb⟩ := rules x y ok
    change b.length = _ at lb
    change Z b = _ at cb
    have bl : b.length ≤ 4 := by
      have t : Z [x,y] ≤ 2 := List.count_le_length
      omega
    have E : Z ((w ++ b).take (2*(p+1))) = Z (w.take (2*p)) + Z [x,y] := by
      rw [List.take_append_of_le_length (by omega), show 2*(p+1) = 2*p+1+1 by omega,
        List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
        ← X, ← Y, List.append_assoc]
      exact List.count_append
    have L := ih.len
    have C := ih.cnt
    constructor
    · exact joinGood ih.good gb
    · rw [List.length_append]; omega
    · rw [List.length_append,E]; omega
    · rw [E, show Z (w ++ b) = Z w + Z b from List.count_append]; omega
    · rw [List.take_append_of_le_length (by omega), ih.seed]
    · intro m hm
      by_cases h : m ≤ w.length
      · rw [List.take_append_of_le_length h]; exact ih.err m h
      rw [List.length_append] at hm
      let j := m-w.length
      have hj : j ≤ b.length := by unfold j; omega
      have ej := jb ⟨j,by omega⟩ hj
      have cj : Z (b.take j) ≤ j := List.count_le_length.trans (by simp)
      rw [List.take_append, List.take_of_length_le (by omega),
          show Z (w ++ b.take (m-w.length)) = Z w + Z (b.take j) from List.count_append,
          C, show m = 2*p + Z (w.take (2*p)) + j by unfold j; omega]
      exact extend _ _ _ _ (ih.err (2*p) (by omega)) cj ej (by omega)

lemma reach (w : List Bool) (n : ℕ) (h : n ≤ Z w) :
    ∃ m ≤ w.length, Z (w.take m) = n := by
  induction w generalizing n with
  | nil => exact ⟨0,le_rfl,by symm; simpa [Z] using h⟩
  | cons x w ih =>
    cases n with
    | zero => exact ⟨0,Nat.zero_le _,by simp [Z]⟩
    | succ n =>
      cases x with
      | false =>
        obtain ⟨m,l,e⟩ := ih n (by simpa [Z,List.count_cons] using h)
        exact ⟨m+1,by simpa using l,by simp [Z] at e ⊢; omega⟩
      | true =>
        obtain ⟨m,l,e⟩ := ih (n+1) (by simpa [Z,List.count_cons] using h)
        exact ⟨m+1,by simpa using l,by simpa [Z,List.count_cons] using e⟩

lemma facts (n : ℕ) (hn : 1 ≤ n) :
    Bound (a n) n ∧ n ≤ a n ∧ (a n = n ↔ n ≤ 2) := by
  have c := (inv n).cnt
  obtain ⟨m,l,e⟩ := reach (word (n+1)) n (by omega)
  have mem : a n ∈ positions n := Nat.sInf_mem ⟨m,n+1,l,e⟩
  obtain ⟨k,hk,hz⟩ := mem
  change Z _ = n at hz
  have low : n ≤ a n := by
    have d : Z ((word k).take (a n)) ≤ a n := List.count_le_length.trans (by simp)
    exact le_trans (le_of_eq hz.symm) d
  cases k with
  | zero => change a n ≤ 0 at hk; omega
  | succ k =>
    have I := inv k
    have err := I.err (a n) hk
    rw [hz] at err
    refine ⟨err,low,?_,?_⟩
    · intro eq
      by_contra! gt
      have t := I.seed
      rw [← List.take_append_drop 3 (word (k+1))] at hz
      rw [t,List.take_append,List.take_of_length_le (by simp; omega),Z,List.count_append] at hz
      have u : ((List.drop 3 (word (k+1))).take (a n - [false,false,true].length)).count false ≤ a n - 3 :=
        List.count_le_length.trans (by simp)
      rw [show [false,false,true].count false = 2 by decide] at hz
      omega
    · intro h
      apply le_antisymm _ low
      apply Nat.sInf_le
      refine ⟨1,?_⟩
      interval_cases n <;> decide

end Check289

open Check289

theorem OMA.solution : type_of% @OMA.S_oeis_a289072_c2.main := by
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (3:ℝ) / n) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p : (0:ℝ) < n := by exact_mod_cast hn
    have t := (facts n hn).1
    change ‖(a n : ℝ) / n - s‖ ≤ 3 / n
    rw [Real.norm_eq_abs, div_sub' p.ne', abs_div, abs_of_pos p]
    simpa [mul_comm,Bound] using div_le_div_of_nonneg_right (show |(a n : ℝ) - s*n| ≤ 3 from le_of_lt t) p.le
  · intro n hn
    obtain ⟨t,l,e⟩ := facts n hn
    have p : (0:ℝ) < n := by exact_mod_cast hn
    have q : (1:ℝ) ≤ (a n : ℝ)/n := by
      rw [le_div_iff₀ p,one_mul]; exact_mod_cast l
    have r : (a n : ℝ)/n = 1 ↔ n ≤ 2 := by
      rw [div_eq_iff p.ne',one_mul,Nat.cast_inj,e]
    refine ⟨?_,by linarith,?_⟩
    · by_cases h : n ≤ 2
      · linarith [r.mpr h,show 1 < Real.sqrt 2 from rangeS.1]
      have g : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      have u := (abs_lt.mp t).2
      have v : (a n : ℝ)/n < Real.sqrt 2 + 1 := by
        rw [div_lt_iff₀ p]
        unfold s at u
        linarith
      linarith
    · rw [← r]
      constructor <;> intro h <;> linarith
