import OMAStatements.S_oeis_a289026_c2
open OMA.S_oeis_a289026_c2 Filter Topology

private def Good (w : List Bool) : Prop :=
  ∀ i : Fin w.length, w[i.val]? = some true → w[i.val+1]? ≠ some true

private lemma join {w b : List Bool} (h : Good w) (g : Good b)
    (e : b[0]? = some false) : Good (w ++ b) := by
  intro i
  have hi : i.val < w.length + b.length := i.isLt.trans_le (List.length_append.le)
  by_cases a : i.val < w.length
  · rw [List.getElem?_append_left a]
    by_cases c : i.val + 1 < w.length
    · rw [List.getElem?_append_left c]
      exact h ⟨_, a⟩
    rw [List.getElem?_append_right (by omega : w.length ≤ i.val + 1),
      show i.val + 1 - w.length = 0 by omega, e]
    simp
  rw [List.getElem?_append_right (by omega : w.length ≤ i.val),
    List.getElem?_append_right (by omega : w.length ≤ i.val + 1),
    show i.val + 1 - w.length = i.val - w.length + 1 by omega]
  exact g ⟨_, by omega⟩

private lemma nextZ (w : List Bool) (i : ℕ) (h : i < w.length) :
    zeros w (i+1) = zeros w i + (if w[i]! then 0 else 1) := by
  unfold zeros
  rw [List.take_add_one, List.count_append, getElem!_pos w i h, List.getElem?_eq_getElem h]
  cases w[i] <;> simp

private lemma pairZ {w : List Bool} (g : Good w) (i : ℕ) (h : i+1 < w.length) :
    let b := block w[i]! w[i+1]!
    Good b ∧ b[0]? = some false ∧ 3 ≤ b.length ∧ b.length ≤ 4 ∧
    b.count false + 1 = b.length ∧
    zeros w (i+2) = zeros w i + (b.length - 2) := by
  have a : i < w.length := by omega
  have t : w[i]! = true → w[i+1]! ≠ true := by
    rw [getElem!_pos w i a, getElem!_pos w _ h]
    have u := g ⟨i,a⟩
    simpa [List.getElem?_eq_getElem a, List.getElem?_eq_getElem h] using u
  dsimp only
  rw [nextZ w (i+1) h, nextZ w i a]
  cases x : w[i]! <;> cases y : w[i+1]! <;> simp [x,y] at t
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Good
      decide
    · decide
    · decide
    · decide
    · decide
    · simp [block]

private lemma inv (k : ℕ) :
    let w := word (k+1)
    Good w ∧ 2*(k+1)+2 ≤ w.length ∧ w.count false + (k+1) = w.length ∧
    w.length = 2*(k+1) + zeros w (2*(k+1)) := by
  induction k with
  | zero => unfold Good; decide
  | succ k ih =>
    obtain ⟨g,l,c,d⟩ := ih
    let w := word (k+1)
    let i := 2*(k+1)
    have hi : i+2 ≤ w.length := l
    obtain ⟨g',e,p,q,r,t⟩ := pairZ g i (by omega)
    let b := block w[i]! w[i+1]!
    rw [show 2*(k+1+1) = i+2 by unfold i; omega]
    change Good (w ++ b) ∧ i+2+2 ≤ (w ++ b).length ∧
      (w ++ b).count false + (k+2) = (w ++ b).length ∧
      (w ++ b).length = i+2 + zeros (w ++ b) (i+2)
    refine ⟨join g g' e, ?_⟩
    rw [List.length_append, List.count_append, show zeros (w ++ b) (i+2) = zeros w (i+2) by
      unfold zeros; rw [List.take_append_of_le_length hi]]
    change w.length = i + zeros w i at d
    change w.count false + (k+1) = w.length at c
    change 3 ≤ b.length at p
    change b.count false + 1 = b.length at r
    change zeros w (i+2) = zeros w i + (b.length - 2) at t
    omega

private lemma rootBounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma err (k m : ℕ) (hm : m ≤ (word (k+1)).length) :
    |(m : ℝ) - Real.sqrt 2 * zeros (word (k+1)) m| ≤ 20 := by
  induction k generalizing m with
  | zero =>
    change m ≤ 4 at hm
    have hz : zeros (word 1) m ≤ m := List.count_le_length.trans (by simp)
    have h1 : (m:ℝ) ≤ 4 := by exact_mod_cast hm
    have h2 : (zeros (word 1) m:ℝ) ≤ m := by exact_mod_cast hz
    have h3 := mul_le_mul_of_nonneg_right rootBounds.2.le
      (Nat.cast_nonneg (α := ℝ) (zeros (word 1) m))
    rw [abs_le]
    constructor <;> linarith [show (0:ℝ) ≤ Real.sqrt 2 * zeros (word 1) m by positivity]
  | succ k ih =>
    obtain ⟨g,l,c,d⟩ := inv k
    let w := word (k+1)
    let i := 2*(k+1)
    let b := block w[i]! w[i+1]!
    change m ≤ (w ++ b).length at hm
    change |(m:ℝ) - Real.sqrt 2 * zeros (w ++ b) m| ≤ 20
    by_cases h : m ≤ w.length
    · unfold zeros
      rw [List.take_append_of_le_length h]
      exact ih m h
    have hi : i+2 ≤ w.length := l
    have hb : b.length ≤ 4 := (pairZ g i (by omega)).2.2.2.1
    rw [List.length_append] at hm
    have M : (w.length:ℝ) ≤ m := by exact_mod_cast (by omega : w.length ≤ m)
    have N : (m:ℝ) ≤ w.length + (4:ℝ) := by exact_mod_cast (by omega : m ≤ w.length + 4)
    let z := zeros w i
    have D : (w.length:ℝ) = 2*((k:ℝ)+1) + z := by exact_mod_cast d
    have C : (w.count false:ℝ) + ((k:ℝ)+1) = w.length := by exact_mod_cast c
    have E : |2*((k:ℝ)+1) - Real.sqrt 2 * z| ≤ 20 := by
      have u := ih i (by omega)
      unfold i at u
      push_cast at u
      exact u
    have F : |(w.length:ℝ) - Real.sqrt 2 * w.count false| ≤ 10 := by
      have eq : (w.length:ℝ) - Real.sqrt 2 * w.count false =
          (1 - Real.sqrt 2 / 2) * (2*((k:ℝ)+1) - Real.sqrt 2 * z) := by
        rw [show (w.count false:ℝ) = w.length - ((k:ℝ)+1) by linarith, D]
        linear_combination -z/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      rw [eq, abs_mul]
      have A : |1 - Real.sqrt 2 / 2| ≤ 1/2 := by
        rw [abs_le]; constructor <;> linarith [rootBounds.1, rootBounds.2]
      exact (mul_le_mul A E (abs_nonneg _) (by norm_num)).trans (by norm_num)
    unfold zeros
    rw [List.take_append, List.take_of_length_le (by omega : w.length ≤ m), List.count_append,
      Nat.cast_add, mul_add]
    have B : ((b.take (m-w.length)).count false:ℝ) ≤ 4 := by
      exact_mod_cast (List.count_le_length.trans (by simp; omega) :
        (b.take (m-w.length)).count false ≤ 4)
    have U := mul_le_mul rootBounds.2.le B (by positivity) (by norm_num)
    have V : 0 ≤ Real.sqrt 2 * ((b.take (m-w.length)).count false:ℝ) := by positivity
    rw [abs_le] at F ⊢
    constructor <;> linarith

private lemma enough {w : List Bool} (g : Good w) (n : ℕ) (h : 2*n ≤ w.length) :
    n ≤ zeros w (2*n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := ih (by omega)
    obtain ⟨_,_,p,_,_,t⟩ := pairZ g (2*n) (by omega)
    rw [show 2*(n+1) = 2*n+2 by omega, t]
    omega

private lemma first (k : ℕ) (m : ℕ) (h : m ≤ 3) :
    zeros (word (k+1)) m = zeros (word 1) m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have l := (inv k).2.1
    let w := word (k+1)
    let b := block w[2*(k+1)]! w[2*(k+1)+1]!
    change ((w ++ b).take m).count false = zeros (word 1) m
    rw [List.take_append_of_le_length (by unfold w; omega : m ≤ w.length)]
    exact ih

private lemma position (n : ℕ) (hn : 1 ≤ n) :
    n ≤ a n ∧ a n ≤ 2*n ∧ zeros (word n) (a n) = n ∧ (a n = n ↔ n ≤ 2) := by
  obtain _ | k := n
  · omega
  let w := word (k+1)
  obtain ⟨g,l,_,_⟩ := inv k
  have h := enough g (k+1) (by omega)
  have up : a (k+1) ≤ 2*(k+1) := Nat.sInf_le (s := {m | k+1 ≤ zeros w m}) h
  have nz : k+1 ≤ zeros w (a (k+1)) :=
    Nat.sInf_mem (s := {m | k+1 ≤ zeros w m}) ⟨_,h⟩
  have low : k+1 ≤ a (k+1) :=
    nz.trans (List.count_le_length.trans (by simp))
  have eq : zeros w (a (k+1)) = k+1 := by
    let j := a (k+1) - 1
    have hj : j+1 = a (k+1) := by unfold j; omega
    have u : zeros w j < k+1 := by
      by_contra! e
      have v : a (k+1) ≤ j := Nat.sInf_le (s := {m | k+1 ≤ zeros w m}) e
      omega
    have t := nextZ w j (by unfold w; omega)
    rw [hj] at t
    split at t <;> omega
  refine ⟨low,up,eq,?_,?_⟩
  · intro e
    rw [e] at eq
    by_contra! r
    have t : zeros w 3 = 2 := (first k 3 le_rfl).trans (by decide)
    have b : ((w.drop 3).take (k+1-3)).count false ≤ k+1-3 :=
      List.count_le_length.trans (by simp)
    have u : zeros w (k+1) = zeros w 3 + ((w.drop 3).take (k+1-3)).count false := by
      unfold zeros
      rw [← List.count_append, ← List.take_add, show 3+(k+1-3) = k+1 by omega]
    omega
  · intro e
    apply le_antisymm _ low
    apply Nat.sInf_le (s := {m | k+1 ≤ zeros (word (k+1)) m})
    change k+1 ≤ zeros (word (k+1)) (k+1)
    rw [first k _ (by omega)]
    have hk : k ≤ 1 := by omega
    interval_cases k <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a289026_c2.main := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    have t : Tendsto (fun n : ℕ => (20:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, t.eventually (gt_mem_nhds he)] with n hn h
    obtain _ | k := n
    · omega
    obtain ⟨_,u,e,_⟩ := position (k+1) hn
    have l := (inv k).2.1
    have b := err k (a (k+1)) (by omega)
    rw [e] at b
    have p : (0:ℝ) < ↑(k+1 : ℕ) := by positivity
    rw [Real.dist_eq, div_sub' p.ne', mul_comm _ (Real.sqrt 2), abs_div, abs_of_pos p]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right b p.le) h
  · intro n hn
    obtain ⟨l,u,_,e⟩ := position n hn
    have p : (0:ℝ) < n := by exact_mod_cast hn
    have L : 1 ≤ (a n:ℝ)/n := by
      rw [le_div_iff₀ p, one_mul]
      exact_mod_cast l
    have U : (a n:ℝ)/n ≤ 2 := by
      rw [div_le_iff₀ p]
      exact_mod_cast u
    refine ⟨by linarith [rootBounds.1], by linarith, ?_⟩
    rw [← e]
    have E : (a n:ℝ)/n = 1 ↔ a n = n := by
      rw [div_eq_iff p.ne', one_mul, Nat.cast_inj]
    rw [← E]
    constructor <;> intro h <;> linarith
