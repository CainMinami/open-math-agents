import OMAStatements.S_oeis_a289012_c2
open OMA.S_oeis_a289012_c2 Filter Topology
namespace ZeroWord

def good : List Bool → Prop
  | true :: true :: _ => False
  | _ :: l => good l
  | [] => True

lemma tailGood {l : List Bool} (h : good (true :: l)) : good l := by
  cases l with
  | nil => trivial
  | cons x xs => cases x <;> simp_all [good]

lemma preserve (l : List Bool) (h : good l) :
    good (step l) ∧ (good (true :: l) → good (true :: step l)) ∧
    l.length + 1 ≤ (step l).length + (if l.length < 2 then 1 else 0) := by
  induction l using step.induct with
  | case1 l ih =>
    obtain ⟨u, _, v⟩ := ih h
    simp [good, step, u]
    split at v <;> omega
  | case2 l ih =>
    obtain ⟨u, w, v⟩ := ih (tailGood h)
    have z := w h
    simp [good, step, z]
    split at v <;> omega
  | case3 l ih =>
    obtain ⟨u, _, v⟩ := ih h
    simp [good, step, u]
    split at v <;> omega
  | case4 x l =>
    cases l with
    | nil => cases x <;> simp [good, step]
    | cons y t => cases x <;> cases y <;> simp_all [good]
  | case5 => simp [step, good]

def bounded : ℝ → List Bool → Prop
  | d, [] => |d| ≤ 4
  | d, false :: l => |d| ≤ 4 ∧ bounded (d + 1 - (Real.sqrt 2)) l
  | d, true :: l => |d| ≤ 4 ∧ bounded (d + 1) l

lemma startBound {d : ℝ} {l : List Bool} (h : bounded d l) : |d| ≤ 4 := by
  cases l with
  | nil => exact h
  | cons b l => cases b <;> exact h.1

lemma sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma low : 1 < (Real.sqrt 2) := by nlinarith [sq, Real.sqrt_nonneg 2]
lemma high : (Real.sqrt 2) < 2 := by nlinarith [sq]

lemma transfer (l : List Bool) (h : good l) (d : ℝ) (b : bounded d l) :
    bounded ((1 - (Real.sqrt 2)/2)*d) (step l) := by
  have small : ∀ x : ℝ, |x| ≤ 4 → |(1 - (Real.sqrt 2)/2)*x| ≤ 2 := by
    intro x hx
    rw [abs_mul, abs_of_pos (show 0 < 1 - (Real.sqrt 2)/2 by linarith [high])]
    nlinarith [abs_nonneg x, low]
  induction l using step.induct generalizing d <;>
    have hd := abs_le.mp (small d (startBound b))
  case case4 x l e1 e2 e3 ih =>
    cases l with
    | nil =>
      cases x <;> simp only [step, bounded, abs_le] <;> constructor <;> constructor <;> linarith [low, high]
    | cons y t => cases x <;> cases y <;> simp_all [good]
  all_goals simp only [step, bounded, good] at *
  all_goals repeat' apply And.intro
  all_goals try (rw [abs_le]; constructor <;> linarith [low, high])
  all_goals
    rename_i l ih
    have ht : good l := by
      first | exact h | exact tailGood h
    have hh := ih ht _ b.2.2
    convert hh using 1; nlinarith [sq]

lemma locate (n : ℕ) (l : List Bool) (h : good l) (hl : 2*n ≤ l.length)
    (d : ℝ) (b : bounded d l) :
    pos l n ≤ 2*n ∧ |d + pos l n - (Real.sqrt 2)*n| ≤ 4 := by
  induction n generalizing l d with
  | zero =>
    cases l <;> simpa [pos] using startBound b
  | succ n ih =>
    match l with
    | [] => simp at hl
    | false :: t =>
      simp only [List.length_cons] at hl
      simp only [bounded] at b
      obtain ⟨u,v⟩ := ih t h (by omega) _ b.2
      rw [pos]
      refine ⟨by omega, ?_⟩
      push_cast
      convert v using 2
      ring
    | [true] => simp at hl; omega
    | true :: true :: t => exact False.elim h
    | true :: false :: t =>
      simp only [List.length_cons] at hl
      simp only [bounded] at b
      obtain ⟨u,v⟩ := ih t h (by omega) _ b.2.2
      rw [pos, pos]
      refine ⟨by omega, ?_⟩
      push_cast
      convert v using 2
      ring

lemma enough (n : ℕ) (l : List Bool) : min n l.length ≤ pos l n := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons]
      have := ih n
      have hh := ih (n+1)
      cases x <;> rw [pos] <;> omega

lemma inv (k : ℕ) : good (iter k) ∧ k+2 ≤ (iter k).length ∧
    bounded 0 (iter k) ∧ ∃ t, iter k = false :: false :: t := by
  induction k with
  | zero =>
    refine ⟨by trivial, by decide, ?_, [], rfl⟩
    simp only [iter, bounded, abs_le]
    constructor
    · norm_num
    constructor <;> constructor <;> linarith [low, high]
  | succ k ih =>
    obtain ⟨h,u,b,t,ht⟩ := ih
    obtain ⟨v,_,w⟩ := preserve _ h
    rw [iter]
    refine ⟨v, by split at w <;> omega, by simpa using transfer _ h 0 b, ?_⟩
    rw [ht, step]
    exact ⟨_, rfl⟩

lemma estimate (n : ℕ) : a n ≤ 2*n ∧ |(a n : ℝ) - (Real.sqrt 2)*n| ≤ 4 := by
  obtain ⟨h,u,b,_⟩ := inv (2*n)
  simpa [a] using locate n _ h (by omega) 0 b

lemma strict (n : ℕ) (hn : 3 ≤ n) : n < a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j,hj⟩ : ∃ j, 2*(3+k) = j+1 := ⟨2*k+5, by omega⟩
  have u := (inv (j+1)).2.1
  obtain ⟨t,ht⟩ := (inv j).2.2.2
  unfold a
  rw [hj]
  rw [iter, ht, step] at u ⊢
  simp only [List.length_cons] at u
  rw [show 3+k = k+1+1+1 by omega, pos, pos, pos]
  have := enough (k+1) (false :: step t)
  simp only [List.length_cons] at this
  omega

lemma limit : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.sqrt 2)) := by
  have z : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e : ∀ᶠ n : ℕ in atTop, (Real.sqrt 2) - 4 / n ≤ (a n : ℝ) / n ∧
      (a n : ℝ) / n ≤ (Real.sqrt 2) + 4 / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := abs_le.mp (estimate n).2
    constructor <;> field_simp <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (Real.sqrt 2))).sub z)
    (by simpa using (tendsto_const_nhds (x := (Real.sqrt 2))).add z)
    (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

end ZeroWord
open ZeroWord

theorem OMA.solution : type_of% @OMA.S_oeis_a289012_c2.main := by
  have one : a 1 = 1 := by decide
  have two : a 2 = 2 := by decide
  refine ⟨ZeroWord.limit, one, two, ?_⟩
  intro n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · have h : (a n : ℝ) / n ≤ 2 := by
      rw [div_le_iff₀ hp]
      exact_mod_cast (estimate n).1
    linarith [low]
  · by_cases h : 3 ≤ n
    · have u : (1 : ℝ) < a n / (n : ℝ) := by
        rw [lt_div_iff₀ hp, one_mul]
        exact_mod_cast strict n h
      exact iff_of_true (by linarith) h
    · interval_cases n <;> norm_num [one, two]
