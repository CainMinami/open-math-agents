import OMAStatements.S_mo_208308_c2
open OMA.S_mo_208308_c2

namespace PivotExample
noncomputable section

private theorem costs (n : ℕ) :
    6 * scans n + 3*n^2 = 2*n^3 + n ∧
    3 * comparisons n + 3*n^2 = n^3 + 2*n := by
  unfold scans comparisons
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h : n * (n - 1) + n = n*n := by
      cases n with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2]

private theorem smallInt (m : ℤ) (h : |m| ≤ 999) : Fl m m :=
  Or.inl ⟨rfl, 1, ⟨0, by norm_num⟩, m, h, by simp⟩

private theorem f0 : Fl 0 0 := by simpa using smallInt 0 (by decide)
private theorem f1 : Fl 1 1 := by simpa using smallInt 1 (by decide)
private theorem f3 : Fl 3 3 := by simpa using smallInt 3 (by decide)
private theorem f4 : Fl 4 4 := by simpa using smallInt 4 (by decide)

private theorem unitFl {a : ℝ} (ha : decade a) : Fl a a :=
  Or.inl ⟨rfl, a, ha, 1, by decide, by simp⟩

private theorem milli : decade (1/1000) := ⟨-3, by norm_num⟩

private theorem third : Fl (1/3) (333/1000) := by
  right
  refine ⟨1/1000, milli, ?_, ?_, ⟨333, ?_⟩, ?_⟩ <;> norm_num

private theorem rounded {a : ℝ} (ha : 0 < a) (hs : a < 1/2000) :
    Fl (1-a) 1 ∧ Fl (a-1) (-1) := by
  constructor
  · right
    refine ⟨1/1000, milli, ?_, ?_, ⟨1000, by norm_num⟩, ?_⟩
    · rw [abs_of_pos (show 0 < 1-a by linarith)]; linarith
    · rw [abs_of_pos (show 0 < 1-a by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith
  · right
    refine ⟨1/1000, milli, ?_, ?_, ⟨-1000, by norm_num⟩, ?_⟩
    · rw [abs_of_neg (show a-1 < 0 by linarith)]; linarith
    · rw [abs_of_neg (show a-1 < 0 by linarith)]; linarith
    · rw [abs_le]; constructor <;> linarith

private theorem skipZero {a : ℝ} (m : ℝ) (h : Fl a a) : subMul a m 0 a :=
  ⟨0, by simpa using f0, by simpa using h⟩

private def P : Row := ⟨1,0,0,0⟩
private def Q (a : ℝ) : Row := ⟨0,a,3,1⟩
private def S (a : ℝ) : Row := ⟨4,a,0,a⟩
private def V (a : ℝ) : Row := ⟨0,a,0,a⟩
private def truth (a : ℝ) : Vec := ⟨0,1,(1-a)/3⟩
private def fixed (a : ℝ) : Vec := ⟨0,1/1000/a,333/1000⟩
private def fresh : Vec := ⟨0,1,333/1000⟩

private theorem fixedEnd {a : ℝ} (ha : 0 < a) (hs : a < 1/2000) (hd : decade a) :
    finish P (Q a) (V a) (fixed a) := by
  have big : decade (1/1000/a) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨-3-k, by rw [zpow_sub₀ (by norm_num : (10:ℝ) ≠ 0), hk]; norm_num⟩
  change a ≠ 0 ∧ _
  refine ⟨ha.ne', 1, -3, -1, 1/1000, 0, 0, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_,
    skipZero _ f0, skipZero _ f0, ?_⟩
  · simp [V, Q, ha.ne', f1]
  · refine ⟨3, by simpa [Q] using f3, ?_⟩
    norm_num [V]
    simpa using smallInt (-3) (by decide)
  · exact ⟨1, by simpa [Q] using f1, (rounded ha hs).2⟩
  · norm_num [fixed]; exact third
  · refine ⟨999/1000, ?_, ?_⟩
    · change Fl (333/1000*3) _
      rw [show (333:ℝ)/1000*3 = 999/1000 by norm_num]
      exact Or.inl ⟨rfl, 1/1000, milli, 999, by decide, by norm_num⟩
    · change Fl (1-999/1000) _
      rw [show (1:ℝ)-999/1000 = 1/1000 by norm_num]
      exact unitFl milli
  · exact unitFl big
  · simpa [P, fixed] using f0

private theorem freshEnd {a : ℝ} (ha : 0 < a) (hs : a < 1/2000) (hd : decade a) :
    finish P (V a) (Q a) fresh := by
  refine ⟨ha.ne', 1, 3, 1, a, 0, 0, ?_, skipZero _ f3, ?_, by norm_num, third,
    skipZero _ (unitFl hd), ?_, skipZero _ f0, skipZero _ f0, ?_⟩
  · simp [V, Q, ha.ne', f1]
  · exact ⟨a, by simpa [V] using unitFl hd, (rounded ha hs).1⟩
  · simp [V, fresh, ha.ne', f1]
  · simpa [P, fresh] using f0

private theorem traces {a : ℝ} (ha : 0 < a) (hs : a < 1/2000) (hd : decade a) :
    run false P (Q a) (S a) (fixed a) ∧ run true P (Q a) (S a) fresh := by
  have ps : P.scale = 1 := by norm_num [P, Row.scale, Row.tailScale]
  have qt : (Q a).tailScale = 3 := by
    simp [Q, Row.tailScale, abs_of_pos ha, max_eq_right (show a ≤ 3 by linarith)]
  have qs : (Q a).scale = 3 := by rw [Row.scale, qt]; norm_num [Q]
  have ss : (S a).scale = 4 := by
    simp [S, Row.scale, Row.tailScale, abs_of_pos ha, max_eq_left ha.le,
      max_eq_left (show a ≤ 4 by linarith)]
  have vt : (V a).tailScale = a := by simp [V, Row.tailScale, abs_of_pos ha, max_eq_left ha.le]
  have rq : reduceRow P (Q a) (Q a) :=
    ⟨0, by simpa [Q,P] using f0, rfl, skipZero _ (unitFl hd), skipZero _ f3, skipZero _ f1⟩
  have rs : reduceRow P (S a) (V a) :=
    ⟨4, by simpa [S,P] using f4, rfl, skipZero _ (unitFl hd), skipZero _ f0,
      skipZero _ (unitFl hd)⟩
  constructor
  · refine ⟨by norm_num [P], by rw [qs]; norm_num, by rw [ss]; norm_num,
      by rw [qs,ps]; norm_num [P,Q], by rw [ss,ps]; norm_num [P,S],
      Q a, V a, rq, rs, by rw [qt]; norm_num, by rw [vt]; exact ha, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, qs, ss]
    rw [if_pos (show |(V a).b| / 4 ≤ |(Q a).b| / 3 by
      simp only [V,Q, abs_of_pos ha]; linarith)]
    exact fixedEnd ha hs hd
  · refine ⟨by norm_num [P], by rw [qs]; norm_num, by rw [ss]; norm_num,
      by rw [qs,ps]; norm_num [P,Q], by rw [ss,ps]; norm_num [P,S],
      Q a, V a, rq, rs, by rw [qt]; norm_num, by rw [vt]; exact ha, ?_⟩
    simp only [↓reduceIte, qt, vt]
    rw [if_neg (show ¬ |(V a).b| / a ≤ |(Q a).b| / 3 by
      simp only [V,Q, abs_of_pos ha, div_self ha.ne']; linarith)]
    exact freshEnd ha hs hd

private theorem uniqueSol {a : ℝ} (ha : 0 < a) (w : Vec)
    (hp : P.fits w) (hq : (Q a).fits w) (hs : (S a).fits w) : w = truth a := by
  rcases w with ⟨x,y,z⟩
  simp [P,Q,S,Row.fits] at hp hq hs
  subst x
  have hy : y = 1 := mul_left_cancel₀ ha.ne' (by linarith)
  subst y
  have hz : z = (1-a)/3 := by linarith
  subst z
  rfl

private theorem exampleFamily (M : ℝ) (hM : 0 < M) :
    ∃ a : ℝ, decade a ∧ 0 < a ∧ a < 1/2000 ∧ M + 2 < 1/1000/a := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < min (1/2000) (1/1000/(M+2)) by positivity)
    (show (1:ℝ)/10 < 1 by norm_num)
  obtain ⟨hs, hb⟩ := lt_min_iff.mp hn
  refine ⟨(1/10)^n, ⟨-(n:ℤ), by rw [zpow_neg, zpow_natCast, one_div, inv_pow]⟩,
    by positivity, hs, ?_⟩
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < M+2)] at hb
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < (1/10)^n), mul_comm]
  exact hb

end
end PivotExample

open PivotExample

theorem OMA.solution : type_of% @OMA.S_mo_208308_c2.main := by
  refine ⟨costs, ?_⟩
  intro M hM
  obtain ⟨a, hd, ha, hs, hb⟩ := exampleFamily M hM
  have ht : max |(truth a).x| (max |(truth a).y| |(truth a).z|) = 1 := by
    change max |(0:ℝ)| (max |(1:ℝ)| |(1-a)/3|) = 1
    rw [abs_zero, abs_one, max_eq_left (show |(1-a)/3| ≤ 1 by
      rw [abs_le]; constructor <;> linarith), max_eq_right zero_le_one]
  have he : relErr fresh (truth a) ≤ 1/1000 := by
    rw [relErr, ht, div_one]
    simp only [fresh, truth, max_le_iff, abs_le]
    constructor
    · constructor <;> linarith
    · constructor <;> constructor <;> linarith
  have hf : 1/1000/a - 1 ≤ relErr (fixed a) (truth a) := by
    rw [relErr, ht, div_one]
    exact le_trans (le_abs_self _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨rf,rd⟩ := traces ha hs hd
  refine ⟨P, Q a, S a, truth a, fixed a, fresh,
    ⟨f1,f0,f0,f0⟩, ⟨f0,unitFl hd,f3,f1⟩, ⟨f4,unitFl hd,f0,unitFl hd⟩,
    ?_, uniqueSol ha, ht, rf, rd, he, by linarith⟩
  simp [P,Q,S,truth,Row.fits]
  ring
