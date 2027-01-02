import OMAStatements.S_oeis_a285374_c2

open OMA.S_oeis_a285374_c2

private noncomputable abbrev s := Real.sqrt 2

private theorem root : 1 < s ∧ s < 2 ∧ s ^ 2 = 2 := by
  have h : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  exact ⟨by nlinarith, by nlinarith, h⟩

private noncomputable def step (b : Bool) : ℝ := ((sigma b).length : ℝ) - (2 + s)

private def good : List Bool → ℝ → Prop
  | [], d => 0 ≤ d ∧ d ≤ 2 + s
  | b :: w, d => 0 ≤ d ∧ d ≤ (if b then 2*s else 2+s) ∧ good w (d + step b)

private theorem expandWord (w : List Bool) (d : ℝ) (h : good w d) :
    good (w.flatMap sigma) ((2-s)*d) := by
  obtain ⟨h1,h2,hs⟩ := root
  have hq : 0 ≤ 2-s := by linarith
  induction w generalizing d with
  | nil =>
    change 0 ≤ d ∧ d ≤ 2+s at h
    change 0 ≤ (2-s)*d ∧ (2-s)*d ≤ 2+s
    exact ⟨mul_nonneg hq h.1, by nlinarith [mul_le_mul_of_nonneg_left h.2 hq]⟩
  | cons b w ih =>
    rw [good] at h
    obtain ⟨lo,hi,tail⟩ := h
    have lower := mul_nonneg hq lo
    have upper := mul_le_mul_of_nonneg_left hi hq
    have recH := ih _ tail
    cases b
    · change (2-s)*d ≤ (2-s)*(2+s) at upper
      have eq : (2-s)*(d + step false) = (2-s)*d + step true + step false := by
        norm_num [step,sigma]
        nlinarith
      rw [eq] at recH
      change good (true :: false :: w.flatMap sigma) _
      rw [good, good]
      refine ⟨lower, ?_, ?_, ?_, recH⟩ <;> norm_num [step,sigma] <;> nlinarith
    · change (2-s)*d ≤ (2-s)*(2*s) at upper
      have eq : (2-s)*(d + step true) =
          (2-s)*d + step true + step true + step true + step false := by
        norm_num [step,sigma]
        nlinarith
      rw [eq] at recH
      change good (true :: true :: true :: false :: w.flatMap sigma) _
      rw [good, good, good, good]
      refine ⟨lower, ?_, ?_, ?_, ?_, ?_, ?_, ?_, recH⟩ <;>
        norm_num [step,sigma] <;> nlinarith

private theorem invariantWord (n : ℕ) : good (word n) 0 ∧ n < (word n).length := by
  induction n with
  | zero =>
    obtain ⟨h1,h2,_⟩ := root
    norm_num [word,good,step,sigma] <;> constructor <;> first | linarith | constructor <;> linarith
  | succ n ih =>
    have grow (w : List Bool) : 2*w.length ≤ (w.flatMap sigma).length := by
      induction w with
      | nil => simp
      | cons b w hw => cases b <;> simp only [List.flatMap_cons, List.length_append, sigma, List.length_cons, List.length_nil] <;> omega
    constructor
    · simpa only [word, mul_zero] using expandWord _ _ ih.1
    · rw [word]
      have := grow (word n)
      omega

private theorem prefixBound (n : ℕ) (w : List Bool) (d : ℝ)
    (h : good w d) (hn : n < w.length) :
    d + ((w.take n |>.flatMap sigma).length : ℝ) - n*(2+s) ∈ Set.Icc (0 : ℝ) (2+s) := by
  induction n generalizing w d with
  | zero =>
    cases w with
    | nil => simp at hn
    | cons b w =>
      rw [good] at h
      obtain ⟨lo,hi,_⟩ := h
      simp only [List.take_zero,List.flatMap_nil,List.length_nil,Nat.cast_zero,
        add_zero,zero_mul,sub_zero,Set.mem_Icc]
      exact ⟨lo, by cases b <;> simp at hi <;> linarith [root.2.1]⟩
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons b w =>
      rw [good] at h
      have ht := ih w _ h.2.2 (by simpa using hn)
      simp only [Set.mem_Icc,step] at ht
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,Nat.cast_add,
        Nat.cast_succ,Set.mem_Icc]
      constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a285374_c2.main := by
  intro n hn
  obtain ⟨hw,hl⟩ := invariantWord n
  have h : 0 + (a n : ℝ) - n*(2+s) ∈ Set.Icc (0 : ℝ) (2+s) :=
    prefixBound n _ _ hw hl
  rw [Set.mem_Icc] at h
  constructor
  · constructor
    · intro hb
      by_contra ne
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      unfold bounds at hb
      change -4 < (n : ℝ)*s - a n ∧ _ at hb
      linarith
    · rintro rfl
      have ha : a 1 = 4 := by decide
      unfold bounds
      rw [ha]
      push_cast
      constructor <;> linarith [root.1,root.2.1]
  · change -4 < (n : ℝ)*(2+s) - a n ∧ (n : ℝ)*(2+s) - a n < 1
    constructor <;> linarith [root.2.1]
