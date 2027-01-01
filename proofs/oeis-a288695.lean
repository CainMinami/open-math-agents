import OMAStatements.S_oeis_a288695

namespace OMA.S_oeis_a288695


open Filter Topology List
open _root_.Nat renaming cast_nonneg → cN, le_induction → li
open _root_.List renaming length_append → la, count_append → ca


/-! ### One pass -/

lemma sc (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  intro w
  induction u using step.induct <;> simp_all [step]
  rename_i x l _ _ _
  cases l <;> simp_all [step]

/-- Remove the first zero. The remaining word begins with a one, so
the replacement rule never crosses a boundary between two such words. -/
def Y : ℕ → List ℕ
  | 0 => [1,1,0]
  | n+1 => step (Y n)

lemma start (n) : ∃ w, Y n = 1 :: w := by
  induction n with
  | zero => exact ⟨[1,0],rfl⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    rw [Y,h]
    rcases w with _|⟨_|a,l⟩ <;> simp [step]

lemma ys (n) : Y (n+3) = Y (n+2) ++ Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (Y (n+3)) = step (Y (n+2)) ++ step (Y n)
    rw [ih, (start n).choose_spec, sc]

def P (n : ℕ) := 0 :: Y n

lemma iP (n) : iter (n+1) = P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (iter (n+1)) = 0 :: step (Y n)
    rw [ih, P, (start n).choose_spec]
    rfl

lemma gain (n) : Y n <+: Y (n+1) ∧ (Y n).length < (Y (n+1)).length := by
  rcases n with _|_|n
  · exact ⟨⟨[0],rfl⟩,by decide⟩
  · exact ⟨⟨[0],rfl⟩,by decide⟩
  change Y (n+2) <+: Y (n+3) ∧ (Y (n+2)).length < (Y (n+3)).length
  rw [ys]
  obtain ⟨w,e⟩ := start n
  exact ⟨prefix_append _ _,by simp [e]⟩

lemma pP {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  induction n, h using li with
  | base => exact prefix_refl _
  | succ n _ ih =>
    obtain ⟨t,ht⟩ := (gain n).1
    exact ih.trans ⟨t,by rw [P,P,← ht]; rfl⟩

lemma pL (n : ℕ) : n < (P n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := (gain n).2
    simp only [P,length_cons] at *
    omega

lemma gpD {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma we (n i : ℕ) (hi : i < (P n).length) : W i = (P n).getD i 0 := by
  rw [W, iP]
  rcases le_total i n with h|h
  · exact gpD (pP h) (pL i)
  · exact (gpD (pP h) hi).symm

lemma μe : ∃ x : ℝ, 1.4655 ≤ x ∧ x ≤ 1.4656 ∧ x ^ 3 - x ^ 2 - 1 = 0 := by
  have hc : ContinuousOn (λ x : ℝ => x ^ 3 - x ^ 2 - 1) (Set.Icc 1.4655 1.4656) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.4655 : ℝ) ≤ 1.4656 by norm_num) hc
  have ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the word recurrence, the root 1.46557... of x^3 - x^2 - 1. -/
noncomputable def μ : ℝ := Classical.choose μe

lemma μs : 1.4655 ≤ μ ∧ μ ≤ 1.4656 ∧ μ ^ 3 - μ ^ 2 - 1 = 0 :=
  Classical.choose_spec μe

noncomputable section
def m : ℝ := 2*μ-1
lemma mb : 1.93 ≤ m ∧ m < 1.94 := by
  obtain ⟨a,b,-⟩ := μs
  unfold m
  constructor <;> linarith

def gL (s : List ℕ) : ℝ := s.length - m * s.count 0

lemma ga (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL,ca,la]
  push_cast
  ring

def X (n) := gL (Y n)

lemma addX n : X (n+3) = X (n+2) + X n := by rw [X,ys,ga];rfl

lemma x0 : X 0 = 3-m := by norm_num [X,gL,Y]
lemma x1 : X 1 = 4-m*2 := by norm_num [X,gL,Y,step,show step [0] = [0] from rfl]
lemma x2 : X 2 = 5-m*3 := by norm_num [X,gL,Y,step,show step [0] = [0] from rfl]

/-- The expanding component vanishes for the chosen slope m. -/
lemma rel n : X (n+2)+(μ-1)*X (n+1)+(μ^2-μ)*X n=0 := by
  have e := μs.2.2
  induction n with
  | zero =>
    rw [x2,x1,x0,m]
    linear_combination -2*e
  | succ n ih =>
    change X (n+3)+(μ-1)*X (n+2)+(μ^2-μ)*X (n+1)=0
    rw [addX]
    linear_combination μ*ih - X n*e

lemma bound n : |X n| ≤ 1.1 * 0.93^n := by
  obtain ⟨a,b,-⟩ := μs
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => rw [abs_le];simp only [x0,x1,x2,m];constructor <;> norm_num <;> linarith
    | n+3 =>
      have h : X (n+3) = (1-μ)*X (n+1)+(1+μ-μ^2)*X n := by
        linarith [rel n,addX n]
      have u : |1-μ| ≤ 0.47 := by rw [abs_le];constructor <;> linarith
      have v : |1+μ-μ^2| ≤ 0.32 := by rw [abs_le];constructor <;> nlinarith
      rw [h]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul u (ih (n+1) (by omega)) (abs_nonneg _) (by norm_num))
        (mul_le_mul v (ih n (by omega)) (abs_nonneg _) (by norm_num))).trans ?_
      rw [pow_succ,pow_add]
      linarith [show (0:ℝ) ≤ 0.93^n by positivity]

def Bd (s : List ℕ) (b : ℝ) := ∀ i, |gL (s.take i)| ≤ b

lemma jb {s t : List ℕ} {a b c : ℝ} (h : Bd s a) (k : Bd t b)
    (ha : a ≤ c) (hb : |gL s|+b ≤ c) : Bd (s++t) c := by
  intro i
  rcases le_total i s.length with hi|hi
  · rw [take_append_of_le_length hi]
    exact (h i).trans ha
  rw [take_append,take_of_length_le hi,ga]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl (k _)).trans hb)

lemma small (s : List ℕ) : Bd s s.length := by
  intro i
  have h := count_le_length (a := 0) (l := s.take i)
  have k : (s.take i).length ≤ s.length := by simp
  have b := mb
  unfold gL
  rw [abs_le]
  rify at h k
  constructor <;> nlinarith [cN (α := ℝ) ((s.take i).count 0)]

lemma pre (n) : Bd (Y n) (11 - 6*0.93^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 =>
      intro i
      refine (small _ i).trans ?_
      norm_num [Y,step,show step [0] = [0] from rfl]
    | n+3 =>
      rw [ys]
      refine jb (ih (n+2) (by omega)) (ih n (by omega)) ?_ ?_
      · rw [pow_add,pow_add]
        linarith [show (0:ℝ) ≤ 0.93^n by positivity]
      have h : |gL (Y (n+2))| ≤ _ := bound (n+2)
      rw [pow_add] at h ⊢
      linarith [show (0:ℝ) ≤ 0.93^n by positivity]

def Z (N : ℕ) := Nat.count (λ i ↦ W i = 0) N

lemma ce (n N : ℕ) (hN : N ≤ (P n).length) :
    Z N = ((P n).take N).count 0 := by
  induction N with
  | zero => simp [Z]
  | succ N ih =>
    have hl : N < (P n).length := hN
    have hw : W N = (P n)[N] := by rw [we n N hl,getD_eq_getElem _ _ hl]
    rw [show Z (N+1) = Z N + if W N = 0 then 1 else 0 from Nat.count_succ _ _,
      ih hl.le,take_add_one,getElem?_eq_getElem hl,ca,hw]
    simp [count_singleton]

lemma close (N : ℕ) : |(N : ℝ) - m * Z N| ≤ 12 := by
  have h := (pL N).le
  have u : Bd (P N) 12 := by
    change Bd ([0] ++ Y N) 12
    refine jb (small [0]) (pre N) (by norm_num) ?_
    have := mb
    simp [gL]
    rw [abs_of_neg (by linarith : 1-m < 0)]
    linarith [show (0:ℝ) ≤ 0.93^N by positivity]
  have v := u N
  rwa [gL, length_take, min_eq_left h, ← ce N N h] at v

lemma zi : (Set.ofPred (λ i ↦ W i = 0)).Infinite := by
  intro hf
  let t := hf.toFinset.card
  have h : Z (2*t+13) ≤ t := Nat.count_le_card (p := λ i ↦ W i = 0) hf _
  have k := (abs_le.mp (close (2*t+13))).2
  have := mb.2
  rify at h
  push_cast at k
  nlinarith [cN (α := ℝ) (Z (2*t+13))]

lemma pos (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n :=
  (Nat.count_nth_succ_of_infinite zi (n-1)).trans (Nat.sub_add_cancel hn)

lemma near (n : ℕ) (h : 1 ≤ n) : |(a n : ℝ) - m*n| ≤ 12 := by
  simpa only [pos n h] using close (a n)

lemma br (n : ℕ) (hn : 1 ≤ n) :
    -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show m - (a n : ℝ) / n = (m * n - a n) / n by field_simp,
    lt_div_iff₀ hp,div_lt_iff₀ hp]
  obtain ⟨l,u⟩ := mb
  constructor
  · have h := (abs_le.mp (near n hn)).2
    by_cases b : n ≤ 12
    · have hr : a n ≤ 38 := by
        by_contra! a'
        rify at b a'
        nlinarith
      let t := Nat.nth (λ i ↦ W i = 0) (n-1)
      have ht : t+1=a n := rfl
      have hl : 38 ≤ (P 9).length := by decide +kernel
      have check : ∀ i < 38, (P 9).getD i 0 = 0 →
          100*(i+1) < 293*((P 9).take (i+1)).count 0 := by decide +kernel
      have e := check t (by omega) (by rw [← we 9 t (by omega)]; exact Nat.nth_mem_of_infinite zi _)
      rw [ht, ← ce 9 _ (by omega), pos n hn] at e
      rify at e
      nlinarith
    have : (12:ℝ) < n := by exact_mod_cast Nat.lt_of_not_le b
    linarith
  have e : Z (a n) ≤ a n := Nat.count_le _
  rw [pos n hn] at e
  rify at e
  nlinarith

end
end OMA.S_oeis_a288695

open OMA.S_oeis_a288695 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288695.main := by
  refine ⟨m,mb,?_,br⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall λ n ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (12:ℝ))
  filter_upwards [eventually_ge_atTop 1] with n h
  have hp : (0:ℝ) < n := by exact_mod_cast h
  rw [Real.norm_eq_abs,show (a n : ℝ) / n - m = (a n - m*n) / n by field_simp,
    abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (near n h) hp.le
