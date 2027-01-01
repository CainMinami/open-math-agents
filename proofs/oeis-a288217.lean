import OMAStatements.S_oeis_a288217

namespace OMA.S_oeis_a288217


open Filter Topology List
open _root_.Nat renaming cast_nonneg → cN, le_induction → li
open _root_.List renaming length_append → la, count_append → ca


lemma sc (u : List ℕ) : ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w := by
  intro w
  induction u using step.induct <;> simp_all [step]
  rename_i x l _ _ _
  cases l <;> simp_all [step]

open Function renaming iterate_succ_apply → iF, iterate_succ_apply' → iB

def tk (k : ℕ) := replicate k 0 ++ [1,0]
def Y (n k : ℕ) := step^[n] (tk k)

lemma cat (n k : ℕ) (hk : k ≤ 4) (w : List ℕ) :
    step^[n] (tk k ++ w) = Y n k ++ step^[n] w := by
  unfold Y
  induction n generalizing k w with
  | zero => rfl
  | succ n ih =>
    have e : step (tk k ++ w) = step (tk k) ++ step w := by
      unfold tk
      rw [append_assoc]
      exact sc _ _
    rw [iF,iF,iF,e]
    interval_cases k <;>
      simp only [show step (tk 0)=tk 1 from rfl,show step (tk 1)=tk 2 from rfl,
        show step (tk 2)=tk 0 ++ tk 3 from rfl,show step (tk 3)=tk 0 ++ tk 4 from rfl,
        show step (tk 4)=tk 0 ++ (tk 2 ++ tk 3) from rfl,append_assoc,
        ih 0 (by decide),ih 1 (by decide),ih 2 (by decide),ih 3 (by decide),ih 4 (by decide)]

lemma s0 n : Y (n+1) 0 = Y n 1 := rfl
lemma s1 n : Y (n+1) 1 = Y n 2 := rfl
lemma s2 n : Y (n+1) 2 = Y n 0 ++ Y n 3 := cat n 0 (by decide) (tk 3)
lemma s3 n : Y (n+1) 3 = Y n 0 ++ Y n 4 := cat n 0 (by decide) (tk 4)
lemma s4 n : Y (n+1) 4 = Y n 0 ++ (Y n 2 ++ Y n 3) := by
  change step^[n] (tk 0 ++ (tk 2 ++ tk 3)) = _
  rw [cat _ _ (by decide),cat _ _ (by decide)]
  rfl

lemma plus n k : 1 ≤ (Y n k).length := by
  have h (s : List ℕ) : s.length ≤ (step s).length := by
    induction s using step.induct <;> simp_all [step] <;> omega
  induction n with
  | zero => simp [Y,tk]
  | succ n ih => exact ih.trans (by unfold Y;rw [iB];apply h)

/-- A prefix growing along a fixed residue class of iterates. -/
def P (n : ℕ) := Y (3*n+2) 0

lemma gain n : P (n+1) = P n ++ Y (3*n+2) 3 := by
  unfold P
  rw [show 3*(n+1)+2=3*n+2+3 by omega,s0,s1,s2]

lemma pP {m n : ℕ} (h : m ≤ n) : P m <+: P n := by
  induction n,h using li with
  | base => exact prefix_refl _
  | succ n _ ih => rw [gain];exact ih.trans (prefix_append _ _)

lemma pL n : n < (P n).length := by
  induction n with
  | zero => exact plus _ _
  | succ n ih => rw [gain,la];have := plus (3*n+2) 3;omega

lemma ip n : P n <+: iter (3*(n+1)) := by
  have h (j) : iter j = step^[j] [0,0] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter,ih,iB]
  rw [h,show 3*(n+1)=3*n+2+1 by omega,iF]
  change P n <+: step^[3*n+2] (tk 0 ++ [0,0])
  rw [cat _ _ (by decide)]
  exact prefix_append _ _

lemma gpD {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma we (n i : ℕ) (hi : i < (P n).length) : W i = (P n).getD i 0 := by
  unfold W
  rw [← gpD (ip i) (pL i)]
  rcases le_total i n with h | h
  · exact gpD (pP h) (pL i)
  · exact (gpD (pP h) hi).symm

lemma φe : ∃ x : ℝ, 1.618 ≤ x ∧ x ≤ 1.6181 ∧ x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (λ x : ℝ => x ^ 2 - x - 1) (Set.Icc 1.618 1.6181) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.618 : ℝ) ≤ 1.6181 by norm_num) hc
  have ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The golden ratio, the Perron root of the token morphism. -/
noncomputable def φ : ℝ := Classical.choose φe

lemma φs : 1.618 ≤ φ ∧ φ ≤ 1.6181 ∧ φ ^ 2 - φ - 1 = 0 :=
  Classical.choose_spec φe

noncomputable section
def m := 3-φ
lemma mb : 1.38 ≤ m ∧ m < 1.39 := by
  unfold m
  constructor <;> linarith [φs.1,φs.2.1]

def gL (s : List ℕ) : ℝ := s.length - m * s.count 0

lemma ga (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL,ca,la]
  push_cast
  ring

/-- After the first pass the discrepancy contracts by a fixed factor. -/
lemma rel n : ∀ k ≤ 4, gL (Y (n+2) k) = (1-φ)*gL (Y (n+1) k) := by
  induction n with
  | zero =>
    intro k hk
    interval_cases k <;>
      norm_num [gL,Y,tk,replicate_succ,iF,step,m] <;> nlinarith [φs.2.2]
  | succ n ih =>
    have go (a b : ℕ) (h : ∀ k ≤ 4, gL (Y a k)=(1-φ)*gL (Y b k)) :
        ∀ k ≤ 4, gL (Y (a+1) k)=(1-φ)*gL (Y (b+1) k) := by
      intro k hk
      interval_cases k <;> simp only [s0,s1,s2,s3,s4,ga] <;>
        linarith only [h 0 (by decide),h 1 (by decide),h 2 (by decide),
          h 3 (by decide),h 4 (by decide)]
    exact go (n+2) (n+1) ih

lemma bound n k (h : k ≤ 4) : |gL (Y n k)| ≤ 0.62^n := by
  induction n with
  | zero =>
    interval_cases k <;> rw [abs_le] <;> norm_num [gL,Y,tk,replicate_succ,m] <;>
      constructor <;> linarith [φs.1,φs.2.1]
  | succ n ih =>
    cases n with
    | zero =>
      interval_cases k <;> rw [abs_le] <;> norm_num [gL,Y,tk,replicate_succ,iF,step,m] <;>
        constructor <;> linarith [φs.1,φs.2.1]
    | succ n =>
      rw [rel n k h,abs_mul,pow_succ']
      exact mul_le_mul (by rw [abs_le];constructor <;> linarith [φs.1,φs.2.1])
        ih (abs_nonneg _) (by norm_num)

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

lemma pre n : ∀ k ≤ 4, Bd (Y n k) (12-6*0.62^n) := by
  induction n with
  | zero =>
    intro k hk i
    refine (small _ i).trans ?_
    norm_num [Y,tk]
    linarith [show (k:ℝ) ≤ 4 by exact_mod_cast hk]
  | succ n ih =>
    have p : (0:ℝ) ≤ 0.62^n := by positivity
    have q : (12:ℝ)-6*0.62^n ≤ 12-6*0.62^(n+1) := by rw [pow_succ];linarith
    have a := ih 0 (by decide)
    have b := ih 2 (by decide)
    have c := ih 3 (by decide)
    have d := bound n 0 (by decide)
    have e := bound n 2 (by decide)
    intro k hk
    interval_cases k
    · rw [s0];exact λ i ↦ (ih 1 (by decide) i).trans q
    · rw [s1];exact λ i ↦ (b i).trans q
    · rw [s2];exact jb a c q (by rw [pow_succ];linarith)
    · rw [s3];exact jb a (ih 4 (by decide)) q (by rw [pow_succ];linarith)
    · rw [s4]
      have j : Bd (Y n 2 ++ Y n 3) (12-5*0.62^n) := jb b c (by linarith) (by linarith)
      exact jb a j q (by rw [pow_succ];linarith)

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
  have v := pre (3*N+2) 0 (by decide) N
  have u : |gL ((P N).take N)| ≤ 12 :=
    v.trans (by linarith [show (0:ℝ) ≤ 0.62^(3*N+2) by positivity])
  rwa [gL,length_take,min_eq_left h,← ce N N h] at u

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
      have hl : 38 ≤ (P 2).length := by decide +kernel
      have check : ∀ i < 38, (P 2).getD i 0 = 0 →
          100*(i+1) < 238*((P 2).take (i+1)).count 0 := by decide +kernel
      have e := check t (by omega) (by rw [← we 2 t (by omega)]; exact Nat.nth_mem_of_infinite zi _)
      rw [ht, ← ce 2 _ (by omega), pos n hn] at e
      rify at e
      linarith only [e,mul_le_mul_of_nonneg_right l hp.le]
    have : (12:ℝ) < n := by exact_mod_cast Nat.lt_of_not_le b
    linarith
  have e : Z (a n) ≤ a n := Nat.count_le _
  rw [pos n hn] at e
  rify at e
  linarith only [e,mul_lt_mul_of_pos_right u hp,hp]

end
end OMA.S_oeis_a288217

open OMA.S_oeis_a288217 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288217.main := by
  refine ⟨m,mb,?_,br⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall λ n ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (12:ℝ))
  filter_upwards [eventually_ge_atTop 1] with n h
  have hp : (0:ℝ) < n := by exact_mod_cast h
  rw [Real.norm_eq_abs,show (a n : ℝ) / n - m = (a n - m*n) / n by field_simp,
    abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (near n h) hp.le
