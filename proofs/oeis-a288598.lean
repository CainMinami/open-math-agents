import OMAStatements.S_oeis_a288598

namespace OMA.S_oeis_a288598


open Filter Topology List
open _root_.Nat renaming cast_nonneg → cN, le_induction → li
open _root_.List renaming length_append → la, count_append → ca


/-! ### One pass -/

lemma sc (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  intro w
  induction u using step.induct <;> simp_all [step]
  rename_i x l _ _ _
  cases l <;> simp_all [step]

/-- Cut the iterate into two kinds of blocks. Both begin with 1, so
the substitution respects concatenation at the block boundaries. -/
def Y : ℕ → List ℕ
  | 0 => [1,0]
  | n+1 => step (Y n)

def A : ℕ → List ℕ
  | 0 => [1,0,0,0,0]
  | n+1 => step (A n)

lemma start (n) : ∃ w, Y n = 1 :: w := by
  induction n with
  | zero => exact ⟨[0],rfl⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    rw [Y,h]
    rcases w with _|⟨_|a,l⟩ <;> simp [step]

lemma cut (s : List ℕ) (n) : step (s ++ Y n) = step s ++ step (Y n) := by
  rw [(start n).choose_spec,sc]

lemma ys (n) : Y (n+2) = A n ++ Y n ++ [1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (Y (n+2)) = step (A n) ++ step (Y n) ++ [1]
    rw [ih, sc, cut]
    rfl

lemma ax (n) : A (n+1) = A n ++ Y n ++ Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (A (n+1)) = step (A n) ++ step (Y n) ++ step (Y n)
    rw [ih, cut, cut]

def P (n : ℕ) := 0 :: Y n

lemma iP (n) : iter (n+1) = P n ++ [1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (iter (n+1)) = (0 :: step (Y n)) ++ [1]
    rw [ih,sc,P,(start n).choose_spec]
    rfl

lemma subA (n) : Y (n+1) <+: A n := by
  cases n with
  | zero => exact ⟨[0],rfl⟩
  | succ n =>
    rw [ys,ax]
    obtain ⟨t,h⟩ := start n
    exact ⟨t,by simp [h,append_assoc]⟩

lemma gain (n) : Y n <+: Y (n+1) ∧ (Y n).length < (Y (n+1)).length := by
  cases n with
  | zero => exact ⟨⟨[0,0],rfl⟩,by decide⟩
  | succ n =>
    rw [ys]
    exact ⟨(subA n).trans ((prefix_append _ _).trans (prefix_append _ _)), by
      have := (subA n).length_le
      simp only [la,length_singleton]
      omega⟩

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
  rw [W, iP, getD_append _ _ _ _ (pL i)]
  rcases le_total i n with h|h
  · exact gpD (pP h) (pL i)
  · exact (gpD (pP h) hi).symm

lemma μe : ∃ x : ℝ, 1.8392 ≤ x ∧ x ≤ 1.8393 ∧ x ^ 3 - x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (λ x : ℝ => x ^ 3 - x ^ 2 - x - 1) (Set.Icc 1.8392 1.8393) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.8392 : ℝ) ≤ 1.8393 by norm_num) hc
  have ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the word recurrence, the tribonacci constant 1.83928... -/
noncomputable def μ : ℝ := Classical.choose μe

lemma μs : 1.8392 ≤ μ ∧ μ ≤ 1.8393 ∧ μ ^ 3 - μ ^ 2 - μ - 1 = 0 :=
  Classical.choose_spec μe

noncomputable section
def m : ℝ := 1+μ
lemma mb : 2.8392 ≤ m ∧ m ≤ 2.8393 := by
  obtain ⟨a,b,-⟩ := μs
  unfold m
  constructor <;> linarith

def gL (s : List ℕ) : ℝ := s.length - m * s.count 1

lemma ga (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL,ca,la]
  push_cast
  ring

def X (n) := gL (Y n)

lemma xa n : gL (A n) = X (n+2) - X n + μ := by
  rw [X,ys,ga,ga,X]
  have e : gL [1] = -μ := by norm_num [gL,m]
  rw [e]
  ring

lemma addX n : X (n+3) = X (n+2) + X (n+1) + X n := by
  have e := xa (n+1)
  rw [ax,ga,ga,xa] at e
  change X (n+2) - X n + μ + X n + X n = X (n+3) - X (n+1) + μ at e
  linarith

lemma x0 : X 0 = 1-μ := by norm_num [X,gL,Y,m];ring
lemma x1 : X 1 = 3-μ := by norm_num [X,gL,Y,m,step];ring
lemma x2 : X 2 = 5-3*μ := by norm_num [X,gL,Y,m,step];ring

def b : ℝ := μ^2-μ-1

lemma rel n : X (n+2)+(μ-1)*X (n+1)+b*X n=0 := by
  have e := μs.2.2
  induction n with
  | zero =>
    rw [x2,x1,x0,b]
    linear_combination -e
  | succ n ih =>
    change X (n+3)+(μ-1)*X (n+2)+b*X (n+1)=0
    rw [addX]
    unfold b at ih ⊢
    linear_combination μ*ih - X n*e

/-- A positive quadratic form contracts by a factor b at each step. -/
def Q (n) := X (n+1)^2+(μ-1)*X (n+1)*X n+b*X n^2

lemma qb (n) : Q n ≤ 1 := by
  obtain ⟨a,c,e⟩ := μs
  have lo : 0 ≤ b := by unfold b;nlinarith
  have hi : b ≤ 1 := by unfold b;nlinarith
  induction n with
  | zero =>
    have h : Q 0 = 4+2*μ-2*μ^2 := by
      rw [Q,x1,x0,b]
      linear_combination (μ-1)*e
    rw [h]
    nlinarith
  | succ n ih =>
    have h : Q (n+1) = b * Q n := by
      rw [Q,Q]
      linear_combination (X (n+2)-b*X n) * rel n
    rw [h]
    nlinarith

lemma bound n : |X n| ≤ 1.5 := by
  obtain ⟨a,c,-⟩ := μs
  rw [abs_le]
  cases n with
  | zero => rw [x0];constructor <;> linarith
  | succ n =>
    have h := qb n
    unfold Q at h
    have v : 0 ≤ 2*b - (μ-1)^2 := by unfold b;nlinarith
    have j : X (n+1)^2 ≤ 2 := by
      nlinarith [sq_nonneg (X (n+1)+(μ-1)*X n), mul_nonneg v (sq_nonneg (X n))]
    constructor <;> nlinarith

def B (s : List ℕ) := ∀ i : ℕ, gL (s.take i)^2 ≤ 144*(i : ℝ)

lemma short {s : List ℕ} (h : s.length ≤ 5) : B s := by
  intro i
  have k : ((s.take i).length:ℝ) ≤ i := by exact_mod_cast (show (s.take i).length ≤ i by simp)
  have j : ((s.take i).length:ℝ) ≤ 5 := by exact_mod_cast (show (s.take i).length ≤ 5 by simp;omega)
  have l : (((s.take i).count 1):ℝ) ≤ (s.take i).length := by exact_mod_cast count_le_length
  have z := cN (α := ℝ) ((s.take i).count 1)
  have e : |gL (s.take i)| ≤ 2*(s.take i).length := by
    rw [abs_le,gL]
    obtain ⟨u,v⟩ := mb
    constructor <;> nlinarith
  have := sq_le_sq.mpr (e.trans (le_abs_self _))
  nlinarith

lemma glue {s t : List ℕ} (u : B s) (v : B t)
    (h : gL s^2 ≤ 9*(s.length:ℝ)) (k : t.length ≤ 3*s.length) : B (s++t) := by
  intro i
  rcases le_total i s.length with hi|hi
  · rw [take_append_of_le_length hi]
    exact u i
  rw [take_append,take_of_length_le hi,ga]
  have z : gL (t.take (i-s.length))^2 ≤ 144 * (t.length:ℝ) := by
    have q := v (min (i-s.length) t.length)
    rw [show t.take (min (i-s.length) t.length) = t.take (i-s.length) by
      rcases le_total (i-s.length) t.length with h|h
      · rw [min_eq_left h]
      rw [min_eq_right h,take_length,take_of_length_le h]] at q
    exact q.trans (by gcongr;exact min_le_right _ _)
  have r := v (i-s.length)
  rw [Nat.cast_sub hi] at r
  rify at k
  nlinarith [sq_nonneg (7*gL s - gL (t.take (i-s.length))), cN (α := ℝ) s.length]

lemma subY (n) : (Y n).length ≤ (A n).length :=
  (gain n).2.le.trans (subA n).length_le

lemma a5 (n) : 5 ≤ (A n).length := by
  induction n with
  | zero => decide
  | succ n ih => rw [ax,la,la];omega

lemma both n : B (A n) ∧ B (Y n) ∧ B (Y (n+1)) := by
  induction n with
  | zero => exact ⟨short (by decide),short (by decide),short (by decide)⟩
  | succ n ih =>
    have a := a5 n
    have t : (5:ℝ) ≤ (A n).length := by exact_mod_cast a
    have j := subY n
    obtain ⟨l,u,-⟩ := μs
    have h := abs_le.mp (bound n)
    have k := abs_le.mp (bound (n+2))
    have r : gL (A n)^2 ≤ 9*((A n).length:ℝ) := by
      rw [xa]
      have b : |X (n+2)-X n+μ| ≤ 5 := by rw [abs_le];constructor <;> linarith
      nlinarith [sq_le_sq.mpr (b.trans (le_abs_self _))]
    have q : gL (A n++Y n)^2 ≤ 9*((A n++Y n).length:ℝ) := by
      rw [ga,xa,la,Nat.cast_add]
      change (X (n+2)-X n+μ+X n)^2 ≤ _
      have b : |X (n+2)-X n+μ+X n| ≤ 5 := by rw [abs_le];constructor <;> linarith
      nlinarith [sq_le_sq.mpr (b.trans (le_abs_self _)), cN (α := ℝ) (Y n).length]
    have p := glue ih.1 ih.2.1 r (by omega)
    rw [ax,ys]
    exact ⟨glue p ih.2.1 q (by rw [la];omega), ih.2.2,
      glue p (short (by decide)) q (by rw [la,length_singleton];omega)⟩

def Z (N : ℕ) := Nat.count (λ i ↦ W i = 1) N

lemma ce (n N : ℕ) (hN : N ≤ (P n).length) :
    Z N = ((P n).take N).count 1 := by
  induction N with
  | zero => simp [Z]
  | succ N ih =>
    have hl : N < (P n).length := hN
    have hw : W N = (P n)[N] := by rw [we n N hl,getD_eq_getElem _ _ hl]
    rw [show Z (N+1) = Z N + if W N = 1 then 1 else 0 from Nat.count_succ _ _,
      ih hl.le,take_add_one,getElem?_eq_getElem hl,ca,hw]
    simp [count_singleton]

lemma close (N : ℕ) : ((N:ℝ)-m*Z N)^2 ≤ 169*N := by
  cases N with
  | zero => simp [Z]
  | succ n =>
    have t := (pL (n+1)).le
    have h : n ≤ (Y (n+1)).length := by simpa [P] using t
    have k := (both n).2.2 n
    rw [ce _ _ t,P,take_succ_cons]
    simp only [gL,length_take,min_eq_left h] at k
    simp
    nlinarith [sq_nonneg ((n:ℝ)-m*((Y (n+1)).take n).count 1 - 12)]

lemma far (N : ℕ) (h : 6273 < N) : |(N:ℝ)-m*Z N| < N/5 := by
  have p : (6273:ℝ) < N := by exact_mod_cast h
  rw [abs_lt]
  constructor <;> nlinarith [close N]

lemma zi : (Set.ofPred (λ i ↦ W i = 1)).Infinite := by
  intro hf
  let t := hf.toFinset.card
  let N := 4*t+6274
  have h : Z N ≤ t := Nat.count_le_card (p := λ i ↦ W i = 1) hf _
  have k := (abs_lt.mp (far N (by unfold N;omega))).2
  have j : (N:ℝ) = 4*t+6274 := by simp [N]
  rify at h
  nlinarith [mb.2,cN (α := ℝ) (Z N)]

lemma pos (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n :=
  (Nat.count_nth_succ_of_infinite zi (n-1)).trans (Nat.sub_add_cancel hn)

lemma p13 : (P 13).length = 6273 := by decide +kernel

def ck : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, o =>
    if x = 1 then decide (18393 * (o + 1) < 10000 * (t + 1) ∧
      10000 * (t + 1) < 38392 * (o + 1)) && ck l (t + 1) (o + 1)
    else ck l (t + 1) o

lemma cS : ∀ (L : List ℕ) (t o : ℕ), ck L t o = true →
    ∀ i < L.length, L.getD i 0 = 1 →
      18393 * (o + (L.take (i + 1)).count 1) < 10000 * (t + i + 1) ∧
        10000 * (t + i + 1) < 38392 * (o + (L.take (i + 1)).count 1) := by
  intro L
  induction L with
  | nil => simp
  | cons x l ih =>
    intro t z h i hi hx
    by_cases e : x = 1 <;> simp [ck,e] at h <;> rcases i with _|i <;>
      simp [e,take_succ_cons] at hi hx ⊢
    · exact h.1
    · have := ih (t+1) (z+1) h.2 i hi hx
      omega
    · have := ih (t+1) z h i hi hx
      omega

lemma cw : ck (P 13) 0 0 = true := by decide +kernel

lemma br (n : ℕ) (hn : 1 ≤ n) :
    -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show m - (a n : ℝ) / n = (m * n - a n) / n by field_simp,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  rcases le_or_gt (a n) 6273 with ha | ha
  · have ⟨hm1, hm2⟩ := mb
    let t := Nat.nth (λ i ↦ W i = 1) (n - 1)
    have ht : t+1=a n := rfl
    have hlen := p13
    have hc := cS (P 13) 0 0 cw t (by omega)
      (by rw [← we 13 t (by omega)];exact Nat.nth_mem_of_infinite zi _)
    simp only [zero_add,← ce 13 (a n) (by omega),ht,pos n hn] at hc
    have ⟨l,r⟩ := hc
    rify at l r
    have i := mul_le_mul_of_nonneg_right hm1 hp.le
    have j := mul_le_mul_of_nonneg_right hm2 hp.le
    constructor <;> linarith only [i,j,l,r]
  · have hm := mul_le_mul_of_nonneg_right mb.2 hp.le
    have h := far _ ha
    rw [pos n hn,abs_lt] at h
    constructor <;> linarith

end
end OMA.S_oeis_a288598

open OMA.S_oeis_a288598 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288598.main := by
  obtain ⟨l,u⟩ := mb
  refine ⟨m,⟨by linarith,by linarith⟩,?_,br⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (676:ℝ)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall λ n ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n h
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have ha : (a n:ℝ) ≤ 4*n := (div_le_iff₀ hp).mp (by linarith [(br n h).1])
  have k := close (a n)
  rw [pos n h] at k
  rw [Real.norm_eq_abs,show (a n:ℝ) / n - m = (a n - m*n) / n by field_simp]
  apply Real.abs_le_sqrt
  field_simp
  nlinarith
