import OMAStatements.S_oeis_a288258

namespace OMA.S_oeis_a288258

open Filter Topology List
open _root_.Nat renaming cast_nonneg → cN, le_induction → li
open _root_.List renaming length_append → la, count_append → ca

lemma sc (u : List ℕ) : ∀ w, step (u ++ 1 :: w) = step u ++ step (1 :: w) := by
  intro w
  induction u using step.induct <;> simp_all [step]
  rename_i x l _ _ _
  cases l <;> simp_all [step]

def Y : ℕ → List ℕ
  | 0 => [1,0]
  | n+1 => step (Y n)

def A : ℕ → List ℕ
  | 0 => [1,0,0,0,0]
  | n+1 => step (A n)

lemma sy n : ∃ w, Y n = 1::w := by
  induction n with
  | zero => exact ⟨[0],rfl⟩
  | succ n ih => rw [Y,ih.choose_spec];simp [step]

lemma sa n : ∃ w, A n = 1::w := by
  induction n with
  | zero => exact ⟨[0,0,0,0],rfl⟩
  | succ n ih => rw [A,ih.choose_spec];simp [step]

lemma cut s n : step (s ++ Y n) = step s ++ step (Y n) := by rw [(sy n).choose_spec,sc]

lemma ax n : A (n+1) = A n ++ Y (n+1) ++ Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (A (n+1)) = step (A n) ++ step (Y (n+1)) ++ step (Y n)
    rw [ih,cut,cut]

lemma ys n : Y (n+3) = A (n+1) ++ (A n ++ Y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (Y (n+3)) = step (A (n+1)) ++ (step (A n) ++ step (Y n))
    rw [ih,(sa n).choose_spec,cons_append,sc,← cons_append,cut]

lemma link n : iter (n+1) = iter n ++ Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (iter (n+1)) = step (iter n) ++ step (Y n)
    rw [ih,cut]

lemma lim3 (s) : (step s).length ≤ 3*s.length := by
  induction s using step.induct <;> simp_all [step] <;> omega

lemma sz n : 4*2^n ≤ (A n).length ∧ 2*2^n ≤ (Y n).length ∧
    4*2^n ≤ (Y (n+1)).length ∧ 8*2^n ≤ (Y (n+2)).length ∧ 2*2^n ≤ (iter n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 4*2^(n+1) ≤ (A (n+1)).length ∧ 2*2^(n+1) ≤ (Y (n+1)).length ∧
      4*2^(n+1) ≤ (Y (n+2)).length ∧ 8*2^(n+1) ≤ (Y (n+3)).length ∧ 2*2^(n+1) ≤ (iter (n+1)).length
    rw [ys,ax,link,pow_succ]
    simp only [la]
    omega

lemma iS (n) : iter n <+: iter (n+1) := ⟨Y n,(link n).symm⟩

lemma ip {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using li with
  | base => exact prefix_refl _
  | succ n _ ih => exact ih.trans (iS n)

lemma il (n : ℕ) : n + 2 ≤ (iter n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [link,la]
    have := (sz n).2.1
    have : 0 < 2^n := by positivity
    omega

lemma gpD {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [getD_append _ _ _ _ hi]

lemma we (m i : ℕ) (hi : i < (iter m).length) : W i = (iter m).getD i 0 := by
  unfold W
  rcases le_total (i + 1) m with h | h
  · exact gpD (ip h) (by have := il (i + 1); omega)
  · exact (gpD (ip h) hi).symm

/-! ### The Perron root -/

lemma μe : ∃ x : ℝ, 2.1303 ≤ x ∧ x ≤ 2.1304 ∧ x ^ 3 - x ^ 2 - x - 3 = 0 := by
  have hc : ContinuousOn (λ x : ℝ => x ^ 3 - x ^ 2 - x - 3) (Set.Icc 2.1303 2.1304) := by
    fun_prop
  have h := intermediate_value_Icc (show (2.1303 : ℝ) ≤ 2.1304 by norm_num) hc
  have ⟨x, ⟨hx1, hx2⟩, hx⟩ := @h 0 (by constructor <;> norm_num)
  exact ⟨x, hx1, hx2, hx⟩

/-- The Perron root of the block recurrence, 2.13039... -/
noncomputable def μ : ℝ := Classical.choose μe

lemma μs : 2.1303 ≤ μ ∧ μ ≤ 2.1304 ∧ μ ^ 3 - μ ^ 2 - μ - 3 = 0 :=
  Classical.choose_spec μe

/-- The limiting number of letters 0 per letter 1. -/
noncomputable def cc : ℝ := (μ ^ 2 + 1) / 2

lemma cb : 2.76908 ≤ cc ∧ cc ≤ 2.76931 := by
  obtain ⟨h1, h2, -⟩ := μs
  unfold cc
  constructor <;> nlinarith

noncomputable def m : ℝ := (1 + cc) / cc

lemma mb : 1.3611 ≤ m ∧ m ≤ 1.3612 := by
  have ⟨hc1, hc2⟩ := cb
  have hc : 0 < cc := by linarith
  unfold m
  constructor <;> field_simp <;> linarith

noncomputable section
def gL (s : List ℕ) : ℝ := s.length - m*s.count 0

lemma ga (s t : List ℕ) : gL (s++t) = gL s + gL t := by
  simp only [gL,la,ca]
  push_cast
  ring

def X n := gL (Y n)
def U n := gL (A n)
def F n := gL (iter n)
def b := μ^2-μ-1

lemma up n : U (n+1) = U n + X (n+1) + X n := by rw [U,ax,ga,ga];rfl
lemma xx n : X (n+3) = U (n+1)+U n+X n := by rw [X,ys,ga,ga,← add_assoc];rfl
lemma fp n : F (n+1) = F n + X n := by rw [F,link,ga];rfl

lemma init : X 0 = 2-m ∧ X 1 = 4-3*m ∧ X 2 = 2*X 1 ∧ X 3 = 18-13*m := by
  have e : Y 2 = [1,0,0,0,0,1,0,0] := rfl
  have f : Y 3 = A 1 ++ (A 0 ++ Y 0) := ys 0
  unfold X
  rw [f,e]
  norm_num [A,Y,step,gL,show step [0] = [0] from rfl];ring_nf;simp

lemma tri n : X (n+4) = X (n+3)+X (n+2)+3*X (n+1) := by
  have t : X (n+4) = U (n+2)+U (n+1)+X (n+1) := xx (n+1)
  linarith [xx n,up n,up (n+1)]

lemma relation n : X (n+3)+(μ-1)*X (n+2)+b*X (n+1)=0 := by
  have e := μs.2.2
  induction n with
  | zero =>
    obtain ⟨-,h,j,k⟩ := init
    change X 3+(μ-1)*X 2+b*X 1=0
    rw [k,j,h,b,m]
    have p : 0 < cc := by linarith [cb.1]
    field_simp
    unfold cc
    linear_combination (μ+2)/2*e
  | succ n ih =>
    change X (n+4)+(μ-1)*X (n+3)+b*X (n+2)=0
    rw [tri]
    unfold b at ih ⊢
    linear_combination μ*ih-X (n+1)*e

def Q n := X (n+2)^2+(μ-1)*X (n+2)*X (n+1)+b*X (n+1)^2

lemma qb n : Q n ≤ 0.5*2^n := by
  obtain ⟨a,c,-⟩ := μs
  have lo : 0 ≤ b := by unfold b;nlinarith
  have hi : b ≤ 1.5 := by unfold b;nlinarith
  induction n with
  | zero =>
    have h : Q 0 = (4+2*(μ-1)+b)*X 1^2 := by
      rw [Q,init.2.2.1]
      ring
    have j : X 1^2 ≤ 0.06 := by
      rw [init.2.1]
      obtain ⟨u,v⟩ := mb
      nlinarith
    rw [h,pow_zero]
    nlinarith [mul_le_mul (by linarith : 4+2*(μ-1)+b ≤ 8) j (sq_nonneg _) (by norm_num)]
  | succ n ih =>
    have h : Q (n+1) = b*Q n := by
      rw [Q,Q]
      linear_combination (X (n+3)-b*X (n+1)) * relation n
    rw [h,pow_succ]
    nlinarith [show (0:ℝ) ≤ 2^n by positivity]

lemma yb n : X (n+1)^2 ≤ 2^n := by
  cases n with
  | zero =>
    rw [init.2.1,pow_zero]
    obtain ⟨a,c⟩ := mb
    nlinarith
  | succ n =>
    have h := qb n
    unfold Q at h
    have v : 0 ≤ 2*b-(μ-1)^2 := by unfold b;nlinarith [μs.1,μs.2.1]
    change X (n+2)^2 ≤ 2^(n+1)
    rw [pow_succ (2:ℝ) n]
    nlinarith [sq_nonneg (X (n+2)+(μ-1)*X (n+1)), mul_nonneg v (sq_nonneg (X (n+1))),
      show (0:ℝ) ≤ 2^n by positivity]

lemma yb0 n : X n^2 ≤ 4*2^n := by
  cases n with
  | zero =>
    rw [init.1,pow_zero]
    obtain ⟨a,c⟩ := mb
    nlinarith
  | succ n => rw [pow_succ (2:ℝ) n];nlinarith [yb n]

lemma mix (x y z : ℝ) : ((x-y-2*z)/2)^2 ≤ x^2+y^2+2*z^2 := by
  nlinarith [sq_nonneg (x+y),sq_nonneg (x-y+2*z)]

lemma caps n : U n^2 ≤ 13*2^n ∧ (U n+X (n+1))^2 ≤ 13*2^n := by
  have e : X (n+3)=2*U n+X (n+1)+2*X n := by linarith [xx n,up n]
  have u : X (n+3)^2 ≤ 2^(n+2) := yb (n+2)
  rw [pow_add] at u
  constructor
  · rw [show U n = (X (n+3)-X (n+1)-2*X n)/2 by linarith]
    exact (mix _ _ _).trans (by linarith [yb n,yb0 n])
  rw [show U n+X (n+1) = (X (n+3)- -X (n+1)-2*X n)/2 by linarith]
  refine (mix _ _ _).trans ?_
  rw [neg_sq]
  linarith [yb n,yb0 n]

lemma fc n : F n^2 ≤ 18*2^n := by
  have e : 2*F n = U n - X n + (1-m) := by
    induction n with
    | zero => norm_num [F,U,X,iter,A,Y,gL];ring
    | succ n ih => rw [fp,up];linarith
  have v : ((1-m)) ^ 2 ≤ (1:ℝ) := by obtain ⟨l,u⟩ := mb;nlinarith
  have j : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [show F n=(U n-X n+((1-m)))/2 by linarith]
  nlinarith [(caps n).1,yb0 n,sq_nonneg (U n+X n-((1-m))),sq_nonneg (X n+((1-m)))]

def B (s : List ℕ) := ∀ i : ℕ, gL (s.take i)^2 ≤ 196*(i : ℝ)

lemma short {s : List ℕ} (h : s.length ≤ 8) : B s := by
  intro i
  have k : ((s.take i).length:ℝ) ≤ i := by exact_mod_cast (show (s.take i).length ≤ i by simp)
  have j : ((s.take i).length:ℝ) ≤ 8 := by exact_mod_cast (show (s.take i).length ≤ 8 by simp;omega)
  have l : (((s.take i).count 0):ℝ) ≤ (s.take i).length := by exact_mod_cast count_le_length
  have z := cN (α := ℝ) ((s.take i).count 0)
  have e : |gL (s.take i)| ≤ 3*(s.take i).length := by
    rw [abs_le,gL]
    obtain ⟨u,v⟩ := mb
    constructor <;> nlinarith
  have := sq_le_sq.mpr (e.trans (le_abs_self _))
  nlinarith

lemma glue {s t : List ℕ} (u : B s) (v : B t)
    (h : gL s^2 ≤ 12*(s.length:ℝ)) (k : t.length ≤ 3*s.length) : B (s++t) := by
  intro i
  rcases le_total i s.length with hi|hi
  · rw [take_append_of_le_length hi]
    exact u i
  rw [take_append,take_of_length_le hi,ga]
  have z : gL (t.take (i-s.length))^2 ≤ 196 * (t.length:ℝ) := by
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

lemma ua n : gL (A n)^2 ≤ 12*((A n).length:ℝ) := by
  have h := (sz n).1
  rify at h
  change U n^2 ≤ _
  linarith [(caps n).1,show (0:ℝ) ≤ 2^n by positivity]

lemma allB n : B (A n) ∧ B (Y n) ∧ B (Y (n+1)) ∧ B (Y (n+2)) ∧ B (iter n) := by
  induction n with
  | zero =>
    refine ⟨short ?_,short ?_,short ?_,short ?_,short ?_⟩ <;> decide
  | succ n ih =>
    obtain ⟨a,y,h,j,t⟩ := ih
    have k : (A (n+1)).length ≤ 3*(A n).length := lim3 (A n)
    rw [ax,la,la] at k
    have r := glue a h (ua n) (by omega)
    have l : gL (A n ++ Y (n+1))^2 ≤ 12*((A n ++ Y (n+1)).length:ℝ) := by
      rw [ga,la,Nat.cast_add]
      change (U n+X (n+1))^2 ≤ _
      have w := (sz n).1
      rify at w
      linarith [(caps n).2,cN (α := ℝ) (Y (n+1)).length,show (0:ℝ) ≤ 2^n by positivity]
    have ap : B (A (n+1)) := by rw [ax];exact glue r y l (by rw [la];omega)
    refine ⟨ap,h,j,?_,?_⟩
    · change B (Y (n+3))
      rw [ys]
      exact glue ap (glue a y (ua n) (by omega)) (ua (n+1)) (by rw [ax,la,la,la];omega)
    rw [link]
    refine glue t y ?_ ?_
    · have v := (sz n).2.2.2.2
      rify at v
      change F n^2 ≤ _
      linarith [fc n,show (0:ℝ) ≤ 2^n by positivity]
    have v : (iter (n+1)).length ≤ 3*(iter n).length := lim3 _
    rw [link,la] at v
    omega

def Z (N : ℕ) := Nat.count (λ i ↦ W i = 0) N

lemma ce (n N : ℕ) (hN : N ≤ (iter n).length) :
    Z N = ((iter n).take N).count 0 := by
  induction N with
  | zero => simp [Z]
  | succ N ih =>
    have hl : N < (iter n).length := hN
    have hw : W N = (iter n)[N] := by rw [we n N hl,getD_eq_getElem _ _ hl]
    rw [show Z (N+1) = Z N + if W N = 0 then 1 else 0 from Nat.count_succ _ _,
      ih hl.le,take_add_one,getElem?_eq_getElem hl,ca,hw]
    simp [count_singleton]

lemma close (N : ℕ) : ((N:ℝ)-m*Z N)^2 ≤ 196*N := by
  have t : N ≤ (iter N).length := by have := il N;omega
  have h := (allB N).2.2.2.2 N
  rwa [gL,length_take,min_eq_left t,← ce N N t] at h

lemma far (N : ℕ) (h : 6664 < N) : |(N:ℝ)-m*Z N| < N/5 := by
  have p : (6664:ℝ) < N := by exact_mod_cast h
  rw [abs_lt]
  constructor <;> nlinarith [close N]

lemma zi : (Set.ofPred (λ i ↦ W i = 0)).Infinite := by
  intro hf
  let t := hf.toFinset.card
  let N := 5*t+6665
  have h : Z N ≤ t := Nat.count_le_card (p := λ i ↦ W i = 0) hf _
  have k := (abs_lt.mp (far N (by unfold N;omega))).2
  have j : (N:ℝ) = 5*t+6665 := by simp [N]
  rify at h
  nlinarith [mb.2,cN (α := ℝ) (Z N)]

lemma pos (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n :=
  (Nat.count_nth_succ_of_infinite zi (n-1)).trans (Nat.sub_add_cancel hn)

lemma i11 : (iter 11).length = 6664 := by decide +kernel

def ck : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 23611 * (z + 1)) && ck l (t + 1) (z + 1)
    else ck l (t + 1) z

lemma cS : ∀ (L : List ℕ) (t z : ℕ), ck L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 23611 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil => simp
  | cons x l ih =>
    intro t z h i hi hx
    by_cases e : x = 0 <;> simp [ck,e] at h <;> rcases i with _|i <;>
      simp [e,take_succ_cons] at hi hx ⊢
    · exact h.1
    · have := ih (t+1) (z+1) h.2 i hi hx
      omega
    · have := ih (t+1) z h i hi hx
      omega

lemma ci : ck (iter 11) 0 0 = true := by decide +kernel

lemma br (n : ℕ) (hn : 1 ≤ n) :
    -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show m - (a n : ℝ) / n = (m * n - a n) / n by field_simp,
    lt_div_iff₀ hp, div_lt_iff₀ hp]
  rcases le_or_gt (a n) 6664 with ha | ha
  · have ⟨hm1, hm2⟩ := mb
    let t := Nat.nth (λ i ↦ W i = 0) (n - 1)
    have ht : t+1=a n := rfl
    have hlen := i11
    have hc := cS (iter 11) 0 0 ci t (by omega)
      (by rw [← we 11 t (by omega)];exact Nat.nth_mem_of_infinite zi _)
    simp only [zero_add,← ce 11 (a n) (by omega),ht,pos n hn] at hc
    have r : Z (a n) ≤ a n := Nat.count_le _
    rw [pos n hn] at r
    rify at hc r
    have i := mul_le_mul_of_nonneg_right hm1 hp.le
    have j := mul_le_mul_of_nonneg_right hm2 hp.le
    constructor <;> linarith only [i,j,hp,hc,r]
  · have hm := mul_le_mul_of_nonneg_right mb.2 hp.le
    have h := far _ ha
    rw [pos n hn,abs_lt] at h
    constructor <;> linarith

end
end OMA.S_oeis_a288258

open OMA.S_oeis_a288258 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a288258.main := by
  obtain ⟨l,u⟩ := mb
  refine ⟨m,⟨by linarith,by linarith⟩,?_,br⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (980:ℝ)).sqrt
  rw [Real.sqrt_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall λ n ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n h
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have ha : (a n:ℝ) ≤ 5*n := (div_le_iff₀ hp).mp (by linarith [(br n h).1])
  have k := close (a n)
  rw [pos n h] at k
  rw [Real.norm_eq_abs,show (a n:ℝ) / n - m = (a n - m*n) / n by field_simp]
  apply Real.abs_le_sqrt
  field_simp
  nlinarith
