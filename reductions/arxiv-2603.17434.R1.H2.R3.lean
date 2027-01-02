import OMAReductions.R_arxiv_2603_17434_R1

/-!
# Discrete gaps between Chebyshev values

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/2603.17434
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2603.17434.R1.H2.R2.lean
-- Credit: @bigdegenenergy for the double-index strategy and recurrence

Let A and B be the sequences at c and y = c+d. The difference at
index j is strictly larger than jd A(j-1) and at most
jd B(j-1) - B(j-2) for j ≥ 2. Thus it cannot equal R A(j-1)
when c ≥ R(R-2)-1. This last unit of precision matters for stride
four, where c = x^4-4x^2+2 and R = x^2-1.

For stride m+2 take R = S_m(x) and c = S_(m+2)(x)-R. A collision
at that stride forces jd < R and (R-jd)(y-1)+1 < R(j-1)d.
For indices between strides, the larger base lies strictly between
the companion values. Both residual noncollision statements are open.
-/

namespace OMA.R_arxiv_2603_17434_R1_H2_R3
open Polynomial.Chebyshev

lemma positive_chain {c : ℤ} (hc : 2 ≤ c) {A : ℕ → ℤ}
    (a0 : A 0 = 1) (a1 : A 1 = c)
    (ra : ∀ i, A (i+2) = c*A (i+1) - A i) (i : ℕ) :
    0 < A i ∧ A i < A (i+1) := by
  induction i with
  | zero => simp only [Nat.zero_add]; omega
  | succ i ih =>
    rw [show i.succ+1 = i+2 by rfl, ra]
    constructor <;> nlinarith [ih.1, ih.2]

lemma base_gap {c y : ℤ} (hc : 2 ≤ c) (hy : c < y) {A B : ℕ → ℤ}
    (a0 : A 0 = 1) (a1 : A 1 = c)
    (ra : ∀ i, A (i+2) = c*A (i+1) - A i)
    (b0 : B 0 = 1) (b1 : B 1 = y)
    (rb : ∀ i, B (i+2) = y*B (i+1) - B i) (i : ℕ) :
    0 ≤ B i - A i ∧ B i - A i + B i ≤ B (i+1) - A (i+1) := by
  induction i with
  | zero => simp only [Nat.zero_add]; omega
  | succ i ih =>
    change 0 ≤ B (i+1) - A (i+1) ∧ _ ≤ B (i+2) - A (i+2)
    rw [ra, rb]
    have p := (positive_chain (by omega : 2 ≤ y) b0 b1 rb i).1
    have q := (positive_chain (by omega : 2 ≤ y) b0 b1 rb (i+1)).1
    have h : 0 ≤ B (i+1) - A (i+1) := by omega
    refine ⟨h,?_⟩
    linarith only [mul_nonneg (sub_nonneg.mpr hc) h,
      mul_nonneg (show 0 ≤ y-c-1 by omega) q.le,ih.2,p]

theorem increments {c y : ℤ} (hc : 2 ≤ c) (hy : c < y) {A B : ℕ → ℤ}
    (a0 : A 0 = 1) (a1 : A 1 = c)
    (ra : ∀ i, A (i+2) = c*A (i+1) - A i)
    (b0 : B 0 = 1) (b1 : B 1 = y)
    (rb : ∀ i, B (i+2) = y*B (i+1) - B i) (j : ℕ) :
    let d := y-c
    let L := fun i : ℕ => B (i+1) - A (i+1) - (i+1 : ℤ)*d*A i
    let U := fun i : ℕ => (i+1 : ℤ)*d*B i - (B (i+1) - A (i+1))
    0 ≤ L j ∧ L j < L (j+1) ∧ 0 ≤ U j ∧ U j + B j ≤ U (j+1) := by
  intro d L U
  have hd : 1 ≤ d := by dsimp [d]; omega
  have pos := positive_chain hc a0 a1 ra
  have pos' := positive_chain (by omega : 2 ≤ y) b0 b1 rb
  have g := base_gap hc hy a0 a1 ra b0 b1 rb
  induction j with
  | zero =>
    simp [L,U,ra 0,rb 0,a0,a1,b0,b1,d]
    constructor <;> linarith [show 1 ≤ (y-c)^2 from one_le_pow₀ (by omega) ]
  | succ j ih =>
    change 0 ≤ L (j+1) ∧ L (j+1) < L (j+2) ∧ 0 ≤ U (j+1) ∧ U (j+1) + B (j+1) ≤ U (j+2)
    have low : L (j+2) = c*L (j+1) - L j + d*(B (j+2)-A (j+2)+A j) := by
      dsimp [L,d]
      rw [ra (j+1), rb (j+1),ra j,rb j]
      ring1
    have up : U (j+2) = y*U (j+1) - U j + d*(B (j+2)-A (j+2)-B j) := by
      dsimp [U,d]
      rw [ra (j+1), rb (j+1),ra j,rb j]
      ring1
    obtain ⟨l0,l1,u0,u1⟩ := ih
    have bj := (pos' j).1
    have l : 0 ≤ L (j+1) := by omega
    have u : 0 ≤ U (j+1) := by omega
    refine ⟨l,?_,u,?_⟩
    · rw [low]
      have h : 0 ≤ B (j+2)-A (j+2)+A j := by linarith [(g (j+2)).1,(pos j).1]
      linarith only [l1,mul_nonneg (sub_nonneg.mpr hc) l,mul_nonneg (by omega : 0 ≤ d) h]
    · rw [up]
      have h : B (j+1) ≤ B (j+2)-A (j+2)-B j := by
        linarith only [(g j).1,(g j).2,(g (j+1)).2]
      have h' := (pos' (j+1)).1
      linarith only [u1,bj,h,mul_nonneg (by omega : 0 ≤ y-2) u,
        mul_nonneg (sub_nonneg.mpr hd) (h'.le.trans h)]

theorem possible_value {c y R : ℤ} (hc : 2 ≤ c) (hy : 2 ≤ y)
    (hr : 0 < R) {A B : ℕ → ℤ}
    (a0 : A 0 = 1) (a1 : A 1 = c)
    (ra : ∀ i, A (i+2) = c*A (i+1) - A i)
    (b0 : B 0 = 1) (b1 : B 1 = y)
    (rb : ∀ i, B (i+2) = y*B (i+1) - B i) (j : ℕ) :
    A (j+2) + R*A (j+1) = B (j+2) →
    let d := y-c
    0 < d ∧ ((j : ℤ)+2)*d < R ∧
      (R-((j : ℤ)+2)*d)*(y-1)+1 < R*(((j : ℤ)+1)*d) ∧ c+1 < R*(R-2) := by
  intro eq
  have ap := (positive_chain hc a0 a1 ra (j+1)).1
  have inc : A (j+2) < B (j+2) := by linarith [mul_pos hr ap]
  have lt : c < y := by
    rcases lt_trichotomy c y with h|h|h
    · exact h
    · have same (i : ℕ) : A i = B i := by
        induction i using Nat.twoStepInduction with
        | zero => omega
        | one => omega
        | more i ih ik => rw [ra,rb,h,ih,ik]
      exact False.elim (inc.ne (same _))
    · have := (base_gap hy h b0 b1 rb a0 a1 ra (j+2)).1
      omega
  let d := y-c
  have hd : 1 ≤ d := by dsimp [d]; omega
  have gap := increments hc lt a0 a1 ra b0 b1 rb j
  dsimp only at gap
  obtain ⟨hl,hl',hu,hu'⟩ := gap
  have k : ((j : ℤ)+2)*d < R := by
    refine lt_of_mul_lt_mul_right ?_ ap.le
    dsimp [d]
    push_cast at hl'
    linarith only [hl,hl',eq]
  let w := R-((j : ℤ)+2)*d
  have hw : 1 ≤ w := by dsimp [w]; omega
  have bp := (positive_chain hy b0 b1 rb j).1
  have top : w*B (j+1) + B j ≤ R*(B (j+1) - A (j+1)) := by
    dsimp [w,d]
    push_cast at hu'
    linarith only [hu,hu',eq]
  have prev : B (j+1) - A (j+1) ≤ (((j : ℤ)+1)*d)*B j := sub_nonneg.mp hu
  have strict : (y-1)*B j < B (j+1) := by
    cases j with
    | zero => simp only [Nat.zero_add,b0,b1,mul_one]; omega
    | succ i =>
      change (y-1)*B (i+1) < B (i+2)
      rw [rb]
      linarith only [(positive_chain hy b0 b1 rb i).2]
  have window : w*(y-1)+1 < R*(((j : ℤ)+1)*d) := by
    refine lt_of_mul_lt_mul_right ?_ bp.le
    linarith only [top,mul_le_mul_of_nonneg_left prev hr.le,
      mul_lt_mul_of_pos_left strict (show 0 < w by omega)]
  refine ⟨sub_pos.mpr lt,k,window,?_⟩
  have k' : ((j : ℤ)+1)*d ≤ R-2 := by linarith only [k,hd]
  linarith only [window,lt,mul_le_mul_of_nonneg_right hw (by omega : 0 ≤ y-1),
    mul_le_mul_of_nonneg_left k' hr.le]

lemma step (x : ℤ) (i : ℕ) :
    (S ℤ ((i+2 : ℕ) : ℤ)).eval x =
      x*(S ℤ ((i+1 : ℕ) : ℤ)).eval x - (S ℤ (i : ℤ)).eval x := by
  simp [S_add_two]

lemma stride {c y R : ℤ} (hc : 2 ≤ c) (hy : 2 ≤ y)
    (hr : 0 < R) (small : R < c) {V : ℕ → ℤ}
    (v0 : V 0 = 1) (v1 : V 1 = c+R)
    (rv : ∀ i, V (i+2) = c*V (i+1) - V i) {j : ℕ} (hj : 2 ≤ j) :
    (S ℤ (j : ℤ)).eval c < V j ∧ V j < 2*(S ℤ (j : ℤ)).eval c ∧
    (V j = (S ℤ (j : ℤ)).eval y →
    let d := y-c
    0 < d ∧ j*d < R ∧ (R-j*d)*(y-1)+1 < R*((j-1 : ℤ)*d) ∧ c+1 < R*(R-2)) := by
  let A := fun i : ℕ => (S ℤ (i : ℤ)).eval c
  let B := fun i : ℕ => (S ℤ (i : ℤ)).eval y
  have a0 : A 0 = 1 := by simp [A]
  have a1 : A 1 = c := by simp [A]
  have ra : ∀ i, A (i+2) = c*A (i+1) - A i := step c
  have form (i : ℕ) : V (i+1) = A (i+1) + R*A i := by
    induction i using Nat.twoStepInduction with
    | zero => change V 1 = A 1 + R*A 0; rw [v1,a0,a1,mul_one]
    | one =>
      change V 2 = A 2 + R*A 1
      rw [rv 0,ra 0]
      simp only [Nat.zero_add,v0,v1,a0,a1]
      ring1
    | more i ih ik =>
      rw [show i+2+1 = i+1+2 by rfl,rv,ik,ih,ra (i+1),ra i]
      ring1
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
  have pos := positive_chain hc a0 a1 ra
  have p := mul_pos hr (pos (i+1)).1
  have less : R*A (i+1) < A (i+2) := by
    rw [ra]
    linarith only [(pos i).2,
      mul_le_mul_of_nonneg_right (show R+1 ≤ c by omega) (pos (i+1)).1.le]
  have v : V (i+2) = A (i+2) + R*A (i+1) := form (i+1)
  refine ⟨show A (i+2) < V (i+2) by omega, show V (i+2) < 2*A (i+2) by omega,?_⟩
  intro h
  change V (i+1+1) = _ at h
  rw [form (i+1)] at h
  have h' := possible_value hc hy hr (B := B) a0 a1 ra (by simp [B]) (by simp [B]) (step y) i h
  simpa only [Nat.cast_add,Nat.cast_ofNat,show (i : ℤ)+2-1 = i+1 by ring1] using h'

lemma symmetric_sum (x n : ℤ) (m : ℕ) :
    let F := fun t : ℤ => (S ℤ t).eval x
    F (n+m) + F (n-m) = (F m + F (-m))*F n := by
  intro F
  have recF (t : ℤ) : F (t+2) = x*F (t+1) - F t := by simp [F,S_add_two]
  have back (t : ℤ) : F (t-2) = x*F (t-1) - F t := by simp [F,S_sub_two]
  have aux (n : ℤ) (m : ℕ) :
      F (n+(↑m+2)) + F (n-(↑m+2)) =
        x*(F (n+(↑m+1)) + F (n-(↑m+1))) - (F (n+m) + F (n-m)) := by
    rw [← add_assoc,← sub_sub,recF,back,← add_assoc,← sub_sub n (m : ℤ) 1]
    ring1
  induction m using Nat.twoStepInduction with
  | zero => simp [F]; ring1
  | one =>
    have h : F (n+1) = x*F n - F (n-1) := by simp [F,S_add_one]
    rw [Nat.cast_one,h,show F 1 = x by simp [F],show F (-1) = 0 by simp [F]]
    ring1
  | more m ih ik =>
    push_cast at ik ⊢
    have z := aux 0 m
    simp only [zero_add,zero_sub] at z
    rw [aux n m,z,ik,ih]
    ring1

lemma all_steps (x : ℤ) (m i : ℕ) :
    let F := fun t : ℕ => (S ℤ (t : ℤ)).eval x
    F ((m+2)*(i+2)) = (F (m+2)-F m)*F ((m+2)*(i+1)) - F ((m+2)*i) := by
  intro F
  have h := symmetric_sum x (((m+2)*(i+1) : ℕ) : ℤ) (m+2)
  dsimp only at h
  rw [← Nat.cast_add,show (m+2)*(i+1)+(m+2) = (m+2)*(i+2) by ring1,
    show (((m+2)*(i+1) : ℕ) : ℤ) - ((m+2 : ℕ) : ℤ) = (((m+2)*i : ℕ) : ℤ) by push_cast; ring1,
    show -((m+2 : ℕ) : ℤ) = -(m : ℤ)-2 by push_cast; ring1,S_neg_sub_two,
    Polynomial.eval_neg] at h
  dsimp only [F]
  linarith only [h]

theorem restrictions {x y : ℤ} (hx : 3 ≤ x) (hy : x < y) {i j : ℕ} (hj : 2 ≤ j)
    (eq : (S ℤ (i : ℤ)).eval x = (S ℤ (j : ℤ)).eval y) :
    j < i ∧ ∀ m : ℕ,
    let R := (S ℤ (m : ℤ)).eval x
    let c := (S ℤ ((m+2 : ℕ) : ℤ)).eval x - R
    let d := y-c
    (i < (m+2)*j ∧ y < c) ∨ ((m+2)*j < i ∧ c < y) ∨
    (i = (m+2)*j ∧ 3 ≤ m ∧ 0 < d ∧ j*d < R ∧
      (R-j*d)*(y-1)+1 < R*((j-1 : ℤ)*d)) := by
  let F := fun t : ℕ => (S ℤ (t : ℤ)).eval x
  let G := fun t : ℕ => (S ℤ (t : ℤ)).eval y
  have f0 : F 0 = 1 := by simp [F]
  have f1 : F 1 = x := by simp [F]
  have fr : ∀ t, F (t+2) = x*F (t+1) - F t := step x
  have fp := positive_chain (by omega : 2 ≤ x) f0 f1 fr
  have mono : StrictMono F := strictMono_nat_of_lt_succ fun t => (fp t).2
  have twice (t : ℕ) : 2*F t < F (t+1) := by
    cases t with
    | zero => simp only [Nat.zero_add,f0,f1]; omega
    | succ t =>
      change 2*F (t+1) < F (t+2)
      rw [fr]
      nlinarith [(fp t).2,(fp (t+1)).1]
  have byBase {u v : ℤ} (hu : 2 ≤ u) (hv : u ≤ v) :
      (S ℤ (j : ℤ)).eval u ≤ (S ℤ (j : ℤ)).eval v := by
    rcases hv.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact sub_nonneg.mp (base_gap hu hlt (A := fun n => (S ℤ (n : ℤ)).eval u)
      (B := fun n => (S ℤ (n : ℤ)).eval v) (by simp) (by simp) (step u)
      (by simp) (by simp) (step v) j).1
  change F i = G j at eq
  constructor
  · have g := base_gap (by omega : 2 ≤ x) hy (B := G) f0 f1 fr
      (by simp [G]) (by simp [G]) (step y) (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at g
    have := (fp (j-1)).1
    apply mono.lt_iff_lt.mp
    omega
  intro m R c d
  have p : 0 < R := (fp m).1
  have small : R < c := by
    change F m < F (m+2) - F m
    linarith only [twice (m+1),(fp m).2]
  have hc : 2 ≤ c := by omega
  obtain ⟨low,high,hit⟩ := stride hc (by omega : 2 ≤ y) p small
    (V := fun n => F ((m+2)*n)) (by simp [F]) (by change F ((m+2)*1) = F (m+2)-F m+F m; rw [mul_one,sub_add_cancel])
    (all_steps x m) hj
  change (S ℤ (j : ℤ)).eval c < F ((m+2)*j) at low
  change F ((m+2)*j) < 2*(S ℤ (j : ℤ)).eval c at high
  rcases lt_trichotomy i ((m+2)*j) with lt|same|gt
  · left
    refine ⟨lt,lt_of_not_ge fun h => ?_⟩
    have le : (S ℤ (j : ℤ)).eval c ≤ G j := byBase hc h
    have big := mono.monotone (show i+1 ≤ (m+2)*j from lt)
    linarith only [le,big,twice i,eq,high]
  · right; right
    obtain ⟨dp,dk,window,size⟩ := hit (show F ((m+2)*j) = G j by rw [← same,eq])
    refine ⟨same,?_,dp,dk,window⟩
    change F (m+2) - F m + 1 < F m*(F m-2) at size
    by_contra! h
    have f2 : F 2 = x^2-1 := by simp [F,S_two]
    have f3 : F 3 = x^3-2*x := by
      rw [fr 1]; simp only [Nat.reduceAdd,f2,f1]; ring1
    have f4 : F 4 = x^4-3*x^2+1 := by
      rw [fr 2]; simp only [Nat.reduceAdd,f3,f2]; ring1
    interval_cases m <;> simp only [Nat.reduceAdd,f0,f1,f2,f3,f4] at size <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)]
  · right; left
    refine ⟨gt,lt_of_not_ge fun h => ?_⟩
    have le : G j ≤ (S ℤ (j : ℤ)).eval c := byBase (by omega) h
    exact (mono gt).not_ge (eq.le.trans (le.trans low.le))

/-- Collisions strictly between successive multiples. The larger base
must be on the same side of each companion value as the index is
of the corresponding multiple. -/
def H1 : Prop :=
  ∀ (x y : ℤ) (i j : ℕ), 3 ≤ x → x < y → 2 ≤ j → j < i →
    (∀ m : ℕ,
      let c := (S ℤ ((m+2 : ℕ) : ℤ)).eval x - (S ℤ (m : ℤ)).eval x
      (i < (m+2)*j ∧ y < c) ∨ ((m+2)*j < i ∧ c < y)) →
    (S ℤ (i : ℤ)).eval x ≠ (S ℤ (j : ℤ)).eval y

/-- Exact multiples at least five, restricted to a short interval of
positive integral offsets from the companion value. -/
def H2 : Prop :=
  ∀ (x : ℤ) (m j : ℕ), 3 ≤ x → 3 ≤ m → 2 ≤ j →
    let R := (S ℤ (m : ℤ)).eval x
    let c := (S ℤ ((m+2 : ℕ) : ℤ)).eval x - R
    ∀ d : ℤ, 0 < d → j*d < R → (R-j*d)*(c+d-1)+1 < R*((j-1 : ℤ)*d) →
      (S ℤ (((m+2)*j : ℕ) : ℤ)).eval x ≠ (S ℤ (j : ℤ)).eval (c+d)

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R1.H2 := by
  intro between exactCase n hn
  let T := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ, (S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)}
  let U := T \ ({2,n} : Set ℕ)
  have rep {k : ℕ} (h : k ∈ U) :
      3 ≤ (k : ℤ) ∧ ∃ j : ℕ, 2 ≤ j ∧ (S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ) := by
    obtain ⟨⟨lb,j,hj⟩,out⟩ := h
    simp at out
    refine ⟨by omega,j,?_,hj⟩
    by_contra! hsmall
    interval_cases j <;> simp at hj <;> omega
  have unique {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (lt : a < b) : False := by
    obtain ⟨ax,i,_,ea⟩ := rep ha
    obtain ⟨_,j,hj,eb⟩ := rep hb
    have eq := ea.trans eb.symm
    have ab : (a : ℤ) < b := by omega
    obtain ⟨hi,tests⟩ := restrictions ax ab hj eq
    refine between _ _ _ _ ax ab hj hi ?_ eq
    intro m
    rcases tests m with h|h|⟨em,hm,hd,dk,window⟩
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      subst i
      have test := exactCase _ m j ax hm hj _ hd dk
      rw [show ∀ z : ℤ, z + ((b : ℤ)-z) = b from fun z => by ring1] at test
      exact test window eq
  have one : U.Subsingleton := by
    intro a ha b hb
    exact le_antisymm (le_of_not_gt (unique hb ha)) (le_of_not_gt (unique ha hb))
  have sub : T ⊆ insert 2 (insert n U) := by
    intro k hk
    by_cases h : k ∈ ({2,n} : Set ℕ)
    · simp at h
      rcases h with rfl|rfl <;> simp
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hk,h⟩)
  let _ : Finite U := one.finite.to_subtype
  have bound : U.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr one
  exact (Set.ncard_le_ncard sub (one.finite.insert n |>.insert 2)).trans
    ((Set.ncard_insert_le _ _).trans (by have := Set.ncard_insert_le n U; omega))

end OMA.R_arxiv_2603_17434_R1_H2_R3
