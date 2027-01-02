import OMAStatements.S_oeis_a280051_c2

open OMA.S_oeis_a280051_c2

namespace Carryless

def shift (b : ℕ) (s : Digits) : Digits := List.replicate b (0, 0) ++ s

lemma shift_zero (s : Digits) : shift 0 s = s := rfl

lemma shift_succ (b : ℕ) (s : Digits) :
    shift (b + 1) s = (0, 0) :: shift b s := by
  simp [shift, List.replicate_succ]

lemma step_shift (n b : ℕ) (s : Digits) :
    step n (shift b s) = shift b (step n s) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [shift_succ, step, ih]

lemma value_shift (n b : ℕ) (s : Digits) :
    value n (shift b s) = value n s * n ^ b := by
  induction b with
  | zero => simp [shift_zero]
  | succ b ih =>
    rw [shift_succ, value, ih, pow_succ]
    ring

lemma propagate {n i j b : ℕ} (e : state n j = shift b (state n i)) (u : ℕ) :
    state n (j + u) = shift b (state n (i + u)) := by
  induction u with
  | zero => exact e
  | succ u ih => rw [← Nat.add_assoc, ← Nat.add_assoc, state, state, ih, step_shift]

lemma cycle_rec {n k p b : ℕ}
    (e : state n (k + 1 + p) = shift b (state n (k + 1))) :
    Recurs n p k b := by
  intro i hi
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
  unfold c
  rw [show k + 1 + u + p = k + 1 + p + u by omega, propagate e, value_shift]

/- 在两位状态 [(r,a),(h,j)] 中，r 和 h 是剩余额度。
   cost r j 是从高位数字 j、低位数字 0 开始（包括这一项），
   耗尽低位所需高位额度的上界，按两倍计以免除法。
   若 r ≥ 3，则低位可以连续取 0,1,2，消耗 3，代价 6j。 -/
def cost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, j => 4*j
  | 2, j => 8*j + 4
  | r+3, j => 2*(r+5)*j + r*(r+5) + 2

lemma enough (r j : ℕ) : 4*j ≤ cost (r+1) j := by
  match r with
  | 0 => simp [cost]
  | 1 => simp [cost]; omega
  | r+2 => rw [cost]; nlinarith

lemma triple (r j : ℕ) : 6*j + cost r (j+1) ≤ cost (r+3) j := by
  match r with
  | 0 => simp [cost]; omega
  | 1 => simp [cost]; omega
  | 2 => simp [cost]; omega
  | r+3 => simp only [cost]; nlinarith

lemma monotone_low (j : ℕ) (hj : 1 ≤ j) : Monotone (fun r => cost r j) := by
  apply monotone_nat_of_le_succ
  intro r
  match r with
  | 0 => simp [cost]
  | 1 => simp [cost]; omega
  | 2 => simp [cost]; omega
  | r+3 => simp only [cost]; nlinarith

lemma monotone_high (r j : ℕ) : cost r j ≤ cost r (j+1) := by
  match r with
  | 0 => simp [cost]
  | 1 => simp [cost]
  | 2 => simp [cost]
  | r+3 => simp only [cost]; nlinarith

/-- 高位已经支付了当前项。低位为 1 且仍能取 2 时，预留这一步的额度。 -/
def Budget (r a h j : ℕ) : Prop :=
  if a = 0 then cost r j ≤ 2*h + 2*j
  else if a = 1 ∧ 2 ≤ r then 2*j + cost (r-2) (j+1) ≤ 2*h
  else cost r (j+1) ≤ 2*h

lemma take_low {r a h j : ℕ} (B : Budget r a h j) (ha : a < r) :
    j ≤ h ∧ Budget (r-(a+1)) (a+1) (h-j) j := by
  match a with
  | 0 =>
    simp only [Budget, if_true] at B
    match r with
    | 1 => simp [cost] at B; simp [Budget, cost]; omega
    | 2 => simp [cost] at B; simp [Budget, cost]; omega
    | r+3 =>
      have ht := triple r j
      simp [Budget]
      omega
  | 1 =>
    have hr : 2 ≤ r := ha
    simp [Budget, hr] at B
    simp [Budget]
    omega
  | a+2 =>
    simp [Budget] at B ⊢
    have ht := triple (r-3) (j+1)
    rw [show r-3+3 = r by omega] at ht
    have hm := monotone_high (r-3) (j+1)
    have hl : cost (r-(a+2+1)) (j+1) ≤ cost (r-3) (j+1) :=
      monotone_low _ (by omega) (by omega)
    omega

lemma blocked {r a h j : ℕ} (B : Budget r a h j) (ha : r ≤ a) (hr : 0 < r) :
    j+1 ≤ h ∧ Budget r 0 (h-(j+1)) (j+1) := by
  have hn : a ≠ 0 := by omega
  have hx : ¬(a = 1 ∧ 2 ≤ r) := by omega
  simp [Budget, hn, hx] at B
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change cost (r+1) (j+1) ≤ 2*h at B
  have he := enough r (j+1)
  simp [Budget]
  omega

lemma init_budget {n r : ℕ} (hn : 82 ≤ n) (hr : r*(r+1) ≤ 2*(n-1)) :
    Budget r 0 (n-2) 1 := by
  simp only [Budget, if_true]
  match r with
  | 0 => simp [cost]
  | 1 => simp [cost]; omega
  | 2 => simp [cost]; omega
  | r+3 =>
    rw [cost]
    rw [show 2 * (r + 5) * 1 + r * (r + 5) + 2 = (r+3)*(r+3+1) by ring]
    omega

lemma shift_add (b d : ℕ) (s : Digits) :
    shift (b+d) s = shift b (shift d s) := by
  simp only [shift, List.replicate_add, List.append_assoc]

/-- 在实际状态左侧补一个耗尽的零位，让第一块也能按两位状态处理。 -/
def AtRow (n d i r : ℕ) : Prop :=
  r*(r+1) ≤ 2*(n-1) ∧
  shift 1 (state n i) = shift d [(r,0),(n-2,1)]

lemma progress {n d i r a h j : ℕ} (hj : 0 < j)
    (bound : j*(j+1) + 2*h ≤ 2*(n-1)) (B : Budget r a h j)
    (e : shift 1 (state n i) = shift d [(r,a),(h,j)]) :
    ∃ k s, i < k ∧ AtRow n (d+1) k s := by
  induction h using Nat.strong_induction_on generalizing i r a j with
  | h h ih =>
    have next : shift 1 (state n (i+1)) = shift d (step n [(r,a),(h,j)]) := by
      rw [state, ← step_shift, e, step_shift]
    by_cases ha : a < r
    · obtain ⟨hle, hb⟩ := take_low B ha
      have nb : j*(j+1) + 2*(h-j) ≤ 2*(n-1) := by omega
      simp [step, fits, spend, ha, hle] at next
      obtain ⟨k, s, hk, hs⟩ := ih (h-j) (by omega) hj nb hb next
      exact ⟨k, s, by omega, hs⟩
    · by_cases hh : j < h
      · have hb : Budget r 0 (h-(j+1)) (j+1) := by
          by_cases hr : r = 0
          · simp [hr, Budget, cost]
          exact (blocked B (by omega) (by omega)).2
        have nb : (j+1)*(j+1+1) + 2*(h-(j+1)) ≤ 2*(n-1) := by
          rw [show (j+1)*(j+1+1) = j*(j+1) + 2*(j+1) by ring]
          omega
        simp [step, fits, ha, hh] at next
        obtain ⟨k, s, hk, hs⟩ := ih (h-(j+1)) (by omega) (by omega) nb hb next
        exact ⟨k, s, by omega, hs⟩
      · have hr : r = 0 := by
          by_contra hr
          have := (blocked B (by omega) (by omega)).1
          omega
        refine ⟨i+1, h, by omega, ?_, ?_⟩
        · have := Nat.mul_le_mul (show h ≤ j by omega) (show h+1 ≤ j+1 by omega)
          omega
        · rw [next, shift_add]
          simp [step, hh, hr, shift_succ, shift_zero]

lemma rows {n : ℕ} (hn : 82 ≤ n) (d : ℕ) :
    ∃ i r, d < i ∧ AtRow n d i r := by
  induction d with
  | zero => exact ⟨1, 0, by decide, by simp, rfl⟩
  | succ d ih =>
    obtain ⟨i,r,hi,hr,e⟩ := ih
    obtain ⟨k,s,hk,hs⟩ := progress (j := 1) (by decide) (by omega)
      (init_budget hn hr) e
    exact ⟨k,s,by omega,hs⟩

lemma repeat_row {n : ℕ} (hn : 82 ≤ n) :
    ∃ d e i j r, d < e ∧ i < j ∧ AtRow n d i r ∧ AtRow n e j r := by
  choose i r H using rows hn
  have hr (d : ℕ) : r d < 2*n := by
    have hb := (H d).2.1
    have ht : r d ≤ r d * (r d + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- 抽取一个位数和时间都严格递增的子序列。
  let D := fun m : ℕ => i^[m] 0
  have eq (m : ℕ) : D (m+1) = i (D m) := Function.iterate_succ_apply' i m 0
  have mono : StrictMono D := strictMono_nat_of_lt_succ fun m => by
    rw [eq]; exact (H (D m)).1
  let f : ℕ → Fin (2*n) := fun m => ⟨r (D m), hr _⟩
  obtain ⟨x,y,hxy,hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ordered : ∃ x y, x < y ∧ f x = f y := by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact ⟨x,y,h,hf⟩
    · exact ⟨y,x,h,hf.symm⟩
  obtain ⟨u,v,huv,he⟩ := ordered
  have heq : r (D u) = r (D v) := congrArg Fin.val he
  refine ⟨D u, D v, i (D u), i (D v), r (D u), mono huv, ?_, (H _).2, ?_⟩
  · rw [← eq, ← eq]
    exact mono (Nat.succ_lt_succ huv)
  · rw [heq]
    exact (H _).2

def HasPeriod (n : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ k b : ℕ, 0 < b ∧ Recurs n p k b

lemma general_period {n : ℕ} (hn : 82 ≤ n) : HasPeriod n := by
  obtain ⟨d,e,i,j,r,hde,hij,hi,hj⟩ := repeat_row hn
  have eq : shift 1 (state n j) = shift 1 (shift (e-d) (state n i)) := by
    rw [← shift_add, Nat.add_comm 1, shift_add, hi.2, ← shift_add,
      Nat.sub_add_cancel hde.le, hj.2]
  have es : state n j = shift (e-d) (state n i) := by
    simpa only [shift_succ, shift_zero, List.cons.injEq, true_and] using eq
  refine ⟨j-i, by omega, i, e-d, by omega, cycle_rec ?_⟩
  rw [show i+1+(j-i) = j+1 by omega]
  exact propagate es 1

/-- 只需验证一次状态平移和阈值处的失败。 -/
def Check (n k p b : ℕ) : Prop :=
  0 < p ∧ 0 < b ∧ state n (k+1+p) = shift b (state n (k+1)) ∧
    (k = 0 ∨ c n (k+p) ≠ c n k * n^b)

instance (n k p b : ℕ) : Decidable (Check n k p b) := by
  unfold Check
  infer_instance

/-- 每个原表值对应的一个周期与指数，无需假定它就是最小周期。 -/
def witnesses : List (ℕ × ℕ) :=
  [(1,1), (3,2), (2,1), (5,2), (9,3), (3,1), (7,2), (4,1), (17,4), (4,1),
   (9,2), (15,3), (21,4), (11,2), (5,1), (11,2), (25,4), (25,4), (13,2), (7,1),
   (6,1), (13,2), (7,1), (29,4), (15,2), (16,2), (25,3), (7,1), (15,2), (9,1),
   (33,4), (17,2), (10,1), (28,3), (57,6), (8,1), (17,2), (49,5), (37,4), (19,2),
   (10,1), (31,3), (63,6), (21,2), (9,1), (19,2), (43,4), (41,4), (21,2), (34,3),
   (34,3), (69,6), (23,2), (12,1), (10,1), (21,2), (13,1), (45,4), (23,2), (51,4),
   (37,3), (75,6), (25,2), (13,1), (67,5), (11,1), (23,2), (42,3), (49,4), (25,2),
   (15,1), (40,3), (81,6), (27,2), (14,1), (72,5), (88,6), (12,1), (25,2), (46,3)]

def test (m : ℕ) : Bool :=
  let w := witnesses.getD m (0,0)
  decide (Check (m+2) (k0Data.getD m 0) w.1 w.2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma table : (List.range 80).all test = true := by decide +kernel

lemma small {n : ℕ} (hn : 2 ≤ n) (h : n < 82) :
    ∃ p b, Check n (k0Data.getD (n-2) 0) p b := by
  have hv := List.all_eq_true.mp table (n-2) (List.mem_range.mpr (by omega))
  unfold test at hv
  dsimp only at hv
  rw [Nat.sub_add_cancel hn] at hv
  exact ⟨_, _, of_decide_eq_true hv⟩

lemma all_periods {n : ℕ} (hn : 2 ≤ n) : HasPeriod n := by
  rcases lt_or_ge n 82 with h|h
  · obtain ⟨p,b,hp,hb,e,_⟩ := small hn h
    exact ⟨p,hp,_,b,hb,cycle_rec e⟩
  exact general_period h

/-- 两个平移可交换。用第一个递推把下标移到第二个递推的有效区间，
    再消去两侧相同的正因子，就能将第二个递推延伸到第一个的阈值。 -/
lemma transfer {n p q k t b d : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    (P : Recurs n p k b) (Q : Recurs n q t d) : Recurs n q k d := by
  have aux (m : ℕ) : ∀ i, k < i → t < i+m → c n (i+q) = c n i * n^d := by
    induction m with
    | zero => exact fun i _ hi => Q i hi
    | succ m ih =>
      intro i hi ht
      apply Nat.eq_of_mul_eq_mul_right (show 0 < n^b from pow_pos (by omega) _)
      calc
        c n (i+q) * n^b = c n (i+q+p) := (P _ (by omega)).symm
        _ = c n (i+p+q) := by rw [show i+q+p = i+p+q by omega]
        _ = c n (i+p) * n^d := ih _ (by omega) (by omega)
        _ = c n i * n^d * n^b := by rw [P i hi, mul_right_comm]
  exact fun i hi => aux t i hi (by omega)

end Carryless

open Carryless

theorem OMA.solution : type_of% @OMA.S_oeis_a280051_c2.main := by
  intro n hn
  have ho : 0 < ord n ∧ ∃ t b, 0 < b ∧ Recurs n (ord n) t b := by
    exact Nat.sInf_mem (s := {p : ℕ | 0 < p ∧ ∃ k b, 0 < b ∧ Recurs n p k b})
      (all_periods hn)
  obtain ⟨hp,t,b,hb,H⟩ := ho
  let starts : Set ℕ := {k | ∃ d, 0 < d ∧ Recurs n (ord n) k d}
  have nonempty : starts.Nonempty := ⟨t,b,hb,H⟩
  obtain ⟨d,hd,R⟩ := Nat.sInf_mem nonempty
  have least : ∀ u e, 0 < e → Recurs n (ord n) u e → sInf starts ≤ u :=
    fun _ e he E => Nat.sInf_le (s := starts) ⟨e,he,E⟩
  refine ⟨hp, sInf starts, d, hd, R, least, ?_⟩
  intro h
  obtain ⟨q,f,hq,hf,e,boundary⟩ := small hn h
  have T := cycle_rec e
  apply le_antisymm (least _ d hd (transfer hn hq T R))
  by_contra! lt
  rcases boundary with zero | fail
  · omega
  · exact fail (transfer hn hp R T _ lt)
