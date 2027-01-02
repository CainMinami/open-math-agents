import OMAStatements.S_oeis_a288468_c2

/-!
将每个 1 连同它前面的连续 0 编为一块。A、B、C 的长度依次为 2、3、4。
除首块外，替换时从前一块接收一个 0，再给下一块留下一个 0，得到替换 f。
两次替换 g 的三个像为 BAB、BAACC、BAACBAA。奇数次迭代去掉第一块 A 后，
其稳定前缀按 T ↦ AA ++ g(T) 延长。

取 q 为 3q³+q²+q−1 在 [0.4693, 0.4694] 内的根，令 m = (1+q)/(1−q)。
每块赋权为块长减 m，则前 n 块权重之和为 a(n)−mn。权重满足线性关系 rel，
它在替换下保持。每次按 g 分解前缀，完整块的数量至多为原长的三分之一，
新权重至多放大 5/2 倍。固定分解次数 k 再令 n 趋于无穷，边界项除以 n 后消失，
其余误差由 2(5/6)^k 控制。
-/

open OMA.S_oeis_a288468_c2 Filter Topology

namespace Gaps

inductive Gap where
  | A | B | C
open Gap

def block : Gap → List Bool
  | A => [false, true]
  | B => [false, false, true]
  | C => [false, false, false, true]

def f : Gap → List Gap
  | A => [C]
  | B => [B,A,A]
  | C => [B,A,B]

def g (d : Gap) := (f d).flatMap f

def tail : ℕ → List Gap
  | 0 => []
  | n+1 => A :: A :: (tail n).flatMap g

lemma carry (l : List Gap) (t : List Bool) :
    false :: step (l.flatMap block ++ t) =
    (l.flatMap f).flatMap block ++ false :: step t := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases d <;> simp only [List.flatMap_cons,
      f, block, List.cons_append,
      List.nil_append, step] <;> rw [ih]

/-- 第一块之前没有从上一个 1 留下的 0，须单独处理。 -/
lemma odd_blocks (n k : ℕ) (hk : n ≤ k) :
    ∃ t, iter (2*k+1) = (A :: tail n).flatMap block ++ t := by
  induction n generalizing k with
  | zero =>
    clear hk
    change ∃ t, iter (2*k+1) = false :: true :: t
    induction k with
    | zero => exact ⟨[false,true], rfl⟩
    | succ j hj =>
      obtain ⟨t, ht⟩ := hj
      rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega, iter, iter, ht]
      exact ⟨false :: true :: false :: true :: false :: step (false :: step t), rfl⟩
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨t, ht⟩ := ih k (by omega)
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, iter, iter, ht]
      have h₁ : step ((A :: tail n).flatMap block ++ t) =
          (B :: (tail n).flatMap f).flatMap block ++ false :: step t := by
        change false :: false :: true :: false :: step ((tail n).flatMap block ++ t) = _
        rw [carry]
        rfl
      rw [h₁]
      refine ⟨false :: step (false :: step t), ?_⟩
      change false :: true :: false :: true :: false :: true :: false ::
        step (((tail n).flatMap f).flatMap block ++ false :: step t) = _
      rw [carry, List.flatMap_assoc (l := tail n) (f := f) (g := f)]
      rfl

def width (l : List Gap) := (l.flatMap block).length

lemma expanded (l : List Gap) : 3*l.length ≤ (l.flatMap g).length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    have h : 3 ≤ (g d).length := by cases d <;> decide
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma long_tail (n : ℕ) : n ≤ (tail n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [tail, List.length_cons, List.length_cons]
    have := expanded (tail n)
    omega

def initial (n : ℕ) := (A :: tail n).take n
def pos (n : ℕ) := width (initial n)

lemma initial_length (n : ℕ) : (initial n).length = n := by
  rw [initial, List.length_take, min_eq_left]
  simpa only [List.length_cons] using (long_tail n).trans (Nat.le_succ _)

lemma last_one (l : List Gap) (h : 1 ≤ l.length) :
    ∃ u : List Bool, l.flatMap block = u ++ [true] ∧ u.count true + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons d l ih =>
    by_cases hl : 1 ≤ l.length
    · obtain ⟨u,hu,hu'⟩ := ih hl
      refine ⟨block d ++ u, ?_, ?_⟩
      · rw [List.flatMap_cons, hu, List.append_assoc]
      · have hd : (block d).count true = 1 := by cases d <;> decide
        rw [List.count_append, hd, List.length_cons]
        omega
    · have : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      cases d
      · exact ⟨[false], rfl, rfl⟩
      · exact ⟨[false,false], rfl, rfl⟩
      · exact ⟨[false,false,false], rfl, rfl⟩

lemma stable (n : ℕ) (hn : 1 ≤ n) :
    ∀ᶠ k : ℕ in atTop, position (iter (2*k+1)) n (pos n) := by
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨t,ht⟩ := odd_blocks n k hk
  obtain ⟨u,hu,hc⟩ := last_one (initial n) (by rwa [initial_length])
  have hs : A :: tail n = initial n ++ (A :: tail n).drop n :=
    (List.take_append_drop n _).symm
  refine ⟨u, ((A :: tail n).drop n).flatMap block ++ t, ?_, hc.trans (initial_length n), ?_⟩
  · rw [hs, List.flatMap_append, hu, List.append_assoc, List.append_assoc] at ht
    exact ht
  · simp [pos, width, hu]

lemma width_append (l r : List Gap) : width (l ++ r) = width l + width r := by
  simp [width]

lemma width_cons (d : Gap) (l : List Gap) : width (d :: l) = (block d).length + width l := by
  simp [width]

lemma low (l : List Gap) : 2*l.length ≤ width l := by
  induction l with
  | nil => decide
  | cons d l ih =>
    rw [width_cons, List.length_cons]
    have : 2 ≤ (block d).length := by cases d <;> decide
    omega

lemma short (d : Gap) (n : ℕ) (hn : n ≤ (g d).length) :
    ((g d).take n).length ≤ 7 ∧ width ((g d).take n) ≤ 3*((g d).take n).length := by
  have h : n ≤ 7 := hn.trans (by cases d <;> decide)
  interval_cases n <;> cases d <;> decide

lemma full_upper (l : List Gap) : width (l.flatMap g) ≤ 3*(l.flatMap g).length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    have h : width (g d) ≤ 3*(g d).length := by cases d <;> decide
    rw [List.flatMap_cons, width_append, List.length_append]
    omega

/-- 任意前缀由若干完整的像和至多一个残块组成。 -/
lemma parts (l : List Gap) (n : ℕ) :
    ∃ j : ℕ, ∃ v : List Gap,
      (l.flatMap g).take n = (l.take j).flatMap g ++ v ∧
      v.length ≤ 7 ∧ width v ≤ 3*v.length := by
  induction l generalizing n with
  | nil => exact ⟨0, [], by simp, by decide, by decide⟩
  | cons d l ih =>
    rw [List.flatMap_cons]
    by_cases h : n ≤ (g d).length
    · exact ⟨0, (g d).take n, by rw [List.take_append_of_le_length h]; rfl, short d n h⟩
    · obtain ⟨j,v,hv,hv'⟩ := ih (n - (g d).length)
      refine ⟨j+1,v,?_,hv'⟩
      rw [List.take_append, List.take_of_length_le (by omega : (g d).length ≤ n),
        hv, List.take_succ_cons, List.flatMap_cons, List.append_assoc]

lemma upper (n : ℕ) : width (initial n) ≤ 3*(initial n).length := by
  cases n with
  | zero => decide
  | succ n =>
    change width ((A :: A :: A :: (tail n).flatMap g).take (n+1)) ≤
      3*((A :: A :: A :: (tail n).flatMap g).take (n+1)).length
    match n with
    | 0 => decide
    | 1 => decide
    | k+2 =>
      obtain ⟨j,v,hv,_,w⟩ := parts (tail (k+2)) k
      simp only [List.take_succ_cons, hv, width_cons, width_append, List.length_cons,
        List.length_append, show (block A).length = 2 from rfl]
      have := full_upper ((tail (k+2)).take j)
      omega

def score (w : Gap → ℝ) : List Gap → ℝ
  | [] => 0
  | d :: l => w d + score w l

def liftW (w : Gap → ℝ) (d : Gap) := score w (f d)

lemma score_append (w : Gap → ℝ) (l r : List Gap) :
    score w (l ++ r) = score w l + score w r := by
  induction l <;> simp_all [score, add_assoc]

lemma score_f (w : Gap → ℝ) (l : List Gap) :
    score w (l.flatMap f) = score (liftW w) l := by
  induction l <;> simp_all [score, score_append, liftW]

lemma score_g (w : Gap → ℝ) (l : List Gap) :
    score w (l.flatMap g) = score (liftW (liftW w)) l := by
  rw [← score_f, ← score_f, List.flatMap_assoc]
  rfl

def rel (q : ℝ) (w : Gap → ℝ) : Prop :=
  2*w A + (1+3*q^2)*w B + 2*q*w C = 0

lemma rel_next {q : ℝ} (hq : 0 < q) (he : 3*q^3+q^2+q-1 = 0)
    {w : Gap → ℝ} (hw : rel q w) : rel q (liftW w) := by
  unfold rel at *
  apply (mul_eq_zero.mp (show q * (2*liftW w A + (1+3*q^2)*liftW w B + 2*q*liftW w C) = 0 from
    by
      simp only [liftW, f, score]
      linear_combination hw + (2*w A + w B)*he)).resolve_left hq.ne'

/-- 特征关系使两步后的权重至多放大 5/2 倍，小于最短的像长 3。 -/
lemma contract {q M : ℝ} (h₁ : 0.4693 ≤ q) (h₂ : q ≤ 0.4694)
    {w : Gap → ℝ} (hw : rel q w) (hb : ∀ d, |w d| ≤ M) :
    ∀ d, |liftW (liftW w) d| ≤ (5/2)*M := by
  have small (a b : ℝ) (ha : |a| ≤ 0.01) (hb' : |b| ≤ M) : |a*b| ≤ 0.01*M := by
    rw [abs_mul]
    exact mul_le_mul ha hb' (abs_nonneg _) (by norm_num)
  have u := abs_le.mp (small (1+3*q^2-1.66) (w B)
    (by rw [abs_le]; constructor <;> nlinarith) (hb B))
  have v := abs_le.mp (small (2*q-0.94) (w C)
    (by rw [abs_le]; constructor <;> linarith) (hb C))
  unfold rel at hw
  have hy := abs_le.mp (hb B)
  have hz := abs_le.mp (hb C)
  intro d
  cases d <;> simp only [liftW, f, score, abs_le] <;> constructor <;>
    linarith only [u.1,u.2,v.1,v.2,hw,hy.1,hy.2,hz.1,hz.2]

lemma mean_exists : ∃ q m : ℝ,
    (0.4693 ≤ q ∧ q ≤ 0.4694) ∧ 3*q^3+q^2+q-1 = 0 ∧
    (2.76 ≤ m ∧ m < 2.77) ∧ rel q (fun d => ((block d).length : ℝ) - m) := by
  obtain ⟨q, ⟨h₁,h₂⟩, he⟩ := intermediate_value_Icc
    (show (0.4693 : ℝ) ≤ 0.4694 by norm_num)
    (f := fun x : ℝ => 3*x^3+x^2+x-1) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (3*0.4693^3+0.4693^2+0.4693-1)
      (3*0.4694^3+0.4694^2+0.4694-1) by constructor <;> norm_num)
  change 3*q^3+q^2+q-1 = 0 at he
  have h : 0 < 1-q := by linarith
  refine ⟨q, (1+q)/(1-q), ⟨h₁,h₂⟩, he, ⟨?_,?_⟩, ?_⟩
  · rw [le_div_iff₀ h]
    linarith
  · rw [div_lt_iff₀ h]
    linarith
  · norm_num [rel, block]
    field_simp
    linear_combination -4 * he

lemma score_bound {M : ℝ} {w : Gap → ℝ} (hb : ∀ d, |w d| ≤ M) (l : List Gap) :
    |score w l| ≤ M * l.length := by
  induction l with
  | nil => simp [score]
  | cons d l ih =>
    rw [score, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith [hb d])

noncomputable def err : ℕ → ℝ
  | 0 => 0
  | k+1 => 9 + (5/2)*err k

lemma err_nonneg (k : ℕ) : 0 ≤ err k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [err]; positivity

/-- 对所有有限迭代的所有前缀统一估计。k 次分解后，边界项只依赖 k。 -/
lemma estimate {q : ℝ} (h₁ : 0.4693 ≤ q) (h₂ : q ≤ 0.4694)
    (he : 3*q^3+q^2+q-1 = 0) (k : ℕ)
    (w : Gap → ℝ) (hw : rel q w) (M : ℝ) (hm : 0 ≤ M) (hb : ∀ d, |w d| ≤ M)
    (t n : ℕ) :
    |score w ((tail t).take n)| ≤ M * ((5/6)^k * ((tail t).take n).length + err k) := by
  induction k generalizing w M t n with
  | zero => simpa [err] using score_bound hb ((tail t).take n)
  | succ k ih =>
    have small (l : List Gap) (hl : l.length ≤ 1) :
        |score w l| ≤ M * ((5/6)^(k+1) * l.length + err (k+1)) := by
      apply (score_bound hb _).trans
      apply mul_le_mul_of_nonneg_left _ hm
      have hl' : (l.length : ℝ) ≤ 1 := by exact_mod_cast hl
      rw [err]
      have h : 0 ≤ (5/6 : ℝ)^(k+1) * l.length := by positivity
      linarith [err_nonneg k]
    cases t with
    | zero => exact small _ (by simp [tail])
    | succ t =>
      match n with
      | 0 => exact small _ (by simp)
      | 1 => exact small _ (List.length_take_le _ _)
      | n+2 =>
        obtain ⟨j,v,hv,hvlen,_⟩ := parts (tail t) n
        let u := (tail t).take j
        have hq : 0 < q := by linarith
        have hi := ih (liftW (liftW w)) (rel_next hq he (rel_next hq he hw))
          ((5/2)*M) (by positivity) (contract h₁ h₂ hw hb) t j
        have hv' : |score w v| ≤ M * 7 := (score_bound hb v).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hvlen) hm)
        rw [tail, List.take_succ_cons, List.take_succ_cons, hv, score, score,
          score_append, score_g]
        apply (abs_add_le _ _).trans
        apply (add_le_add (hb A) (abs_add_le _ _)).trans
        apply (add_le_add le_rfl (add_le_add (hb A) (abs_add_le _ _))).trans
        apply (add_le_add le_rfl (add_le_add le_rfl (add_le_add hi hv'))).trans
        simp only [List.length_cons, List.length_append, Nat.cast_add, Nat.cast_one, err, pow_succ]
        have hlen : 3*(u.length : ℝ) ≤ ((u.flatMap g).length : ℝ) := by
          exact_mod_cast expanded u
        have hmul := mul_le_mul_of_nonneg_left
          (show 3*(u.length : ℝ) ≤ ((u.flatMap g).length : ℝ) + v.length + 1 + 1 by
            linarith [Nat.cast_nonneg (α := ℝ) v.length])
          (show 0 ≤ M*(5/6)^k from by positivity)
        dsimp [u] at hmul
        linarith only [hmul]

lemma center (m : ℝ) (l : List Gap) :
    score (fun d => ((block d).length : ℝ) - m) l =
      (width l : ℝ) - m * l.length := by
  induction l with
  | nil => simp [score, width]
  | cons d l ih =>
    rw [score, ih, width_cons, List.length_cons]
    push_cast
    ring

lemma converges {q m : ℝ} (h₁ : 0.4693 ≤ q) (h₂ : q ≤ 0.4694)
    (he : 3*q^3+q^2+q-1 = 0) (hm : 2.76 ≤ m ∧ m < 2.77)
    (hw : rel q (fun d => ((block d).length : ℝ) - m)) :
    Tendsto (fun n : ℕ => (pos n : ℝ) / n) atTop (𝓝 m) := by
  let w : Gap → ℝ := fun d => ((block d).length : ℝ) - m
  have hb : ∀ d, |w d| ≤ 2 := by
    intro d
    cases d <;> norm_num [w, block, abs_le] <;> constructor <;> linarith [hm.1,hm.2]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 5/6 by norm_num) (show (5/6 : ℝ) < 1 by norm_num)
  obtain ⟨k,hk⟩ := (hp.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))).exists
  change (5/6 : ℝ)^k < ε/4 at hk
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (eventually_gt_atTop ((4 + 4*err k)/ε))] with n hn hbig
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbig' : 4 + 4*err k < (n : ℝ)*ε := (div_lt_iff₀ hε).mp hbig
  rw [Real.dist_eq, show (pos n : ℝ) / n - m = ((pos n : ℝ) - m*n) / n by
    field_simp, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  have hc : score w (initial n) = (pos n : ℝ) - m*n := by
    unfold w
    rw [center, initial_length]
    rfl
  rw [← hc]
  have hs : initial n = A :: (tail n).take (n-1) := by
    cases n with
    | zero => omega
    | succ n => rfl
  rw [hs, score]
  apply (abs_add_le _ _).trans_lt
  apply (add_le_add (hb A) (estimate h₁ h₂ he k w hw 2 (by norm_num) hb n (n-1))).trans_lt
  have hl : (((tail n).take (n-1)).length : ℝ) ≤ n := by
    exact_mod_cast (List.length_take_le (n-1) (tail n)).trans (Nat.sub_le n 1)
  have hu := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (5/6)^k by positivity)
  linarith only [hu,hbig',mul_lt_mul_of_pos_right hk hn']

lemma bounds {m : ℝ} (hm : 2.76 ≤ m ∧ m < 2.77) (n : ℕ) (hn : 1 ≤ n) :
    -1 < m - (pos n : ℝ) / n ∧ m - (pos n : ℝ) / n < 1 := by
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l : 2 ≤ (pos n : ℝ) / n := by
    rw [le_div_iff₀ h]
    have hl := low (initial n)
    rw [initial_length] at hl
    exact_mod_cast hl
  have u : (pos n : ℝ) / n ≤ 3 := by
    rw [div_le_iff₀ h]
    have hu := upper n
    rw [initial_length] at hu
    exact_mod_cast hu
  constructor <;> linarith [hm.1,hm.2]

end Gaps

open Gaps in
theorem OMA.solution : type_of% @OMA.S_oeis_a288468_c2.main := by
  obtain ⟨q,m,⟨h₁,h₂⟩,he,hm,hw⟩ := mean_exists
  exact ⟨pos, stable, m, hm, converges h₁ h₂ he hm hw, bounds hm⟩
