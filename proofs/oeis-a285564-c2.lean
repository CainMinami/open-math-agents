import OMAStatements.S_oeis_a285564_c2
open OMA.S_oeis_a285564_c2 OMA.S_oeis_a285564_c2.Gap Filter Topology
namespace GapProof

private theorem splitWord (l : List Gap) (n : ℕ) (hn : n ≤ (expand l).length) :
    ∃ k x y z r : ℕ, k ≤ l.length ∧ k ≤ n ∧ r ≤ 2 ∧
      counts (l.take k) = (x,y,z) ∧
      counts ((expand l).take n) = (y+2*z+r,x+z,y) := by
  induction l generalizing n with
  | nil =>
    simp [expand] at hn
    subst n
    exact ⟨0,0,0,0,0,by simp [counts, expand]⟩
  | cons g l ih =>
    cases g <;> simp only [expand, List.length_cons] at hn ⊢
    · cases n with
      | zero => exact ⟨0,0,0,0,0,by simp [counts]⟩
      | succ n =>
        obtain ⟨k,x,y,z,r,hk,hl,hr,hc,he⟩ := ih n (by omega)
        exact ⟨k+1,x+1,y,z,r,by simp [counts,hc,he]; omega⟩
    · match n with
      | 0 => exact ⟨0,0,0,0,0,by simp [counts]⟩
      | 1 => exact ⟨0,0,0,0,1,by simp [counts]⟩
      | n+2 =>
        obtain ⟨k,x,y,z,r,hk,hl,hr,hc,he⟩ := ih n (by omega)
        exact ⟨k+1,x,y+1,z,r,by simp [counts,hc,he]; omega⟩
    · match n with
      | 0 => exact ⟨0,0,0,0,0,by simp [counts]⟩
      | 1 => exact ⟨0,0,0,0,1,by simp [counts]⟩
      | 2 => exact ⟨0,0,0,0,2,by simp [counts]⟩
      | n+3 =>
        obtain ⟨k,x,y,z,r,hk,hl,hr,hc,he⟩ := ih n (by omega)
        exact ⟨k+1,x,y,z+1,r,by simp [counts,hc,he]; omega⟩

private theorem sizeExpand (l : List Gap) : l.length ≤ (expand l).length := by
  induction l with
  | nil => simp
  | cons g l ih => cases g <;> simp [expand] <;> omega

private theorem sizeWord (d : ℕ) : d ≤ (word d).length := by
  induction d with
  | zero => omega
  | succ d ih => simpa [word] using ih.trans (sizeExpand (word d))

private theorem sizeCounts (l : List Gap) :
    (counts l).1 + (counts l).2.1 + (counts l).2.2 = l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    cases h : counts l with
    | mk x yz =>
      cases yz
      rw [h] at ih
      cases g <;> simp [counts,h] at * <;> omega

inductive Reach : ℕ → ℕ → ℕ → Prop
  | start : Reach 0 0 0
  | next {x y z r : ℕ} : Reach x y z → r ≤ 2 → Reach (y+2*z+r+1) (x+z) y

private theorem prefixReach (d n : ℕ) (hn : n ≤ d) :
    Reach (counts ((word d).take n)).1 (counts ((word d).take n)).2.1
      (counts ((word d).take n)).2.2 := by
  induction d generalizing n with
  | zero => simp [show n = 0 by omega, counts, Reach.start]
  | succ d ih =>
    cases n with
    | zero => simp [counts, Reach.start]
    | succ n =>
      obtain ⟨k,x,y,z,r,_,hk,hr,hc,he⟩ :=
        splitWord (word d) n (by have := sizeWord (d+1); simp [word] at this; omega)
      have h := ih k (by omega)
      rw [hc] at h
      simpa [word,counts,he] using Reach.next h hr

theorem dataN (n : ℕ) : ∃ x y z, Reach x y z ∧ x+y+z = n ∧ a n = 3*x+6*y+7*z := by
  have h := prefixReach n n le_rfl
  have e := sizeCounts ((word n).take n)
  rw [List.length_take, min_eq_left (sizeWord n)] at e
  unfold a
  generalize counts ((word n).take n) = c at *
  obtain ⟨x,y,z⟩ := c
  exact ⟨x,y,z,h,e,rfl⟩

theorem bounds (n : ℕ) (hn : 2 ≤ n) : 4*n ≤ a n ∧ a n ≤ 6*n := by
  by_cases h : n ≤ 7
  · interval_cases n <;> decide
  obtain ⟨x,y,z,H,e,f⟩ := dataN n
  have hz : ∀ {i j k}, Reach i j k → k ≤ i := by
    intro i j k h'
    cases h' <;> omega
  have := hz H
  cases H with
  | start => omega
  | next h' _ => have := hz h'; omega

structure Params where
  b : ℝ
  q : ℝ
  m : ℝ
  hb : 0.9214 ≤ b ∧ b ≤ 0.9216
  hq : 0.56519 ≤ q ∧ q ≤ 0.56520
  hm : 4.89 ≤ m ∧ m < 4.90
  eq₁ : b * (b + 1.5*q) = 0.5 + 2*q
  eq₂ : q * (b + 1.5*q) = 1
  eq₃ : m * (b + 1.5*q + 1) = 3*b + 8.5*q + 6

set_option maxHeartbeats 1000000 in
theorem params : Nonempty Params := by
  obtain ⟨q,hq,e⟩ := intermediate_value_Icc (a := (0.56519 : ℝ)) (b := 0.56520)
    (f := fun q => 2*q^3 + 2*q^2) (by norm_num) (by fun_prop)
    (show (1 : ℝ) ∈ Set.Icc _ _ from by constructor <;> norm_num)
  change 2*q^3 + 2*q^2 = 1 at e
  obtain ⟨l,u⟩ := hq
  let b := 0.5*q + 2*q^2
  have hb : 0.92145 ≤ b ∧ b ≤ 0.92151 := by
    unfold b
    constructor <;> nlinarith
  have pos : 0 < b + 1.5*q + 1 := by linarith
  refine ⟨⟨b,q,(3*b + 8.5*q + 6)/(b+1.5*q+1), ⟨by linarith, by linarith⟩,
    ⟨l,u⟩, ⟨(le_div_iff₀ pos).2 (by linarith), (div_lt_iff₀ pos).2 (by linarith)⟩,
    ?_, ?_, div_mul_cancel₀ _ pos.ne'⟩⟩
  · unfold b
    linear_combination (0.5 + 2*q) * e
  · unfold b
    linear_combination e

def Wt (x y z : ℝ) := 10*x+17*y+22*z
def U (p : Params) (x y z : ℝ) := x - 0.5*z - p.b*y
def V (p : Params) (y z : ℝ) := z - p.q*y

private theorem combo {a b u v t : ℝ} (hu : |u| ≤ t) (hv : |v| ≤ t)
    (h : |a| + |b| ≤ 1.6) : |a*u+b*v| ≤ 1.6*t := by
  calc
    _ ≤ |a*u| + |b*v| := abs_add_le _ _
    _ = |a| * |u| + |b| * |v| := by rw [abs_mul,abs_mul]
    _ ≤ |a| * t + |b| * t := by gcongr
    _ = (|a|+|b|)*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h ((abs_nonneg _).trans hu)

private theorem advance (p : Params) (x y z r t : ℝ)
    (hu : |U p x y z| ≤ t) (hv : |V p y z| ≤ t) (hr : 0 ≤ r) (hr' : r ≤ 2) :
    |U p (y+2*z+r+1) (x+z) y| ≤ 1.6*t+3 ∧
    |V p (x+z) y| ≤ 1.6*t+3 := by
  have hb := p.hb
  have hq := p.hq
  constructor
  · have id : U p (y+2*z+r+1) (x+z) y =
        (-p.b)*U p x y z + (2-1.5*p.b)*V p y z + (r+1) := by
      unfold U V
      linear_combination -y * p.eq₁
    rw [id]
    refine (abs_add_le _ _).trans (add_le_add (combo hu hv ?_) (abs_le.mpr ⟨by linarith,by linarith⟩))
    rw [abs_neg, abs_of_nonneg (show 0 ≤ p.b by linarith),
      abs_of_nonneg (show 0 ≤ 2-1.5*p.b by linarith)]
    linarith
  · have id : V p (x+z) y = (-p.q)*U p x y z + (-(1.5*p.q))*V p y z := by
      unfold U V
      linear_combination -y * p.eq₂
    rw [id]
    refine (combo hu hv ?_).trans (by linarith)
    rw [abs_neg, abs_neg, abs_of_nonneg (show 0 ≤ p.q by linarith),
      abs_of_nonneg (show 0 ≤ 1.5*p.q by linarith)]
    linarith

set_option maxHeartbeats 1000000 in
private theorem shrink (p : Params) (k : ℕ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x y z : ℕ, Reach x y z → N ≤ Wt x y z →
      |U p x y z| ≤ 0.98^k * Wt x y z ∧ |V p y z| ≤ 0.98^k * Wt x y z := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro x y z _ _
    have hb := p.hb
    have hq := p.hq
    have hy : (0 : ℝ) ≤ y := by positivity
    have hx : (0 : ℝ) ≤ x := by positivity
    have hz : (0 : ℝ) ≤ z := by positivity
    have b₁ := mul_le_mul_of_nonneg_right hb.1 hy
    have b₂ := mul_le_mul_of_nonneg_right hb.2 hy
    have q₁ := mul_le_mul_of_nonneg_right hq.1 hy
    have q₂ := mul_le_mul_of_nonneg_right hq.2 hy
    simp only [pow_zero, one_mul, U,V,Wt,abs_le]
    constructor <;> constructor <;> linarith
  | succ k ih =>
    obtain ⟨N,hN,ih⟩ := ih
    let c : ℝ := 0.98^k
    have hc : 0 < c := by unfold c; positivity
    refine ⟨3*(N+200/c)+30,by positivity,?_⟩
    intro i j y H h
    cases H with
    | start =>
      simp only [Nat.cast_zero,Wt] at h
      have : 0 < 200/c := by positivity
      linarith
    | @next x y z r H hr =>
      push_cast at h ⊢
      have hx : (0 : ℝ) ≤ x := by positivity
      have hy : (0 : ℝ) ≤ y := by positivity
      have hz : (0 : ℝ) ≤ z := by positivity
      have hr₀ : (0 : ℝ) ≤ r := by positivity
      have hr₂ : (r : ℝ) ≤ 2 := by exact_mod_cast hr
      have large : N + 200/c ≤ Wt x y z := by unfold Wt at *; linarith
      have hd : 0 < 200/c := by positivity
      obtain ⟨hu,hv⟩ := ih x y z H (by linarith)
      obtain ⟨u,v⟩ := advance p x y z r _ hu hv hr₀ hr₂
      have grow : 1.65 * Wt x y z ≤ Wt (y+2*(z : ℝ)+r+1) ((x : ℝ)+z) y := by
        unfold Wt; linarith
      have big := (div_le_iff₀ hc).mp (show 200/c ≤ Wt x y z by linarith)
      have cut : 1.6*(c*Wt x y z)+3 ≤ 0.98^(k+1)*Wt (y+2*(z : ℝ)+r+1) ((x : ℝ)+z) y := by
        rw [pow_succ]
        change _ ≤ c * _ * _
        linarith [mul_le_mul_of_nonneg_left grow hc.le]
      exact ⟨u.trans cut,v.trans cut⟩

private theorem errorBound (p : Params) (x y z t : ℝ)
    (hu : |U p x y z| ≤ t) (hv : |V p y z| ≤ t) :
    |3*x+6*y+7*z-p.m*(x+y+z)| ≤ 4*t := by
  have id : 3*x+6*y+7*z-p.m*(x+y+z) =
      (3-p.m)*U p x y z + (8.5-1.5*p.m)*V p y z := by
    unfold U V
    linear_combination -y * p.eq₃
  have hm := p.hm
  have h₁ : |3-p.m| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |8.5-1.5*p.m| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 4*t = 2*t+2*t by ring]
  exact add_le_add (mul_le_mul h₁ hu (abs_nonneg _) (by norm_num))
    (mul_le_mul h₂ hv (abs_nonneg _) (by norm_num))

theorem conv (p : Params) : Tendsto (fun n : ℕ => (a n : ℝ)/n) atTop (𝓝 p.m) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/88 by positivity)
    (show (0.98 : ℝ) < 1 by norm_num)
  obtain ⟨N,hN,h⟩ := shrink p k
  obtain ⟨K,hK⟩ := exists_nat_gt N
  refine ⟨K,?_⟩
  intro n hn
  have hNn : N < n := hK.trans_le (by exact_mod_cast hn)
  have pos := hN.trans_lt hNn
  obtain ⟨x,y,z,H,e,f⟩ := dataN n
  have en : (x : ℝ)+y+z = n := by exact_mod_cast e
  have fn : (a n : ℝ) = 3*(x : ℝ)+6*(y : ℝ)+7*(z : ℝ) := by exact_mod_cast f
  have hx : (0 : ℝ) ≤ x := by positivity
  have hy : (0 : ℝ) ≤ y := by positivity
  have hz : (0 : ℝ) ≤ z := by positivity
  obtain ⟨hu,hv⟩ := h x y z H (by unfold Wt; linarith)
  have hb := errorBound p x y z _ hu hv
  rw [en,← fn] at hb
  rw [Real.dist_eq, show (a n : ℝ)/n - p.m = ((a n : ℝ)-p.m*n)/n by field_simp,abs_div,abs_of_pos pos, div_lt_iff₀ pos]
  have small : Wt x y z ≤ 22*(n : ℝ) := by unfold Wt; linarith
  have s := mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ 0.98^k by positivity)
  have t := mul_lt_mul_of_pos_right hk pos
  exact hb.trans_lt (by linarith)
end GapProof

theorem OMA.solution : type_of% @OMA.S_oeis_a285564_c2.main := by
  obtain ⟨p⟩ := GapProof.params
  refine ⟨rfl,p.m,p.hm,GapProof.conv p,?_⟩
  intro n hn
  have hm := p.hm
  by_cases h : 2 ≤ n
  · obtain ⟨l,u⟩ := GapProof.bounds n h
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hl : (4 : ℝ) ≤ (a n : ℝ)/n := (le_div_iff₀ pos).2 (by exact_mod_cast l)
    have hu : (a n : ℝ)/n ≤ 6 := (div_le_iff₀ pos).2 (by exact_mod_cast u)
    exact iff_of_true ⟨by linarith,by linarith⟩ h
  · have e : n = 1 := by omega
    subst n
    rw [show a 1 = 3 by rfl]
    apply iff_of_false _ h
    intro H
    have lo := H.1
    norm_num at lo
    linarith
