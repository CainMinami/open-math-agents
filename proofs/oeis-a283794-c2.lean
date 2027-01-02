import OMAStatements.S_oeis_a283794_c2

open OMA.S_oeis_a283794_c2 Filter Topology

namespace A283794

def seg : ℕ → List Bool
  | 0 => [true, false, false]
  | t+1 => step (seg t)

lemma splitStep (x y : List Bool) :
    step (x ++ true :: y) = step x ++ step (true :: y) := by
  induction x using step.induct with
  | case1 b xs ih => simp [step, ih]
  | case2 b xs h ih =>
    cases xs with
    | nil => simp [step]
    | cons c cs =>
      cases c
      · simp_all
      · simp [step] at ih ⊢
        exact ih
  | case3 => simp [step]

lemma starts (y : List Bool) : ∃ z, step (true :: y) = true :: z := by
  cases y with
  | nil => exact ⟨[], rfl⟩
  | cons b bs => cases b <;> simp [step]

lemma stable (k t : ℕ) (h : k + 2 ≤ t) :
    ∃ y, word t = seg k ++ true :: y := by
  induction k generalizing t with
  | zero =>
    induction t, h using Nat.le_induction with
    | base => exact ⟨[true,false,false,false], rfl⟩
    | succ t _ ih =>
      obtain ⟨y, hy⟩ := ih
      rw [word, hy, splitStep]
      exact ⟨false :: step (true :: y), rfl⟩
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨y, hy⟩ := ih t (by omega)
      obtain ⟨z, hz⟩ := starts y
      rw [word, hy, splitStep, hz, seg]
      exact ⟨z, rfl⟩

def bonus : List Bool → ℕ
  | false :: _ => 1
  | _ => 0

lemma growth (x : List Bool) :
    (step x).length + 2 * x.count true = x.length + 2 * (step x).count true ∧
    x.length + 2 * x.count true ≤ 3 * (step x).count true + bonus x := by
  induction x using step.induct with
  | case1 b xs ih =>
    have hb : bonus xs ≤ 1 := by
      cases xs with
      | nil => decide
      | cons c cs => cases c <;> simp [bonus]
    cases b <;> simp [step, bonus] <;> omega
  | case2 b xs h ih =>
    cases xs with
    | nil => cases b <;> decide
    | cons c cs =>
      cases c
      · simp_all
      · cases b <;> simp [step, bonus] at ih ⊢ <;> omega
  | case3 => decide

def size (k : ℕ) := (seg k).count true

lemma rate (k : ℕ) : k + 1 ≤ size k ∧ (seg k).length = 2 * size k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have g := growth (seg k)
    have hb : bonus (seg k) ≤ 1 := by
      generalize seg k = x
      cases x with
      | nil => decide
      | cons b bs => cases b <;> simp [bonus]
    unfold size at *
    rw [seg]
    omega

lemma grow (k : ℕ) : 4 * size k ≤ 3 * size (k+1) := by
  have g := growth (seg k)
  have e := (rate k).2
  have hb : bonus (seg k) ≤ 1 := by
    generalize seg k = x
    cases x with
    | nil => decide
    | cons b bs => cases b <;> simp [bonus]
  unfold size at *
  rw [seg]
  omega

/- The excess of zeros over ones changes by the same amount across
a whole token and its image. Within a new token it deviates by at most
one beyond the old range. -/
def safe (k : ℕ) : ℤ → List Bool → Prop
  | d, [] => - (k : ℤ) ≤ d ∧ d ≤ k
  | d, true :: xs => (- (k : ℤ) ≤ d ∧ d ≤ k) ∧ safe k (d-1) xs
  | d, false :: xs => (- (k : ℤ) ≤ d ∧ d ≤ k) ∧ safe k (d+1) xs

lemma expand (k : ℕ) (x : List Bool) (d : ℤ) (hx : safe k d x) :
    safe (k+1) d (step x) := by
  induction x using step.induct generalizing d with
  | case1 b xs ih =>
    cases b <;> simp only [step, safe] at hx ⊢
    · have h := ih _ hx.2.2
      rw [show d - 1 + 1 + 1 + 1 = d + 1 + 1 by ring]
      exact ⟨by omega, by omega, by omega, by omega, h⟩
    · have h := ih _ hx.2.2
      rw [show d - 1 + 1 + 1 - 1 = d - 1 + 1 by ring]
      exact ⟨by omega, by omega, by omega, by omega, h⟩
  | case2 b xs h ih =>
    have e : step (b :: xs) = b :: step xs := by
      cases xs with
      | nil => rfl
      | cons c cs => cases c <;> simp_all [step]
    rw [e]
    cases b <;> simp only [safe] at hx ⊢ <;> exact ⟨by omega, ih _ hx.2⟩
  | case3 => simp only [safe, step] at hx ⊢; omega

lemma controlled (k : ℕ) : safe (k+1) 0 (seg k) := by
  induction k with
  | zero => simp [seg, safe]
  | succ k ih => exact expand _ _ _ ih

lemma findBit (x : List Bool) (k : ℕ) (d : ℤ) (p i : ℕ)
    (hx : safe k d x) (hi : i < x.count true) :
    ∃ q : ℕ, (∀ y, locate (x ++ y) p i = some q) ∧
      -(k : ℤ) ≤ d + q - p - 2 * i - 1 ∧ d + q - p - 2 * i - 1 ≤ k := by
  induction x generalizing d p i with
  | nil => simp at hi
  | cons b xs ih =>
    cases b <;> simp only [safe] at hx
    · simp at hi
      obtain ⟨q, hq, h⟩ := ih _ (p+1) i hx.2 hi
      exact ⟨q, fun y => hq y, by omega⟩
    · cases i with
      | zero =>
        have h : -(k : ℤ) ≤ d-1 ∧ d-1 ≤ k := by
          have hh := hx.2
          cases xs with
          | nil => exact hh
          | cons c cs => cases c <;> exact hh.1
        exact ⟨p, fun y => rfl, by omega⟩
      | succ i =>
        simp at hi
        obtain ⟨q, hq, h⟩ := ih _ (p+1) i hx.2 hi
        exact ⟨q, fun y => hq y, by omega⟩

lemma large (k : ℕ) (hk : 7 ≤ k) :
    4 * (k+2) ≤ size k ∧ (k+2)^2 ≤ 2 * size k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have g := grow k
    constructor
    · omega
    · nlinarith [ih.2, Nat.mul_le_mul_right k hk]

def bounds (n p : ℕ) : Prop :=
  (n = 1 → p = 1) ∧ (n = 4 → p = 9) ∧
  (n ≠ 4 → 4*p < 9*n) ∧ (2 ≤ n → n < p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma initial (i : Fin 54) :
    bounds (i.val+1) ((locate (seg 7) 1 i.val).getD 0) := by
  revert i
  unfold bounds
  decide +kernel

lemma position (n : ℕ) (hn : 1 ≤ n) :
    ∃ p, isPosition n p ∧ bounds n p ∧
      ∃ e : ℕ, e^2 ≤ 64*n ∧ 2*n ≤ p+e ∧ p ≤ 2*n+e := by
  have ex : ∃ k, 7 ≤ k ∧ n ≤ size k :=
    ⟨n+7, by omega, by have := rate (n+7); omega⟩
  let k := Nat.find ex
  have hk : 7 ≤ k ∧ n ≤ size k := Nat.find_spec ex
  have hi : n-1 < (seg k).count true := by change n-1 < size k; omega
  obtain ⟨p, hp, hlow, hupp⟩ := findBit _ _ _ 1 _ (controlled k) hi
  have he : 2*n ≤ p+(k+1) ∧ p ≤ 2*n+(k+1) := by omega
  refine ⟨p, ?_, ?_⟩
  · apply eventually_atTop.2
    refine ⟨k+2, fun t ht => ?_⟩
    obtain ⟨y, hy⟩ := stable k t ht
    rw [hy]
    exact hp _
  by_cases h : k = 7
  · have hs : size 7 = 54 := by decide
    have hn' : n ≤ 54 := by rw [h] at hk; omega
    have hx := initial ⟨n-1, by omega⟩
    change bounds (n-1+1) ((locate (seg 7) 1 (n-1)).getD 0) at hx
    have hq := hp []
    rw [List.append_nil, h] at hq
    rw [Nat.sub_add_cancel hn, hq] at hx
    refine ⟨hx, k+1, ?_, he⟩
    rw [h]
    norm_num
    omega
  · have hm : ¬ (7 ≤ k-1 ∧ n ≤ size (k-1)) :=
      Nat.find_min ex (show k-1 < k by omega)
    have hl := large (k-1) (by omega)
    rw [show k-1+2 = k+1 by omega] at hl
    exact ⟨by unfold bounds; omega, k+1, by omega, he⟩

lemma limit (a : ℕ → ℕ) (ha : ∀ n, 1 ≤ n →
    ∃ e : ℕ, e^2 ≤ 64*n ∧ 2*n ≤ a n+e ∧ a n ≤ 2*n+e) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (64 / ε^2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨e, he, hl, hu⟩ := ha n hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbig : (64 : ℝ) < n * ε^2 :=
    (div_lt_iff₀ (by positivity : 0 < ε^2)).mp
      (hN.trans_le (by exact_mod_cast hn))
  have hsq : (e : ℝ)^2 ≤ 64*n := by exact_mod_cast he
  have herr : (e : ℝ) < ε*n := by
    have hlt : (e : ℝ)^2 < (ε*n)^2 := by
      apply hsq.trans_lt
      convert mul_lt_mul_of_pos_right hbig hn0 using 1
      ring
    nlinarith [mul_pos hε hn0]
  have h₁ : 2*(n : ℝ) ≤ a n + (e : ℝ) := by exact_mod_cast hl
  have h₂ : (a n : ℝ) ≤ 2*(n : ℝ) + e := by exact_mod_cast hu
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hn0, div_lt_iff₀ hn0]
  constructor <;> linarith

end A283794

theorem OMA.solution : type_of% @OMA.S_oeis_a283794_c2.main := by
  choose! a ha using A283794.position
  refine ⟨a, fun n hn => (ha n hn).1, A283794.limit a (fun n hn => (ha n hn).2.2),
    (ha 1 le_rfl).2.1.1 rfl, (ha 4 (by decide)).2.1.2.1 rfl, ?_, ?_⟩
  · intro n hn h4
    have h : 4 * (a n : ℝ) < 9 * (n : ℝ) := by
      exact_mod_cast (ha n hn).2.1.2.2.1 h4
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hn0]
    linarith
  · intro n hn
    have h : (n : ℝ) < a n := by
      exact_mod_cast (ha n (by omega)).2.1.2.2.2 hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [sub_lt_comm, lt_div_iff₀ hn0]
    linarith
