import OMAStatements.S_oeis_a289113_c2

open Filter Topology OMA.S_oeis_a289113_c2

namespace ZeroPositions

/- Seven blocks synchronize the greedy substitution. The two bits 01 at the
right end of each image are carried over to the next block. -/
inductive Tile where
  | X | Y | Z | F | W | Q | R

open Tile

def headWord : List ℕ :=
  [0,0,1,0,0,0,1,0,0,1,0,0,0,1,0,1,1,0,0,1,0,0,1,1,0,1,1,0,0,1,0,1,1,0]

def block : ℕ → Tile → List ℕ
  | 0, X => [0,1,1,0]
  | 0, Y => [0,1,0,1,1,0]
  | 0, Z => [1,1,0]
  | 0, F => [0,1,0,1,0,0,1,1,0,0,1,0,1,1,0]
  | 0, W => [0,1,0,1,0,0,1,0,1,1,0,1,1,0]
  | 0, Q => [0,1,0,0,0,1,1,0,0,1,1,0]
  | 0, R => [0,1,0,0,1,1,0,0,1,0,1,1,0]
  | k+1, X => block k Y
  | k+1, Y => block k Y ++ block k Z
  | k+1, Z => block k X
  | k+1, F => (block k Y ++ block k Z) ++ block k W
  | k+1, W => (block k Y ++ block k Z) ++ block k Q
  | k+1, Q => block k Y ++ block k R
  | k+1, R => block k Y ++ block k W

def full : ℕ → List ℕ
  | 0 => headWord
  | k+1 => full k ++ (block k F ++ block k Z)

def carries (u v : List ℕ) : Prop :=
  ∀ l, [0,1] ++ step (u ++ l) = v ++ ([0,1] ++ step l)

lemma joins {u v w z} (h : carries u v) (g : carries w z) :
    carries (u ++ w) (v ++ z) := by
  intro l
  rw [List.append_assoc, h, g, List.append_assoc]

lemma sync (k : ℕ) (c : Tile) : carries (block k c) (block (k+1) c) := by
  induction k generalizing c with
  | zero => cases c <;> intro l <;> rfl
  | succ k ih =>
    cases c
    · exact ih Y
    · exact joins (ih Y) (ih Z)
    · exact ih X
    · exact joins (joins (ih Y) (ih Z)) (ih W)
    · exact joins (joins (ih Y) (ih Z)) (ih Q)
    · exact joins (ih Y) (ih R)
    · exact joins (ih Y) (ih W)

lemma grow (k : ℕ) (l : List ℕ) :
    step (full k ++ l) = full (k+1) ++ ([0,1] ++ step l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h := joins (sync k F) (sync k Z)
    rw [full, List.append_assoc, ih, h]
    exact (List.append_assoc _ _ _).symm

lemma contained (k : ℕ) : ∀ᶠ i in atTop, full k <+: iter i := by
  induction k with
  | zero =>
    apply eventually_atTop.2
    refine ⟨6, ?_⟩
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨[0,1,0,1,0,0,1,1,0,0,1,0,1,1,1,1], by decide⟩
    | succ i _ ih =>
      obtain ⟨l, hl⟩ := ih
      rw [iter, ← hl, grow]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  | succ k ih =>
    obtain ⟨N, h⟩ := eventually_atTop.1 ih
    apply eventually_atTop.2
    refine ⟨N+1, ?_⟩
    rintro (_|i) hi
    · omega
    obtain ⟨l, hl⟩ := h i (by omega)
    rw [iter, ← hl, grow]
    exact List.prefix_append _ _

lemma splitPrefix {u v w : List ℕ} (h : u <+: v ++ w) :
    u <+: v ∨ ∃ s, u = v ++ s ∧ s <+: w := by
  obtain ⟨l, hl⟩ := h
  rcases List.append_eq_append_iff.mp hl with ⟨s, hs, _⟩ | ⟨s, hs, ht⟩
  · exact .inl ⟨s, hs.symm⟩
  · exact .inr ⟨s, hs, l, ht.symm⟩

lemma many (k : ℕ) : 2 ≤ (block k Y).count 0 ∧
    2*k+2 ≤ (block k F).count 0 ∧ 2*k+2 ≤ (block k W).count 0 ∧
    2*k+2 ≤ (block k Q).count 0 ∧ 2*k+2 ≤ (block k R).count 0 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [block, List.count_append]; omega

lemma enough (k : ℕ) : k^2 + 20 ≤ (full k).count 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [full, List.count_append, List.count_append]
    have h := (many k).2.1
    nlinarith

lemma locate (w : List ℕ) (n : ℕ) (hn : 1 ≤ n) (h : n ≤ w.count 0) :
    ∃ u v : List ℕ, w = u ++ 0 :: v ∧ u.count 0 + 1 = n := by
  induction w generalizing n with
  | nil => simp at h; omega
  | cons b w ih =>
    by_cases hb : b = 0
    · subst b
      by_cases he : n = 1
      · exact ⟨[], w, rfl, he.symm⟩
      simp at h
      obtain ⟨u,v,hv,hu⟩ := ih (n-1) (by omega) (by omega)
      exact ⟨0 :: u, v, by rw [hv]; rfl, by simp; omega⟩
    · simp [hb] at h
      obtain ⟨u,v,hv,hu⟩ := ih n hn h
      exact ⟨b :: u, v, by rw [hv]; rfl, by simp [hb, hu]⟩

lemma uniquePos {n p q : ℕ} (hp : position n p) (hq : position n q) : p = q := by
  obtain ⟨i, ⟨u,v,hu,hp',hn⟩, w,z,hw,hq',hm⟩ := (hp.and hq).exists
  rcases List.append_eq_append_iff.mp (hu.symm.trans hw) with
    ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  all_goals
    cases s with
    | nil => simp only [List.append_nil] at *; omega
    | cons b s =>
      simp only [List.cons_append, List.cons.injEq] at hs
      have hb : b = 0 := by first | exact hs.1 | exact hs.1.symm
      subst b
      simp only [List.count_append, List.count_cons_self] at *
      omega

lemma realize (n : ℕ) (hn : 1 ≤ n) : position n (a n) ∧
    ∃ u : List ℕ, u <+: full n ∧ u.count 0 = n ∧ u.length = a n := by
  obtain ⟨u,v,hw,hu⟩ := locate (full n) n hn (by nlinarith [enough n])
  have hp : position n (u.length + 1) := by
    filter_upwards [contained n] with i hi
    obtain ⟨l, hl⟩ := hi
    exact ⟨u, v ++ l, by rw [← hl, hw, List.append_assoc]; rfl, rfl, hu⟩
  have ha : position n (a n) := Nat.sInf_mem (s := {p | position n p}) ⟨_, hp⟩
  refine ⟨ha, u ++ [0], ⟨v, by rw [hw, List.append_assoc]; rfl⟩, ?_, ?_⟩
  · simpa using hu
  · simpa using uniquePos hp ha


/- The discrepancy of a finite word measures the excess of m times its
zero count over its length. On X,Y,Z the substitution acts by
(x,y,z) ↦ (y,y+z,x). Its contracting plane determines m. -/
def d (m : ℝ) (u : List ℕ) : ℝ := m * (u.count 0 : ℝ) - u.length

lemma addD (m : ℝ) (u v : List ℕ) : d m (u ++ v) = d m u + d m v := by
  simp only [d, List.count_append, List.length_append, Nat.cast_add]
  ring

def val (m : ℝ) (k : ℕ) (c : Tile) : ℝ := d m (block k c)

lemma recX (m : ℝ) (k : ℕ) : val m (k+1) X = val m k Y := by rfl
lemma recY (m : ℝ) (k : ℕ) : val m (k+1) Y = val m k Y + val m k Z :=
  addD _ _ _
lemma recZ (m : ℝ) (k : ℕ) : val m (k+1) Z = val m k X := by rfl

lemma exceptional (m : ℝ) (k : ℕ) :
    val m k F = 2 - val m k X + 3 * val m k Y + val m k Z ∧
    val m k W = 2 + val m k X + val m k Y + 2 * val m k Z ∧
    val m k Q = 2 + 2 * val m k X + val m k Y ∧
    val m k R = 2 + 2 * val m k Y + val m k Z := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [val, d, block] <;> ring
  | succ k ih =>
    unfold val at *
    simp only [block, addD]
    rcases ih with ⟨_, hw, hq, hr⟩
    rw [hw, hq, hr]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

structure Root (t m : ℝ) : Prop where
  lo : 0.6823 ≤ t
  hi : t ≤ 0.6824
  eqn : t^3 + t = 1
  slope : m = 1 + t + t^2

lemma root_exists : ∃ t m, Root t m := by
  have h := intermediate_value_Icc (a := (0.6823 : ℝ)) (b := 0.6824)
    (f := fun t => t^3 + t) (by norm_num) (by fun_prop)
  obtain ⟨t, ht, he⟩ := h (show (1 : ℝ) ∈ _ from by norm_num [Set.mem_Icc])
  exact ⟨t, _, ht.1, ht.2, he, rfl⟩

variable {t m : ℝ}

lemma Root.bounds (h : Root t m) : 2.14 ≤ m ∧ m < 2.15 := by
  rw [h.slope]
  constructor <;> nlinarith [h.lo, h.hi]

lemma Root.cubic (h : Root t m) : m^3 = (m+1)^2 := by
  have h₁ : (m+1)*t = m := by
    rw [h.slope]
    linear_combination h.eqn
  have h₂ : m*t^2 = 1 := by
    rw [h.slope]
    linear_combination (t+1)*h.eqn
  calc
    m^3 = m * ((m+1)*t)^2 := by rw [h₁]; ring
    _ = (m+1)^2 * (m*t^2) := by ring
    _ = (m+1)^2 := by rw [h₂, mul_one]

def energy (t x z : ℝ) : ℝ := x^2 + t^2*x*z + t*z^2

lemma contract (h : Root t m) (k : ℕ) :
    val m k Y + t^2 * val m k X + t * val m k Z = 0 ∧
    energy t (val m k X) (val m k Z) = t^2 * t^k := by
  induction k with
  | zero =>
    norm_num [val, d, block, energy, h.slope]
    constructor
    · linear_combination (2*t+3) * h.eqn
    · linear_combination (2*t^3+5*t^2-4) * h.eqn
  | succ k ih =>
    rw [recX, recY, recZ, pow_succ t k, ← mul_assoc, ← ih.2]
    constructor
    · linear_combination (1+t^2)*ih.1 - (t * val m k X + val m k Z)*h.eqn
    · unfold energy
      linear_combination (val m k Y - t * val m k Z) * ih.1

lemma z_bound (h : Root t m) (k : ℕ) :
    |val m k Z| ≤ 0.88 * (0.83 : ℝ)^k := by
  have ht : t^2 ≤ 0.47 := by nlinarith [h.lo, h.hi]
  have ht4 : t^4 ≤ 0.25 := by nlinarith [sq_nonneg t]
  have hl (x z : ℝ) : 0.61*z^2 ≤ energy t x z := by
    unfold energy
    have hh : 0 ≤ (t - 0.61 - t^4/4) * z^2 :=
      mul_nonneg (by linarith [h.lo]) (sq_nonneg _)
    nlinarith [sq_nonneg (x + t^2*z/2)]
  have hs := hl (val m k X) (val m k Z)
  rw [(contract h k).2] at hs
  have hp : t^k ≤ ((0.83 : ℝ)^2)^k :=
    pow_le_pow_left₀ (by linarith [h.lo]) (by linarith [h.hi]) _
  rw [← pow_mul, mul_comm 2 k, pow_mul] at hp
  have hu := mul_le_mul ht hp (pow_nonneg (by linarith [h.lo]) _) (by norm_num)
  have hnon : 0 ≤ 0.88 * (0.83 : ℝ)^k := by positivity
  nlinarith [sq_abs (val m k Z), sq_nonneg ((0.83 : ℝ)^k)]

lemma small (h : Root t m) (k : ℕ) :
    |val m k X| ≤ 0.74 * (0.83 : ℝ)^k ∧
    |val m k Y| ≤ 0.61 * (0.83 : ℝ)^k ∧
    |val m k Y + val m k Z| ≤ 0.51 * (0.83 : ℝ)^k := by
  have hx := z_bound h (k+1)
  have hy := z_bound h (k+1+1)
  have hz := z_bound h (k+1+1+1)
  simp only [recZ, recX, recY, pow_succ] at hx hy hz
  have hp : 0 ≤ (0.83 : ℝ)^k := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩


lemma layer_bounds (h : Root t m) (k : ℕ) :
    -1 ≤ val m k F ∧ val m k F ≤ 5 ∧
    0 ≤ val m k F + val m k Z ∧ val m k F + val m k Z ≤ 5 := by
  obtain ⟨hx, hy, hz⟩ := small h k
  rw [abs_le] at hx hy hz
  have hf := (exceptional m k).1
  have hp : (0.83 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  cases k with
  | zero =>
    norm_num [val, d, block]
    linarith [h.bounds.1]
  | succ k =>
    have hq : (0.83 : ℝ)^(k+1) ≤ 0.83 := by
      rw [pow_succ]
      linarith [show (0.83 : ℝ)^k ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
    linarith

/- At each depth the only possible nonempty strings of complete siblings
before a partial block are Y and YZ. Sum their geometric error bounds. -/
def controlled (m : ℝ) (k : ℕ) (w : List ℕ) : Prop :=
  ∀ u : List ℕ, u <+: w →
    -6 + 4 * (0.83 : ℝ)^k ≤ d m u ∧ d m u ≤ 22 - 4 * (0.83 : ℝ)^k

lemma relax {k : ℕ} {w : List ℕ} (hw : controlled m k w) : controlled m (k+1) w := by
  intro u hu
  rw [pow_succ]
  have hp : 0 ≤ (0.83 : ℝ)^k := by positivity
  have hb := hw _ hu
  constructor <;> linarith

lemma extend {k : ℕ} {v w : List ℕ}
    (hv : controlled m (k+1) v) (hw : controlled m k w)
    (hd : |d m v| ≤ 0.61 * (0.83 : ℝ)^k) : controlled m (k+1) (v ++ w) := by
  intro u hu
  rw [pow_succ]
  have hp : 0 ≤ (0.83 : ℝ)^k := by positivity
  rcases splitPrefix hu with hl | ⟨s, rfl, hs⟩
  · simpa only [pow_succ] using hv _ hl
  · rw [addD]
    have hb := hw _ hs
    rw [abs_le] at hd
    constructor <;> linarith

lemma baseControl (h : Root t m) (c : Tile) : controlled m 0 (block 0 c) := by
  intro u hu
  have hl : (block 0 c).length ≤ 15 := by cases c <;> decide
  have hn : (block 0 c).count 0 ≤ 8 := by cases c <;> decide
  have htest : ∀ i : Fin 16, ((block 0 c).take i).length ≤
      2 * ((block 0 c).take i).count 0 + 2 := by cases c <;> decide
  have hf := htest ⟨u.length, by have := hu.length_le; omega⟩
  change ((block 0 c).take u.length).length ≤
      2 * ((block 0 c).take u.length).count 0 + 2 at hf
  rw [← List.prefix_iff_eq_take.mp hu] at hf
  have hl' : (u.length : ℝ) ≤ 2 * (u.count 0 : ℝ) + 2 := by exact_mod_cast hf
  have hn' : (u.count 0 : ℝ) ≤ 8 := by exact_mod_cast (hu.count_le 0).trans hn
  unfold d
  rw [pow_zero]
  have hpos : 0 ≤ (u.count 0 : ℝ) := by positivity
  constructor <;> nlinarith [h.bounds.1, h.bounds.2, Nat.cast_nonneg (α := ℝ) u.length]

lemma allControl (h : Root t m) (k : ℕ) (c : Tile) : controlled m k (block k c) := by
  induction k generalizing c with
  | zero => exact baseControl h c
  | succ k ih =>
    obtain ⟨_, hy, hz⟩ := small h k
    have h1 : |d m (block k Y)| ≤ 0.61 * (0.83 : ℝ)^k := hy
    have h2 : |d m (block k Y ++ block k Z)| ≤ 0.61 * (0.83 : ℝ)^k := by
      rw [addD]
      exact hz.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have pair := extend (relax (ih Y)) (ih Z) h1
    cases c
    · exact relax (ih Y)
    · exact extend (relax (ih Y)) (ih Z) h1
    · exact relax (ih X)
    · exact extend pair (ih W) h2
    · exact extend pair (ih Q) h2
    · exact extend (relax (ih Y)) (ih R) h1
    · exact extend (relax (ih Y)) (ih W) h1


lemma fullBounds (h : Root t m) (k : ℕ) :
    8 ≤ d m (full k) ∧ d m (full k) ≤ 10 + 5 * (k : ℝ) := by
  induction k with
  | zero =>
    norm_num [d, full, headWord]
    constructor <;> linarith [h.bounds.1, h.bounds.2]
  | succ k ih =>
    rw [full, addD, addD, Nat.cast_succ]
    have hb := layer_bounds h k
    unfold val at hb
    constructor <;> linarith

lemma layerPrefix (h : Root t m) (k : ℕ) {u : List ℕ}
    (hu : u <+: block k F ++ block k Z) : -7 ≤ d m u ∧ d m u ≤ 27 := by
  have hp : 0 ≤ (0.83 : ℝ)^k := by positivity
  rcases splitPrefix hu with hl | ⟨s,rfl,hs⟩
  · have hb := allControl h k F _ hl
    constructor <;> linarith
  · rw [addD]
    have hb := allControl h k Z _ hs
    have hf := layer_bounds h k
    unfold val at hf
    constructor <;> linarith

/- Up through layer k we have accumulated at most linear discrepancy.
The preceding complete layers already contain at least k² zeros. -/
lemma prefixBounds (h : Root t m) (k : ℕ) {u : List ℕ} (hu : u <+: full k)
    (hn : 1 ≤ u.count 0) :
    0 < d m u ∧ (u.length = u.count 0 → u.count 0 ≤ 2) ∧
    ∃ j : ℕ, j^2 ≤ u.count 0 ∧ d m u ≤ 37 + 5 * (j : ℝ) := by
  induction k generalizing u with
  | zero =>
    have test : ∀ i : Fin 35, let v := (full 0).take i
        v.length ≤ 2 * v.count 0 ∧ (v.length = v.count 0 → v.count 0 ≤ 2) := by
      decide
    have hu' : u.length ≤ 34 := hu.length_le
    have hb := test ⟨u.length, by omega⟩
    dsimp only at hb
    rw [← List.prefix_iff_eq_take.mp hu] at hb
    have hl : (u.length : ℝ) ≤ 2 * (u.count 0 : ℝ) := by exact_mod_cast hb.1
    have hn' : (1 : ℝ) ≤ u.count 0 := by exact_mod_cast hn
    refine ⟨?_, hb.2, 0, by norm_num, ?_⟩
    · unfold d
      nlinarith [h.bounds.1]
    · have hs : (u.count 0 : ℝ) ≤ 20 := by
        exact_mod_cast (hu.count_le 0).trans (show (full 0).count 0 ≤ 20 by decide)
      have ht : (u.count 0 : ℝ) ≤ u.length := by exact_mod_cast List.count_le_length
      unfold d
      norm_num
      nlinarith [h.bounds.2]
  | succ k ih =>
    rw [full] at hu
    rcases splitPrefix hu with hl | ⟨s, rfl, hs⟩
    · exact ih hl hn
    have hb := layerPrefix h k hs
    have hf := fullBounds h k
    have he := enough k
    rw [addD, List.count_append, List.length_append]
    refine ⟨by linarith, ?_, k, by omega, by linarith⟩
    have hlt : (full k).count 0 < (full k).length := by
      clear he hf ih hs hu hn
      induction k with
      | zero => decide
      | succ j ihj =>
        rw [full, List.count_append, List.length_append]
        exact Nat.add_lt_add_of_lt_of_le ihj List.count_le_length
    have hc : s.count 0 ≤ s.length := List.count_le_length
    omega

lemma firstTwo (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) : position n n := by
  filter_upwards [contained 0] with i hi
  obtain ⟨l, hl⟩ := hi
  rw [← hl]
  interval_cases n
  · exact ⟨[], (full 0).drop 1 ++ l, rfl, rfl, rfl⟩
  · exact ⟨[0], (full 0).drop 2 ++ l, rfl, rfl, rfl⟩

lemma positions (h : Root t m) (n : ℕ) (hn : 1 ≤ n) :
    position n (a n) ∧ n ≤ a n ∧ (a n = n ↔ n ≤ 2) ∧
    0 < m * n - a n ∧ ∃ j : ℕ, j^2 ≤ n ∧ m * n - a n ≤ 37 + 5 * (j : ℝ) := by
  obtain ⟨ha,u,hu,hc,hl⟩ := realize n hn
  have hb := prefixBounds h n hu (by omega)
  unfold d at hb
  rw [hc,hl] at hb
  have hle : u.count 0 ≤ u.length := List.count_le_length
  exact ⟨ha, by omega, ⟨hb.2.1, fun he => uniquePos ha (firstTwo n hn he)⟩, hb.1, hb.2.2⟩

lemma converge (h : Root t m) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    let e := m - b
    have he : 0 < e := sub_pos.mpr hb
    obtain ⟨N,hN⟩ := exists_nat_gt ((74 * e + 25) / e^2)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hNn hn
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hn' : 74 * e + 25 < (n : ℝ) * e^2 :=
      (div_lt_iff₀ (by positivity : 0 < e^2)).mp
        (hN.trans_le (by exact_mod_cast hNn))
    obtain ⟨j,hj,hu⟩ := (positions h n hn).2.2.2.2
    have hj' : (j : ℝ)^2 ≤ n := by exact_mod_cast hj
    have ht : 37 + 5 * (j : ℝ) < e * n := by
      apply lt_of_mul_lt_mul_left _ he.le
      nlinarith [sq_nonneg (e * (j : ℝ) - 5), mul_le_mul_of_nonneg_right hj' (sq_nonneg e)]
    apply (lt_div_iff₀ hpos).2
    dsimp [e] at ht
    linarith
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_lt_iff₀ hpos).2
    linarith [(positions h n hn).2.2.2.1, mul_lt_mul_of_pos_right hb hpos]

end ZeroPositions

open ZeroPositions

theorem OMA.solution : type_of% @OMA.S_oeis_a289113_c2.main := by
  obtain ⟨t,m,h⟩ := root_exists
  have ht := converge h
  refine ⟨m, h.bounds, h.cubic, ht, (tendsto_order.mp ht).1 (m-1) (by linarith), ?_⟩
  intro n hn
  obtain ⟨ha,hle,he,hp,_⟩ := positions h n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (a n : ℝ) / n := (le_div_iff₀ hpos).2 (by
    rw [one_mul]
    exact_mod_cast hle)
  have h2 : (a n : ℝ) / n < m := (div_lt_iff₀ hpos).2 (by linarith)
  refine ⟨ha, by linarith, by linarith, ?_⟩
  rw [sub_right_inj, div_eq_iff hpos.ne', one_mul, Nat.cast_inj]
  exact he

