import OMAStatements.S_oeis_a336090_c2

open OMA.S_oeis_a336090_c2

namespace LastZero

private theorem stable (f g x y : ℕ) (hf : y ≤ f) (hg : y ≤ g) :
    cfLenAux f x y = cfLenAux g x y := by
  induction f generalizing g x y with
  | zero =>
    have : y = 0 := by omega
    cases g <;> simp [cfLenAux, this]
  | succ f ih =>
    cases g with
    | zero =>
      have : y = 0 := by omega
      simp [cfLenAux, this]
    | succ g =>
      by_cases h : y = 0
      · simp [cfLenAux, h]
      have hm := Nat.mod_lt x (Nat.pos_of_ne_zero h)
      simp only [cfLenAux, if_neg h]
      rw [ih g y (x % y) (by omega) (by omega)]

private theorem step (x y : ℕ) (h : 0 < y) :
    cfLen x y = 1 + cfLen y (x % y) := by
  unfold cfLen
  rw [stable y (y+1) x y (by omega) (by omega)]
  rw [cfLenAux, if_neg h.ne', stable y (x % y) y (x % y) (Nat.mod_lt _ h).le le_rfl]

private theorem scale (d x y : ℕ) (hd : 0 < d) :
    cfLen (d*x) (d*y) = cfLen x y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · simp [hy, cfLen, cfLenAux]
    have hp := Nat.pos_of_ne_zero hy
    rw [step _ _ (Nat.mul_pos hd hp), step x y hp, Nat.mul_mod_mul_left,
      ih (x % y) (Nat.mod_lt _ hp) y]

def Good (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ cfLen (n*n) (k*k) = 2 * cfLen n k

theorem liftGood (d n : ℕ) (hd : 0 < d) (h : Good n) : Good (d*n) := by
  obtain ⟨k, hk, hn, he⟩ := h
  refine ⟨d*k, Nat.mul_pos hd hk, Nat.mul_le_mul_left d hn, ?_⟩
  rw [mul_mul_mul_comm d n d n, mul_mul_mul_comm d k d k,
    scale (d*d) _ _ (Nat.mul_pos hd hd), scale d _ _ hd, he]

def Free (n : ℕ) : Prop := ∀ d : ℕ, 2 ≤ d → d ≤ 7 → ¬ d ∣ n

def Cover (r p : ℕ) : Prop := ∀ t : ℕ, Free (r+p*t) → Good (r+p*t)

theorem excluded (r p d : ℕ) (hd : 2 ≤ d ∧ d ≤ 7 ∧ d ∣ r ∧ d ∣ p) : Cover r p := by
  intro t h
  exact (h d hd.1 hd.2.1 (dvd_add hd.2.2.1 (dvd_mul_of_dvd_left hd.2.2.2 t))).elim

theorem point (n k : ℕ) (h : 0 < k ∧ k ≤ n ∧ cfLen (n*n) (k*k) = 2 * cfLen n k) :
    Good n := ⟨k,h⟩

theorem extra (r p : ℕ) (h : Good r) (hs : Cover (r+p) p) : Cover r p := by
  rintro (_ | t) hf
  · simpa using h
  · rw [Nat.mul_succ, add_comm (p*t), ← add_assoc] at hf ⊢
    exact hs t hf

private theorem same (x y k : ℕ) (hk : 0 < k) (h : k ∣ y) :
    cfLen (x+y) k = cfLen x k := by
  rw [step _ _ hk, step x k hk, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_mod]

theorem fixed (r p k : ℕ)
    (h : 0 < k ∧ k ≤ r ∧ k ∣ p ∧ k*k ∣ 2*r*p ∧ k*k ∣ p*p ∧
      cfLen (r*r) (k*k) = 2 * cfLen r k) : Cover r p := by
  obtain ⟨hk,hr,hp,h1,h2,he⟩ := h
  intro t _
  refine ⟨k, hk, by omega, ?_⟩
  rw [show (r+p*t)*(r+p*t) = r*r + (2*r*p*t + p*p*(t*t)) by ring,
    same _ _ _ (Nat.mul_pos hk hk) (dvd_add (dvd_mul_of_dvd_left h1 t)
      (dvd_mul_of_dvd_left h2 (t*t))), same r _ k hk (dvd_mul_of_dvd_left hp t), he]

theorem splitClasses (r p q : ℕ) (hq : 0 < q)
    (h : ∀ i : ℕ, i < q → Cover (r+p*i) (p*q)) : Cover r p := by
  intro t
  have he : r+p*t = (r+p*(t%q))+(p*q)*(t/q) := by
    rw [add_assoc, mul_assoc p q, ← mul_add, Nat.mod_add_div]
  rw [he]
  exact h (t%q) (Nat.mod_lt _ hq) (t/q)

theorem boundary : a 15 = 0 := by decide +kernel

/- 对变化的分母，给出 n/k 和 n²/k² 的逐项连分数展开。
每个商为 x + y*t。从末端往前算分子与分母，始终保存二次多项式的三个系数。
每步检查潜在的三次项为零，以及商为正、最后一项至少为 2。 -/
structure Poly where
  c : ℕ
  b : ℕ
  a : ℕ
  deriving DecidableEq

def Poly.val (f : Poly) (t : ℕ) := f.c + f.b*t + f.a*t*t

def combine (x y : ℕ) (f g : Poly) : Poly :=
  ⟨x*f.c+g.c, x*f.b+y*f.c+g.b, x*f.a+y*f.b+g.a⟩

theorem combine_val (x y : ℕ) (f g : Poly) (h : y*f.a = 0) (t : ℕ) :
    (combine x y f g).val t = g.val t + f.val t * (x+y*t) := by
  simp only [combine, Poly.val]
  have hz : y*f.a*t*t*t = 0 := by rw [h]; simp
  rw [← add_zero (x * f.c + g.c + (x * f.b + y * f.c + g.b) * t + (x * f.a + y * f.b + g.a) * t * t), ← hz]
  ring

structure Expansion where
  num : Poly
  den : Poly
  valid : Bool

def prepend (x y : ℕ) (e : Expansion) : Expansion :=
  ⟨combine x y e.num e.den, e.num, e.valid && decide (y*e.num.a = 0) &&
    decide (0 < x) && (decide (1 < x) || decide (0 < e.den.c))⟩

def expand : List (ℕ × ℕ) → Expansion
  | [] => ⟨⟨1,0,0⟩, ⟨0,0,0⟩, true⟩
  | (x,y) :: ds => prepend x y (expand ds)

theorem expand_ok (ds : List (ℕ × ℕ)) (t : ℕ) (h : (expand ds).valid = true) :
    (expand ds).den.val t < (expand ds).num.val t ∧
    cfLen ((expand ds).num.val t) ((expand ds).den.val t) = ds.length := by
  induction ds with
  | nil => simp [expand, Poly.val, cfLen, cfLenAux]
  | cons d ds ih =>
    rcases d with ⟨x,y⟩
    simp only [expand, prepend, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv,ha⟩,hx⟩,hl⟩ := h
    obtain ⟨hlt,he⟩ := ih hv
    have hp : 0 < (expand ds).num.val t := by omega
    simp only [expand, prepend, combine_val x y _ _ ha, List.length_cons]
    constructor
    · rcases hl with hl | hl
      · have hm := Nat.mul_lt_mul_of_pos_left (show 1 < x+y*t by omega) hp
        omega
      · have hm := Nat.mul_le_mul_left ((expand ds).num.val t) (show 1 ≤ x+y*t by omega)
        have hd : 0 < (expand ds).den.val t := by unfold Poly.val; omega
        omega
    · rw [step _ _ hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, he, add_comm]

def matchesCF (ds : List (ℕ × ℕ)) (f g : Poly) : Prop :=
  (expand ds).valid = true ∧ (expand ds).num = f ∧ (expand ds).den = g

instance (ds : List (ℕ × ℕ)) (f g : Poly) : Decidable (matchesCF ds f g) := by
  unfold matchesCF
  infer_instance

theorem readCF (ds : List (ℕ × ℕ)) (f g : Poly) (h : matchesCF ds f g) (t : ℕ) :
    cfLen (f.val t) (g.val t) = ds.length := by
  rw [← h.2.1, ← h.2.2]
  exact (expand_ok ds t h.1).2

def sq (x y : ℕ) : Poly := ⟨x*x,2*x*y,y*y⟩

theorem sq_val (x y t : ℕ) : (sq x y).val t = (x+y*t)*(x+y*t) := by
  simp only [Poly.val, sq]
  ring

theorem varying (r p s q : ℕ) (ds es : List (ℕ × ℕ))
    (h : 0 < s ∧ s ≤ r ∧ q ≤ p ∧ es.length = 2 * ds.length ∧
      matchesCF ds ⟨r,p,0⟩ ⟨s,q,0⟩ ∧ matchesCF es (sq r p) (sq s q)) : Cover r p := by
  intro t _
  obtain ⟨hs,hr,hq,hl,h1,h2⟩ := h
  refine ⟨s+q*t, by omega, Nat.add_le_add hr (Nat.mul_le_mul_right t hq), ?_⟩
  have he := readCF _ _ _ h2 t
  rw [sq_val, sq_val] at he
  have hd := readCF _ _ _ h1 t
  simp only [Poly.val, zero_mul, add_zero] at hd
  rw [he,hd,hl]

theorem split2 (r p : ℕ)
    (h0 : Cover (r+p*0) (p*2))
    (h1 : Cover (r+p*1) (p*2))
    : Cover r p := by
  apply splitClasses r p 2 (by decide)
  intro i hi
  interval_cases i
  · exact h0
  · exact h1

theorem split3 (r p : ℕ)
    (h0 : Cover (r+p*0) (p*3))
    (h1 : Cover (r+p*1) (p*3))
    (h2 : Cover (r+p*2) (p*3))
    : Cover r p := by
  apply splitClasses r p 3 (by decide)
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2

theorem split5 (r p : ℕ)
    (h0 : Cover (r+p*0) (p*5))
    (h1 : Cover (r+p*1) (p*5))
    (h2 : Cover (r+p*2) (p*5))
    (h3 : Cover (r+p*3) (p*5))
    (h4 : Cover (r+p*4) (p*5))
    : Cover r p := by
  apply splitClasses r p 5 (by decide)
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem split7 (r p : ℕ)
    (h0 : Cover (r+p*0) (p*7))
    (h1 : Cover (r+p*1) (p*7))
    (h2 : Cover (r+p*2) (p*7))
    (h3 : Cover (r+p*3) (p*7))
    (h4 : Cover (r+p*4) (p*7))
    (h5 : Cover (r+p*5) (p*7))
    (h6 : Cover (r+p*6) (p*7))
    : Cover r p := by
  apply splitClasses r p 7 (by decide)
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/- 直接给出 16 至 105 的见证。此后若 n 有 2 至 7 之间的因子 d，
则 n/d 大于 15，可用强归纳和同比例放大。 -/
set_option maxHeartbeats 4000000 in
theorem initial (n : ℕ) (h : 15 < n) (hu : n < 106) : Good n := by
  interval_cases n
  · exact point 16 11 (by decide +kernel)
  · exact point 17 5 (by decide +kernel)
  · exact point 18 7 (by decide +kernel)
  · exact point 19 8 (by decide +kernel)
  · exact point 20 13 (by decide +kernel)
  · exact point 21 17 (by decide +kernel)
  · exact point 22 3 (by decide +kernel)
  · exact point 23 6 (by decide +kernel)
  · exact point 24 11 (by decide +kernel)
  · exact point 25 13 (by decide +kernel)
  · exact point 26 6 (by decide +kernel)
  · exact point 27 16 (by decide +kernel)
  · exact point 28 18 (by decide +kernel)
  · exact point 29 5 (by decide +kernel)
  · exact point 30 23 (by decide +kernel)
  · exact point 31 3 (by decide +kernel)
  · exact point 32 17 (by decide +kernel)
  · exact point 33 15 (by decide +kernel)
  · exact point 34 7 (by decide +kernel)
  · exact point 35 19 (by decide +kernel)
  · exact point 36 5 (by decide +kernel)
  · exact point 37 9 (by decide +kernel)
  · exact point 38 13 (by decide +kernel)
  · exact point 39 8 (by decide +kernel)
  · exact point 40 3 (by decide +kernel)
  · exact point 41 6 (by decide +kernel)
  · exact point 42 5 (by decide +kernel)
  · exact point 43 30 (by decide +kernel)
  · exact point 44 6 (by decide +kernel)
  · exact point 45 19 (by decide +kernel)
  · exact point 46 12 (by decide +kernel)
  · exact point 47 17 (by decide +kernel)
  · exact point 48 22 (by decide +kernel)
  · exact point 49 3 (by decide +kernel)
  · exact point 50 26 (by decide +kernel)
  · exact point 51 8 (by decide +kernel)
  · exact point 52 9 (by decide +kernel)
  · exact point 53 9 (by decide +kernel)
  · exact point 54 5 (by decide +kernel)
  · exact point 55 7 (by decide +kernel)
  · exact point 56 9 (by decide +kernel)
  · exact point 57 24 (by decide +kernel)
  · exact point 58 3 (by decide +kernel)
  · exact point 59 6 (by decide +kernel)
  · exact point 60 31 (by decide +kernel)
  · exact point 61 5 (by decide +kernel)
  · exact point 62 6 (by decide +kernel)
  · exact point 63 10 (by decide +kernel)
  · exact point 64 11 (by decide +kernel)
  · exact point 65 15 (by decide +kernel)
  · exact point 66 9 (by decide +kernel)
  · exact point 67 3 (by decide +kernel)
  · exact point 68 11 (by decide +kernel)
  · exact point 69 13 (by decide +kernel)
  · exact point 70 38 (by decide +kernel)
  · exact point 71 7 (by decide +kernel)
  · exact point 72 10 (by decide +kernel)
  · exact point 73 17 (by decide +kernel)
  · exact point 74 18 (by decide +kernel)
  · exact point 75 17 (by decide +kernel)
  · exact point 76 3 (by decide +kernel)
  · exact point 77 6 (by decide +kernel)
  · exact point 78 16 (by decide +kernel)
  · exact point 79 5 (by decide +kernel)
  · exact point 80 6 (by decide +kernel)
  · exact point 81 17 (by decide +kernel)
  · exact point 82 12 (by decide +kernel)
  · exact point 83 7 (by decide +kernel)
  · exact point 84 10 (by decide +kernel)
  · exact point 85 3 (by decide +kernel)
  · exact point 86 5 (by decide +kernel)
  · exact point 87 11 (by decide +kernel)
  · exact point 88 12 (by decide +kernel)
  · exact point 89 9 (by decide +kernel)
  · exact point 90 29 (by decide +kernel)
  · exact point 91 21 (by decide +kernel)
  · exact point 92 5 (by decide +kernel)
  · exact point 93 9 (by decide +kernel)
  · exact point 94 3 (by decide +kernel)
  · exact point 95 6 (by decide +kernel)
  · exact point 96 44 (by decide +kernel)
  · exact point 97 13 (by decide +kernel)
  · exact point 98 6 (by decide +kernel)
  · exact point 99 25 (by decide +kernel)
  · exact point 100 17 (by decide +kernel)
  · exact point 101 11 (by decide +kernel)
  · exact point 102 16 (by decide +kernel)
  · exact point 103 3 (by decide +kernel)
  · exact point 104 5 (by decide +kernel)
  · exact point 105 17 (by decide +kernel)

/- 以下各引理构成一个有限的余数分类树。Cover r p 处理 r+p*t (t ≥ 0)。
split 每次按参数 t 的余数细分，extra 把首项单独提出。
fixed 的整除检查保证平方前后的首次余数都不随 t 变化。
varying 后的两个列表分别是平方前后的商，每对 (x,y) 表示 x+y*t。 -/

theorem cover_107_96 : Cover 107 96 :=
  split3 107 96
    (varying 107 288 36 96
      [(2,0),(1,0),(35,96)]
      [(8,0),(1,0),(5,16),(35,0),(1,0),(5,16)] (by decide +kernel))
    (fixed 203 288 6 (by decide +kernel))
    (fixed 299 288 12 (by decide +kernel))

theorem cover_235_288 : Cover 235 288 :=
  split3 235 288
    (extra 235 864 (point 235 34 (by decide +kernel)) (extra 1099 864 (point 1099 11 (by decide +kernel)) (varying 1963 864 1951 864
      [(1,0),(162,72),(1,0),(1,0),(2,0),(2,0)]
      [(1,0),(81,36),(23,0),(1,0),(1,1),(3,0),(3,0),(1,0),(5,0),(3,0),(1,0),(2,0)] (by decide +kernel))))
    (extra 523 864 (point 523 9 (by decide +kernel)) (extra 1387 864 (point 1387 11 (by decide +kernel)) (varying 2251 864 2239 864
      [(1,0),(186,72),(1,0),(1,0),(2,0),(2,0)]
      [(1,0),(93,36),(23,0),(1,0),(1,1),(1,0),(1,0),(1,0),(3,0),(1,0),(1,0),(34,0)] (by decide +kernel))))
    (varying 811 864 407 432
      [(1,0),(1,0),(134,144),(1,0),(2,0)]
      [(3,0),(1,0),(32,36),(1,0),(47,0),(3,4),(1,0),(2,0),(1,0),(6,0)] (by decide +kernel))

theorem cover_8971_43200 : Cover 8971 43200 :=
  split2 8971 43200
    (fixed 8971 86400 80 (by decide +kernel))
    (varying 52171 86400 10869 18000
      [(4,0),(1,0),(3,0),(1,0),(2173,3600)]
      [(23,0),(25,0),(9,15),(57,0),(11,0),(1,0),(1,0),(2,0),(17,0),(9,15)] (by decide +kernel))

theorem cover_1149451_9072000 : Cover 1149451 9072000 :=
  split7 1149451 9072000
    (fixed 1149451 63504000 7 (by decide +kernel))
    (varying 10221451 63504000 2920406 18144000
      [(3,0),(1,0),(1,0),(24336,151200),(4,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(12,0),(3,0),(1,0),(868,5400),(2,0),(2,0),(1,0),(1,0),(13,0),(36,0),(15,96),(2,0),(2,0),(1,0),(3,0),(1,0),(15,0),(3,0),(1,0),(12,0)] (by decide +kernel))
    (fixed 19293451 63504000 63 (by decide +kernel))
    (fixed 28365451 63504000 56 (by decide +kernel))
    (fixed 37437451 63504000 21 (by decide +kernel))
    (fixed 46509451 63504000 140 (by decide +kernel))
    (fixed 55581451 63504000 42 (by decide +kernel))

theorem cover_2445451_9072000 : Cover 2445451 9072000 :=
  split7 2445451 9072000
    (fixed 2445451 63504000 28 (by decide +kernel))
    (varying 11517451 63504000 6581402 36288000
      [(1,0),(1,0),(2,0),(1,0),(164534,907200),(3,0),(3,0)]
      [(3,0),(16,0),(2938,16200),(15,0),(1,0),(2,0),(3,0),(2,0),(43,0),(117,648),(1,0),(1,0),(124,0),(2,0)] (by decide +kernel))
    (fixed 20589451 63504000 56 (by decide +kernel))
    (fixed 29661451 63504000 84 (by decide +kernel))
    (fixed 38733451 63504000 140 (by decide +kernel))
    (fixed 47805451 63504000 7 (by decide +kernel))
    (fixed 56877451 63504000 28 (by decide +kernel))

theorem cover_5037451_9072000 : Cover 5037451 9072000 :=
  split7 5037451 9072000
    (fixed 5037451 63504000 7 (by decide +kernel))
    (varying 14109451 63504000 2015636 9072000
      [(6,0),(1,0),(2015635,9072000)]
      [(48,0),(1,0),(143973,648000),(195,0),(1,0),(143973,648000)] (by decide +kernel))
    (fixed 23181451 63504000 35 (by decide +kernel))
    (fixed 32253451 63504000 7 (by decide +kernel))
    (fixed 41325451 63504000 28 (by decide +kernel))
    (fixed 50397451 63504000 126 (by decide +kernel))
    (fixed 59469451 63504000 14 (by decide +kernel))

theorem cover_6333451_9072000 : Cover 6333451 9072000 :=
  split7 6333451 9072000
    (fixed 6333451 63504000 63 (by decide +kernel))
    (fixed 15405451 63504000 28 (by decide +kernel))
    (fixed 24477451 63504000 28 (by decide +kernel))
    (fixed 33549451 63504000 42 (by decide +kernel))
    (fixed 42621451 63504000 140 (by decide +kernel))
    (fixed 51693451 63504000 21 (by decide +kernel))
    (fixed 60765451 63504000 56 (by decide +kernel))

theorem cover_7629451_9072000 : Cover 7629451 9072000 :=
  split7 7629451 9072000
    (fixed 7629451 63504000 168 (by decide +kernel))
    (fixed 16701451 63504000 105 (by decide +kernel))
    (fixed 25773451 63504000 63 (by decide +kernel))
    (fixed 34845451 63504000 28 (by decide +kernel))
    (fixed 43917451 63504000 56 (by decide +kernel))
    (fixed 52989451 63504000 7 (by decide +kernel))
    (fixed 62061451 63504000 14 (by decide +kernel))

theorem cover_27069451_63504000 : Cover 27069451 63504000 :=
  split5 27069451 63504000
    (fixed 27069451 317520000 450 (by decide +kernel))
    (fixed 90573451 317520000 100 (by decide +kernel))
    (fixed 154077451 317520000 12600 (by decide +kernel))
    (fixed 217581451 317520000 1575 (by decide +kernel))
    (fixed 281085451 317520000 225 (by decide +kernel))

theorem cover_8925451_9072000 : Cover 8925451 9072000 :=
  split7 8925451 9072000
    (fixed 8925451 63504000 56 (by decide +kernel))
    (fixed 17997451 63504000 126 (by decide +kernel))
    cover_27069451_63504000
    (fixed 36141451 63504000 21 (by decide +kernel))
    (fixed 45213451 63504000 140 (by decide +kernel))
    (varying 54285451 63504000 20680172 24192000
      [(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(646254,756000),(1,0),(3,0)]
      [(6,0),(1,0),(8,0),(7,0),(1923,2250),(4,0),(5,0),(5,0),(1,0),(3,0),(4,0),(1,0),(1,0),(4,0),(5,0),(1923,2250),(5,0),(3,0)] (by decide +kernel))
    (fixed 63357451 63504000 28 (by decide +kernel))

theorem cover_1149451_1296000 : Cover 1149451 1296000 :=
  split7 1149451 1296000
    cover_1149451_9072000
    cover_2445451_9072000
    (excluded 3741451 9072000 7 (by decide +kernel))
    cover_5037451_9072000
    cover_6333451_9072000
    cover_7629451_9072000
    cover_8925451_9072000

theorem cover_112651_259200 : Cover 112651 259200 :=
  split5 112651 259200
    (varying 112651 1296000 37557 432000
      [(2,0),(1,0),(1876,21600),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(312,3600),(359,0),(1,0),(2,36),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    (varying 371851 1296000 247914 864000
      [(1,0),(2,0),(3098,10800),(2,0),(2,0),(1,0),(5,0)]
      [(2,0),(4,0),(258,900),(1439,0),(1,0),(1,9),(1,0),(1,0),(2,0),(1,0),(1,0),(25,0),(17,0),(3,0)] (by decide +kernel))
    (varying 631051 1296000 315523 648000
      [(2,0),(63104,129600),(1,0),(1,0),(2,0)]
      [(4,0),(15776,32400),(11,0),(2,0),(2,0),(1,0),(630,1296),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 890251 1296000 445128 648000
      [(1,0),(1,0),(89024,129600),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(22255,32400),(2,0),(6,0),(5,0),(1,0),(889,1296),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))
    cover_1149451_1296000

theorem cover_26251_86400 : Cover 26251 86400 :=
  split3 26251 86400
    (varying 26251 259200 11668 115200
      [(2,0),(4,0),(364,3600),(2,0),(1,0),(2,0)]
      [(5,0),(16,0),(5,50),(518,0),(2,0),(1,0),(1,0),(19,200),(1,0),(1,0),(1,0),(10,0)] (by decide +kernel))
    cover_112651_259200
    (fixed 199051 259200 36 (by decide +kernel))

theorem cover_26251_43200 : Cover 26251 43200 :=
  split2 26251 43200
    cover_26251_86400
    (varying 69451 86400 14469 18000
      [(4,0),(1,0),(3,0),(1,0),(2893,3600)]
      [(23,0),(25,0),(12,15),(57,0),(11,0),(1,0),(1,0),(2,0),(17,0),(12,15)] (by decide +kernel))

theorem cover_331_8640 : Cover 331 8640 :=
  split5 331 8640
    (fixed 331 43200 15 (by decide +kernel))
    cover_8971_43200
    (fixed 17611 43200 5 (by decide +kernel))
    cover_26251_43200
    (varying 34891 43200 20935 25920
      [(1,0),(1,0),(1,0),(1,0),(3488,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(115,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(1860,2304)] (by decide +kernel))

theorem cover_2059_8640 : Cover 2059 8640 :=
  split3 2059 8640
    (fixed 2059 25920 36 (by decide +kernel))
    (varying 10699 25920 4756 11520
      [(2,0),(4,0),(148,360),(2,0),(1,0),(2,0)]
      [(5,0),(16,0),(2,5),(518,0),(2,0),(1,0),(1,0),(7,20),(1,0),(1,0),(1,0),(10,0)] (by decide +kernel))
    (varying 19339 25920 10744 14400
      [(1,0),(1,0),(3,0),(1,0),(2148,2880)]
      [(3,0),(4,0),(5,0),(1,0),(23,32),(28,0),(36,0),(7,0),(1,0),(23,32)] (by decide +kernel))

theorem cover_3787_8640 : Cover 3787 8640 :=
  split5 3787 8640
    (fixed 3787 43200 40 (by decide +kernel))
    (varying 12427 43200 2486 8640
      [(4,0),(1,0),(827,2880),(1,0),(2,0)]
      [(24,0),(1,0),(81,288),(1,0),(7,0),(9,0),(4,0),(8,32),(1,0),(26,0)] (by decide +kernel))
    (fixed 21067 43200 5 (by decide +kernel))
    (fixed 29707 43200 30 (by decide +kernel))
    (varying 38347 43200 15340 17280
      [(2,0),(2,0),(1277,1440),(1,0),(5,0)]
      [(6,0),(4,0),(63,72),(1,0),(2,0),(44,0),(9,0),(6,8),(1,0),(107,0)] (by decide +kernel))

theorem cover_85003_216000 : Cover 85003 216000 :=
  split5 85003 216000
    (fixed 85003 1080000 75 (by decide +kernel))
    (fixed 301003 1080000 50 (by decide +kernel))
    (fixed 517003 1080000 25 (by decide +kernel))
    (fixed 733003 1080000 50 (by decide +kernel))
    (fixed 949003 1080000 100 (by decide +kernel))

theorem cover_214603_432000 : Cover 214603 432000 :=
  split5 214603 432000
    (fixed 214603 2160000 400 (by decide +kernel))
    (fixed 646603 2160000 200 (by decide +kernel))
    (fixed 1078603 2160000 300 (by decide +kernel))
    (fixed 1510603 2160000 50 (by decide +kernel))
    (fixed 1942603 2160000 150 (by decide +kernel))

theorem cover_214603_216000 : Cover 214603 216000 :=
  split2 214603 216000
    cover_214603_432000
    (varying 430603 432000 161478 162000
      [(2,0),(1,0),(1,0),(1,0),(3587,3600),(1,0),(2,0),(1,0),(3,0)]
      [(7,0),(9,0),(74,75),(1,0),(1,0),(1,0),(5,0),(5,0),(1,0),(1,0),(1,0),(1,0),(2,0),(241,243),(1,0),(4,0),(1,0),(20,0)] (by decide +kernel))

theorem cover_41803_43200 : Cover 41803 43200 :=
  split5 41803 43200
    (varying 41803 216000 41798 216000
      [(1,0),(8359,43200),(1,0),(1,0),(2,0)]
      [(1,0),(4179,21600),(1,0),(1,0),(4,0),(2,0),(166,864),(1,0),(3,0),(31,0)] (by decide +kernel))
    cover_85003_216000
    (varying 128203 216000 32052 54000
      [(3,0),(1,0),(6409,10800),(2,0),(2,0)]
      [(15,0),(1,0),(800,1350),(3,0),(5,0),(1,0),(16,0),(31,54),(1,0),(124,0)] (by decide +kernel))
    (varying 171403 216000 171393 216000
      [(1,0),(17139,21600),(3,0),(3,0)]
      [(1,0),(8569,10800),(2,0),(2,0),(5484,6912),(2,0),(1,0),(41,0)] (by decide +kernel))
    cover_214603_216000

theorem cover_7243_8640 : Cover 7243 8640 :=
  split5 7243 8640
    (fixed 7243 43200 30 (by decide +kernel))
    (fixed 15883 43200 40 (by decide +kernel))
    (varying 24523 43200 14714 25920
      [(1,0),(1,0),(1,0),(1,0),(4904,8640)]
      [(2,0),(1,0),(3,0),(2,0),(163,288),(21,0),(1,0),(19,0),(2,0),(163,288)] (by decide +kernel))
    (fixed 33163 43200 10 (by decide +kernel))
    cover_41803_43200

theorem cover_331_1728 : Cover 331 1728 :=
  split5 331 1728
    cover_331_8640
    cover_2059_8640
    cover_3787_8640
    (excluded 5515 8640 5 (by decide +kernel))
    cover_7243_8640

theorem cover_927403_2116800 : Cover 927403 2116800 :=
  split3 927403 2116800
    (fixed 927403 6350400 36 (by decide +kernel))
    (fixed 3044203 6350400 315 (by decide +kernel))
    (fixed 5161003 6350400 630 (by decide +kernel))

theorem cover_20203_302400 : Cover 20203 302400 :=
  split7 20203 302400
    (fixed 20203 2116800 28 (by decide +kernel))
    (fixed 322603 2116800 84 (by decide +kernel))
    (fixed 625003 2116800 28 (by decide +kernel))
    cover_927403_2116800
    (fixed 1229803 2116800 420 (by decide +kernel))
    (fixed 1532203 2116800 7 (by decide +kernel))
    (fixed 1834603 2116800 56 (by decide +kernel))

theorem cover_63403_2116800 : Cover 63403 2116800 :=
  split5 63403 2116800
    (varying 63403 10584000 63393 10584000
      [(1,0),(6339,1058400),(3,0),(3,0)]
      [(1,0),(3169,529200),(2,0),(2,0),(2028,338688),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 2180203 10584000 545052 2646000
      [(3,0),(1,0),(109009,529200),(2,0),(2,0)]
      [(15,0),(1,0),(13625,66150),(3,0),(5,0),(1,0),(16,0),(544,2646),(1,0),(124,0)] (by decide +kernel))
    (varying 4297003 10584000 2455436 6048000
      [(1,0),(1,0),(2,0),(1,0),(15345,37800),(1,0),(2,0),(1,0),(1,0),(1,0),(3,0)]
      [(3,0),(16,0),(273,675),(1,0),(54,0),(1,0),(1,0),(1,0),(1,0),(13,0),(2,0),(43,108),(2,0),(1,0),(2,0),(1,0),(6,0),(1,0),(2,0),(3,0),(1,0),(3,0)] (by decide +kernel))
    (varying 6413803 10584000 6413798 10584000
      [(1,0),(1282759,2116800),(1,0),(1,0),(2,0)]
      [(1,0),(641379,1058400),(1,0),(1,0),(4,0),(2,0),(25654,42336),(1,0),(3,0),(31,0)] (by decide +kernel))
    (varying 8530603 10584000 4874636 6048000
      [(1,0),(1,0),(2,0),(1,0),(30465,37800),(1,0),(2,0),(1,0),(1,0),(1,0),(3,0)]
      [(3,0),(16,0),(543,675),(1,0),(54,0),(1,0),(1,0),(1,0),(1,0),(13,0),(2,0),(86,108),(1,0),(1,0),(3,0),(2,0),(1,0),(3,0),(2,0),(1,0),(6,0),(2,0)] (by decide +kernel))

theorem cover_63403_302400 : Cover 63403 302400 :=
  split7 63403 302400
    cover_63403_2116800
    (fixed 365803 2116800 7 (by decide +kernel))
    (fixed 668203 2116800 70 (by decide +kernel))
    (fixed 970603 2116800 14 (by decide +kernel))
    (fixed 1273003 2116800 28 (by decide +kernel))
    (fixed 1575403 2116800 35 (by decide +kernel))
    (fixed 1877803 2116800 56 (by decide +kernel))

theorem cover_149803_302400 : Cover 149803 302400 :=
  split7 149803 302400
    (fixed 149803 2116800 28 (by decide +kernel))
    (fixed 452203 2116800 21 (by decide +kernel))
    (fixed 754603 2116800 56 (by decide +kernel))
    (fixed 1057003 2116800 210 (by decide +kernel))
    (fixed 1359403 2116800 35 (by decide +kernel))
    (fixed 1661803 2116800 840 (by decide +kernel))
    (fixed 1964203 2116800 105 (by decide +kernel))

theorem cover_193003_302400 : Cover 193003 302400 :=
  split7 193003 302400
    (varying 193003 2116800 110288 1209600
      [(1,0),(1,0),(2,0),(1,0),(6892,75600),(4,0)]
      [(3,0),(16,0),(123,1350),(36,0),(1,0),(8,0),(2,0),(3,0),(1,0),(122,1350),(3,0),(5,0)] (by decide +kernel))
    (fixed 495403 2116800 14 (by decide +kernel))
    (fixed 797803 2116800 7 (by decide +kernel))
    (fixed 1100203 2116800 7 (by decide +kernel))
    (fixed 1402603 2116800 28 (by decide +kernel))
    (varying 1705003 2116800 243572 302400
      [(6,0),(1,0),(243571,302400)]
      [(48,0),(1,0),(17397,21600),(195,0),(1,0),(17397,21600)] (by decide +kernel))
    (fixed 2007403 2116800 105 (by decide +kernel))

theorem cover_236203_302400 : Cover 236203 302400 :=
  split7 236203 302400
    (fixed 236203 2116800 70 (by decide +kernel))
    (varying 538603 2116800 307772 1209600
      [(1,0),(1,0),(3,0),(9617,37800),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(170,675),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(2747,10800),(1,0),(2,0),(5,0)] (by decide +kernel))
    (fixed 841003 2116800 42 (by decide +kernel))
    (fixed 1143403 2116800 56 (by decide +kernel))
    (fixed 1445803 2116800 7 (by decide +kernel))
    (fixed 1748203 2116800 21 (by decide +kernel))
    (fixed 2050603 2116800 210 (by decide +kernel))

theorem cover_279403_302400 : Cover 279403 302400 :=
  split7 279403 302400
    (extra 279403 2116800 (point 279403 25 (by decide +kernel)) (varying 2396203 2116800 821556 725760
      [(2,0),(1,0),(10,0),(1,0),(2851,2520),(1,0),(2,0),(2,0),(3,0)]
      [(8,0),(1,0),(1,0),(35,0),(1,0),(1,0),(2,3),(1,0),(8,0),(82,0),(14,0),(2,0),(5,0),(122,108),(13,0),(1,0),(2,0),(2,0)] (by decide +kernel)))
    (fixed 581803 2116800 168 (by decide +kernel))
    (fixed 884203 2116800 28 (by decide +kernel))
    (fixed 1186603 2116800 21 (by decide +kernel))
    (fixed 1489003 2116800 28 (by decide +kernel))
    (fixed 1791403 2116800 35 (by decide +kernel))
    (fixed 2093803 2116800 42 (by decide +kernel))

theorem cover_20203_43200 : Cover 20203 43200 :=
  split7 20203 43200
    cover_20203_302400
    cover_63403_302400
    (excluded 106603 302400 7 (by decide +kernel))
    cover_149803_302400
    cover_193003_302400
    cover_236203_302400
    cover_279403_302400

theorem cover_2923_8640 : Cover 2923 8640 :=
  split5 2923 8640
    (varying 2923 43200 1754 25920
      [(1,0),(1,0),(1,0),(1,0),(584,8640)]
      [(2,0),(1,0),(3,0),(2,0),(19,288),(21,0),(1,0),(19,0),(2,0),(19,288)] (by decide +kernel))
    (fixed 11563 43200 10 (by decide +kernel))
    cover_20203_43200
    (fixed 28843 43200 30 (by decide +kernel))
    (fixed 37483 43200 40 (by decide +kernel))

theorem cover_27825451_63504000 : Cover 27825451 63504000 :=
  split5 27825451 63504000
    (fixed 27825451 317520000 350 (by decide +kernel))
    (fixed 91329451 317520000 525 (by decide +kernel))
    (fixed 154833451 317520000 100 (by decide +kernel))
    (fixed 218337451 317520000 700 (by decide +kernel))
    (fixed 281841451 317520000 225 (by decide +kernel))

theorem cover_609451_9072000 : Cover 609451 9072000 :=
  split7 609451 9072000
    (fixed 609451 63504000 126 (by decide +kernel))
    (fixed 9681451 63504000 21 (by decide +kernel))
    (fixed 18753451 63504000 126 (by decide +kernel))
    cover_27825451_63504000
    (fixed 36897451 63504000 28 (by decide +kernel))
    (fixed 45969451 63504000 56 (by decide +kernel))
    (fixed 55041451 63504000 210 (by decide +kernel))

theorem cover_1905451_9072000 : Cover 1905451 9072000 :=
  split7 1905451 9072000
    (fixed 1905451 63504000 56 (by decide +kernel))
    (fixed 10977451 63504000 21 (by decide +kernel))
    (fixed 20049451 63504000 140 (by decide +kernel))
    (fixed 29121451 63504000 42 (by decide +kernel))
    (fixed 38193451 63504000 7 (by decide +kernel))
    (fixed 47265451 63504000 112 (by decide +kernel))
    (fixed 56337451 63504000 560 (by decide +kernel))

theorem cover_3201451_9072000 : Cover 3201451 9072000 :=
  split7 3201451 9072000
    (fixed 3201451 63504000 84 (by decide +kernel))
    (fixed 12273451 63504000 140 (by decide +kernel))
    (fixed 21345451 63504000 7 (by decide +kernel))
    (fixed 30417451 63504000 28 (by decide +kernel))
    (fixed 39489451 63504000 28 (by decide +kernel))
    (varying 48561451 63504000 27749402 36288000
      [(1,0),(1,0),(2,0),(1,0),(693734,907200),(3,0),(3,0)]
      [(3,0),(16,0),(12388,16200),(15,0),(1,0),(2,0),(3,0),(2,0),(43,0),(495,648),(1,0),(1,0),(124,0),(2,0)] (by decide +kernel))
    (fixed 57633451 63504000 56 (by decide +kernel))

theorem cover_5793451_9072000 : Cover 5793451 9072000 :=
  split7 5793451 9072000
    (fixed 5793451 63504000 7 (by decide +kernel))
    (fixed 14865451 63504000 28 (by decide +kernel))
    (fixed 23937451 63504000 168 (by decide +kernel))
    (fixed 33009451 63504000 14 (by decide +kernel))
    (fixed 42081451 63504000 7 (by decide +kernel))
    (fixed 51153451 63504000 1008 (by decide +kernel))
    (fixed 60225451 63504000 35 (by decide +kernel))

theorem cover_7089451_9072000 : Cover 7089451 9072000 :=
  split7 7089451 9072000
    (fixed 7089451 63504000 42 (by decide +kernel))
    (fixed 16161451 63504000 112 (by decide +kernel))
    (fixed 25233451 63504000 21 (by decide +kernel))
    (fixed 34305451 63504000 56 (by decide +kernel))
    (fixed 43377451 63504000 210 (by decide +kernel))
    (fixed 52449451 63504000 28 (by decide +kernel))
    (fixed 61521451 63504000 28 (by decide +kernel))

theorem cover_8385451_9072000 : Cover 8385451 9072000 :=
  split7 8385451 9072000
    (fixed 8385451 63504000 28 (by decide +kernel))
    (fixed 17457451 63504000 56 (by decide +kernel))
    (fixed 26529451 63504000 7 (by decide +kernel))
    (fixed 35601451 63504000 14 (by decide +kernel))
    (fixed 44673451 63504000 168 (by decide +kernel))
    (fixed 53745451 63504000 105 (by decide +kernel))
    (fixed 62817451 63504000 105 (by decide +kernel))

theorem cover_609451_1296000 : Cover 609451 1296000 :=
  split7 609451 1296000
    cover_609451_9072000
    cover_1905451_9072000
    cover_3201451_9072000
    (excluded 4497451 9072000 7 (by decide +kernel))
    cover_5793451_9072000
    cover_7089451_9072000
    cover_8385451_9072000

theorem cover_1127851_9072000 : Cover 1127851 9072000 :=
  split7 1127851 9072000
    (fixed 1127851 63504000 7 (by decide +kernel))
    (fixed 10199851 63504000 14 (by decide +kernel))
    (fixed 19271851 63504000 168 (by decide +kernel))
    (fixed 28343851 63504000 105 (by decide +kernel))
    (fixed 37415851 63504000 105 (by decide +kernel))
    (fixed 46487851 63504000 28 (by decide +kernel))
    (fixed 55559851 63504000 56 (by decide +kernel))

theorem cover_2423851_9072000 : Cover 2423851 9072000 :=
  split7 2423851 9072000
    (varying 2423851 63504000 692526 18144000
      [(3,0),(1,0),(1,0),(17312,453600),(1,0),(1,0),(1,0),(6,0)]
      [(12,0),(3,0),(1,0),(617,16200),(1,0),(1,0),(2,0),(1,0),(4,0),(3,0),(1,0),(1,0),(6331,165888),(8,0),(1,0),(13,0)] (by decide +kernel))
    (fixed 11495851 63504000 28 (by decide +kernel))
    (fixed 20567851 63504000 56 (by decide +kernel))
    (fixed 29639851 63504000 210 (by decide +kernel))
    (fixed 38711851 63504000 126 (by decide +kernel))
    (fixed 47783851 63504000 21 (by decide +kernel))
    (fixed 56855851 63504000 126 (by decide +kernel))

theorem cover_3719851_9072000 : Cover 3719851 9072000 :=
  split7 3719851 9072000
    (fixed 3719851 63504000 42 (by decide +kernel))
    (fixed 12791851 63504000 7 (by decide +kernel))
    (fixed 21863851 63504000 112 (by decide +kernel))
    (fixed 30935851 63504000 560 (by decide +kernel))
    (fixed 40007851 63504000 56 (by decide +kernel))
    (fixed 49079851 63504000 21 (by decide +kernel))
    (fixed 58151851 63504000 140 (by decide +kernel))

theorem cover_23159851_381024000 : Cover 23159851 381024000 :=
  split3 23159851 381024000
    (fixed 23159851 1143072000 27 (by decide +kernel))
    (varying 404183851 1143072000 404183833 1143072000
      [(1,0),(22454657,63504000),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(11227328,31752000),(2,0),(4,0),(2217743,6272000),(1,0),(3,0),(3,0),(2,0),(7,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 785207851 1143072000 270 (by decide +kernel))

theorem cover_6627575851_10668672000 : Cover 6627575851 10668672000 :=
  split2 6627575851 10668672000
    (varying 6627575851 21337344000 2209191913 7112448000
      [(3,0),(19724927,63504000),(1,0),(3,0),(1,0),(6,0),(1,0),(2,0)]
      [(9,0),(3287487,10584000),(1,0),(15,0),(7,0),(1,0),(4,0),(3,0),(1047,3375),(1,0),(168,0),(1,0),(27,0),(3,0),(4,0),(11,0)] (by decide +kernel))
    (fixed 17296247851 21337344000 192 (by decide +kernel))

theorem cover_1293239851_5334336000 : Cover 1293239851 5334336000 :=
  split2 1293239851 5334336000
    (varying 1293239851 10668672000 862159906 7112448000
      [(1,0),(2,0),(26942496,222264000),(1,0),(1,0),(3,0),(2,0)]
      [(2,0),(4,0),(2245207,18522000),(1,0),(5,0),(2,0),(8,0),(2,0),(2,0),(140325,1157625),(9,0),(1,0),(16,0),(6,0)] (by decide +kernel))
    cover_6627575851_10668672000

theorem cover_1293239851_2667168000 : Cover 1293239851 2667168000 :=
  split2 1293239851 2667168000
    cover_1293239851_5334336000
    (fixed 3960407851 5334336000 32 (by decide +kernel))

theorem cover_4341431851_5334336000 : Cover 4341431851 5334336000 :=
  split3 4341431851 5334336000
    (fixed 4341431851 16003008000 6048 (by decide +kernel))
    (fixed 9675767851 16003008000 189 (by decide +kernel))
    (varying 15010103851 16003008000 12008082980 12802406400
      [(1,0),(3,0),(1,0),(5956389,6350400),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0),(1,0),(10,0)]
      [(1,0),(1,0),(1,0),(3,0),(2,0),(148909,158760),(3,0),(8,0),(1,0),(2,0),(2,0),(26,0),(9,0),(1,0),(149,160),(5,0),(1,0),(3,0),(1,0),(34,0),(1,0),(3,0),(1,0),(7,0),(14,0),(14,0)] (by decide +kernel))

theorem cover_1674263851_2667168000 : Cover 1674263851 2667168000 :=
  split2 1674263851 2667168000
    (fixed 1674263851 5334336000 32 (by decide +kernel))
    cover_4341431851_5334336000

theorem cover_2055287851_5334336000 : Cover 2055287851 5334336000 :=
  split3 2055287851 5334336000
    (fixed 2055287851 16003008000 6048 (by decide +kernel))
    (fixed 7389623851 16003008000 189 (by decide +kernel))
    (varying 12723959851 16003008000 10179167780 12802406400
      [(1,0),(3,0),(1,0),(5049189,6350400),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0),(1,0),(10,0)]
      [(1,0),(1,0),(1,0),(3,0),(2,0),(126229,158760),(3,0),(8,0),(1,0),(2,0),(2,0),(26,0),(9,0),(1,0),(126,160),(3,0),(5,0),(1,0),(4,0),(1,0),(6,0),(1,0),(1,0),(3,0),(695,0),(2,0)] (by decide +kernel))

theorem cover_2055287851_2667168000 : Cover 2055287851 2667168000 :=
  split2 2055287851 2667168000
    cover_2055287851_5334336000
    (fixed 4722455851 5334336000 32 (by decide +kernel))

theorem cover_150167851_381024000 : Cover 150167851 381024000 :=
  split7 150167851 381024000
    (varying 150167851 2667168000 75083929 1333584000
      [(1,0),(1,0),(10726274,190512000),(1,0),(1,0),(3,0)]
      [(3,0),(1,0),(2681567,47628000),(1,0),(21,0),(2,0),(2,0),(54725,972000),(2,0),(33,0),(1,0),(4,0)] (by decide +kernel))
    (varying 531191851 2667168000 177063941 889056000
      [(3,0),(6323712,31752000),(5,0),(1,0),(1,0),(2,0)]
      [(9,0),(1053952,5292000),(503,0),(1,0),(5376,27000),(3,0),(4,0),(8,0),(7,0),(1,0),(3,0),(3,0)] (by decide +kernel))
    (varying 912215851 2667168000 304071969 889056000
      [(2,0),(1,0),(5429855,15876000),(1,0),(1,0),(2,0),(3,0),(3,0)]
      [(8,0),(1,0),(904975,2646000),(7,0),(1,0),(14,0),(1,0),(6,0),(1,0),(1153,3375),(2,0),(3,0),(5,0),(3,0),(74,0),(10,0)] (by decide +kernel))
    cover_1293239851_2667168000
    cover_1674263851_2667168000
    cover_2055287851_2667168000
    (varying 2436311851 2667168000 1218155929 1333584000
      [(1,0),(1,0),(174022274,190512000),(1,0),(1,0),(3,0)]
      [(3,0),(1,0),(43505567,47628000),(1,0),(21,0),(2,0),(2,0),(887868,972000),(2,0),(1,0),(6,0),(17,0)] (by decide +kernel))

theorem cover_277175851_381024000 : Cover 277175851 381024000 :=
  split3 277175851 381024000
    (fixed 277175851 1143072000 27 (by decide +kernel))
    (fixed 658199851 1143072000 1080 (by decide +kernel))
    (fixed 1039223851 1143072000 54 (by decide +kernel))

theorem cover_23159851_127008000 : Cover 23159851 127008000 :=
  split3 23159851 127008000
    cover_23159851_381024000
    cover_150167851_381024000
    cover_277175851_381024000

theorem cover_213671851_254016000 : Cover 213671851 254016000 :=
  split5 213671851 254016000
    (fixed 213671851 1270080000 225 (by decide +kernel))
    (fixed 467687851 1270080000 50400 (by decide +kernel))
    (fixed 721703851 1270080000 600 (by decide +kernel))
    (fixed 975719851 1270080000 1200 (by decide +kernel))
    (fixed 1229735851 1270080000 300 (by decide +kernel))

theorem cover_86663851_127008000 : Cover 86663851 127008000 :=
  split2 86663851 127008000
    (fixed 86663851 254016000 160 (by decide +kernel))
    cover_213671851_254016000

theorem cover_23159851_63504000 : Cover 23159851 63504000 :=
  split2 23159851 63504000
    cover_23159851_127008000
    cover_86663851_127008000

theorem cover_5015851_9072000 : Cover 5015851 9072000 :=
  split7 5015851 9072000
    (fixed 5015851 63504000 28 (by decide +kernel))
    (fixed 14087851 63504000 28 (by decide +kernel))
    cover_23159851_63504000
    (fixed 32231851 63504000 56 (by decide +kernel))
    (fixed 41303851 63504000 84 (by decide +kernel))
    (fixed 50375851 63504000 140 (by decide +kernel))
    (fixed 59447851 63504000 7 (by decide +kernel))

theorem cover_7607851_9072000 : Cover 7607851 9072000 :=
  split7 7607851 9072000
    (fixed 7607851 63504000 14 (by decide +kernel))
    (fixed 16679851 63504000 7 (by decide +kernel))
    (fixed 25751851 63504000 1008 (by decide +kernel))
    (fixed 34823851 63504000 35 (by decide +kernel))
    (fixed 43895851 63504000 7 (by decide +kernel))
    (fixed 52967851 63504000 28 (by decide +kernel))
    (fixed 62039851 63504000 168 (by decide +kernel))

theorem cover_8903851_9072000 : Cover 8903851 9072000 :=
  split7 8903851 9072000
    (fixed 8903851 63504000 56 (by decide +kernel))
    (fixed 17975851 63504000 210 (by decide +kernel))
    (fixed 27047851 63504000 28 (by decide +kernel))
    (fixed 36119851 63504000 28 (by decide +kernel))
    (fixed 45191851 63504000 42 (by decide +kernel))
    (fixed 54263851 63504000 112 (by decide +kernel))
    (fixed 63335851 63504000 21 (by decide +kernel))

theorem cover_1127851_1296000 : Cover 1127851 1296000 :=
  split7 1127851 1296000
    cover_1127851_9072000
    cover_2423851_9072000
    cover_3719851_9072000
    cover_5015851_9072000
    (excluded 6311851 9072000 7 (by decide +kernel))
    cover_7607851_9072000
    cover_8903851_9072000

theorem cover_91051_259200 : Cover 91051 259200 :=
  split5 91051 259200
    (varying 91051 1296000 45523 648000
      [(2,0),(9104,129600),(1,0),(1,0),(2,0)]
      [(4,0),(2276,32400),(11,0),(2,0),(2,0),(1,0),(90,1296),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 350251 1296000 175128 648000
      [(1,0),(1,0),(35024,129600),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(8755,32400),(2,0),(6,0),(5,0),(1,0),(349,1296),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))
    cover_609451_1296000
    (varying 868651 1296000 289557 432000
      [(2,0),(1,0),(14476,21600),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(2412,3600),(359,0),(1,0),(23,36),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    cover_1127851_1296000

theorem cover_177451_9072000 : Cover 177451 9072000 :=
  split7 177451 9072000
    (fixed 177451 63504000 7 (by decide +kernel))
    (fixed 9249451 63504000 28 (by decide +kernel))
    (fixed 18321451 63504000 28 (by decide +kernel))
    (varying 27393451 63504000 15653402 36288000
      [(1,0),(1,0),(2,0),(1,0),(391334,907200),(3,0),(3,0)]
      [(3,0),(16,0),(6988,16200),(15,0),(1,0),(2,0),(3,0),(2,0),(43,0),(279,648),(1,0),(1,0),(124,0),(2,0)] (by decide +kernel))
    (fixed 36465451 63504000 56 (by decide +kernel))
    (fixed 45537451 63504000 84 (by decide +kernel))
    (fixed 54609451 63504000 140 (by decide +kernel))

theorem cover_1991851_9072000 : Cover 1991851 9072000 :=
  split5 1991851 9072000
    (fixed 1991851 45360000 300 (by decide +kernel))
    (fixed 11063851 45360000 600 (by decide +kernel))
    (fixed 20135851 45360000 300 (by decide +kernel))
    (fixed 29207851 45360000 450 (by decide +kernel))
    (fixed 38279851 45360000 1200 (by decide +kernel))

theorem cover_177451_1814400 : Cover 177451 1814400 :=
  split5 177451 1814400
    cover_177451_9072000
    cover_1991851_9072000
    (varying 3806251 9072000 1903128 4536000
      [(1,0),(1,0),(380624,907200),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(95155,226800),(2,0),(6,0),(5,0),(1,0),(3805,9072),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))
    (varying 5620651 9072000 1873557 3024000
      [(2,0),(1,0),(93676,151200),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(15612,25200),(359,0),(1,0),(155,252),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    (varying 7435051 9072000 3717523 4536000
      [(2,0),(743504,907200),(1,0),(1,0),(2,0)]
      [(4,0),(185876,226800),(11,0),(2,0),(2,0),(1,0),(7434,9072),(2,0),(1,0),(41,0)] (by decide +kernel))

theorem cover_436651_1814400 : Cover 436651 1814400 :=
  split7 436651 1814400
    (fixed 436651 12700800 56 (by decide +kernel))
    (fixed 2251051 12700800 28 (by decide +kernel))
    (fixed 4065451 12700800 21 (by decide +kernel))
    (fixed 5879851 12700800 28 (by decide +kernel))
    (fixed 7694251 12700800 112 (by decide +kernel))
    (fixed 9508651 12700800 63 (by decide +kernel))
    (fixed 11323051 12700800 42 (by decide +kernel))

theorem cover_695851_1814400 : Cover 695851 1814400 :=
  split7 695851 1814400
    (fixed 695851 12700800 112 (by decide +kernel))
    (fixed 2510251 12700800 21 (by decide +kernel))
    (fixed 4324651 12700800 7 (by decide +kernel))
    (fixed 6139051 12700800 56 (by decide +kernel))
    (fixed 7953451 12700800 42 (by decide +kernel))
    (fixed 9767851 12700800 63 (by decide +kernel))
    (fixed 11582251 12700800 140 (by decide +kernel))

theorem cover_955051_1814400 : Cover 955051 1814400 :=
  split7 955051 1814400
    (fixed 955051 12700800 35 (by decide +kernel))
    (fixed 2769451 12700800 126 (by decide +kernel))
    (fixed 4583851 12700800 1008 (by decide +kernel))
    (fixed 6398251 12700800 28 (by decide +kernel))
    (fixed 8212651 12700800 7 (by decide +kernel))
    (fixed 10027051 12700800 7 (by decide +kernel))
    (fixed 11841451 12700800 14 (by decide +kernel))

theorem cover_4843051_12700800 : Cover 4843051 12700800 :=
  split7 4843051 12700800
    (varying 4843051 88905600 645742 11854080
      [(7,0),(2,0),(11530,211680),(1,0),(1,0),(1,0),(1,0),(5,0)]
      [(56,0),(4,0),(191,3528),(1,0),(14,0),(2,0),(11,0),(2,0),(8,0),(62,1152),(1,0),(1,0),(1,0),(2,0),(1,0),(124,0)] (by decide +kernel))
    (varying 17543851 88905600 17543809 88905600
      [(1,0),(417709,2116800),(1,0),(2,0),(1,0),(4,0),(2,0)]
      [(1,0),(208854,1058400),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0),(7577,38400),(7,0),(1,0),(2,0),(1,0),(298,0)] (by decide +kernel))
    (varying 30244651 88905600 8065244 23708160
      [(3,0),(1,0),(2,0),(1,0),(36004,105840),(1,0),(4,0),(11,0)]
      [(14,0),(16,0),(299,882),(1,0),(60,0),(1,0),(10,0),(1,0),(33,0),(97,288),(1,0),(17,0),(8,0),(1,0),(10,0),(3,0)] (by decide +kernel))
    (varying 42945451 88905600 17178186 35562240
      [(2,0),(2,0),(306752,635040),(1,0),(4,0),(1,0),(1,0),(2,0)]
      [(6,0),(4,0),(15337,31752),(2,0),(2,0),(1,0),(1,0),(3,0),(16,0),(5008,10368),(6,0),(2,0),(3,0),(1,0),(3,0),(6,0)] (by decide +kernel))
    (varying 55646251 88905600 27823129 44452800
      [(1,0),(1,0),(3974731,6350400),(1,0),(2,0),(2,0)]
      [(3,0),(1,0),(993682,1587600),(4,0),(6,0),(1,0),(3,0),(20278,32400),(1,0),(84,0),(1,0),(3,0)] (by decide +kernel))
    (varying 68347051 88905600 13669413 17781120
      [(4,0),(1,0),(976385,1270080),(1,0),(1,0),(1,0),(4,0)]
      [(24,0),(1,0),(97637,127008),(1,0),(2,0),(14,0),(4,0),(31881,41472),(1,0),(3,0),(4,0),(3,0),(1,0),(4,0)] (by decide +kernel))
    (varying 81047851 88905600 20261968 22226400
      [(3,0),(1,0),(964854,1058400),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(15,0),(1,0),(120605,132300),(1,0),(30,0),(3,0),(1,0),(9,0),(1,0),(272,300),(1,0),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0),(144,0)] (by decide +kernel))

theorem cover_1214251_1814400 : Cover 1214251 1814400 :=
  split7 1214251 1814400
    (fixed 1214251 12700800 21 (by decide +kernel))
    (fixed 3028651 12700800 28 (by decide +kernel))
    cover_4843051_12700800
    (fixed 6657451 12700800 5040 (by decide +kernel))
    (fixed 8471851 12700800 126 (by decide +kernel))
    (fixed 10286251 12700800 140 (by decide +kernel))
    (fixed 12100651 12700800 56 (by decide +kernel))

theorem cover_1732651_1814400 : Cover 1732651 1814400 :=
  split7 1732651 1814400
    (fixed 1732651 12700800 14 (by decide +kernel))
    (fixed 3547051 12700800 63 (by decide +kernel))
    (fixed 5361451 12700800 7 (by decide +kernel))
    (fixed 7175851 12700800 105 (by decide +kernel))
    (fixed 8990251 12700800 56 (by decide +kernel))
    (fixed 10804651 12700800 168 (by decide +kernel))
    (fixed 12619051 12700800 28 (by decide +kernel))

theorem cover_177451_259200 : Cover 177451 259200 :=
  split7 177451 259200
    cover_177451_1814400
    cover_436651_1814400
    cover_695851_1814400
    cover_955051_1814400
    cover_1214251_1814400
    (excluded 1473451 1814400 7 (by decide +kernel))
    cover_1732651_1814400

theorem cover_4651_86400 : Cover 4651 86400 :=
  split3 4651 86400
    (fixed 4651 259200 36 (by decide +kernel))
    cover_91051_259200
    cover_177451_259200

theorem cover_47851_1814400 : Cover 47851 1814400 :=
  split7 47851 1814400
    (fixed 47851 12700800 28 (by decide +kernel))
    (fixed 1862251 12700800 7 (by decide +kernel))
    (fixed 3676651 12700800 7 (by decide +kernel))
    (fixed 5491051 12700800 14 (by decide +kernel))
    (fixed 7305451 12700800 35 (by decide +kernel))
    (fixed 9119851 12700800 126 (by decide +kernel))
    (varying 10934251 12700800 1562036 1814400
      [(6,0),(1,0),(1562035,1814400)]
      [(48,0),(1,0),(111573,129600),(195,0),(1,0),(111573,129600)] (by decide +kernel))

theorem cover_11193451_12700800 : Cover 11193451 12700800 :=
  split7 11193451 12700800
    (varying 11193451 88905600 5596729 44452800
      [(1,0),(1,0),(799531,6350400),(1,0),(2,0),(2,0)]
      [(3,0),(1,0),(199882,1587600),(4,0),(6,0),(1,0),(3,0),(4078,32400),(1,0),(84,0),(1,0),(3,0)] (by decide +kernel))
    (varying 23894251 88905600 4778853 17781120
      [(4,0),(1,0),(341345,1270080),(1,0),(1,0),(1,0),(4,0)]
      [(24,0),(1,0),(34133,127008),(1,0),(2,0),(14,0),(4,0),(11145,41472),(1,0),(3,0),(4,0),(3,0),(1,0),(4,0)] (by decide +kernel))
    (varying 36595051 88905600 9148768 22226400
      [(3,0),(1,0),(435654,1058400),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(15,0),(1,0),(54455,132300),(1,0),(30,0),(3,0),(1,0),(9,0),(1,0),(122,300),(1,0),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0),(144,0)] (by decide +kernel))
    (varying 49295851 88905600 6572782 11854080
      [(7,0),(2,0),(117370,211680),(1,0),(1,0),(1,0),(1,0),(5,0)]
      [(56,0),(4,0),(1955,3528),(1,0),(14,0),(2,0),(11,0),(2,0),(8,0),(638,1152),(1,0),(1,0),(1,0),(2,0),(1,0),(124,0)] (by decide +kernel))
    (varying 61996651 88905600 61996609 88905600
      [(1,0),(1476109,2116800),(1,0),(2,0),(1,0),(4,0),(2,0)]
      [(1,0),(738054,1058400),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0),(26777,38400),(7,0),(1,0),(2,0),(1,0),(298,0)] (by decide +kernel))
    (varying 74697451 88905600 19919324 23708160
      [(3,0),(1,0),(2,0),(1,0),(88924,105840),(1,0),(4,0),(11,0)]
      [(14,0),(16,0),(740,882),(1,0),(60,0),(1,0),(10,0),(1,0),(33,0),(241,288),(1,0),(17,0),(8,0),(1,0),(10,0),(3,0)] (by decide +kernel))
    (varying 87398251 88905600 34959306 35562240
      [(2,0),(2,0),(624272,635040),(1,0),(4,0),(1,0),(1,0),(2,0)]
      [(6,0),(4,0),(31213,31752),(2,0),(2,0),(1,0),(1,0),(3,0),(16,0),(10192,10368),(6,0),(2,0),(3,0),(1,0),(3,0),(6,0)] (by decide +kernel))

theorem cover_307051_1814400 : Cover 307051 1814400 :=
  split7 307051 1814400
    (fixed 307051 12700800 336 (by decide +kernel))
    (fixed 2121451 12700800 126 (by decide +kernel))
    (fixed 3935851 12700800 140 (by decide +kernel))
    (fixed 5750251 12700800 56 (by decide +kernel))
    (fixed 7564651 12700800 21 (by decide +kernel))
    (fixed 9379051 12700800 28 (by decide +kernel))
    cover_11193451_12700800

theorem cover_825451_1814400 : Cover 825451 1814400 :=
  split7 825451 1814400
    (fixed 825451 12700800 105 (by decide +kernel))
    (fixed 2639851 12700800 56 (by decide +kernel))
    (fixed 4454251 12700800 168 (by decide +kernel))
    (fixed 6268651 12700800 28 (by decide +kernel))
    (fixed 8083051 12700800 14 (by decide +kernel))
    (fixed 9897451 12700800 63 (by decide +kernel))
    (fixed 11711851 12700800 7 (by decide +kernel))

theorem cover_4713451_9072000 : Cover 4713451 9072000 :=
  split7 4713451 9072000
    (fixed 4713451 63504000 56 (by decide +kernel))
    (fixed 13785451 63504000 84 (by decide +kernel))
    (fixed 22857451 63504000 140 (by decide +kernel))
    (fixed 31929451 63504000 7 (by decide +kernel))
    (fixed 41001451 63504000 28 (by decide +kernel))
    (fixed 50073451 63504000 28 (by decide +kernel))
    (varying 59145451 63504000 33797402 36288000
      [(1,0),(1,0),(2,0),(1,0),(844934,907200),(3,0),(3,0)]
      [(3,0),(16,0),(15088,16200),(15,0),(1,0),(2,0),(3,0),(2,0),(43,0),(603,648),(1,0),(1,0),(124,0),(2,0)] (by decide +kernel))

theorem cover_6527851_9072000 : Cover 6527851 9072000 :=
  split5 6527851 9072000
    (fixed 6527851 45360000 450 (by decide +kernel))
    (fixed 15599851 45360000 1800 (by decide +kernel))
    (fixed 24671851 45360000 300 (by decide +kernel))
    (fixed 33743851 45360000 600 (by decide +kernel))
    (fixed 42815851 45360000 300 (by decide +kernel))

theorem cover_1084651_1814400 : Cover 1084651 1814400 :=
  split5 1084651 1814400
    (varying 1084651 9072000 361557 3024000
      [(2,0),(1,0),(18076,151200),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(3012,25200),(359,0),(1,0),(29,252),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    (varying 2899051 9072000 1449523 4536000
      [(2,0),(289904,907200),(1,0),(1,0),(2,0)]
      [(4,0),(72476,226800),(11,0),(2,0),(2,0),(1,0),(2898,9072),(2,0),(1,0),(41,0)] (by decide +kernel))
    cover_4713451_9072000
    cover_6527851_9072000
    (varying 8342251 9072000 4171128 4536000
      [(1,0),(1,0),(834224,907200),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(208555,226800),(2,0),(6,0),(5,0),(1,0),(8341,9072),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))

theorem cover_1343851_1814400 : Cover 1343851 1814400 :=
  split7 1343851 1814400
    (fixed 1343851 12700800 140 (by decide +kernel))
    (fixed 3158251 12700800 63 (by decide +kernel))
    (fixed 4972651 12700800 42 (by decide +kernel))
    (fixed 6787051 12700800 56 (by decide +kernel))
    (fixed 8601451 12700800 28 (by decide +kernel))
    (fixed 10415851 12700800 21 (by decide +kernel))
    (fixed 12230251 12700800 28 (by decide +kernel))

theorem cover_1603051_1814400 : Cover 1603051 1814400 :=
  split7 1603051 1814400
    (fixed 1603051 12700800 42 (by decide +kernel))
    (fixed 3417451 12700800 63 (by decide +kernel))
    (fixed 5231851 12700800 140 (by decide +kernel))
    (varying 7046251 12700800 3019821 5443200
      [(2,0),(2,0),(1,0),(167767,302400),(6,0)]
      [(5,0),(2,0),(4,0),(3994,7200),(4,0),(110,0),(63911,115200),(1,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 8860651 12700800 21 (by decide +kernel))
    (fixed 10675051 12700800 7 (by decide +kernel))
    (fixed 12489451 12700800 56 (by decide +kernel))

theorem cover_47851_259200 : Cover 47851 259200 :=
  split7 47851 259200
    cover_47851_1814400
    cover_307051_1814400
    (excluded 566251 1814400 7 (by decide +kernel))
    cover_825451_1814400
    cover_1084651_1814400
    cover_1343851_1814400
    cover_1603051_1814400

theorem cover_435935851_571536000 : Cover 435935851 571536000 :=
  split5 435935851 571536000
    (fixed 435935851 2857680000 300 (by decide +kernel))
    (fixed 1007471851 2857680000 225 (by decide +kernel))
    (fixed 1579007851 2857680000 10800 (by decide +kernel))
    (fixed 2150543851 2857680000 600 (by decide +kernel))
    (fixed 2722079851 2857680000 2100 (by decide +kernel))

theorem cover_54911851_190512000 : Cover 54911851 190512000 :=
  split3 54911851 190512000
    (fixed 54911851 571536000 3024 (by decide +kernel))
    (fixed 245423851 571536000 189 (by decide +kernel))
    cover_435935851_571536000

theorem cover_118415851_190512000 : Cover 118415851 190512000 :=
  split3 118415851 190512000
    (varying 118415851 571536000 118415833 571536000
      [(1,0),(6578657,31752000),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(3289328,15876000),(2,0),(4,0),(649743,3136000),(1,0),(3,0),(3,0),(2,0),(7,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 308927851 571536000 27 (by decide +kernel))
    (fixed 499439851 571536000 270 (by decide +kernel))

theorem cover_181919851_190512000 : Cover 181919851 190512000 :=
  split3 181919851 190512000
    (fixed 181919851 571536000 54 (by decide +kernel))
    (fixed 372431851 571536000 1080 (by decide +kernel))
    (fixed 562943851 571536000 27 (by decide +kernel))

theorem cover_54911851_63504000 : Cover 54911851 63504000 :=
  split3 54911851 63504000
    cover_54911851_190512000
    cover_118415851_190512000
    cover_181919851_190512000

theorem cover_479851_9072000 : Cover 479851 9072000 :=
  split7 479851 9072000
    (fixed 479851 63504000 56 (by decide +kernel))
    (fixed 9551851 63504000 84 (by decide +kernel))
    (fixed 18623851 63504000 140 (by decide +kernel))
    (fixed 27695851 63504000 7 (by decide +kernel))
    (fixed 36767851 63504000 28 (by decide +kernel))
    (fixed 45839851 63504000 28 (by decide +kernel))
    cover_54911851_63504000

theorem cover_3071851_9072000 : Cover 3071851 9072000 :=
  split7 3071851 9072000
    (fixed 3071851 63504000 35 (by decide +kernel))
    (fixed 12143851 63504000 7 (by decide +kernel))
    (fixed 21215851 63504000 28 (by decide +kernel))
    (fixed 30287851 63504000 168 (by decide +kernel))
    (fixed 39359851 63504000 14 (by decide +kernel))
    (fixed 48431851 63504000 7 (by decide +kernel))
    (varying 57503851 63504000 8214836 9072000
      [(6,0),(1,0),(8214835,9072000)]
      [(48,0),(1,0),(586773,648000),(195,0),(1,0),(586773,648000)] (by decide +kernel))

theorem cover_4367851_9072000 : Cover 4367851 9072000 :=
  split7 4367851 9072000
    (fixed 4367851 63504000 28 (by decide +kernel))
    (fixed 13439851 63504000 42 (by decide +kernel))
    (fixed 22511851 63504000 140 (by decide +kernel))
    (fixed 31583851 63504000 21 (by decide +kernel))
    (fixed 40655851 63504000 56 (by decide +kernel))
    (fixed 49727851 63504000 210 (by decide +kernel))
    (fixed 58799851 63504000 28 (by decide +kernel))

theorem cover_5663851_9072000 : Cover 5663851 9072000 :=
  split7 5663851 9072000
    (fixed 5663851 63504000 105 (by decide +kernel))
    (fixed 14735851 63504000 28 (by decide +kernel))
    (fixed 23807851 63504000 56 (by decide +kernel))
    (fixed 32879851 63504000 7 (by decide +kernel))
    (fixed 41951851 63504000 14 (by decide +kernel))
    (fixed 51023851 63504000 168 (by decide +kernel))
    (fixed 60095851 63504000 105 (by decide +kernel))

theorem cover_6959851_9072000 : Cover 6959851 9072000 :=
  split7 6959851 9072000
    (fixed 6959851 63504000 126 (by decide +kernel))
    (fixed 16031851 63504000 21 (by decide +kernel))
    (fixed 25103851 63504000 126 (by decide +kernel))
    (fixed 34175851 63504000 336 (by decide +kernel))
    (fixed 43247851 63504000 28 (by decide +kernel))
    (fixed 52319851 63504000 56 (by decide +kernel))
    (fixed 61391851 63504000 210 (by decide +kernel))

theorem cover_8255851_9072000 : Cover 8255851 9072000 :=
  split7 8255851 9072000
    (fixed 8255851 63504000 56 (by decide +kernel))
    (fixed 17327851 63504000 21 (by decide +kernel))
    (fixed 26399851 63504000 140 (by decide +kernel))
    (fixed 35471851 63504000 42 (by decide +kernel))
    (fixed 44543851 63504000 7 (by decide +kernel))
    (fixed 53615851 63504000 252 (by decide +kernel))
    (varying 62687851 63504000 35821628 36288000
      [(1,0),(1,0),(3,0),(1119425,1134000),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(19988,20250),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(319835,324000),(1,0),(2,0),(5,0)] (by decide +kernel))

theorem cover_479851_1296000 : Cover 479851 1296000 :=
  split7 479851 1296000
    cover_479851_9072000
    (excluded 1775851 9072000 7 (by decide +kernel))
    cover_3071851_9072000
    cover_4367851_9072000
    cover_5663851_9072000
    cover_6959851_9072000
    cover_8255851_9072000

theorem cover_1257451_9072000 : Cover 1257451 9072000 :=
  split7 1257451 9072000
    (fixed 1257451 63504000 14 (by decide +kernel))
    (fixed 10329451 63504000 7 (by decide +kernel))
    (varying 19401451 63504000 2771636 9072000
      [(6,0),(1,0),(2771635,9072000)]
      [(48,0),(1,0),(197973,648000),(195,0),(1,0),(197973,648000)] (by decide +kernel))
    (fixed 28473451 63504000 35 (by decide +kernel))
    (fixed 37545451 63504000 7 (by decide +kernel))
    (fixed 46617451 63504000 28 (by decide +kernel))
    (fixed 55689451 63504000 168 (by decide +kernel))

theorem cover_2553451_9072000 : Cover 2553451 9072000 :=
  split7 2553451 9072000
    (fixed 2553451 63504000 56 (by decide +kernel))
    (fixed 11625451 63504000 210 (by decide +kernel))
    (fixed 20697451 63504000 28 (by decide +kernel))
    (fixed 29769451 63504000 28 (by decide +kernel))
    (fixed 38841451 63504000 42 (by decide +kernel))
    (fixed 47913451 63504000 140 (by decide +kernel))
    (fixed 56985451 63504000 21 (by decide +kernel))

theorem cover_3849451_9072000 : Cover 3849451 9072000 :=
  split7 3849451 9072000
    (fixed 3849451 63504000 14 (by decide +kernel))
    (fixed 12921451 63504000 168 (by decide +kernel))
    (fixed 21993451 63504000 105 (by decide +kernel))
    (fixed 31065451 63504000 105 (by decide +kernel))
    (fixed 40137451 63504000 28 (by decide +kernel))
    (fixed 49209451 63504000 56 (by decide +kernel))
    (fixed 58281451 63504000 7 (by decide +kernel))

theorem cover_5145451_9072000 : Cover 5145451 9072000 :=
  split7 5145451 9072000
    (fixed 5145451 63504000 28 (by decide +kernel))
    (fixed 14217451 63504000 56 (by decide +kernel))
    (fixed 23289451 63504000 210 (by decide +kernel))
    (fixed 32361451 63504000 126 (by decide +kernel))
    (fixed 41433451 63504000 21 (by decide +kernel))
    (fixed 50505451 63504000 126 (by decide +kernel))
    (fixed 59577451 63504000 336 (by decide +kernel))

theorem cover_6441451_9072000 : Cover 6441451 9072000 :=
  split7 6441451 9072000
    (fixed 6441451 63504000 7 (by decide +kernel))
    (fixed 15513451 63504000 252 (by decide +kernel))
    (varying 24585451 63504000 14048828 36288000
      [(1,0),(1,0),(3,0),(439025,1134000),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(7838,20250),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(125435,324000),(1,0),(2,0),(5,0)] (by decide +kernel))
    (fixed 33657451 63504000 56 (by decide +kernel))
    (fixed 42729451 63504000 21 (by decide +kernel))
    (fixed 51801451 63504000 140 (by decide +kernel))
    (fixed 60873451 63504000 42 (by decide +kernel))

theorem cover_7737451_9072000 : Cover 7737451 9072000 :=
  split7 7737451 9072000
    (fixed 7737451 63504000 28 (by decide +kernel))
    (varying 16809451 63504000 9605402 36288000
      [(1,0),(1,0),(2,0),(1,0),(240134,907200),(3,0),(3,0)]
      [(3,0),(16,0),(4288,16200),(15,0),(1,0),(2,0),(3,0),(2,0),(43,0),(171,648),(1,0),(1,0),(124,0),(2,0)] (by decide +kernel))
    (fixed 25881451 63504000 56 (by decide +kernel))
    (fixed 34953451 63504000 84 (by decide +kernel))
    (fixed 44025451 63504000 140 (by decide +kernel))
    (fixed 53097451 63504000 7 (by decide +kernel))
    (fixed 62169451 63504000 28 (by decide +kernel))

theorem cover_1257451_1296000 : Cover 1257451 1296000 :=
  split7 1257451 1296000
    cover_1257451_9072000
    cover_2553451_9072000
    cover_3849451_9072000
    cover_5145451_9072000
    cover_6441451_9072000
    cover_7737451_9072000
    (excluded 9033451 9072000 7 (by decide +kernel))

theorem cover_220651_259200 : Cover 220651 259200 :=
  split5 220651 259200
    (varying 220651 1296000 73557 432000
      [(2,0),(1,0),(3676,21600),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(612,3600),(359,0),(1,0),(5,36),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    cover_479851_1296000
    (varying 739051 1296000 369523 648000
      [(2,0),(73904,129600),(1,0),(1,0),(2,0)]
      [(4,0),(18476,32400),(11,0),(2,0),(2,0),(1,0),(738,1296),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 998251 1296000 499128 648000
      [(1,0),(1,0),(99824,129600),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(24955,32400),(2,0),(6,0),(5,0),(1,0),(997,1296),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))
    cover_1257451_1296000

theorem cover_47851_86400 : Cover 47851 86400 :=
  split3 47851 86400
    cover_47851_259200
    (fixed 134251 259200 36 (by decide +kernel))
    cover_220651_259200

theorem cover_4651_43200 : Cover 4651 43200 :=
  split2 4651 43200
    cover_4651_86400
    cover_47851_86400

theorem cover_30571_43200 : Cover 30571 43200 :=
  split3 30571 43200
    (fixed 30571 129600 36 (by decide +kernel))
    (fixed 73771 129600 90 (by decide +kernel))
    (fixed 116971 129600 180 (by decide +kernel))

theorem cover_4651_8640 : Cover 4651 8640 :=
  split5 4651 8640
    cover_4651_43200
    (varying 13291 43200 7975 25920
      [(1,0),(1,0),(1,0),(1,0),(1328,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(43,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(708,2304)] (by decide +kernel))
    (fixed 21931 43200 15 (by decide +kernel))
    cover_30571_43200
    (fixed 39211 43200 5 (by decide +kernel))

theorem cover_6379_8640 : Cover 6379 8640 :=
  split5 6379 8640
    (fixed 6379 43200 5 (by decide +kernel))
    (fixed 15019 43200 20 (by decide +kernel))
    (fixed 23659 43200 10 (by decide +kernel))
    (varying 32299 43200 6460 8640
      [(4,0),(1,0),(6459,8640)]
      [(24,0),(1,0),(645,864),(99,0),(1,0),(645,864)] (by decide +kernel))
    (varying 40939 43200 8189 8640
      [(4,0),(1,0),(1363,1440),(1,0),(5,0)]
      [(24,0),(1,0),(135,144),(2,0),(37,0),(242,256),(1,0),(1,0),(2,0),(5,0)] (by decide +kernel))

theorem cover_8107_8640 : Cover 8107 8640 :=
  split5 8107 8640
    (fixed 8107 43200 30 (by decide +kernel))
    (varying 16747 43200 6700 17280
      [(2,0),(2,0),(557,1440),(1,0),(5,0)]
      [(6,0),(4,0),(27,72),(1,0),(2,0),(44,0),(9,0),(2,8),(1,0),(107,0)] (by decide +kernel))
    (fixed 25387 43200 40 (by decide +kernel))
    (varying 34027 43200 6806 8640
      [(4,0),(1,0),(2267,2880),(1,0),(2,0)]
      [(24,0),(1,0),(225,288),(1,0),(7,0),(9,0),(4,0),(24,32),(1,0),(26,0)] (by decide +kernel))
    (fixed 42667 43200 5 (by decide +kernel))

theorem cover_1195_1728 : Cover 1195 1728 :=
  split5 1195 1728
    (excluded 1195 8640 5 (by decide +kernel))
    cover_2923_8640
    cover_4651_8640
    cover_6379_8640
    cover_8107_8640

theorem cover_331_864 : Cover 331 864 :=
  split2 331 864
    cover_331_1728
    cover_1195_1728

theorem cover_5279947_45360000 : Cover 5279947 45360000 :=
  split7 5279947 45360000
    (fixed 5279947 317520000 252 (by decide +kernel))
    (fixed 50639947 317520000 28 (by decide +kernel))
    (fixed 95999947 317520000 1575 (by decide +kernel))
    (fixed 141359947 317520000 56 (by decide +kernel))
    (fixed 186719947 317520000 28 (by decide +kernel))
    (fixed 232079947 317520000 7 (by decide +kernel))
    (fixed 277439947 317520000 84 (by decide +kernel))

theorem cover_11759947_45360000 : Cover 11759947 45360000 :=
  split7 11759947 45360000
    (fixed 11759947 317520000 336 (by decide +kernel))
    (fixed 57119947 317520000 28 (by decide +kernel))
    (fixed 102479947 317520000 336 (by decide +kernel))
    (fixed 147839947 317520000 210 (by decide +kernel))
    (fixed 193199947 317520000 56 (by decide +kernel))
    (fixed 238559947 317520000 35 (by decide +kernel))
    (fixed 283919947 317520000 21 (by decide +kernel))

theorem cover_18239947_45360000 : Cover 18239947 45360000 :=
  split7 18239947 45360000
    (fixed 18239947 317520000 28 (by decide +kernel))
    (fixed 63599947 317520000 336 (by decide +kernel))
    (fixed 108959947 317520000 21 (by decide +kernel))
    (fixed 154319947 317520000 42 (by decide +kernel))
    (fixed 199679947 317520000 28 (by decide +kernel))
    (fixed 245039947 317520000 35 (by decide +kernel))
    (fixed 290399947 317520000 63 (by decide +kernel))

theorem cover_31199947_45360000 : Cover 31199947 45360000 :=
  split7 31199947 45360000
    (fixed 31199947 317520000 21 (by decide +kernel))
    (fixed 76559947 317520000 700 (by decide +kernel))
    (fixed 121919947 317520000 7 (by decide +kernel))
    (fixed 167279947 317520000 35 (by decide +kernel))
    (fixed 212639947 317520000 56 (by decide +kernel))
    (fixed 257999947 317520000 70 (by decide +kernel))
    (fixed 303359947 317520000 42 (by decide +kernel))

theorem cover_37679947_45360000 : Cover 37679947 45360000 :=
  split7 37679947 45360000
    (fixed 37679947 317520000 56 (by decide +kernel))
    (fixed 83039947 317520000 35 (by decide +kernel))
    (fixed 128399947 317520000 112 (by decide +kernel))
    (fixed 173759947 317520000 7 (by decide +kernel))
    (fixed 219119947 317520000 28 (by decide +kernel))
    (fixed 264479947 317520000 210 (by decide +kernel))
    (fixed 309839947 317520000 14 (by decide +kernel))

theorem cover_44159947_45360000 : Cover 44159947 45360000 :=
  split7 44159947 45360000
    (fixed 44159947 317520000 168 (by decide +kernel))
    (fixed 89519947 317520000 7 (by decide +kernel))
    (varying 134879947 317520000 19268564 45360000
      [(6,0),(1,0),(19268563,45360000)]
      [(48,0),(1,0),(1376325,3240000),(195,0),(1,0),(1376325,3240000)] (by decide +kernel))
    (fixed 180239947 317520000 14 (by decide +kernel))
    (fixed 225599947 317520000 28 (by decide +kernel))
    (fixed 270959947 317520000 105 (by decide +kernel))
    (fixed 316319947 317520000 7 (by decide +kernel))

theorem cover_5279947_6480000 : Cover 5279947 6480000 :=
  split7 5279947 6480000
    cover_5279947_45360000
    cover_11759947_45360000
    cover_18239947_45360000
    (excluded 24719947 45360000 7 (by decide +kernel))
    cover_31199947_45360000
    cover_37679947_45360000
    cover_44159947_45360000

theorem cover_95947_1296000 : Cover 95947 1296000 :=
  split5 95947 1296000
    (fixed 95947 6480000 1200 (by decide +kernel))
    (fixed 1391947 6480000 25 (by decide +kernel))
    (fixed 2687947 6480000 150 (by decide +kernel))
    (fixed 3983947 6480000 100 (by decide +kernel))
    cover_5279947_6480000

theorem cover_873547_1296000 : Cover 873547 1296000 :=
  split5 873547 1296000
    (fixed 873547 6480000 100 (by decide +kernel))
    (fixed 2169547 6480000 75 (by decide +kernel))
    (fixed 3465547 6480000 25 (by decide +kernel))
    (fixed 4761547 6480000 75 (by decide +kernel))
    (fixed 6057547 6480000 25 (by decide +kernel))

theorem cover_95947_259200 : Cover 95947 259200 :=
  split5 95947 259200
    cover_95947_1296000
    (varying 355147 1296000 44394 162000
      [(7,0),(1,0),(8877,32400),(1,0),(4,0)]
      [(63,0),(1,0),(553,2025),(1,0),(13,0),(15,0),(6,0),(22,81),(31,0),(4,0)] (by decide +kernel))
    (varying 614347 1296000 614342 1296000
      [(1,0),(122868,259200),(2,0),(2,0)]
      [(1,0),(61433,129600),(1,0),(19,0),(2457,5184),(3,0),(20,0),(2,0)] (by decide +kernel))
    cover_873547_1296000
    (varying 1132747 1296000 1132737 1296000
      [(1,0),(113273,129600),(1,0),(2,0),(3,0)]
      [(1,0),(56636,64800),(1,0),(1,0),(1,0),(1,0),(36247,41472),(6,0),(1,0),(17,0)] (by decide +kernel))

theorem cover_9547_86400 : Cover 9547 86400 :=
  split3 9547 86400
    (fixed 9547 259200 45 (by decide +kernel))
    cover_95947_259200
    (fixed 182347 259200 36 (by decide +kernel))

theorem cover_52747_172800 : Cover 52747 172800 :=
  split2 52747 172800
    (fixed 52747 345600 480 (by decide +kernel))
    (fixed 225547 345600 160 (by decide +kernel))

theorem cover_139147_172800 : Cover 139147 172800 :=
  split2 139147 172800
    (fixed 139147 345600 32 (by decide +kernel))
    (fixed 311947 345600 96 (by decide +kernel))

theorem cover_52747_86400 : Cover 52747 86400 :=
  split2 52747 86400
    cover_52747_172800
    cover_139147_172800

theorem cover_9547_43200 : Cover 9547 43200 :=
  split2 9547 43200
    cover_9547_86400
    cover_52747_86400

theorem cover_26827_43200 : Cover 26827 43200 :=
  split3 26827 43200
    (fixed 26827 129600 36 (by decide +kernel))
    (fixed 70027 129600 45 (by decide +kernel))
    (fixed 113227 129600 180 (by decide +kernel))

theorem cover_907_8640 : Cover 907 8640 :=
  split5 907 8640
    (fixed 907 43200 30 (by decide +kernel))
    cover_9547_43200
    (fixed 18187 43200 40 (by decide +kernel))
    cover_26827_43200
    (fixed 35467 43200 5 (by decide +kernel))

theorem cover_13003_388800 : Cover 13003 388800 :=
  split3 13003 388800
    (extra 13003 1166400 (point 13003 7 (by decide +kernel)) (varying 1179403 1166400 471754 466560
      [(2,0),(1,0),(1,0),(6551,6480),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(3,0),(1,0),(326,324),(1,0),(5,0),(1,0),(6,0),(1,0),(2,0),(2,0),(2,0),(64,64),(3,0),(3,0),(12,0),(1,0),(21,0)] (by decide +kernel)))
    (fixed 401803 1166400 54 (by decide +kernel))
    (varying 790603 1166400 790585 1166400
      [(1,0),(43921,64800),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(21960,32400),(2,0),(4,0),(4337,6400),(1,0),(2,0),(1,0),(7,0),(5,0),(1,0),(3,0)] (by decide +kernel))

theorem cover_142603_388800 : Cover 142603 388800 :=
  split3 142603 388800
    (fixed 142603 1166400 108 (by decide +kernel))
    (fixed 531403 1166400 54 (by decide +kernel))
    (varying 920203 1166400 920185 1166400
      [(1,0),(51121,64800),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(25560,32400),(2,0),(4,0),(5048,6400),(1,0),(5,0),(1,0),(4,0),(2,0),(1,0),(6,0)] (by decide +kernel))

theorem cover_272203_388800 : Cover 272203 388800 :=
  split3 272203 388800
    (fixed 272203 1166400 540 (by decide +kernel))
    (fixed 661003 1166400 54 (by decide +kernel))
    (fixed 1049803 1166400 540 (by decide +kernel))

theorem cover_13003_129600 : Cover 13003 129600 :=
  split3 13003 129600
    cover_13003_388800
    cover_142603_388800
    cover_272203_388800

theorem cover_13003_43200 : Cover 13003 43200 :=
  split3 13003 43200
    cover_13003_129600
    (fixed 56203 129600 45 (by decide +kernel))
    (fixed 99403 129600 36 (by decide +kernel))

theorem cover_4363_8640 : Cover 4363 8640 :=
  split5 4363 8640
    (fixed 4363 43200 10 (by decide +kernel))
    cover_13003_43200
    (fixed 21643 43200 30 (by decide +kernel))
    (fixed 30283 43200 40 (by decide +kernel))
    (varying 38923 43200 23354 25920
      [(1,0),(1,0),(1,0),(1,0),(7784,8640)]
      [(2,0),(1,0),(3,0),(2,0),(259,288),(21,0),(1,0),(19,0),(2,0),(259,288)] (by decide +kernel))

theorem cover_23371_43200 : Cover 23371 43200 :=
  split2 23371 43200
    (varying 23371 86400 4869 18000
      [(4,0),(1,0),(3,0),(1,0),(973,3600)]
      [(23,0),(25,0),(4,15),(57,0),(11,0),(1,0),(1,0),(2,0),(17,0),(4,15)] (by decide +kernel))
    (fixed 66571 86400 80 (by decide +kernel))

theorem cover_83851_216000 : Cover 83851 216000 :=
  split2 83851 216000
    (extra 83851 432000 (point 83851 32 (by decide +kernel)) (varying 515851 432000 343914 288000
      [(1,0),(2,0),(4298,3600),(2,0),(2,0),(1,0),(5,0)]
      [(2,0),(4,0),(358,300),(1439,0),(1,0),(2,3),(1,0),(1,0),(2,0),(1,0),(1,0),(25,0),(17,0),(3,0)] (by decide +kernel)))
    (varying 299851 432000 62469 90000
      [(4,0),(1,0),(3,0),(1,0),(12493,18000)]
      [(23,0),(25,0),(52,75),(57,0),(11,0),(1,0),(1,0),(2,0),(17,0),(52,75)] (by decide +kernel))

theorem cover_429451_1512000 : Cover 429451 1512000 :=
  split7 429451 1512000
    (fixed 429451 10584000 28 (by decide +kernel))
    (fixed 1941451 10584000 7 (by decide +kernel))
    (fixed 3453451 10584000 140 (by decide +kernel))
    (fixed 4965451 10584000 84 (by decide +kernel))
    (fixed 6477451 10584000 56 (by decide +kernel))
    (varying 7989451 10584000 4565402 6048000
      [(1,0),(1,0),(2,0),(1,0),(114134,151200),(3,0),(3,0)]
      [(3,0),(16,0),(2038,2700),(15,0),(1,0),(2,0),(3,0),(2,0),(43,0),(81,108),(1,0),(1,0),(124,0),(2,0)] (by decide +kernel))
    (fixed 9501451 10584000 28 (by decide +kernel))

theorem cover_645451_1512000 : Cover 645451 1512000 :=
  split7 645451 1512000
    (fixed 645451 10584000 140 (by decide +kernel))
    (fixed 2157451 10584000 21 (by decide +kernel))
    (fixed 3669451 10584000 56 (by decide +kernel))
    (varying 5181451 10584000 2960832 6048000
      [(1,0),(1,0),(2,0),(1,0),(37009,75600),(1,0),(1,0),(1,0),(6,0)]
      [(3,0),(16,0),(660,1350),(1,0),(5,0),(6,0),(38,0),(2,0),(1,0),(2,0),(1,0),(25,54),(1,0),(2,0),(2,0),(3,0),(10,0),(8,0)] (by decide +kernel))
    (varying 6693451 10584000 2868621 4536000
      [(2,0),(2,0),(1,0),(159367,252000),(6,0)]
      [(5,0),(2,0),(4,0),(3794,6000),(4,0),(110,0),(60711,96000),(1,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 8205451 10584000 7 (by decide +kernel))
    (fixed 9717451 10584000 42 (by decide +kernel))

theorem cover_861451_1512000 : Cover 861451 1512000 :=
  split7 861451 1512000
    (fixed 861451 10584000 21 (by decide +kernel))
    (extra 2373451 10584000 (point 2373451 41 (by decide +kernel)) (varying 12957451 10584000 1851073 1512000
      [(6,0),(1,0),(30850,25200),(4,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(48,0),(1,0),(2202,1800),(1,0),(1,0),(1,0),(33,0),(1,0),(2,0),(1,0),(1,0),(3,0),(2,0),(2,2),(101,0),(34,0),(2,0),(15,0)] (by decide +kernel)))
    (fixed 3885451 10584000 210 (by decide +kernel))
    (fixed 5397451 10584000 56 (by decide +kernel))
    (fixed 6909451 10584000 28 (by decide +kernel))
    (varying 8421451 10584000 1203073 1512000
      [(6,0),(1,0),(20050,25200),(4,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(48,0),(1,0),(1431,1800),(4,0),(3,0),(1,0),(7,0),(3,0),(1,0),(1,0),(2,0),(1,0),(1,0),(1,2),(101,0),(34,0),(2,0),(15,0)] (by decide +kernel))
    (fixed 9933451 10584000 140 (by decide +kernel))

theorem cover_1077451_1512000 : Cover 1077451 1512000 :=
  split7 1077451 1512000
    (fixed 1077451 10584000 105 (by decide +kernel))
    (fixed 2589451 10584000 105 (by decide +kernel))
    (fixed 4101451 10584000 168 (by decide +kernel))
    (fixed 5613451 10584000 14 (by decide +kernel))
    (fixed 7125451 10584000 7 (by decide +kernel))
    (fixed 8637451 10584000 56 (by decide +kernel))
    (fixed 10149451 10584000 28 (by decide +kernel))

theorem cover_1293451_1512000 : Cover 1293451 1512000 :=
  split7 1293451 1512000
    (fixed 1293451 10584000 28 (by decide +kernel))
    (fixed 2805451 10584000 210 (by decide +kernel))
    (fixed 4317451 10584000 56 (by decide +kernel))
    (fixed 5829451 10584000 21 (by decide +kernel))
    (fixed 7341451 10584000 140 (by decide +kernel))
    (fixed 8853451 10584000 42 (by decide +kernel))
    (fixed 10365451 10584000 28 (by decide +kernel))

theorem cover_1509451_1512000 : Cover 1509451 1512000 :=
  split7 1509451 1512000
    (fixed 1509451 10584000 7 (by decide +kernel))
    (fixed 3021451 10584000 14 (by decide +kernel))
    (fixed 4533451 10584000 168 (by decide +kernel))
    (fixed 6045451 10584000 28 (by decide +kernel))
    (fixed 7557451 10584000 7 (by decide +kernel))
    (fixed 9069451 10584000 35 (by decide +kernel))
    (varying 10581451 10584000 1511636 1512000
      [(6,0),(1,0),(1511635,1512000)]
      [(48,0),(1,0),(107973,108000),(195,0),(1,0),(107973,108000)] (by decide +kernel))

theorem cover_213451_216000 : Cover 213451 216000 :=
  split7 213451 216000
    (excluded 213451 1512000 7 (by decide +kernel))
    cover_429451_1512000
    cover_645451_1512000
    cover_861451_1512000
    cover_1077451_1512000
    cover_1293451_1512000
    cover_1509451_1512000

theorem cover_40651_43200 : Cover 40651 43200 :=
  split5 40651 43200
    (extra 40651 216000 (point 40651 21 (by decide +kernel)) (varying 256651 216000 85557 72000
      [(2,0),(1,0),(4276,3600),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(712,600),(359,0),(1,0),(6,6),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel)))
    cover_83851_216000
    (varying 127051 216000 63523 108000
      [(2,0),(12704,21600),(1,0),(1,0),(2,0)]
      [(4,0),(3176,5400),(11,0),(2,0),(2,0),(1,0),(126,216),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 170251 216000 85128 108000
      [(1,0),(1,0),(17024,21600),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(4255,5400),(2,0),(6,0),(5,0),(1,0),(169,216),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))
    cover_213451_216000

theorem cover_6091_8640 : Cover 6091 8640 :=
  split5 6091 8640
    (varying 6091 43200 3655 25920
      [(1,0),(1,0),(1,0),(1,0),(608,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(19,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(324,2304)] (by decide +kernel))
    (fixed 14731 43200 15 (by decide +kernel))
    cover_23371_43200
    (fixed 32011 43200 5 (by decide +kernel))
    cover_40651_43200

theorem cover_76939_388800 : Cover 76939 388800 :=
  split3 76939 388800
    (fixed 76939 1166400 270 (by decide +kernel))
    (fixed 465739 1166400 135 (by decide +kernel))
    (fixed 854539 1166400 270 (by decide +kernel))

theorem cover_206539_388800 : Cover 206539 388800 :=
  split3 206539 388800
    (fixed 206539 1166400 54 (by decide +kernel))
    (fixed 595339 1166400 270 (by decide +kernel))
    (varying 984139 1166400 393652 466560
      [(2,0),(1,0),(1,0),(10934,12960),(3,0),(1,0),(1,0),(2,0)]
      [(6,0),(3,0),(1,0),(545,648),(1,0),(72,0),(2,0),(7,0),(1,0),(2,0),(6,8),(2,0),(2,0),(13,0),(6,0),(7,0)] (by decide +kernel))

theorem cover_336139_388800 : Cover 336139 388800 :=
  split3 336139 388800
    (fixed 336139 1166400 540 (by decide +kernel))
    (fixed 724939 1166400 27 (by decide +kernel))
    (varying 1113739 1166400 1113721 1166400
      [(1,0),(61873,64800),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(30936,32400),(2,0),(4,0),(6110,6400),(1,0),(3,0),(1,0),(1,0),(8,0),(2,0),(4,0)] (by decide +kernel))

theorem cover_76939_129600 : Cover 76939 129600 :=
  split3 76939 129600
    cover_76939_388800
    cover_206539_388800
    cover_336139_388800

theorem cover_33739_43200 : Cover 33739 43200 :=
  split3 33739 43200
    (fixed 33739 129600 90 (by decide +kernel))
    cover_76939_129600
    (fixed 120139 129600 36 (by decide +kernel))

theorem cover_7819_8640 : Cover 7819 8640 :=
  split5 7819 8640
    (fixed 7819 43200 20 (by decide +kernel))
    (fixed 16459 43200 10 (by decide +kernel))
    (varying 25099 43200 5020 8640
      [(4,0),(1,0),(5019,8640)]
      [(24,0),(1,0),(501,864),(99,0),(1,0),(501,864)] (by decide +kernel))
    cover_33739_43200
    (fixed 42379 43200 5 (by decide +kernel))

theorem cover_907_1728 : Cover 907 1728 :=
  split5 907 1728
    cover_907_8640
    (excluded 2635 8640 5 (by decide +kernel))
    cover_4363_8640
    cover_6091_8640
    cover_7819_8640

theorem cover_8296171_12960000 : Cover 8296171 12960000 :=
  split2 8296171 12960000
    (fixed 8296171 25920000 7200 (by decide +kernel))
    (fixed 21256171 25920000 480 (by decide +kernel))

theorem cover_1816171_6480000 : Cover 1816171 6480000 :=
  split2 1816171 6480000
    (varying 1816171 12960000 1816163 12960000
      [(1,0),(227020,1620000),(2,0),(1,0),(2,0)]
      [(1,0),(113509,810000),(1,0),(15,0),(7094,50625),(2,0),(1,0),(16,0),(2,0),(2,0)] (by decide +kernel))
    cover_8296171_12960000

theorem cover_4408171_19440000 : Cover 4408171 19440000 :=
  split3 4408171 19440000
    (fixed 4408171 58320000 1080 (by decide +kernel))
    (fixed 23848171 58320000 1350 (by decide +kernel))
    (varying 43288171 58320000 43288153 58320000
      [(1,0),(2404897,3240000),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(1202448,1620000),(2,0),(4,0),(237520,320000),(1,0),(1,0),(3,0),(1,0),(8,0),(4,0),(2,0)] (by decide +kernel))

theorem cover_10888171_19440000 : Cover 10888171 19440000 :=
  split3 10888171 19440000
    (fixed 10888171 58320000 1350 (by decide +kernel))
    (fixed 30328171 58320000 27 (by decide +kernel))
    (varying 49768171 58320000 24884108 29160000
      [(1,0),(1,0),(552979,648000),(5,0),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(138244,162000),(9,0),(2,0),(1,0),(5,0),(1,0),(3,0),(68,80),(106,0),(3,0),(35,0),(2,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_17368171_19440000 : Cover 17368171 19440000 :=
  split3 17368171 19440000
    (varying 17368171 58320000 16081640 54000000
      [(1,0),(12,0),(1,0),(1,0),(128652,432000),(1,0),(1,0),(2,0)]
      [(1,0),(6,0),(103,0),(1,0),(94,320),(3,0),(4,0),(11,0),(4,0),(10,0),(1,0),(15,0),(17,0),(95,320),(4,0),(6,0)] (by decide +kernel))
    (fixed 36808171 58320000 54 (by decide +kernel))
    (fixed 56248171 58320000 135 (by decide +kernel))

theorem cover_4408171_6480000 : Cover 4408171 6480000 :=
  split3 4408171 6480000
    cover_4408171_19440000
    cover_10888171_19440000
    cover_17368171_19440000

theorem cover_520171_1296000 : Cover 520171 1296000 :=
  split5 520171 1296000
    (fixed 520171 6480000 300 (by decide +kernel))
    cover_1816171_6480000
    (fixed 3112171 6480000 450 (by decide +kernel))
    cover_4408171_6480000
    (fixed 5704171 6480000 300 (by decide +kernel))

theorem cover_1771_259200 : Cover 1771 259200 :=
  split5 1771 259200
    (varying 1771 1296000 883 648000
      [(2,0),(176,129600),(1,0),(1,0),(2,0)]
      [(4,0),(44,32400),(11,0),(2,0),(2,0),(1,0),(1,1296),(17,0),(1,0),(6,0)] (by decide +kernel))
    (varying 260971 1296000 130488 648000
      [(1,0),(1,0),(26096,129600),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(6523,32400),(2,0),(6,0),(5,0),(1,0),(260,1296),(7,0),(2,0),(1,0),(5,0)] (by decide +kernel))
    cover_520171_1296000
    (varying 779371 1296000 259787 432000
      [(3,0),(25978,43200),(1,0),(2,0),(3,0)]
      [(9,0),(4329,7200),(1,0),(3,0),(10,0),(1,0),(2770,4608),(5,0),(1,0),(20,0)] (by decide +kernel))
    (varying 1038571 1296000 389466 486000
      [(2,0),(1,0),(1,0),(1,0),(8654,10800),(7,0),(2,0)]
      [(7,0),(9,0),(180,225),(5,0),(16,0),(1,0),(6,0),(1,0),(1,0),(583,729),(1,0),(1,0),(1,0),(41,0)] (by decide +kernel))

theorem cover_1771_86400 : Cover 1771 86400 :=
  split3 1771 86400
    cover_1771_259200
    (fixed 88171 259200 720 (by decide +kernel))
    (fixed 174571 259200 36 (by decide +kernel))

theorem cover_44971_86400 : Cover 44971 86400 :=
  split5 44971 86400
    (varying 44971 432000 22488 216000
      [(1,0),(1,0),(4496,43200),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(1123,10800),(2,0),(6,0),(5,0),(1,0),(44,432),(7,0),(2,0),(1,0),(5,0)] (by decide +kernel))
    (varying 131371 432000 43787 144000
      [(3,0),(4378,14400),(1,0),(2,0),(3,0)]
      [(9,0),(729,2400),(1,0),(3,0),(10,0),(1,0),(466,1536),(5,0),(1,0),(20,0)] (by decide +kernel))
    (varying 217771 432000 108883 216000
      [(2,0),(21776,43200),(1,0),(1,0),(2,0)]
      [(4,0),(5444,10800),(11,0),(2,0),(2,0),(1,0),(217,432),(17,0),(1,0),(6,0)] (by decide +kernel))
    (varying 304171 432000 202794 288000
      [(1,0),(2,0),(2534,3600),(2,0),(2,0),(1,0),(5,0)]
      [(2,0),(4,0),(211,300),(1439,0),(1,0),(1,3),(8,0),(1,0),(5,0),(2,0),(3,0),(1,0),(1,0),(17,0)] (by decide +kernel))
    (varying 390571 432000 146466 162000
      [(2,0),(1,0),(1,0),(1,0),(3254,3600),(7,0),(2,0)]
      [(7,0),(9,0),(67,75),(1,0),(2,0),(3,0),(3,0),(1,0),(29,0),(219,243),(1,0),(1,0),(1,0),(41,0)] (by decide +kernel))

theorem cover_1771_43200 : Cover 1771 43200 :=
  split2 1771 43200
    cover_1771_86400
    cover_44971_86400

theorem cover_19051_302400 : Cover 19051 302400 :=
  split7 19051 302400
    (fixed 19051 2116800 105 (by decide +kernel))
    (fixed 321451 2116800 14 (by decide +kernel))
    (fixed 623851 2116800 28 (by decide +kernel))
    (fixed 926251 2116800 168 (by decide +kernel))
    (fixed 1228651 2116800 56 (by decide +kernel))
    (fixed 1531051 2116800 105 (by decide +kernel))
    (fixed 1833451 2116800 7 (by decide +kernel))

theorem cover_1012651_2116800 : Cover 1012651 2116800 :=
  split5 1012651 2116800
    (varying 1012651 10584000 337557 3528000
      [(2,0),(1,0),(16876,176400),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(2812,29400),(359,0),(1,0),(27,294),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    (extra 3129451 10584000 (point 3129451 17 (by decide +kernel)) (varying 13713451 10584000 1959073 1512000
      [(6,0),(1,0),(32650,25200),(4,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(48,0),(1,0),(2331,1800),(4,0),(3,0),(1,0),(7,0),(3,0),(1,0),(1,0),(2,0),(1,0),(1,0),(2,2),(101,0),(34,0),(2,0),(15,0)] (by decide +kernel)))
    (varying 5246251 10584000 2623128 5292000
      [(1,0),(1,0),(524624,1058400),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(131155,264600),(2,0),(6,0),(5,0),(1,0),(5245,10584),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))
    (varying 7363051 10584000 3681523 5292000
      [(2,0),(736304,1058400),(1,0),(1,0),(2,0)]
      [(4,0),(184076,264600),(11,0),(2,0),(2,0),(1,0),(7362,10584),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 9479851 10584000 2708526 3024000
      [(3,0),(1,0),(1,0),(67712,75600),(1,0),(1,0),(1,0),(6,0)]
      [(12,0),(3,0),(1,0),(2417,2700),(1,0),(1,0),(2,0),(1,0),(4,0),(3,0),(1,0),(1,0),(24763,27648),(8,0),(1,0),(13,0)] (by decide +kernel))

theorem cover_1315051_2116800 : Cover 1315051 2116800 :=
  split5 1315051 2116800
    (varying 1315051 10584000 657523 5292000
      [(2,0),(131504,1058400),(1,0),(1,0),(2,0)]
      [(4,0),(32876,264600),(11,0),(2,0),(2,0),(1,0),(1314,10584),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 3431851 10584000 980526 3024000
      [(3,0),(1,0),(1,0),(24512,75600),(1,0),(1,0),(1,0),(6,0)]
      [(12,0),(3,0),(1,0),(874,2700),(1,0),(2,0),(1,0),(1,0),(4,0),(2,0),(2,0),(1,0),(8964,27648),(8,0),(1,0),(13,0)] (by decide +kernel))
    (varying 5548651 10584000 1849557 3528000
      [(2,0),(1,0),(92476,176400),(1,0),(5,0),(1,0),(2,0)]
      [(8,0),(1,0),(15412,29400),(359,0),(1,0),(153,294),(7,0),(1,0),(1,0),(3,0),(1,0),(1,0),(3,0),(9,0)] (by decide +kernel))
    (varying 7665451 10584000 1095073 1512000
      [(6,0),(1,0),(18250,25200),(4,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(48,0),(1,0),(1302,1800),(1,0),(1,0),(1,0),(33,0),(1,0),(2,0),(1,0),(1,0),(3,0),(2,0),(1,2),(101,0),(34,0),(2,0),(15,0)] (by decide +kernel))
    (varying 9782251 10584000 4891128 5292000
      [(1,0),(1,0),(978224,1058400),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(244555,264600),(2,0),(6,0),(5,0),(1,0),(9781,10584),(2,0),(2,0),(2,0),(10,0)] (by decide +kernel))

theorem cover_105451_302400 : Cover 105451 302400 :=
  split7 105451 302400
    (fixed 105451 2116800 56 (by decide +kernel))
    (fixed 407851 2116800 140 (by decide +kernel))
    (fixed 710251 2116800 210 (by decide +kernel))
    cover_1012651_2116800
    cover_1315051_2116800
    (fixed 1617451 2116800 28 (by decide +kernel))
    (fixed 1919851 2116800 21 (by decide +kernel))

theorem cover_148651_302400 : Cover 148651 302400 :=
  split7 148651 302400
    (fixed 148651 2116800 7 (by decide +kernel))
    (fixed 451051 2116800 7 (by decide +kernel))
    (fixed 753451 2116800 28 (by decide +kernel))
    (varying 1055851 2116800 150836 302400
      [(6,0),(1,0),(150835,302400)]
      [(48,0),(1,0),(10773,21600),(195,0),(1,0),(10773,21600)] (by decide +kernel))
    (fixed 1358251 2116800 168 (by decide +kernel))
    (fixed 1660651 2116800 35 (by decide +kernel))
    (fixed 1963051 2116800 14 (by decide +kernel))

theorem cover_191851_302400 : Cover 191851 302400 :=
  split7 191851 302400
    (fixed 191851 2116800 42 (by decide +kernel))
    (fixed 494251 2116800 56 (by decide +kernel))
    (fixed 796651 2116800 7 (by decide +kernel))
    (fixed 1099051 2116800 21 (by decide +kernel))
    (varying 1401451 2116800 600621 907200
      [(2,0),(2,0),(1,0),(33367,50400),(6,0)]
      [(5,0),(2,0),(4,0),(794,1200),(4,0),(110,0),(12711,19200),(1,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 1703851 2116800 140 (by decide +kernel))
    (varying 2006251 2116800 1146428 1209600
      [(1,0),(1,0),(3,0),(35825,37800),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(638,675),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(10235,10800),(1,0),(2,0),(5,0)] (by decide +kernel))

theorem cover_235051_302400 : Cover 235051 302400 :=
  split7 235051 302400
    (fixed 235051 2116800 28 (by decide +kernel))
    (fixed 537451 2116800 21 (by decide +kernel))
    (fixed 839851 2116800 28 (by decide +kernel))
    (fixed 1142251 2116800 56 (by decide +kernel))
    (fixed 1444651 2116800 42 (by decide +kernel))
    (fixed 1747051 2116800 210 (by decide +kernel))
    (fixed 2049451 2116800 140 (by decide +kernel))

theorem cover_883051_907200 : Cover 883051 907200 :=
  split7 883051 907200
    (fixed 883051 6350400 7 (by decide +kernel))
    (fixed 1790251 6350400 84 (by decide +kernel))
    (fixed 2697451 6350400 63 (by decide +kernel))
    (fixed 3604651 6350400 28 (by decide +kernel))
    (fixed 4511851 6350400 140 (by decide +kernel))
    (fixed 5419051 6350400 56 (by decide +kernel))
    (fixed 6326251 6350400 28 (by decide +kernel))

theorem cover_278251_302400 : Cover 278251 302400 :=
  split3 278251 302400
    (fixed 278251 907200 36 (by decide +kernel))
    (fixed 580651 907200 45 (by decide +kernel))
    cover_883051_907200

theorem cover_19051_43200 : Cover 19051 43200 :=
  split7 19051 43200
    cover_19051_302400
    (excluded 62251 302400 7 (by decide +kernel))
    cover_105451_302400
    cover_148651_302400
    cover_191851_302400
    cover_235051_302400
    cover_278251_302400

theorem cover_1771_8640 : Cover 1771 8640 :=
  split5 1771 8640
    cover_1771_43200
    (fixed 10411 43200 5 (by decide +kernel))
    cover_19051_43200
    (varying 27691 43200 16615 25920
      [(1,0),(1,0),(1,0),(1,0),(2768,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(91,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(1476,2304)] (by decide +kernel))
    (fixed 36331 43200 15 (by decide +kernel))

theorem cover_12139_388800 : Cover 12139 388800 :=
  split3 12139 388800
    (fixed 12139 1166400 270 (by decide +kernel))
    (varying 400939 1166400 160372 466560
      [(2,0),(1,0),(1,0),(4454,12960),(3,0),(1,0),(1,0),(2,0)]
      [(6,0),(3,0),(1,0),(221,648),(1,0),(72,0),(2,0),(7,0),(1,0),(2,0),(2,8),(2,0),(2,0),(13,0),(6,0),(7,0)] (by decide +kernel))
    (fixed 789739 1166400 54 (by decide +kernel))

theorem cover_141739_388800 : Cover 141739 388800 :=
  split3 141739 388800
    (fixed 141739 1166400 27 (by decide +kernel))
    (varying 530539 1166400 530521 1166400
      [(1,0),(29473,64800),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(14736,32400),(2,0),(4,0),(2910,6400),(1,0),(3,0),(1,0),(1,0),(8,0),(2,0),(4,0)] (by decide +kernel))
    (fixed 919339 1166400 540 (by decide +kernel))

theorem cover_271339_388800 : Cover 271339 388800 :=
  split3 271339 388800
    (fixed 271339 1166400 270 (by decide +kernel))
    (fixed 660139 1166400 270 (by decide +kernel))
    (fixed 1048939 1166400 135 (by decide +kernel))

theorem cover_12139_129600 : Cover 12139 129600 :=
  split3 12139 129600
    cover_12139_388800
    cover_141739_388800
    cover_271339_388800

theorem cover_12139_43200 : Cover 12139 43200 :=
  split3 12139 43200
    cover_12139_129600
    (fixed 55339 129600 36 (by decide +kernel))
    (fixed 98539 129600 90 (by decide +kernel))

theorem cover_3499_8640 : Cover 3499 8640 :=
  split5 3499 8640
    (varying 3499 43200 700 8640
      [(4,0),(1,0),(699,8640)]
      [(24,0),(1,0),(69,864),(99,0),(1,0),(69,864)] (by decide +kernel))
    cover_12139_43200
    (fixed 20779 43200 5 (by decide +kernel))
    (fixed 29419 43200 20 (by decide +kernel))
    (fixed 38059 43200 10 (by decide +kernel))

theorem cover_5227_43200 : Cover 5227 43200 :=
  split3 5227 43200
    (fixed 5227 129600 45 (by decide +kernel))
    (fixed 48427 129600 180 (by decide +kernel))
    (fixed 91627 129600 36 (by decide +kernel))

theorem cover_31147_9072000 : Cover 31147 9072000 :=
  split7 31147 9072000
    (fixed 31147 63504000 28 (by decide +kernel))
    (fixed 9103147 63504000 56 (by decide +kernel))
    (fixed 18175147 63504000 7 (by decide +kernel))
    (fixed 27247147 63504000 14 (by decide +kernel))
    (fixed 36319147 63504000 168 (by decide +kernel))
    (fixed 45391147 63504000 210 (by decide +kernel))
    (fixed 54463147 63504000 35 (by decide +kernel))

theorem cover_1327147_9072000 : Cover 1327147 9072000 :=
  split7 1327147 9072000
    (fixed 1327147 63504000 21 (by decide +kernel))
    (fixed 10399147 63504000 1680 (by decide +kernel))
    (fixed 19471147 63504000 35 (by decide +kernel))
    (fixed 28543147 63504000 28 (by decide +kernel))
    (fixed 37615147 63504000 56 (by decide +kernel))
    (varying 46687147 63504000 8003511 10886400
      [(5,0),(1,0),(4,0),(1,0),(444638,604800),(1,0),(2,0)]
      [(34,0),(36,0),(1058,1440),(1,0),(1,0),(1,0),(3,0),(5,0),(1,0),(8,0),(3,0),(9,0),(1,0),(85751,116640)] (by decide +kernel))
    (fixed 55759147 63504000 210 (by decide +kernel))

theorem cover_2623147_9072000 : Cover 2623147 9072000 :=
  split7 2623147 9072000
    (fixed 2623147 63504000 21 (by decide +kernel))
    (fixed 11695147 63504000 35 (by decide +kernel))
    (fixed 20767147 63504000 42 (by decide +kernel))
    (fixed 29839147 63504000 7 (by decide +kernel))
    (fixed 38911147 63504000 70 (by decide +kernel))
    (varying 47983147 63504000 27418940 36288000
      [(1,0),(1,0),(3,0),(856841,1134000),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(15299,20250),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(244811,324000),(1,0),(2,0),(5,0)] (by decide +kernel))
    (fixed 57055147 63504000 56 (by decide +kernel))

theorem cover_3919147_63504000 : Cover 3919147 63504000 :=
  split5 3919147 63504000
    (fixed 3919147 317520000 1050 (by decide +kernel))
    (fixed 67423147 317520000 25 (by decide +kernel))
    (fixed 130927147 317520000 600 (by decide +kernel))
    (fixed 194431147 317520000 175 (by decide +kernel))
    (fixed 257935147 317520000 25 (by decide +kernel))

theorem cover_3919147_9072000 : Cover 3919147 9072000 :=
  split7 3919147 9072000
    cover_3919147_63504000
    (fixed 12991147 63504000 7 (by decide +kernel))
    (fixed 22063147 63504000 28 (by decide +kernel))
    (fixed 31135147 63504000 28 (by decide +kernel))
    (fixed 40207147 63504000 252 (by decide +kernel))
    (fixed 49279147 63504000 56 (by decide +kernel))
    (fixed 58351147 63504000 84 (by decide +kernel))

theorem cover_6511147_9072000 : Cover 6511147 9072000 :=
  split7 6511147 9072000
    (fixed 6511147 63504000 28 (by decide +kernel))
    (fixed 15583147 63504000 168 (by decide +kernel))
    (fixed 24655147 63504000 14 (by decide +kernel))
    (fixed 33727147 63504000 7 (by decide +kernel))
    (varying 42799147 63504000 6114164 9072000
      [(6,0),(1,0),(6114163,9072000)]
      [(48,0),(1,0),(436725,648000),(195,0),(1,0),(436725,648000)] (by decide +kernel))
    (fixed 51871147 63504000 105 (by decide +kernel))
    (fixed 60943147 63504000 7 (by decide +kernel))

theorem cover_7807147_9072000 : Cover 7807147 9072000 :=
  split7 7807147 9072000
    (fixed 7807147 63504000 63 (by decide +kernel))
    (fixed 16879147 63504000 21 (by decide +kernel))
    (fixed 25951147 63504000 35 (by decide +kernel))
    (fixed 35023147 63504000 5040 (by decide +kernel))
    (fixed 44095147 63504000 28 (by decide +kernel))
    (fixed 53167147 63504000 28 (by decide +kernel))
    (fixed 62239147 63504000 42 (by decide +kernel))

theorem cover_31147_1296000 : Cover 31147 1296000 :=
  split7 31147 1296000
    cover_31147_9072000
    cover_1327147_9072000
    cover_2623147_9072000
    cover_3919147_9072000
    (excluded 5215147 9072000 7 (by decide +kernel))
    cover_6511147_9072000
    cover_7807147_9072000

theorem cover_549547_1296000 : Cover 549547 1296000 :=
  split5 549547 1296000
    (fixed 549547 6480000 75 (by decide +kernel))
    (fixed 1845547 6480000 25 (by decide +kernel))
    (fixed 3141547 6480000 75 (by decide +kernel))
    (fixed 4437547 6480000 25 (by decide +kernel))
    (fixed 5733547 6480000 100 (by decide +kernel))

theorem cover_1067947_9072000 : Cover 1067947 9072000 :=
  split7 1067947 9072000
    (fixed 1067947 63504000 105 (by decide +kernel))
    (fixed 10139947 63504000 7 (by decide +kernel))
    (fixed 19211947 63504000 28 (by decide +kernel))
    (fixed 28283947 63504000 168 (by decide +kernel))
    (fixed 37355947 63504000 14 (by decide +kernel))
    (fixed 46427947 63504000 7 (by decide +kernel))
    (varying 55499947 63504000 7928564 9072000
      [(6,0),(1,0),(7928563,9072000)]
      [(48,0),(1,0),(566325,648000),(195,0),(1,0),(566325,648000)] (by decide +kernel))

theorem cover_2363947_9072000 : Cover 2363947 9072000 :=
  split7 2363947 9072000
    (fixed 2363947 63504000 28 (by decide +kernel))
    (fixed 11435947 63504000 42 (by decide +kernel))
    (fixed 20507947 63504000 63 (by decide +kernel))
    (fixed 29579947 63504000 21 (by decide +kernel))
    (fixed 38651947 63504000 35 (by decide +kernel))
    (fixed 47723947 63504000 5040 (by decide +kernel))
    (fixed 56795947 63504000 28 (by decide +kernel))

theorem cover_3659947_9072000 : Cover 3659947 9072000 :=
  split7 3659947 9072000
    (fixed 3659947 63504000 35 (by decide +kernel))
    (fixed 12731947 63504000 28 (by decide +kernel))
    (fixed 21803947 63504000 56 (by decide +kernel))
    (fixed 30875947 63504000 7 (by decide +kernel))
    (fixed 39947947 63504000 14 (by decide +kernel))
    (fixed 49019947 63504000 168 (by decide +kernel))
    (fixed 58091947 63504000 210 (by decide +kernel))

theorem cover_4955947_9072000 : Cover 4955947 9072000 :=
  split7 4955947 9072000
    (fixed 4955947 63504000 210 (by decide +kernel))
    (fixed 14027947 63504000 21 (by decide +kernel))
    (fixed 23099947 63504000 1680 (by decide +kernel))
    (fixed 32171947 63504000 35 (by decide +kernel))
    (fixed 41243947 63504000 28 (by decide +kernel))
    (fixed 50315947 63504000 56 (by decide +kernel))
    (varying 59387947 63504000 33935964 36288000
      [(1,0),(1,0),(3,0),(212099,226800),(1,0),(1,0),(9,0),(2,0)]
      [(3,0),(15,0),(1,0),(3786,4050),(1,0),(1,0),(3,0),(1,0),(3,0),(1,0),(21,0),(1,0),(38783,41472),(166,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_6251947_9072000 : Cover 6251947 9072000 :=
  split7 6251947 9072000
    (fixed 6251947 63504000 56 (by decide +kernel))
    (fixed 15323947 63504000 21 (by decide +kernel))
    (fixed 24395947 63504000 35 (by decide +kernel))
    (fixed 33467947 63504000 42 (by decide +kernel))
    (fixed 42539947 63504000 7 (by decide +kernel))
    (fixed 51611947 63504000 70 (by decide +kernel))
    (varying 60683947 63504000 34676540 36288000
      [(1,0),(1,0),(3,0),(1083641,1134000),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(19349,20250),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(309611,324000),(1,0),(2,0),(5,0)] (by decide +kernel))

theorem cover_16619947_63504000 : Cover 16619947 63504000 :=
  split7 16619947 63504000
    (varying 16619947 444528000 5539973 148176000
      [(3,0),(197856,5292000),(5,0),(1,0),(1,0),(2,0)]
      [(9,0),(32976,882000),(503,0),(1,0),(167,4500),(4,0),(21,0),(1,0),(7,0),(3,0),(1,0),(3,0)] (by decide +kernel))
    (varying 80123947 444528000 53415974 296352000
      [(1,0),(2,0),(953856,5292000),(5,0),(1,0),(1,0),(2,0)]
      [(2,0),(4,0),(79487,441000),(1,0),(4,0),(2,0),(1,0),(3,0),(4,0),(25955,144000),(21,0),(9,0),(3,0),(2,0)] (by decide +kernel))
    (varying 143627947 444528000 71813977 222264000
      [(1,0),(1,0),(10259138,31752000),(1,0),(1,0),(3,0)]
      [(3,0),(1,0),(2564783,7938000),(1,0),(21,0),(2,0),(2,0),(52342,162000),(6,0),(1,0),(6,0),(7,0)] (by decide +kernel))
    (varying 207131947 444528000 69043980 148176000
      [(3,0),(9863425,21168000),(1,0),(2,0),(2,0)]
      [(9,0),(1643904,3528000),(3,0),(1,0),(7,0),(8,0),(33548,72000),(1,0),(17,0),(19,0)] (by decide +kernel))
    (varying 270635947 444528000 67658992 111132000
      [(3,0),(1,0),(3221855,5292000),(1,0),(3,0),(5,0)]
      [(15,0),(1,0),(402731,661500),(9,0),(49,0),(1,0),(2,0),(912,1500),(1,0),(8,0),(57,0),(18,0)] (by decide +kernel))
    (varying 334139947 444528000 111379987 148176000
      [(2,0),(1,0),(7955712,10584000),(2,0),(1,0),(4,0)]
      [(8,0),(1,0),(1325951,1764000),(3,0),(1,0),(14,0),(1,0),(432963,576000),(21,0),(2,0),(3,0),(2,0)] (by decide +kernel))
    (varying 397643947 444528000 176730612 197568000
      [(2,0),(3,0),(1,0),(157794,176400),(2,0),(3,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2,0)]
      [(5,0),(15,0),(1,0),(2190,2450),(1,0),(1,0),(1,0),(23,0),(1,0),(46,0),(5,0),(5,0),(6,8),(1,0),(26,0),(1,0),(2,0),(2,0),(1,0),(1,0),(6,0),(1,0),(6,0),(4,0),(6,0),(2,0)] (by decide +kernel))

theorem cover_7547947_9072000 : Cover 7547947 9072000 :=
  split7 7547947 9072000
    (fixed 7547947 63504000 84 (by decide +kernel))
    cover_16619947_63504000
    (fixed 25691947 63504000 7 (by decide +kernel))
    (fixed 34763947 63504000 28 (by decide +kernel))
    (fixed 43835947 63504000 28 (by decide +kernel))
    (fixed 52907947 63504000 252 (by decide +kernel))
    (fixed 61979947 63504000 56 (by decide +kernel))

theorem cover_1067947_1296000 : Cover 1067947 1296000 :=
  split7 1067947 1296000
    cover_1067947_9072000
    cover_2363947_9072000
    cover_3659947_9072000
    cover_4955947_9072000
    cover_6251947_9072000
    cover_7547947_9072000
    (excluded 8843947 9072000 7 (by decide +kernel))

theorem cover_31147_259200 : Cover 31147 259200 :=
  split5 31147 259200
    cover_31147_1296000
    (varying 290347 1296000 290342 1296000
      [(1,0),(58068,259200),(2,0),(2,0)]
      [(1,0),(29033,129600),(1,0),(19,0),(1161,5184),(3,0),(20,0),(2,0)] (by decide +kernel))
    cover_549547_1296000
    (varying 808747 1296000 808737 1296000
      [(1,0),(80873,129600),(1,0),(2,0),(3,0)]
      [(1,0),(40436,64800),(1,0),(1,0),(1,0),(1,0),(25879,41472),(6,0),(1,0),(17,0)] (by decide +kernel))
    cover_1067947_1296000

theorem cover_31147_86400 : Cover 31147 86400 :=
  split3 31147 86400
    cover_31147_259200
    (fixed 117547 259200 36 (by decide +kernel))
    (fixed 203947 259200 45 (by decide +kernel))

theorem cover_419947_9072000 : Cover 419947 9072000 :=
  split7 419947 9072000
    (fixed 419947 63504000 35 (by decide +kernel))
    (fixed 9491947 63504000 28 (by decide +kernel))
    (fixed 18563947 63504000 56 (by decide +kernel))
    (varying 27635947 63504000 15791964 36288000
      [(1,0),(1,0),(3,0),(98699,226800),(1,0),(1,0),(9,0),(2,0)]
      [(3,0),(15,0),(1,0),(1761,4050),(1,0),(1,0),(3,0),(1,0),(3,0),(1,0),(21,0),(1,0),(18047,41472),(166,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 36707947 63504000 210 (by decide +kernel))
    (fixed 45779947 63504000 21 (by decide +kernel))
    (varying 54851947 63504000 23507977 27216000
      [(2,0),(2,0),(1,0),(3917995,4536000),(2,0)]
      [(5,0),(2,0),(4,0),(93285,108000),(2,0),(2,0),(175,0),(1,0),(373141,432000),(2,0)] (by decide +kernel))

theorem cover_1715947_9072000 : Cover 1715947 9072000 :=
  split7 1715947 9072000
    (fixed 1715947 63504000 42 (by decide +kernel))
    (fixed 10787947 63504000 7 (by decide +kernel))
    (fixed 19859947 63504000 70 (by decide +kernel))
    (varying 28931947 63504000 16532540 36288000
      [(1,0),(1,0),(3,0),(516641,1134000),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(9224,20250),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(147611,324000),(1,0),(2,0),(5,0)] (by decide +kernel))
    (fixed 38003947 63504000 56 (by decide +kernel))
    (fixed 47075947 63504000 21 (by decide +kernel))
    (fixed 56147947 63504000 35 (by decide +kernel))

theorem cover_48371947_63504000 : Cover 48371947 63504000 :=
  split5 48371947 63504000
    (fixed 48371947 317520000 25 (by decide +kernel))
    (fixed 111875947 317520000 8400 (by decide +kernel))
    (fixed 175379947 317520000 1575 (by decide +kernel))
    (fixed 238883947 317520000 100 (by decide +kernel))
    (fixed 302387947 317520000 150 (by decide +kernel))

theorem cover_3011947_9072000 : Cover 3011947 9072000 :=
  split7 3011947 9072000
    (fixed 3011947 63504000 28 (by decide +kernel))
    (fixed 12083947 63504000 28 (by decide +kernel))
    (fixed 21155947 63504000 252 (by decide +kernel))
    (fixed 30227947 63504000 56 (by decide +kernel))
    (fixed 39299947 63504000 84 (by decide +kernel))
    cover_48371947_63504000
    (fixed 57443947 63504000 7 (by decide +kernel))

theorem cover_5603947_9072000 : Cover 5603947 9072000 :=
  split7 5603947 9072000
    (fixed 5603947 63504000 14 (by decide +kernel))
    (fixed 14675947 63504000 7 (by decide +kernel))
    (varying 23747947 63504000 3392564 9072000
      [(6,0),(1,0),(3392563,9072000)]
      [(48,0),(1,0),(242325,648000),(195,0),(1,0),(242325,648000)] (by decide +kernel))
    (fixed 32819947 63504000 105 (by decide +kernel))
    (fixed 41891947 63504000 7 (by decide +kernel))
    (fixed 50963947 63504000 28 (by decide +kernel))
    (fixed 60035947 63504000 168 (by decide +kernel))

theorem cover_15971947_63504000 : Cover 15971947 63504000 :=
  split5 15971947 63504000
    (fixed 15971947 317520000 25 (by decide +kernel))
    (fixed 79475947 317520000 525 (by decide +kernel))
    (fixed 142979947 317520000 525 (by decide +kernel))
    (fixed 206483947 317520000 100 (by decide +kernel))
    (fixed 269987947 317520000 150 (by decide +kernel))

theorem cover_6899947_9072000 : Cover 6899947 9072000 :=
  split7 6899947 9072000
    (fixed 6899947 63504000 35 (by decide +kernel))
    cover_15971947_63504000
    (fixed 25043947 63504000 28 (by decide +kernel))
    (fixed 34115947 63504000 28 (by decide +kernel))
    (fixed 43187947 63504000 42 (by decide +kernel))
    (fixed 52259947 63504000 63 (by decide +kernel))
    (fixed 61331947 63504000 21 (by decide +kernel))

theorem cover_8195947_9072000 : Cover 8195947 9072000 :=
  split7 8195947 9072000
    (fixed 8195947 63504000 14 (by decide +kernel))
    (fixed 17267947 63504000 168 (by decide +kernel))
    (fixed 26339947 63504000 210 (by decide +kernel))
    (fixed 35411947 63504000 35 (by decide +kernel))
    (fixed 44483947 63504000 28 (by decide +kernel))
    (fixed 53555947 63504000 56 (by decide +kernel))
    (fixed 62627947 63504000 7 (by decide +kernel))

theorem cover_419947_1296000 : Cover 419947 1296000 :=
  split7 419947 1296000
    cover_419947_9072000
    cover_1715947_9072000
    cover_3011947_9072000
    (excluded 4307947 9072000 7 (by decide +kernel))
    cover_5603947_9072000
    cover_6899947_9072000
    cover_8195947_9072000

theorem cover_1975147_9072000 : Cover 1975147 9072000 :=
  split7 1975147 9072000
    (fixed 1975147 63504000 7 (by decide +kernel))
    (varying 11047147 63504000 1578164 9072000
      [(6,0),(1,0),(1578163,9072000)]
      [(48,0),(1,0),(112725,648000),(195,0),(1,0),(112725,648000)] (by decide +kernel))
    (fixed 20119147 63504000 105 (by decide +kernel))
    (fixed 29191147 63504000 7 (by decide +kernel))
    (fixed 38263147 63504000 28 (by decide +kernel))
    (fixed 47335147 63504000 168 (by decide +kernel))
    (fixed 56407147 63504000 14 (by decide +kernel))

theorem cover_3271147_63504000 : Cover 3271147 63504000 :=
  split7 3271147 63504000
    (extra 3271147 444528000 (point 3271147 26 (by decide +kernel)) (varying 447799147 444528000 223899521 222264000
      [(2,0),(2132376,2116800),(2,0),(1,0),(1,0),(3,0),(1,0),(1,0),(2,0)]
      [(4,0),(533094,529200),(28,0),(2,0),(9,0),(3,0),(48,48),(32,0),(15,0),(1,0),(2,0),(1,0),(1,0),(5,0),(11,0),(1,0),(1,0),(2,0)] (by decide +kernel)))
    (varying 66775147 444528000 66775105 444528000
      [(1,0),(1589883,10584000),(2,0),(4,0),(1,0),(3,0)]
      [(1,0),(794941,5292000),(2,0),(10,0),(28841,192000),(2,0),(1,0),(29,0),(1,0),(1,0),(2,0),(20,0)] (by decide +kernel))
    (varying 130279147 444528000 130279133 444528000
      [(1,0),(9305652,31752000),(2,0),(1,0),(4,0)]
      [(1,0),(4652825,15876000),(1,0),(13,0),(379822,1296000),(2,0),(42,0),(2,0),(1,0),(2,0)] (by decide +kernel))
    (varying 193783147 444528000 116269884 266716800
      [(1,0),(1,0),(2,0),(1845553,4233600),(2,0),(1,0),(1,0),(1,0),(2,0)]
      [(2,0),(1,0),(3,0),(1,0),(1,0),(61517,141120),(1,0),(9,0),(20,0),(1,0),(8,0),(1,0),(11298,25920),(2,0),(2,0),(3,0),(1,0),(46,0)] (by decide +kernel))
    (varying 257287147 444528000 102914842 177811200
      [(2,0),(1,0),(1,0),(612587,1058400),(1,0),(5,0),(2,0),(6,0)]
      [(6,0),(3,0),(1,0),(30628,52920),(1,0),(1,0),(1,0),(57,0),(1,0),(2,0),(17780,30720),(121,0),(1,0),(5,0),(1,0),(10,0)] (by decide +kernel))
    (varying 320791147 444528000 192474684 266716800
      [(1,0),(1,0),(2,0),(3055153,4233600),(2,0),(1,0),(1,0),(1,0),(2,0)]
      [(2,0),(1,0),(3,0),(1,0),(1,0),(101837,141120),(1,0),(9,0),(20,0),(1,0),(8,0),(1,0),(18704,25920),(8,0),(9,0),(1,0),(3,0),(3,0)] (by decide +kernel))
    (varying 384295147 444528000 192147521 222264000
      [(2,0),(1829976,2116800),(2,0),(1,0),(1,0),(3,0),(1,0),(1,0),(2,0)]
      [(4,0),(457494,529200),(28,0),(2,0),(9,0),(3,0),(41,48),(5,0),(1,0),(2,0),(1,0),(13,0),(1,0),(1,0),(2,0),(1,0),(55,0),(9,0)] (by decide +kernel))

theorem cover_3271147_9072000 : Cover 3271147 9072000 :=
  split7 3271147 9072000
    cover_3271147_63504000
    (fixed 12343147 63504000 28 (by decide +kernel))
    (fixed 21415147 63504000 28 (by decide +kernel))
    (fixed 30487147 63504000 42 (by decide +kernel))
    (fixed 39559147 63504000 63 (by decide +kernel))
    (fixed 48631147 63504000 21 (by decide +kernel))
    (fixed 57703147 63504000 35 (by decide +kernel))

theorem cover_4567147_9072000 : Cover 4567147 9072000 :=
  split7 4567147 9072000
    (fixed 4567147 63504000 168 (by decide +kernel))
    (fixed 13639147 63504000 210 (by decide +kernel))
    (fixed 22711147 63504000 35 (by decide +kernel))
    (fixed 31783147 63504000 28 (by decide +kernel))
    (fixed 40855147 63504000 56 (by decide +kernel))
    (fixed 49927147 63504000 7 (by decide +kernel))
    (fixed 58999147 63504000 14 (by decide +kernel))

theorem cover_5863147_9072000 : Cover 5863147 9072000 :=
  split7 5863147 9072000
    (fixed 5863147 63504000 56 (by decide +kernel))
    (varying 14935147 63504000 2560311 10886400
      [(5,0),(1,0),(4,0),(1,0),(142238,604800),(1,0),(2,0)]
      [(34,0),(36,0),(338,1440),(1,0),(1,0),(1,0),(3,0),(5,0),(1,0),(8,0),(3,0),(9,0),(1,0),(27431,116640)] (by decide +kernel))
    (fixed 24007147 63504000 210 (by decide +kernel))
    (fixed 33079147 63504000 21 (by decide +kernel))
    (varying 42151147 63504000 18064777 27216000
      [(2,0),(2,0),(1,0),(3010795,4536000),(2,0)]
      [(5,0),(2,0),(4,0),(71685,108000),(2,0),(2,0),(175,0),(1,0),(286741,432000),(2,0)] (by decide +kernel))
    (fixed 51223147 63504000 35 (by decide +kernel))
    (fixed 60295147 63504000 28 (by decide +kernel))

theorem cover_7159147_9072000 : Cover 7159147 9072000 :=
  split7 7159147 9072000
    (fixed 7159147 63504000 70 (by decide +kernel))
    (varying 16231147 63504000 9274940 36288000
      [(1,0),(1,0),(3,0),(289841,1134000),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(15,0),(1,0),(5174,20250),(1,0),(4,0),(3,0),(1,0),(4,0),(1,0),(1,0),(3,0),(82811,324000),(1,0),(2,0),(5,0)] (by decide +kernel))
    (fixed 25303147 63504000 56 (by decide +kernel))
    (fixed 34375147 63504000 21 (by decide +kernel))
    (fixed 43447147 63504000 35 (by decide +kernel))
    (fixed 52519147 63504000 42 (by decide +kernel))
    (fixed 61591147 63504000 7 (by decide +kernel))

theorem cover_35671147_63504000 : Cover 35671147 63504000 :=
  split5 35671147 63504000
    (fixed 35671147 317520000 175 (by decide +kernel))
    (fixed 99175147 317520000 25 (by decide +kernel))
    (fixed 162679147 317520000 1050 (by decide +kernel))
    (fixed 226183147 317520000 25 (by decide +kernel))
    (fixed 289687147 317520000 600 (by decide +kernel))

theorem cover_8455147_9072000 : Cover 8455147 9072000 :=
  split7 8455147 9072000
    (fixed 8455147 63504000 252 (by decide +kernel))
    (fixed 17527147 63504000 56 (by decide +kernel))
    (fixed 26599147 63504000 84 (by decide +kernel))
    cover_35671147_63504000
    (fixed 44743147 63504000 7 (by decide +kernel))
    (fixed 53815147 63504000 28 (by decide +kernel))
    (fixed 62887147 63504000 28 (by decide +kernel))

theorem cover_679147_1296000 : Cover 679147 1296000 :=
  split7 679147 1296000
    (excluded 679147 9072000 7 (by decide +kernel))
    cover_1975147_9072000
    cover_3271147_9072000
    cover_4567147_9072000
    cover_5863147_9072000
    cover_7159147_9072000
    cover_8455147_9072000

theorem cover_1197547_1296000 : Cover 1197547 1296000 :=
  split5 1197547 1296000
    (fixed 1197547 6480000 25 (by decide +kernel))
    (fixed 2493547 6480000 100 (by decide +kernel))
    (fixed 3789547 6480000 75 (by decide +kernel))
    (fixed 5085547 6480000 25 (by decide +kernel))
    (fixed 6381547 6480000 75 (by decide +kernel))

theorem cover_160747_259200 : Cover 160747 259200 :=
  split5 160747 259200
    (varying 160747 1296000 160737 1296000
      [(1,0),(16073,129600),(1,0),(2,0),(3,0)]
      [(1,0),(8036,64800),(1,0),(1,0),(1,0),(1,0),(5143,41472),(6,0),(1,0),(17,0)] (by decide +kernel))
    cover_419947_1296000
    cover_679147_1296000
    (varying 938347 1296000 938342 1296000
      [(1,0),(187668,259200),(2,0),(2,0)]
      [(1,0),(93833,129600),(1,0),(19,0),(3753,5184),(3,0),(20,0),(2,0)] (by decide +kernel))
    cover_1197547_1296000

theorem cover_74347_86400 : Cover 74347 86400 :=
  split3 74347 86400
    (fixed 74347 259200 45 (by decide +kernel))
    cover_160747_259200
    (fixed 247147 259200 36 (by decide +kernel))

theorem cover_31147_43200 : Cover 31147 43200 :=
  split2 31147 43200
    cover_31147_86400
    cover_74347_86400

theorem cover_5227_8640 : Cover 5227 8640 :=
  split5 5227 8640
    cover_5227_43200
    (fixed 13867 43200 5 (by decide +kernel))
    (fixed 22507 43200 30 (by decide +kernel))
    cover_31147_43200
    (fixed 39787 43200 40 (by decide +kernel))

theorem cover_77803_86400 : Cover 77803 86400 :=
  split3 77803 86400
    (fixed 77803 259200 720 (by decide +kernel))
    (fixed 164203 259200 36 (by decide +kernel))
    (fixed 250603 259200 45 (by decide +kernel))

theorem cover_34603_43200 : Cover 34603 43200 :=
  split2 34603 43200
    (fixed 34603 86400 80 (by decide +kernel))
    cover_77803_86400

theorem cover_8683_8640 : Cover 8683 8640 :=
  split5 8683 8640
    (fixed 8683 43200 40 (by decide +kernel))
    (varying 17323 43200 10394 25920
      [(1,0),(1,0),(1,0),(1,0),(3464,8640)]
      [(2,0),(1,0),(3,0),(2,0),(115,288),(21,0),(1,0),(19,0),(2,0),(115,288)] (by decide +kernel))
    (fixed 25963 43200 10 (by decide +kernel))
    cover_34603_43200
    (fixed 43243 43200 30 (by decide +kernel))

theorem cover_1771_1728 : Cover 1771 1728 :=
  split5 1771 1728
    cover_1771_8640
    cover_3499_8640
    cover_5227_8640
    (excluded 6955 8640 5 (by decide +kernel))
    cover_8683_8640

theorem cover_907_864 : Cover 907 864 :=
  split2 907 864
    cover_907_1728
    cover_1771_1728

theorem cover_331_288 : Cover 331 288 :=
  split3 331 288
    cover_331_864
    (varying 619 864 311 432
      [(1,0),(1,0),(102,144),(1,0),(2,0)]
      [(3,0),(1,0),(24,36),(1,0),(47,0),(2,4),(1,0),(5,0),(1,0),(3,0)] (by decide +kernel))
    cover_907_864

theorem cover_139_96 : Cover 139 96 :=
  split3 139 96
    (fixed 139 288 3 (by decide +kernel))
    cover_235_288
    cover_331_288

theorem cover_107_32 : Cover 107 32 :=
  split3 107 32
    cover_107_96
    cover_139_96
    (excluded 171 96 3 (by decide +kernel))

theorem cover_155_96 : Cover 155 96 :=
  split3 155 96
    (fixed 155 288 12 (by decide +kernel))
    (varying 251 288 84 96
      [(2,0),(1,0),(83,96)]
      [(8,0),(1,0),(13,16),(35,0),(1,0),(13,16)] (by decide +kernel))
    (fixed 347 288 6 (by decide +kernel))

theorem cover_45403_388800 : Cover 45403 388800 :=
  split3 45403 388800
    (fixed 45403 1166400 1080 (by decide +kernel))
    (fixed 434203 1166400 108 (by decide +kernel))
    (fixed 823003 1166400 54 (by decide +kernel))

theorem cover_175003_388800 : Cover 175003 388800 :=
  split3 175003 388800
    (fixed 175003 1166400 540 (by decide +kernel))
    (fixed 563803 1166400 540 (by decide +kernel))
    (fixed 952603 1166400 54 (by decide +kernel))

theorem cover_304603_388800 : Cover 304603 388800 :=
  split3 304603 388800
    (varying 304603 1166400 121834 466560
      [(2,0),(1,0),(1,0),(1691,6480),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(3,0),(1,0),(83,324),(1,0),(5,0),(1,0),(6,0),(1,0),(2,0),(2,0),(2,0),(16,64),(3,0),(3,0),(12,0),(1,0),(21,0)] (by decide +kernel))
    (fixed 693403 1166400 54 (by decide +kernel))
    (varying 1082203 1166400 1082185 1166400
      [(1,0),(60121,64800),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(30060,32400),(2,0),(4,0),(5937,6400),(1,0),(2,0),(1,0),(7,0),(5,0),(1,0),(3,0)] (by decide +kernel))

theorem cover_45403_129600 : Cover 45403 129600 :=
  split3 45403 129600
    cover_45403_388800
    cover_175003_388800
    cover_304603_388800

theorem cover_2203_43200 : Cover 2203 43200 :=
  split3 2203 43200
    (fixed 2203 129600 36 (by decide +kernel))
    cover_45403_129600
    (fixed 88603 129600 45 (by decide +kernel))

theorem cover_62683_86400 : Cover 62683 86400 :=
  split3 62683 86400
    (fixed 62683 259200 45 (by decide +kernel))
    (fixed 149083 259200 720 (by decide +kernel))
    (fixed 235483 259200 36 (by decide +kernel))

theorem cover_19483_43200 : Cover 19483 43200 :=
  split2 19483 43200
    (fixed 19483 86400 16 (by decide +kernel))
    cover_62683_86400

theorem cover_2203_8640 : Cover 2203 8640 :=
  split5 2203 8640
    cover_2203_43200
    (fixed 10843 43200 30 (by decide +kernel))
    cover_19483_43200
    (fixed 28123 43200 40 (by decide +kernel))
    (fixed 36763 43200 10 (by decide +kernel))

theorem cover_55771_1814400 : Cover 55771 1814400 :=
  split7 55771 1814400
    (fixed 55771 12700800 7 (by decide +kernel))
    (fixed 1870171 12700800 35 (by decide +kernel))
    (fixed 3684571 12700800 42 (by decide +kernel))
    (fixed 5498971 12700800 280 (by decide +kernel))
    (fixed 7313371 12700800 35 (by decide +kernel))
    (varying 9127771 12700800 3911901 5443200
      [(2,0),(2,0),(1,0),(217327,302400),(6,0)]
      [(5,0),(2,0),(4,0),(5174,7200),(4,0),(110,0),(82791,115200),(1,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 10942171 12700800 21 (by decide +kernel))

theorem cover_314971_1814400 : Cover 314971 1814400 :=
  split7 314971 1814400
    (fixed 314971 12700800 112 (by decide +kernel))
    (fixed 2129371 12700800 28 (by decide +kernel))
    (fixed 3943771 12700800 7 (by decide +kernel))
    (fixed 5758171 12700800 7 (by decide +kernel))
    (fixed 7572571 12700800 14 (by decide +kernel))
    (fixed 9386971 12700800 56 (by decide +kernel))
    (fixed 11201371 12700800 35 (by decide +kernel))

theorem cover_574171_1814400 : Cover 574171 1814400 :=
  split7 574171 1814400
    (fixed 574171 12700800 56 (by decide +kernel))
    (fixed 2388571 12700800 112 (by decide +kernel))
    (fixed 4202971 12700800 70 (by decide +kernel))
    (varying 6017371 12700800 2578873 5443200
      [(2,0),(2,0),(1,0),(429811,907200),(2,0)]
      [(5,0),(2,0),(4,0),(10233,21600),(2,0),(2,0),(175,0),(1,0),(40933,86400),(2,0)] (by decide +kernel))
    (fixed 7831771 12700800 210 (by decide +kernel))
    (fixed 9646171 12700800 21 (by decide +kernel))
    (fixed 11460571 12700800 28 (by decide +kernel))

theorem cover_1092571_1814400 : Cover 1092571 1814400 :=
  split7 1092571 1814400
    (fixed 1092571 12700800 7 (by decide +kernel))
    (fixed 2906971 12700800 112 (by decide +kernel))
    (fixed 4721371 12700800 84 (by decide +kernel))
    (fixed 6535771 12700800 70 (by decide +kernel))
    (fixed 8350171 12700800 28 (by decide +kernel))
    (fixed 10164571 12700800 14 (by decide +kernel))
    (fixed 11978971 12700800 56 (by decide +kernel))

theorem cover_1351771_1814400 : Cover 1351771 1814400 :=
  split7 1351771 1814400
    (fixed 1351771 12700800 28 (by decide +kernel))
    (fixed 3166171 12700800 84 (by decide +kernel))
    (fixed 4980571 12700800 28 (by decide +kernel))
    (fixed 6794971 12700800 252 (by decide +kernel))
    (fixed 8609371 12700800 7 (by decide +kernel))
    (fixed 10423771 12700800 252 (by decide +kernel))
    (fixed 12238171 12700800 1008 (by decide +kernel))

theorem cover_1610971_1814400 : Cover 1610971 1814400 :=
  split7 1610971 1814400
    (fixed 1610971 12700800 28 (by decide +kernel))
    (fixed 3425371 12700800 63 (by decide +kernel))
    (varying 5239771 12700800 332684 806400
      [(15,0),(1,0),(2,0),(1,0),(10395,25200),(1,0),(1,0),(1,0),(2,0)]
      [(248,0),(16,0),(20,50),(1,0),(1,0),(3,0),(3,0),(128,0),(8,0),(1,0),(1,0),(1,0),(1,0),(81,200),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 7054171 12700800 42 (by decide +kernel))
    (fixed 8868571 12700800 63 (by decide +kernel))
    (fixed 10682971 12700800 28 (by decide +kernel))
    (fixed 12497371 12700800 21 (by decide +kernel))

theorem cover_55771_259200 : Cover 55771 259200 :=
  split7 55771 259200
    cover_55771_1814400
    cover_314971_1814400
    cover_574171_1814400
    (excluded 833371 1814400 7 (by decide +kernel))
    cover_1092571_1814400
    cover_1351771_1814400
    cover_1610971_1814400

theorem cover_228571_777600 : Cover 228571 777600 :=
  split3 228571 777600
    (extra 228571 2332800 (point 228571 46 (by decide +kernel)) (varying 2561371 2332800 512267 466560
      [(5,0),(14229,12960),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(25,0),(1422,1296),(1,0),(20,0),(1,0),(2,0),(5,0),(5,0),(4,4),(5,0),(45,0),(10,0),(3,0),(3,0)] (by decide +kernel)))
    (fixed 1006171 2332800 2160 (by decide +kernel))
    (varying 1783771 2332800 356756 466560
      [(4,0),(1,0),(39638,51840),(1,0),(1,0),(4,0)]
      [(24,0),(1,0),(3962,5184),(1,0),(28,0),(30,0),(1,0),(47,64),(1,0),(32,0),(7,0),(3,0)] (by decide +kernel))

theorem cover_487771_2332800 : Cover 487771 2332800 :=
  split5 487771 2332800
    (varying 487771 11664000 243883 5832000
      [(2,0),(48776,1166400),(1,0),(1,0),(2,0)]
      [(4,0),(12194,291600),(11,0),(2,0),(2,0),(1,0),(487,11664),(17,0),(1,0),(6,0)] (by decide +kernel))
    (varying 2820571 11664000 2820511 11664000
      [(1,0),(47008,194400),(1,0),(1,0),(14,0),(2,0)]
      [(1,0),(23504,97200),(119,0),(1,0),(25,108),(8,0),(28,0),(2,0),(10,0),(4,0),(2,0),(2,0)] (by decide +kernel))
    (varying 5153371 11664000 1717787 3888000
      [(3,0),(171778,388800),(1,0),(2,0),(3,0)]
      [(9,0),(28629,64800),(1,0),(3,0),(10,0),(1,0),(18322,41472),(5,0),(1,0),(20,0)] (by decide +kernel))
    (varying 7486171 11664000 3743108 5832000
      [(1,0),(1,0),(83179,129600),(5,0),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(20794,32400),(9,0),(2,0),(1,0),(5,0),(1,0),(3,0),(10,16),(106,0),(3,0),(35,0),(2,0),(1,0),(2,0)] (by decide +kernel))
    (varying 9818971 11664000 4909488 5832000
      [(1,0),(1,0),(981896,1166400),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(245473,291600),(2,0),(6,0),(5,0),(1,0),(9818,11664),(7,0),(2,0),(1,0),(5,0)] (by decide +kernel))

theorem cover_487771_777600 : Cover 487771 777600 :=
  split3 487771 777600
    cover_487771_2332800
    (varying 1265371 2332800 1265353 2332800
      [(1,0),(70297,129600),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(35148,64800),(2,0),(4,0),(6942,12800),(1,0),(3,0),(1,0),(1,0),(8,0),(2,0),(4,0)] (by decide +kernel))
    (fixed 2042971 2332800 27 (by decide +kernel))

theorem cover_746971_777600 : Cover 746971 777600 :=
  split3 746971 777600
    (fixed 746971 2332800 1080 (by decide +kernel))
    (fixed 1524571 2332800 54 (by decide +kernel))
    (fixed 2302171 2332800 135 (by decide +kernel))

theorem cover_228571_259200 : Cover 228571 259200 :=
  split3 228571 259200
    cover_228571_777600
    cover_487771_777600
    cover_746971_777600

theorem cover_55771_86400 : Cover 55771 86400 :=
  split3 55771 86400
    cover_55771_259200
    (fixed 142171 259200 36 (by decide +kernel))
    cover_228571_259200

theorem cover_12571_43200 : Cover 12571 43200 :=
  split2 12571 43200
    (fixed 12571 86400 16 (by decide +kernel))
    cover_55771_86400

theorem cover_3931_8640 : Cover 3931 8640 :=
  split5 3931 8640
    (fixed 3931 43200 15 (by decide +kernel))
    cover_12571_43200
    (fixed 21211 43200 5 (by decide +kernel))
    (fixed 29851 43200 120 (by decide +kernel))
    (varying 38491 43200 23095 25920
      [(1,0),(1,0),(1,0),(1,0),(3848,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(127,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(2052,2304)] (by decide +kernel))

theorem cover_5659_8640 : Cover 5659 8640 :=
  split5 5659 8640
    (fixed 5659 43200 10 (by decide +kernel))
    (varying 14299 43200 2860 8640
      [(4,0),(1,0),(2859,8640)]
      [(24,0),(1,0),(285,864),(99,0),(1,0),(285,864)] (by decide +kernel))
    (fixed 22939 43200 120 (by decide +kernel))
    (fixed 31579 43200 5 (by decide +kernel))
    (fixed 40219 43200 20 (by decide +kernel))

theorem cover_93787_907200 : Cover 93787 907200 :=
  split7 93787 907200
    (fixed 93787 6350400 63 (by decide +kernel))
    (fixed 1000987 6350400 28 (by decide +kernel))
    (fixed 1908187 6350400 140 (by decide +kernel))
    (varying 2815387 6350400 1608796 3628800
      [(1,0),(1,0),(2,0),(1,0),(16757,37800),(1,0),(1,0),(5,0),(2,0)]
      [(3,0),(16,0),(299,675),(5,0),(5,0),(1,0),(1,0),(6,0),(3,0),(2127,4800),(1,0),(2,0),(1,0),(1,0),(5,0),(1,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 3722587 6350400 28 (by decide +kernel))
    (fixed 4629787 6350400 7 (by decide +kernel))
    (fixed 5536987 6350400 84 (by decide +kernel))

theorem cover_223387_907200 : Cover 223387 907200 :=
  split7 223387 907200
    (fixed 223387 6350400 105 (by decide +kernel))
    (fixed 1130587 6350400 28 (by decide +kernel))
    (fixed 2037787 6350400 70 (by decide +kernel))
    (fixed 2944987 6350400 56 (by decide +kernel))
    (fixed 3852187 6350400 315 (by decide +kernel))
    (fixed 4759387 6350400 35 (by decide +kernel))
    (fixed 5666587 6350400 21 (by decide +kernel))

theorem cover_352987_907200 : Cover 352987 907200 :=
  split7 352987 907200
    (fixed 352987 6350400 28 (by decide +kernel))
    (fixed 1260187 6350400 280 (by decide +kernel))
    (fixed 2167387 6350400 21 (by decide +kernel))
    (fixed 3074587 6350400 42 (by decide +kernel))
    (fixed 3981787 6350400 28 (by decide +kernel))
    (fixed 4888987 6350400 140 (by decide +kernel))
    (fixed 5796187 6350400 840 (by decide +kernel))

theorem cover_612187_907200 : Cover 612187 907200 :=
  split7 612187 907200
    (fixed 612187 6350400 21 (by decide +kernel))
    (fixed 1519387 6350400 70 (by decide +kernel))
    (fixed 2426587 6350400 7 (by decide +kernel))
    (fixed 3333787 6350400 210 (by decide +kernel))
    (fixed 4240987 6350400 35 (by decide +kernel))
    (fixed 5148187 6350400 63 (by decide +kernel))
    (fixed 6055387 6350400 42 (by decide +kernel))

theorem cover_741787_907200 : Cover 741787 907200 :=
  split7 741787 907200
    (fixed 741787 6350400 70 (by decide +kernel))
    (fixed 1648987 6350400 56 (by decide +kernel))
    (fixed 2556187 6350400 210 (by decide +kernel))
    (fixed 3463387 6350400 7 (by decide +kernel))
    (fixed 4370587 6350400 28 (by decide +kernel))
    (fixed 5277787 6350400 35 (by decide +kernel))
    (fixed 6184987 6350400 14 (by decide +kernel))

theorem cover_871387_907200 : Cover 871387 907200 :=
  split7 871387 907200
    (fixed 871387 6350400 56 (by decide +kernel))
    (fixed 1778587 6350400 7 (by decide +kernel))
    (fixed 2685787 6350400 63 (by decide +kernel))
    (fixed 3592987 6350400 14 (by decide +kernel))
    (fixed 4500187 6350400 28 (by decide +kernel))
    (fixed 5407387 6350400 56 (by decide +kernel))
    (fixed 6314587 6350400 7 (by decide +kernel))

theorem cover_93787_129600 : Cover 93787 129600 :=
  split7 93787 129600
    cover_93787_907200
    cover_223387_907200
    cover_352987_907200
    (excluded 482587 907200 7 (by decide +kernel))
    cover_612187_907200
    cover_741787_907200
    cover_871387_907200

theorem cover_7387_43200 : Cover 7387 43200 :=
  split3 7387 43200
    (fixed 7387 129600 36 (by decide +kernel))
    (fixed 50587 129600 90 (by decide +kernel))
    cover_93787_129600

theorem cover_16027_43200 : Cover 16027 43200 :=
  split3 16027 43200
    (fixed 16027 129600 180 (by decide +kernel))
    (fixed 59227 129600 36 (by decide +kernel))
    (fixed 102427 129600 45 (by decide +kernel))

theorem cover_7387_8640 : Cover 7387 8640 :=
  split5 7387 8640
    cover_7387_43200
    cover_16027_43200
    (fixed 24667 43200 5 (by decide +kernel))
    (fixed 33307 43200 30 (by decide +kernel))
    (fixed 41947 43200 40 (by decide +kernel))

theorem cover_475_1728 : Cover 475 1728 :=
  split5 475 1728
    (excluded 475 8640 5 (by decide +kernel))
    cover_2203_8640
    cover_3931_8640
    cover_5659_8640
    cover_7387_8640

theorem cover_1339_8640 : Cover 1339 8640 :=
  split5 1339 8640
    (fixed 1339 43200 120 (by decide +kernel))
    (fixed 9979 43200 5 (by decide +kernel))
    (fixed 18619 43200 20 (by decide +kernel))
    (fixed 27259 43200 10 (by decide +kernel))
    (varying 35899 43200 7180 8640
      [(4,0),(1,0),(7179,8640)]
      [(24,0),(1,0),(717,864),(99,0),(1,0),(717,864)] (by decide +kernel))

theorem cover_288187_1814400 : Cover 288187 1814400 :=
  split7 288187 1814400
    (fixed 288187 12700800 7 (by decide +kernel))
    (fixed 2102587 12700800 35 (by decide +kernel))
    (fixed 3916987 12700800 70 (by decide +kernel))
    (fixed 5731387 12700800 210 (by decide +kernel))
    (fixed 7545787 12700800 28 (by decide +kernel))
    (fixed 9360187 12700800 14 (by decide +kernel))
    (fixed 11174587 12700800 56 (by decide +kernel))

theorem cover_547387_1814400 : Cover 547387 1814400 :=
  split7 547387 1814400
    (fixed 547387 12700800 28 (by decide +kernel))
    (fixed 2361787 12700800 84 (by decide +kernel))
    (fixed 4176187 12700800 28 (by decide +kernel))
    (fixed 5990587 12700800 560 (by decide +kernel))
    (fixed 7804987 12700800 7 (by decide +kernel))
    (fixed 9619387 12700800 63 (by decide +kernel))
    (fixed 11433787 12700800 140 (by decide +kernel))

theorem cover_806587_1814400 : Cover 806587 1814400 :=
  split7 806587 1814400
    (fixed 806587 12700800 28 (by decide +kernel))
    (fixed 2620987 12700800 840 (by decide +kernel))
    (fixed 4435387 12700800 112 (by decide +kernel))
    (fixed 6249787 12700800 42 (by decide +kernel))
    (fixed 8064187 12700800 140 (by decide +kernel))
    (fixed 9878587 12700800 28 (by decide +kernel))
    (fixed 11692987 12700800 21 (by decide +kernel))

theorem cover_1065787_1814400 : Cover 1065787 1814400 :=
  split7 1065787 1814400
    (fixed 1065787 12700800 35 (by decide +kernel))
    (fixed 2880187 12700800 42 (by decide +kernel))
    (fixed 4694587 12700800 70 (by decide +kernel))
    (fixed 6508987 12700800 112 (by decide +kernel))
    (fixed 8323387 12700800 63 (by decide +kernel))
    (fixed 10137787 12700800 21 (by decide +kernel))
    (fixed 11952187 12700800 7 (by decide +kernel))

theorem cover_1324987_1814400 : Cover 1324987 1814400 :=
  split7 1324987 1814400
    (fixed 1324987 12700800 28 (by decide +kernel))
    (fixed 3139387 12700800 7 (by decide +kernel))
    (fixed 4953787 12700800 7 (by decide +kernel))
    (fixed 6768187 12700800 14 (by decide +kernel))
    (fixed 8582587 12700800 56 (by decide +kernel))
    (fixed 10396987 12700800 56 (by decide +kernel))
    (fixed 12211387 12700800 63 (by decide +kernel))

theorem cover_1584187_1814400 : Cover 1584187 1814400 :=
  split7 1584187 1814400
    (fixed 1584187 12700800 35 (by decide +kernel))
    (fixed 3398587 12700800 105 (by decide +kernel))
    (fixed 5212987 12700800 70 (by decide +kernel))
    (fixed 7027387 12700800 315 (by decide +kernel))
    (fixed 8841787 12700800 21 (by decide +kernel))
    (fixed 10656187 12700800 28 (by decide +kernel))
    (fixed 12470587 12700800 56 (by decide +kernel))

theorem cover_28987_259200 : Cover 28987 259200 :=
  split7 28987 259200
    (excluded 28987 1814400 7 (by decide +kernel))
    cover_288187_1814400
    cover_547387_1814400
    cover_806587_1814400
    cover_1065787_1814400
    cover_1324987_1814400
    cover_1584187_1814400

theorem cover_28987_86400 : Cover 28987 86400 :=
  split3 28987 86400
    cover_28987_259200
    (fixed 115387 259200 90 (by decide +kernel))
    (fixed 201787 259200 36 (by decide +kernel))

theorem cover_417787_1296000 : Cover 417787 1296000 :=
  split2 417787 1296000
    (extra 417787 2592000 (point 417787 14 (by decide +kernel)) (varying 3009787 2592000 3009667 2592000
      [(1,0),(25080,21600),(1,0),(1,0),(3,0),(1,0),(3,0),(1,0),(2,0)]
      [(1,0),(12540,10800),(34,0),(3,0),(1,0),(1,0),(2,3),(1,0),(10,0),(2,0),(4,0),(3,0),(2,0),(4,0),(1,0),(22,0),(4,0),(2,0)] (by decide +kernel)))
    (varying 1713787 2592000 1713779 2592000
      [(1,0),(214222,324000),(2,0),(1,0),(2,0)]
      [(1,0),(107110,162000),(1,0),(15,0),(6694,10125),(2,0),(2,0),(16,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_676987_1296000 : Cover 676987 1296000 :=
  split5 676987 1296000
    (fixed 676987 6480000 600 (by decide +kernel))
    (fixed 1972987 6480000 25 (by decide +kernel))
    (fixed 3268987 6480000 100 (by decide +kernel))
    (fixed 4564987 6480000 1800 (by decide +kernel))
    (fixed 5860987 6480000 25 (by decide +kernel))

theorem cover_936187_1296000 : Cover 936187 1296000 :=
  split2 936187 1296000
    (extra 936187 2592000 (point 936187 11 (by decide +kernel)) (varying 3528187 2592000 3528067 2592000
      [(1,0),(29400,21600),(1,0),(1,0),(3,0),(1,0),(3,0),(1,0),(2,0)]
      [(1,0),(14700,10800),(34,0),(3,0),(1,0),(1,0),(3,3),(1,0),(1,0),(19,0),(3,0),(1,0),(2,0),(1,0),(4,0),(3,0),(4,0),(22,0)] (by decide +kernel)))
    (varying 2232187 2592000 2232179 2592000
      [(1,0),(279022,324000),(2,0),(1,0),(2,0)]
      [(1,0),(139510,162000),(1,0),(15,0),(8719,10125),(2,0),(2,0),(16,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_158587_259200 : Cover 158587 259200 :=
  split5 158587 259200
    (varying 158587 1296000 158577 1296000
      [(1,0),(15857,129600),(1,0),(2,0),(3,0)]
      [(1,0),(7928,64800),(1,0),(1,0),(1,0),(1,0),(5074,41472),(41,0),(1,0),(2,0)] (by decide +kernel))
    cover_417787_1296000
    cover_676987_1296000
    cover_936187_1296000
    (varying 1195387 1296000 1195382 1296000
      [(1,0),(239076,259200),(2,0),(2,0)]
      [(1,0),(119537,129600),(1,0),(19,0),(4781,5184),(2,0),(20,0),(3,0)] (by decide +kernel))

theorem cover_72187_86400 : Cover 72187 86400 :=
  split3 72187 86400
    (fixed 72187 259200 36 (by decide +kernel))
    cover_158587_259200
    (fixed 244987 259200 90 (by decide +kernel))

theorem cover_28987_43200 : Cover 28987 43200 :=
  split2 28987 43200
    cover_28987_86400
    cover_72187_86400

theorem cover_37627_43200 : Cover 37627 43200 :=
  split3 37627 43200
    (fixed 37627 129600 45 (by decide +kernel))
    (fixed 80827 129600 180 (by decide +kernel))
    (fixed 124027 129600 36 (by decide +kernel))

theorem cover_3067_8640 : Cover 3067 8640 :=
  split5 3067 8640
    (fixed 3067 43200 5 (by decide +kernel))
    (fixed 11707 43200 30 (by decide +kernel))
    (fixed 20347 43200 40 (by decide +kernel))
    cover_28987_43200
    cover_37627_43200

theorem cover_110203_388800 : Cover 110203 388800 :=
  split3 110203 388800
    (fixed 110203 1166400 54 (by decide +kernel))
    (varying 499003 1166400 498985 1166400
      [(1,0),(27721,64800),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(13860,32400),(2,0),(4,0),(2737,6400),(1,0),(2,0),(1,0),(7,0),(5,0),(1,0),(3,0)] (by decide +kernel))
    (varying 887803 1166400 355114 466560
      [(2,0),(1,0),(1,0),(4931,6480),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(3,0),(1,0),(245,324),(1,0),(5,0),(1,0),(6,0),(1,0),(2,0),(2,0),(2,0),(48,64),(3,0),(3,0),(12,0),(1,0),(21,0)] (by decide +kernel))

theorem cover_239803_388800 : Cover 239803 388800 :=
  split3 239803 388800
    (fixed 239803 1166400 54 (by decide +kernel))
    (fixed 628603 1166400 1080 (by decide +kernel))
    (fixed 1017403 1166400 108 (by decide +kernel))

theorem cover_369403_388800 : Cover 369403 388800 :=
  split3 369403 388800
    (fixed 369403 1166400 54 (by decide +kernel))
    (fixed 758203 1166400 540 (by decide +kernel))
    (fixed 1147003 1166400 540 (by decide +kernel))

theorem cover_110203_129600 : Cover 110203 129600 :=
  split3 110203 129600
    cover_110203_388800
    cover_239803_388800
    cover_369403_388800

theorem cover_23803_43200 : Cover 23803 43200 :=
  split3 23803 43200
    (fixed 23803 129600 45 (by decide +kernel))
    (fixed 67003 129600 36 (by decide +kernel))
    cover_110203_129600

theorem cover_84283_907200 : Cover 84283 907200 :=
  split7 84283 907200
    (fixed 84283 6350400 70 (by decide +kernel))
    (fixed 991483 6350400 70 (by decide +kernel))
    (fixed 1898683 6350400 21 (by decide +kernel))
    (fixed 2805883 6350400 105 (by decide +kernel))
    (fixed 3713083 6350400 28 (by decide +kernel))
    (fixed 4620283 6350400 630 (by decide +kernel))
    (fixed 5527483 6350400 56 (by decide +kernel))

theorem cover_213883_907200 : Cover 213883 907200 :=
  split7 213883 907200
    (fixed 213883 6350400 28 (by decide +kernel))
    (fixed 1121083 6350400 35 (by decide +kernel))
    (fixed 2028283 6350400 63 (by decide +kernel))
    (fixed 2935483 6350400 28 (by decide +kernel))
    (fixed 3842683 6350400 315 (by decide +kernel))
    (fixed 4749883 6350400 21 (by decide +kernel))
    (fixed 5657083 6350400 42 (by decide +kernel))

theorem cover_473083_907200 : Cover 473083 907200 :=
  split7 473083 907200
    (fixed 473083 6350400 63 (by decide +kernel))
    (fixed 1380283 6350400 35 (by decide +kernel))
    (fixed 2287483 6350400 42 (by decide +kernel))
    (fixed 3194683 6350400 21 (by decide +kernel))
    (fixed 4101883 6350400 210 (by decide +kernel))
    (fixed 5009083 6350400 7 (by decide +kernel))
    (fixed 5916283 6350400 63 (by decide +kernel))

theorem cover_602683_907200 : Cover 602683 907200 :=
  split7 602683 907200
    (fixed 602683 6350400 28 (by decide +kernel))
    (fixed 1509883 6350400 168 (by decide +kernel))
    (fixed 2417083 6350400 14 (by decide +kernel))
    (fixed 3324283 6350400 70 (by decide +kernel))
    (fixed 4231483 6350400 56 (by decide +kernel))
    (fixed 5138683 6350400 1260 (by decide +kernel))
    (fixed 6045883 6350400 7 (by decide +kernel))

theorem cover_732283_907200 : Cover 732283 907200 :=
  split7 732283 907200
    (fixed 732283 6350400 28 (by decide +kernel))
    (fixed 1639483 6350400 56 (by decide +kernel))
    (fixed 2546683 6350400 7 (by decide +kernel))
    (fixed 3453883 6350400 35 (by decide +kernel))
    (fixed 4361083 6350400 7 (by decide +kernel))
    (varying 5268283 6350400 752612 907200
      [(6,0),(1,0),(752611,907200)]
      [(48,0),(1,0),(53757,64800),(195,0),(1,0),(53757,64800)] (by decide +kernel))
    (fixed 6175483 6350400 14 (by decide +kernel))

theorem cover_861883_907200 : Cover 861883 907200 :=
  split7 861883 907200
    (fixed 861883 6350400 7 (by decide +kernel))
    (fixed 1769083 6350400 84 (by decide +kernel))
    (fixed 2676283 6350400 252 (by decide +kernel))
    (fixed 3583483 6350400 28 (by decide +kernel))
    (fixed 4490683 6350400 35 (by decide +kernel))
    (fixed 5397883 6350400 105 (by decide +kernel))
    (fixed 6305083 6350400 28 (by decide +kernel))

theorem cover_84283_129600 : Cover 84283 129600 :=
  split7 84283 129600
    cover_84283_907200
    cover_213883_907200
    (excluded 343483 907200 7 (by decide +kernel))
    cover_473083_907200
    cover_602683_907200
    cover_732283_907200
    cover_861883_907200

theorem cover_41083_43200 : Cover 41083 43200 :=
  split3 41083 43200
    (fixed 41083 129600 36 (by decide +kernel))
    cover_84283_129600
    (fixed 127483 129600 45 (by decide +kernel))

theorem cover_6523_8640 : Cover 6523 8640 :=
  split5 6523 8640
    (fixed 6523 43200 40 (by decide +kernel))
    (fixed 15163 43200 10 (by decide +kernel))
    cover_23803_43200
    (fixed 32443 43200 30 (by decide +kernel))
    cover_41083_43200

theorem cover_34171_777600 : Cover 34171 777600 :=
  split3 34171 777600
    (extra 34171 2332800 (point 34171 7 (by decide +kernel)) (varying 2366971 2332800 473396 466560
      [(4,0),(1,0),(52598,51840),(1,0),(1,0),(4,0)]
      [(24,0),(1,0),(5258,5184),(1,0),(28,0),(30,0),(1,0),(63,64),(1,0),(32,0),(7,0),(3,0)] (by decide +kernel)))
    (varying 811771 2332800 162347 466560
      [(5,0),(4509,12960),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(25,0),(450,1296),(1,0),(20,0),(1,0),(2,0),(5,0),(5,0),(1,4),(5,0),(45,0),(10,0),(3,0),(3,0)] (by decide +kernel))
    (varying 1589371 2332800 1589353 2332800
      [(1,0),(88297,129600),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(44148,64800),(2,0),(4,0),(8720,12800),(1,0),(1,0),(3,0),(1,0),(8,0),(4,0),(2,0)] (by decide +kernel))

theorem cover_1070971_2332800 : Cover 1070971 2332800 :=
  split5 1070971 2332800
    (varying 1070971 11664000 535488 5832000
      [(1,0),(1,0),(107096,1166400),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(26773,291600),(2,0),(6,0),(5,0),(1,0),(1070,11664),(7,0),(2,0),(1,0),(5,0)] (by decide +kernel))
    (varying 3403771 11664000 1701883 5832000
      [(2,0),(340376,1166400),(1,0),(1,0),(2,0)]
      [(4,0),(85094,291600),(11,0),(2,0),(2,0),(1,0),(3403,11664),(17,0),(1,0),(6,0)] (by decide +kernel))
    (varying 5736571 11664000 5736511 11664000
      [(1,0),(95608,194400),(1,0),(1,0),(14,0),(2,0)]
      [(1,0),(47804,97200),(119,0),(1,0),(52,108),(8,0),(28,0),(2,0),(10,0),(4,0),(2,0),(2,0)] (by decide +kernel))
    (varying 8069371 11664000 2689787 3888000
      [(3,0),(268978,388800),(1,0),(2,0),(3,0)]
      [(9,0),(44829,64800),(1,0),(3,0),(10,0),(1,0),(28690,41472),(5,0),(1,0),(20,0)] (by decide +kernel))
    (varying 10402171 11664000 5201108 5832000
      [(1,0),(1,0),(115579,129600),(5,0),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(28894,32400),(9,0),(2,0),(1,0),(5,0),(1,0),(3,0),(14,16),(106,0),(3,0),(35,0),(2,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_293371_777600 : Cover 293371 777600 :=
  split3 293371 777600
    (fixed 293371 2332800 27 (by decide +kernel))
    cover_1070971_2332800
    (varying 1848571 2332800 1848553 2332800
      [(1,0),(102697,129600),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(51348,64800),(2,0),(4,0),(10142,12800),(1,0),(3,0),(1,0),(1,0),(8,0),(2,0),(4,0)] (by decide +kernel))

theorem cover_552571_777600 : Cover 552571 777600 :=
  split3 552571 777600
    (fixed 552571 2332800 135 (by decide +kernel))
    (fixed 1330171 2332800 1080 (by decide +kernel))
    (fixed 2107771 2332800 54 (by decide +kernel))

theorem cover_34171_259200 : Cover 34171 259200 :=
  split3 34171 259200
    cover_34171_777600
    cover_293371_777600
    cover_552571_777600

theorem cover_898171_1296000 : Cover 898171 1296000 :=
  split5 898171 1296000
    (fixed 898171 6480000 450 (by decide +kernel))
    (fixed 2194171 6480000 300 (by decide +kernel))
    (fixed 3490171 6480000 300 (by decide +kernel))
    (fixed 4786171 6480000 1800 (by decide +kernel))
    (fixed 6082171 6480000 1200 (by decide +kernel))

theorem cover_120571_259200 : Cover 120571 259200 :=
  split5 120571 259200
    (extra 120571 1296000 (point 120571 17 (by decide +kernel)) (varying 1416571 1296000 1416511 1296000
      [(1,0),(23608,21600),(1,0),(1,0),(14,0),(2,0)]
      [(1,0),(11804,10800),(119,0),(1,0),(12,12),(8,0),(28,0),(2,0),(10,0),(4,0),(2,0),(2,0)] (by decide +kernel)))
    (varying 379771 1296000 189883 648000
      [(2,0),(37976,129600),(1,0),(1,0),(2,0)]
      [(4,0),(9494,32400),(11,0),(2,0),(2,0),(1,0),(379,1296),(17,0),(1,0),(6,0)] (by decide +kernel))
    (varying 638971 1296000 319488 648000
      [(1,0),(1,0),(63896,129600),(1,0),(1,0),(2,0)]
      [(3,0),(1,0),(15973,32400),(2,0),(6,0),(5,0),(1,0),(638,1296),(7,0),(2,0),(1,0),(5,0)] (by decide +kernel))
    cover_898171_1296000
    (varying 1157371 1296000 385787 432000
      [(3,0),(38578,43200),(1,0),(2,0),(3,0)]
      [(9,0),(6429,7200),(1,0),(3,0),(10,0),(1,0),(4114,4608),(5,0),(1,0),(20,0)] (by decide +kernel))

theorem cover_34171_86400 : Cover 34171 86400 :=
  split3 34171 86400
    cover_34171_259200
    cover_120571_259200
    (fixed 206971 259200 36 (by decide +kernel))

theorem cover_34171_43200 : Cover 34171 43200 :=
  split2 34171 43200
    cover_34171_86400
    (fixed 77371 86400 80 (by decide +kernel))

theorem cover_8251_8640 : Cover 8251 8640 :=
  split5 8251 8640
    (fixed 8251 43200 120 (by decide +kernel))
    (varying 16891 43200 10135 25920
      [(1,0),(1,0),(1,0),(1,0),(1688,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(55,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(900,2304)] (by decide +kernel))
    (fixed 25531 43200 15 (by decide +kernel))
    cover_34171_43200
    (fixed 42811 43200 5 (by decide +kernel))

theorem cover_1339_1728 : Cover 1339 1728 :=
  split5 1339 1728
    cover_1339_8640
    cover_3067_8640
    (excluded 4795 8640 5 (by decide +kernel))
    cover_6523_8640
    cover_8251_8640

theorem cover_475_864 : Cover 475 864 :=
  split2 475 864
    cover_475_1728
    cover_1339_1728

theorem cover_268603_1296000 : Cover 268603 1296000 :=
  split5 268603 1296000
    (fixed 268603 6480000 300 (by decide +kernel))
    (fixed 1564603 6480000 400 (by decide +kernel))
    (fixed 2860603 6480000 50 (by decide +kernel))
    (fixed 4156603 6480000 400 (by decide +kernel))
    (fixed 5452603 6480000 150 (by decide +kernel))

theorem cover_787003_1296000 : Cover 787003 1296000 :=
  split5 787003 1296000
    (fixed 787003 6480000 25 (by decide +kernel))
    (fixed 2083003 6480000 50 (by decide +kernel))
    (fixed 3379003 6480000 100 (by decide +kernel))
    (fixed 4675003 6480000 75 (by decide +kernel))
    (fixed 5971003 6480000 50 (by decide +kernel))

theorem cover_1046203_1296000 : Cover 1046203 1296000 :=
  split5 1046203 1296000
    (fixed 1046203 6480000 50 (by decide +kernel))
    (fixed 2342203 6480000 75 (by decide +kernel))
    (fixed 3638203 6480000 1800 (by decide +kernel))
    (fixed 4934203 6480000 75 (by decide +kernel))
    (fixed 6230203 6480000 50 (by decide +kernel))

theorem cover_9403_259200 : Cover 9403 259200 :=
  split5 9403 259200
    (varying 9403 1296000 9393 1296000
      [(1,0),(939,129600),(3,0),(3,0)]
      [(1,0),(469,64800),(2,0),(2,0),(300,41472),(2,0),(1,0),(41,0)] (by decide +kernel))
    cover_268603_1296000
    (varying 527803 1296000 527798 1296000
      [(1,0),(105559,259200),(1,0),(1,0),(2,0)]
      [(1,0),(52779,129600),(1,0),(1,0),(4,0),(2,0),(2110,5184),(1,0),(3,0),(31,0)] (by decide +kernel))
    cover_787003_1296000
    cover_1046203_1296000

theorem cover_95803_1814400 : Cover 95803 1814400 :=
  split7 95803 1814400
    (fixed 95803 12700800 28 (by decide +kernel))
    (fixed 1910203 12700800 84 (by decide +kernel))
    (fixed 3724603 12700800 28 (by decide +kernel))
    (fixed 5539003 12700800 140 (by decide +kernel))
    (fixed 7353403 12700800 7 (by decide +kernel))
    (fixed 9167803 12700800 420 (by decide +kernel))
    (fixed 10982203 12700800 315 (by decide +kernel))

theorem cover_355003_1814400 : Cover 355003 1814400 :=
  split7 355003 1814400
    (fixed 355003 12700800 28 (by decide +kernel))
    (fixed 2169403 12700800 252 (by decide +kernel))
    (fixed 3983803 12700800 63 (by decide +kernel))
    (fixed 5798203 12700800 42 (by decide +kernel))
    (fixed 7612603 12700800 35 (by decide +kernel))
    (fixed 9427003 12700800 28 (by decide +kernel))
    (fixed 11241403 12700800 21 (by decide +kernel))

theorem cover_614203_1814400 : Cover 614203 1814400 :=
  split7 614203 1814400
    (fixed 614203 12700800 84 (by decide +kernel))
    (fixed 2428603 12700800 42 (by decide +kernel))
    (fixed 4243003 12700800 63 (by decide +kernel))
    (fixed 6057403 12700800 70 (by decide +kernel))
    (fixed 7871803 12700800 210 (by decide +kernel))
    (fixed 9686203 12700800 21 (by decide +kernel))
    (fixed 11500603 12700800 7 (by decide +kernel))

theorem cover_873403_1814400 : Cover 873403 1814400 :=
  split7 873403 1814400
    (fixed 873403 12700800 28 (by decide +kernel))
    (fixed 2687803 12700800 7 (by decide +kernel))
    (fixed 4502203 12700800 7 (by decide +kernel))
    (fixed 6316603 12700800 14 (by decide +kernel))
    (fixed 8131003 12700800 56 (by decide +kernel))
    (fixed 9945403 12700800 56 (by decide +kernel))
    (fixed 11759803 12700800 112 (by decide +kernel))

theorem cover_1132603_1814400 : Cover 1132603 1814400 :=
  split7 1132603 1814400
    (fixed 1132603 12700800 336 (by decide +kernel))
    (fixed 2947003 12700800 35 (by decide +kernel))
    (fixed 4761403 12700800 210 (by decide +kernel))
    (fixed 6575803 12700800 210 (by decide +kernel))
    (fixed 8390203 12700800 21 (by decide +kernel))
    (fixed 10204603 12700800 28 (by decide +kernel))
    (fixed 12019003 12700800 56 (by decide +kernel))

theorem cover_1651003_1814400 : Cover 1651003 1814400 :=
  split7 1651003 1814400
    (fixed 1651003 12700800 168 (by decide +kernel))
    (fixed 3465403 12700800 63 (by decide +kernel))
    (fixed 5279803 12700800 35 (by decide +kernel))
    (fixed 7094203 12700800 28 (by decide +kernel))
    (fixed 8908603 12700800 14 (by decide +kernel))
    (fixed 10723003 12700800 56 (by decide +kernel))
    (fixed 12537403 12700800 7 (by decide +kernel))

theorem cover_95803_259200 : Cover 95803 259200 :=
  split7 95803 259200
    cover_95803_1814400
    cover_355003_1814400
    cover_614203_1814400
    cover_873403_1814400
    cover_1132603_1814400
    (excluded 1391803 1814400 7 (by decide +kernel))
    cover_1651003_1814400

theorem cover_9403_86400 : Cover 9403 86400 :=
  split3 9403 86400
    cover_9403_259200
    cover_95803_259200
    (fixed 182203 259200 36 (by decide +kernel))

theorem cover_9403_43200 : Cover 9403 43200 :=
  split2 9403 43200
    cover_9403_86400
    (fixed 52603 86400 80 (by decide +kernel))

theorem cover_113083_129600 : Cover 113083 129600 :=
  split5 113083 129600
    (varying 113083 648000 62825 360000
      [(1,0),(1,0),(3,0),(1,0),(1255,7200),(1,0),(2,0),(3,0)]
      [(3,0),(4,0),(5,0),(1,0),(13,80),(8,0),(4,0),(40,0),(1,0),(1,0),(1,0),(55,320),(5,0),(1,0),(1,0),(4,0)] (by decide +kernel))
    (varying 242683 648000 134825 360000
      [(1,0),(1,0),(3,0),(1,0),(2695,7200),(1,0),(2,0),(3,0)]
      [(3,0),(4,0),(5,0),(1,0),(29,80),(8,0),(4,0),(40,0),(1,0),(1,0),(1,0),(119,320),(5,0),(1,0),(1,0),(4,0)] (by decide +kernel))
    (varying 372283 648000 372263 648000
      [(1,0),(18613,32400),(6,0),(1,0),(2,0)]
      [(1,0),(9306,16200),(3,0),(13,0),(92,162),(1,0),(147,0),(6,0),(1,0),(3,0)] (by decide +kernel))
    (varying 501883 648000 501878 648000
      [(1,0),(100375,129600),(1,0),(1,0),(2,0)]
      [(1,0),(50187,64800),(1,0),(1,0),(4,0),(2,0),(2007,2592),(13,0),(1,0),(8,0)] (by decide +kernel))
    (varying 631483 648000 315744 324000
      [(1,0),(1,0),(63147,64800),(1,0),(4,0)]
      [(3,0),(1,0),(15786,16200),(3,0),(1,0),(4,0),(4,0),(631,648),(4,0),(31,0)] (by decide +kernel))

theorem cover_26683_43200 : Cover 26683 43200 :=
  split3 26683 43200
    (fixed 26683 129600 36 (by decide +kernel))
    (fixed 69883 129600 45 (by decide +kernel))
    cover_113083_129600

theorem cover_763_8640 : Cover 763 8640 :=
  split5 763 8640
    (fixed 763 43200 10 (by decide +kernel))
    cover_9403_43200
    (fixed 18043 43200 30 (by decide +kernel))
    cover_26683_43200
    (fixed 35323 43200 40 (by decide +kernel))

theorem cover_19771_43200 : Cover 19771 43200 :=
  split3 19771 43200
    (fixed 19771 129600 180 (by decide +kernel))
    (fixed 62971 129600 36 (by decide +kernel))
    (fixed 106171 129600 90 (by decide +kernel))

theorem cover_2491_8640 : Cover 2491 8640 :=
  split5 2491 8640
    (varying 2491 43200 1495 25920
      [(1,0),(1,0),(1,0),(1,0),(248,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(7,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(132,2304)] (by decide +kernel))
    (fixed 11131 43200 15 (by decide +kernel))
    cover_19771_43200
    (fixed 28411 43200 5 (by decide +kernel))
    (fixed 37051 43200 120 (by decide +kernel))

theorem cover_4219_8640 : Cover 4219 8640 :=
  split5 4219 8640
    (fixed 4219 43200 20 (by decide +kernel))
    (fixed 12859 43200 10 (by decide +kernel))
    (varying 21499 43200 4300 8640
      [(4,0),(1,0),(4299,8640)]
      [(24,0),(1,0),(429,864),(99,0),(1,0),(429,864)] (by decide +kernel))
    (fixed 30139 43200 120 (by decide +kernel))
    (fixed 38779 43200 5 (by decide +kernel))

theorem cover_100987_1296000 : Cover 100987 1296000 :=
  split5 100987 1296000
    (fixed 100987 6480000 25 (by decide +kernel))
    (fixed 1396987 6480000 600 (by decide +kernel))
    (fixed 2692987 6480000 25 (by decide +kernel))
    (fixed 3988987 6480000 100 (by decide +kernel))
    (fixed 5284987 6480000 900 (by decide +kernel))

theorem cover_4248187_11664000 : Cover 4248187 11664000 :=
  split5 4248187 11664000
    (fixed 4248187 58320000 200 (by decide +kernel))
    (varying 15912187 58320000 11456775 41990400
      [(1,0),(2,0),(1,0),(1,0),(2,0),(1,0),(70720,259200),(9,0)]
      [(1,0),(1,0),(13,0),(11,0),(1,0),(1,0),(78,288),(17,0),(1,0),(1,0),(18,0),(1,0),(1,0),(6,0),(1,0),(515554,1889568)] (by decide +kernel))
    (fixed 27576187 58320000 225 (by decide +kernel))
    (fixed 39240187 58320000 1200 (by decide +kernel))
    (fixed 50904187 58320000 1350 (by decide +kernel))

theorem cover_360187_3888000 : Cover 360187 3888000 :=
  split3 360187 3888000
    (fixed 360187 11664000 27 (by decide +kernel))
    cover_4248187_11664000
    (varying 8136187 11664000 8136169 11664000
      [(1,0),(452009,648000),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(226004,324000),(2,0),(4,0),(44642,64000),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0),(19,0)] (by decide +kernel))

theorem cover_1656187_3888000 : Cover 1656187 3888000 :=
  split3 1656187 3888000
    (varying 1656187 11664000 662482 4665600
      [(2,0),(2,0),(9200,64800),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(4,0),(459,3240),(1,0),(4,0),(4,0),(28,0),(2,0),(1,0),(22,160),(20,0),(1,0),(3,0),(13,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 5544187 11664000 27 (by decide +kernel))
    (fixed 9432187 11664000 54 (by decide +kernel))

theorem cover_2952187_3888000 : Cover 2952187 3888000 :=
  split3 2952187 3888000
    (fixed 2952187 11664000 270 (by decide +kernel))
    (fixed 6840187 11664000 54 (by decide +kernel))
    (varying 10728187 11664000 4291282 4665600
      [(2,0),(2,0),(59600,64800),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(4,0),(2979,3240),(1,0),(4,0),(4,0),(28,0),(2,0),(1,0),(146,160),(2,0),(33,0),(2,0),(2,0),(5,0),(3,0)] (by decide +kernel))

theorem cover_360187_1296000 : Cover 360187 1296000 :=
  split3 360187 1296000
    cover_360187_3888000
    cover_1656187_3888000
    cover_2952187_3888000

theorem cover_1137787_1296000 : Cover 1137787 1296000 :=
  split5 1137787 1296000
    (fixed 1137787 6480000 150 (by decide +kernel))
    (fixed 2433787 6480000 400 (by decide +kernel))
    (fixed 3729787 6480000 100 (by decide +kernel))
    (fixed 5025787 6480000 150 (by decide +kernel))
    (fixed 6321787 6480000 600 (by decide +kernel))

theorem cover_100987_259200 : Cover 100987 259200 :=
  split5 100987 259200
    cover_100987_1296000
    cover_360187_1296000
    (varying 619387 1296000 619382 1296000
      [(1,0),(123876,259200),(2,0),(2,0)]
      [(1,0),(61937,129600),(1,0),(19,0),(2477,5184),(2,0),(20,0),(3,0)] (by decide +kernel))
    (varying 878587 1296000 878577 1296000
      [(1,0),(87857,129600),(1,0),(2,0),(3,0)]
      [(1,0),(43928,64800),(1,0),(1,0),(1,0),(1,0),(28114,41472),(41,0),(1,0),(2,0)] (by decide +kernel))
    cover_1137787_1296000

theorem cover_14587_86400 : Cover 14587 86400 :=
  split3 14587 86400
    (fixed 14587 259200 90 (by decide +kernel))
    cover_100987_259200
    (fixed 187387 259200 36 (by decide +kernel))

theorem cover_489787_1296000 : Cover 489787 1296000 :=
  split2 489787 1296000
    (extra 489787 2592000 (point 489787 13 (by decide +kernel)) (varying 3081787 2592000 3081667 2592000
      [(1,0),(25680,21600),(1,0),(1,0),(3,0),(1,0),(3,0),(1,0),(2,0)]
      [(1,0),(12840,10800),(34,0),(3,0),(1,0),(1,0),(2,3),(1,0),(247,0),(1,0),(3,0),(2,0),(7,0),(1,0),(3,0),(3,0),(1,0),(2,0)] (by decide +kernel)))
    (varying 1785787 2592000 1785779 2592000
      [(1,0),(223222,324000),(2,0),(1,0),(2,0)]
      [(1,0),(111610,162000),(1,0),(15,0),(6975,10125),(1,0),(1,0),(1,0),(7,0),(11,0)] (by decide +kernel))

theorem cover_1008187_9072000 : Cover 1008187 9072000 :=
  split7 1008187 9072000
    (fixed 1008187 63504000 126 (by decide +kernel))
    (fixed 10080187 63504000 63 (by decide +kernel))
    (fixed 19152187 63504000 28 (by decide +kernel))
    (fixed 28224187 63504000 28 (by decide +kernel))
    (fixed 37296187 63504000 42 (by decide +kernel))
    (fixed 46368187 63504000 252 (by decide +kernel))
    (fixed 55440187 63504000 21 (by decide +kernel))

theorem cover_2304187_9072000 : Cover 2304187 9072000 :=
  split7 2304187 9072000
    (fixed 2304187 63504000 14 (by decide +kernel))
    (fixed 11376187 63504000 210 (by decide +kernel))
    (fixed 20448187 63504000 35 (by decide +kernel))
    (fixed 29520187 63504000 56 (by decide +kernel))
    (fixed 38592187 63504000 28 (by decide +kernel))
    (fixed 47664187 63504000 63 (by decide +kernel))
    (fixed 56736187 63504000 7 (by decide +kernel))

theorem cover_12672187_63504000 : Cover 12672187 63504000 :=
  split5 12672187 63504000
    (fixed 12672187 317520000 1050 (by decide +kernel))
    (fixed 76176187 317520000 225 (by decide +kernel))
    (fixed 139680187 317520000 6300 (by decide +kernel))
    (fixed 203184187 317520000 1800 (by decide +kernel))
    (fixed 266688187 317520000 200 (by decide +kernel))

theorem cover_3600187_9072000 : Cover 3600187 9072000 :=
  split7 3600187 9072000
    (fixed 3600187 63504000 28 (by decide +kernel))
    cover_12672187_63504000
    (fixed 21744187 63504000 105 (by decide +kernel))
    (fixed 30816187 63504000 56 (by decide +kernel))
    (fixed 39888187 63504000 21 (by decide +kernel))
    (fixed 48960187 63504000 70 (by decide +kernel))
    (fixed 58032187 63504000 35 (by decide +kernel))

theorem cover_4896187_9072000 : Cover 4896187 9072000 :=
  split7 4896187 9072000
    (fixed 4896187 63504000 7 (by decide +kernel))
    (fixed 13968187 63504000 70 (by decide +kernel))
    (fixed 23040187 63504000 63 (by decide +kernel))
    (fixed 32112187 63504000 35 (by decide +kernel))
    (fixed 41184187 63504000 21 (by decide +kernel))
    (fixed 50256187 63504000 112 (by decide +kernel))
    (fixed 59328187 63504000 42 (by decide +kernel))

theorem cover_6192187_9072000 : Cover 6192187 9072000 :=
  split7 6192187 9072000
    (fixed 6192187 63504000 28 (by decide +kernel))
    (fixed 15264187 63504000 840 (by decide +kernel))
    (fixed 24336187 63504000 560 (by decide +kernel))
    (fixed 33408187 63504000 84 (by decide +kernel))
    (fixed 42480187 63504000 140 (by decide +kernel))
    (fixed 51552187 63504000 7 (by decide +kernel))
    (fixed 60624187 63504000 28 (by decide +kernel))

theorem cover_8784187_9072000 : Cover 8784187 9072000 :=
  split7 8784187 9072000
    (fixed 8784187 63504000 7 (by decide +kernel))
    (fixed 17856187 63504000 112 (by decide +kernel))
    (fixed 26928187 63504000 56 (by decide +kernel))
    (fixed 36000187 63504000 7 (by decide +kernel))
    (fixed 45072187 63504000 28 (by decide +kernel))
    (fixed 54144187 63504000 56 (by decide +kernel))
    (fixed 63216187 63504000 14 (by decide +kernel))

theorem cover_1008187_1296000 : Cover 1008187 1296000 :=
  split7 1008187 1296000
    cover_1008187_9072000
    cover_2304187_9072000
    cover_3600187_9072000
    cover_4896187_9072000
    cover_6192187_9072000
    (excluded 7488187 9072000 7 (by decide +kernel))
    cover_8784187_9072000

theorem cover_230587_259200 : Cover 230587 259200 :=
  split5 230587 259200
    (varying 230587 1296000 230577 1296000
      [(1,0),(23057,129600),(1,0),(2,0),(3,0)]
      [(1,0),(11528,64800),(1,0),(1,0),(1,0),(1,0),(7378,41472),(41,0),(1,0),(2,0)] (by decide +kernel))
    cover_489787_1296000
    (varying 748987 1296000 280872 486000
      [(2,0),(1,0),(1,0),(1,0),(6240,10800),(1,0),(14,0)]
      [(7,0),(9,0),(129,225),(1,0),(11,0),(1,0),(13,0),(6,0),(1,0),(420,729),(2,0),(4,0),(3,0),(4,0)] (by decide +kernel))
    cover_1008187_1296000
    (varying 1267387 1296000 1267382 1296000
      [(1,0),(253476,259200),(2,0),(2,0)]
      [(1,0),(126737,129600),(1,0),(19,0),(5069,5184),(2,0),(20,0),(3,0)] (by decide +kernel))

theorem cover_57787_86400 : Cover 57787 86400 :=
  split3 57787 86400
    (fixed 57787 259200 36 (by decide +kernel))
    (fixed 144187 259200 90 (by decide +kernel))
    cover_230587_259200

theorem cover_14587_43200 : Cover 14587 43200 :=
  split2 14587 43200
    cover_14587_86400
    cover_57787_86400

theorem cover_5947_8640 : Cover 5947 8640 :=
  split5 5947 8640
    (fixed 5947 43200 40 (by decide +kernel))
    cover_14587_43200
    (varying 23227 43200 4646 8640
      [(4,0),(1,0),(1547,2880),(1,0),(2,0)]
      [(24,0),(1,0),(153,288),(1,0),(7,0),(9,0),(4,0),(16,32),(1,0),(26,0)] (by decide +kernel))
    (fixed 31867 43200 5 (by decide +kernel))
    (fixed 40507 43200 30 (by decide +kernel))

theorem cover_763_1728 : Cover 763 1728 :=
  split5 763 1728
    cover_763_8640
    cover_2491_8640
    cover_4219_8640
    cover_5947_8640
    (excluded 7675 8640 5 (by decide +kernel))

theorem cover_36187_9072000 : Cover 36187 9072000 :=
  split7 36187 9072000
    (fixed 36187 63504000 63 (by decide +kernel))
    (fixed 9108187 63504000 7 (by decide +kernel))
    (fixed 18180187 63504000 14 (by decide +kernel))
    (fixed 27252187 63504000 210 (by decide +kernel))
    (fixed 36324187 63504000 35 (by decide +kernel))
    (fixed 45396187 63504000 56 (by decide +kernel))
    (fixed 54468187 63504000 28 (by decide +kernel))

theorem cover_1332187_9072000 : Cover 1332187 9072000 :=
  split7 1332187 9072000
    (fixed 1332187 63504000 70 (by decide +kernel))
    (fixed 10404187 63504000 35 (by decide +kernel))
    (fixed 19476187 63504000 28 (by decide +kernel))
    (varying 28548187 63504000 16313244 36288000
      [(1,0),(1,0),(3,0),(101957,226800),(1,0),(1,0),(9,0),(2,0)]
      [(3,0),(15,0),(1,0),(1819,4050),(1,0),(2,0),(1,0),(3,0),(1,0),(25,0),(74574,165888),(1,0),(4,0),(9,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 37620187 63504000 105 (by decide +kernel))
    (fixed 46692187 63504000 56 (by decide +kernel))
    (fixed 55764187 63504000 21 (by decide +kernel))

theorem cover_2628187_9072000 : Cover 2628187 9072000 :=
  split7 2628187 9072000
    (fixed 2628187 63504000 112 (by decide +kernel))
    (fixed 11700187 63504000 42 (by decide +kernel))
    (fixed 20772187 63504000 7 (by decide +kernel))
    (fixed 29844187 63504000 70 (by decide +kernel))
    (fixed 38916187 63504000 63 (by decide +kernel))
    (fixed 47988187 63504000 35 (by decide +kernel))
    (fixed 57060187 63504000 21 (by decide +kernel))

theorem cover_3924187_9072000 : Cover 3924187 9072000 :=
  split7 3924187 9072000
    (fixed 3924187 63504000 7 (by decide +kernel))
    (fixed 12996187 63504000 28 (by decide +kernel))
    (fixed 22068187 63504000 28 (by decide +kernel))
    (fixed 31140187 63504000 840 (by decide +kernel))
    (fixed 40212187 63504000 5040 (by decide +kernel))
    (fixed 49284187 63504000 84 (by decide +kernel))
    (fixed 58356187 63504000 140 (by decide +kernel))

theorem cover_6516187_9072000 : Cover 6516187 9072000 :=
  split7 6516187 9072000
    (fixed 6516187 63504000 56 (by decide +kernel))
    (fixed 15588187 63504000 14 (by decide +kernel))
    (fixed 24660187 63504000 7 (by decide +kernel))
    (fixed 33732187 63504000 112 (by decide +kernel))
    (fixed 42804187 63504000 56 (by decide +kernel))
    (fixed 51876187 63504000 7 (by decide +kernel))
    (fixed 60948187 63504000 28 (by decide +kernel))

theorem cover_7812187_9072000 : Cover 7812187 9072000 :=
  split7 7812187 9072000
    (fixed 7812187 63504000 21 (by decide +kernel))
    (fixed 16884187 63504000 126 (by decide +kernel))
    (fixed 25956187 63504000 63 (by decide +kernel))
    (fixed 35028187 63504000 28 (by decide +kernel))
    (fixed 44100187 63504000 28 (by decide +kernel))
    (fixed 53172187 63504000 42 (by decide +kernel))
    (fixed 62244187 63504000 252 (by decide +kernel))

theorem cover_36187_1296000 : Cover 36187 1296000 :=
  split7 36187 1296000
    cover_36187_9072000
    cover_1332187_9072000
    cover_2628187_9072000
    cover_3924187_9072000
    (excluded 5220187 9072000 7 (by decide +kernel))
    cover_6516187_9072000
    cover_7812187_9072000

theorem cover_813787_3888000 : Cover 813787 3888000 :=
  split3 813787 3888000
    (varying 813787 11664000 325522 4665600
      [(2,0),(2,0),(4520,64800),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(4,0),(225,3240),(1,0),(4,0),(4,0),(28,0),(2,0),(1,0),(10,160),(2,0),(33,0),(2,0),(2,0),(5,0),(3,0)] (by decide +kernel))
    (fixed 4701787 11664000 270 (by decide +kernel))
    (fixed 8589787 11664000 54 (by decide +kernel))

theorem cover_5997787_11664000 : Cover 5997787 11664000 :=
  split5 5997787 11664000
    (fixed 5997787 58320000 150 (by decide +kernel))
    (fixed 17661787 58320000 600 (by decide +kernel))
    (fixed 29325787 58320000 150 (by decide +kernel))
    (fixed 40989787 58320000 100 (by decide +kernel))
    (varying 52653787 58320000 37910727 41990400
      [(1,0),(2,0),(1,0),(1,0),(2,0),(1,0),(234016,259200),(9,0)]
      [(1,0),(1,0),(13,0),(11,0),(1,0),(1,0),(259,288),(2,0),(85,0),(1,0),(2,0),(2,0),(2,0),(2,0),(1,0),(1705982,1889568)] (by decide +kernel))

theorem cover_2109787_3888000 : Cover 2109787 3888000 :=
  split3 2109787 3888000
    (fixed 2109787 11664000 27 (by decide +kernel))
    cover_5997787_11664000
    (varying 9885787 11664000 9885769 11664000
      [(1,0),(549209,648000),(2,0),(1,0),(1,0),(3,0)]
      [(1,0),(274604,324000),(2,0),(4,0),(54242,64000),(1,0),(2,0),(1,0),(2,0),(2,0),(1,0),(19,0)] (by decide +kernel))

theorem cover_3405787_3888000 : Cover 3405787 3888000 :=
  split3 3405787 3888000
    (varying 3405787 11664000 1362322 4665600
      [(2,0),(2,0),(18920,64800),(1,0),(1,0),(1,0),(3,0),(3,0)]
      [(6,0),(4,0),(945,3240),(1,0),(4,0),(4,0),(28,0),(2,0),(1,0),(46,160),(20,0),(1,0),(3,0),(13,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 7293787 11664000 27 (by decide +kernel))
    (fixed 11181787 11664000 54 (by decide +kernel))

theorem cover_813787_1296000 : Cover 813787 1296000 :=
  split3 813787 1296000
    cover_813787_3888000
    cover_2109787_3888000
    cover_3405787_3888000

theorem cover_36187_259200 : Cover 36187 259200 :=
  split5 36187 259200
    cover_36187_1296000
    (varying 295387 1296000 295382 1296000
      [(1,0),(59076,259200),(2,0),(2,0)]
      [(1,0),(29537,129600),(1,0),(19,0),(1181,5184),(2,0),(20,0),(3,0)] (by decide +kernel))
    (varying 554587 1296000 554577 1296000
      [(1,0),(55457,129600),(1,0),(2,0),(3,0)]
      [(1,0),(27728,64800),(1,0),(1,0),(1,0),(1,0),(17746,41472),(41,0),(1,0),(2,0)] (by decide +kernel))
    cover_813787_1296000
    (varying 1072987 1296000 402372 486000
      [(2,0),(1,0),(1,0),(1,0),(8940,10800),(1,0),(14,0)]
      [(7,0),(9,0),(186,225),(5,0),(1,0),(3,0),(1,0),(4,0),(9,0),(603,729),(2,0),(4,0),(3,0),(4,0)] (by decide +kernel))

theorem cover_36187_86400 : Cover 36187 86400 :=
  split3 36187 86400
    cover_36187_259200
    (fixed 122587 259200 36 (by decide +kernel))
    (fixed 208987 259200 90 (by decide +kernel))

theorem cover_36187_43200 : Cover 36187 43200 :=
  split2 36187 43200
    cover_36187_86400
    (fixed 79387 86400 16 (by decide +kernel))

theorem cover_1627_8640 : Cover 1627 8640 :=
  split5 1627 8640
    (extra 1627 43200 (point 1627 28 (by decide +kernel)) (varying 44827 43200 8966 8640
      [(4,0),(1,0),(2987,2880),(1,0),(2,0)]
      [(24,0),(1,0),(297,288),(1,0),(7,0),(9,0),(4,0),(32,32),(1,0),(26,0)] (by decide +kernel)))
    (fixed 10267 43200 5 (by decide +kernel))
    (fixed 18907 43200 30 (by decide +kernel))
    (fixed 27547 43200 40 (by decide +kernel))
    cover_36187_43200

theorem cover_5083_60480 : Cover 5083 60480 :=
  split7 5083 60480
    (fixed 5083 423360 84 (by decide +kernel))
    (varying 65563 423360 37468 241920
      [(1,0),(1,0),(2,0),(1,0),(389,2520),(1,0),(1,0),(5,0),(2,0)]
      [(3,0),(16,0),(6,45),(1,0),(9,0),(1,0),(3,0),(1,0),(2,0),(1,0),(5,0),(49,320),(2,0),(1,0),(1,0),(1,0),(1,0),(16,0)] (by decide +kernel))
    (fixed 126043 423360 28 (by decide +kernel))
    (varying 186523 423360 106588 241920
      [(1,0),(1,0),(2,0),(1,0),(1109,2520),(1,0),(1,0),(5,0),(2,0)]
      [(3,0),(16,0),(19,45),(1,0),(3,0),(4,0),(13,0),(1,0),(1,0),(1,0),(1,0),(140,320),(2,0),(1,0),(1,0),(1,0),(1,0),(16,0)] (by decide +kernel))
    (varying 247003 423360 141145 241920
      [(1,0),(1,0),(2,0),(1,0),(11761,20160),(3,0)]
      [(3,0),(16,0),(209,360),(1,0),(39,0),(29,0),(2,0),(1,0),(2,0),(22,40),(1,0),(26,0)] (by decide +kernel))
    (fixed 307483 423360 28 (by decide +kernel))
    (fixed 367963 423360 7 (by decide +kernel))

theorem cover_13723_423360 : Cover 13723 423360 :=
  split5 13723 423360
    (fixed 13723 2116800 40 (by decide +kernel))
    (fixed 437083 2116800 70 (by decide +kernel))
    (fixed 860443 2116800 30 (by decide +kernel))
    (fixed 1283803 2116800 210 (by decide +kernel))
    (fixed 1707163 2116800 10 (by decide +kernel))

theorem cover_13723_60480 : Cover 13723 60480 :=
  split7 13723 60480
    cover_13723_423360
    (varying 74203 423360 28268 161280
      [(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(882,5040),(1,0),(3,0)]
      [(6,0),(1,0),(8,0),(7,0),(2,15),(2,0),(21,0),(5,0),(6,0),(1,0),(1,0),(3,0),(1,0),(3,0),(2,0),(2,15),(5,0),(3,0)] (by decide +kernel))
    (fixed 134683 423360 21 (by decide +kernel))
    (varying 195163 423360 74348 161280
      [(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2322,5040),(1,0),(3,0)]
      [(6,0),(1,0),(8,0),(7,0),(6,15),(1,0),(3,0),(2,0),(2,0),(1,0),(330,0),(2,0),(1,0),(2,0),(1,0),(6,15),(5,0),(3,0)] (by decide +kernel))
    (fixed 255643 423360 28 (by decide +kernel))
    (varying 316123 423360 135481 181440
      [(2,0),(2,0),(1,0),(22579,30240),(2,0)]
      [(5,0),(2,0),(4,0),(537,720),(2,0),(2,0),(175,0),(1,0),(2149,2880),(2,0)] (by decide +kernel))
    (fixed 376603 423360 56 (by decide +kernel))

theorem cover_22363_181440 : Cover 22363 181440 :=
  split2 22363 181440
    (fixed 22363 362880 144 (by decide +kernel))
    (fixed 203803 362880 16 (by decide +kernel))

theorem cover_82843_181440 : Cover 82843 181440 :=
  split7 82843 181440
    (fixed 82843 1270080 42 (by decide +kernel))
    (fixed 264283 1270080 252 (by decide +kernel))
    (fixed 445723 1270080 21 (by decide +kernel))
    (fixed 627163 1270080 126 (by decide +kernel))
    (fixed 808603 1270080 63 (by decide +kernel))
    (fixed 990043 1270080 28 (by decide +kernel))
    (fixed 1171483 1270080 28 (by decide +kernel))

theorem cover_22363_60480 : Cover 22363 60480 :=
  split3 22363 60480
    cover_22363_181440
    cover_82843_181440
    (fixed 143323 181440 36 (by decide +kernel))

theorem cover_100123_181440 : Cover 100123 181440 :=
  split2 100123 181440
    (fixed 100123 362880 16 (by decide +kernel))
    (fixed 281563 362880 144 (by decide +kernel))

theorem cover_160603_181440 : Cover 160603 181440 :=
  split7 160603 181440
    (fixed 160603 1270080 21 (by decide +kernel))
    (fixed 342043 1270080 252 (by decide +kernel))
    (fixed 523483 1270080 42 (by decide +kernel))
    (fixed 704923 1270080 7 (by decide +kernel))
    (varying 886363 1270080 379869 544320
      [(2,0),(2,0),(1,0),(21103,30240),(6,0)]
      [(5,0),(2,0),(4,0),(502,720),(4,0),(110,0),(8039,11520),(1,0),(1,0),(4,0)] (by decide +kernel))
    (fixed 1067803 1270080 63 (by decide +kernel))
    (fixed 1249243 1270080 84 (by decide +kernel))

theorem cover_39643_60480 : Cover 39643 60480 :=
  split3 39643 60480
    (fixed 39643 181440 36 (by decide +kernel))
    cover_100123_181440
    cover_160603_181440

theorem cover_108763_120960 : Cover 108763 120960 :=
  split7 108763 120960
    (fixed 108763 846720 28 (by decide +kernel))
    (fixed 229723 846720 14 (by decide +kernel))
    (fixed 350683 846720 56 (by decide +kernel))
    (fixed 471643 846720 7 (by decide +kernel))
    (fixed 592603 846720 112 (by decide +kernel))
    (fixed 713563 846720 84 (by decide +kernel))
    (varying 834523 846720 238434 241920
      [(3,0),(1,0),(1,0),(14901,15120),(1,0),(1,0),(1,0),(2,0)]
      [(12,0),(3,0),(1,0),(531,540),(2,0),(7,0),(5,0),(2,0),(1,0),(2,0),(1,0),(1,0),(132,135),(2,0),(10,0),(6,0)] (by decide +kernel))

theorem cover_48283_60480 : Cover 48283 60480 :=
  split2 48283 60480
    (fixed 48283 120960 16 (by decide +kernel))
    cover_108763_120960

theorem cover_56923_60480 : Cover 56923 60480 :=
  split7 56923 60480
    (fixed 56923 423360 7 (by decide +kernel))
    (varying 117403 423360 16772 60480
      [(6,0),(1,0),(16771,60480)]
      [(48,0),(1,0),(1197,4320),(195,0),(1,0),(1197,4320)] (by decide +kernel))
    (fixed 177883 423360 14 (by decide +kernel))
    (fixed 238363 423360 28 (by decide +kernel))
    (fixed 298843 423360 56 (by decide +kernel))
    (fixed 359323 423360 7 (by decide +kernel))
    (fixed 419803 423360 56 (by decide +kernel))

theorem cover_5083_8640 : Cover 5083 8640 :=
  split7 5083 8640
    cover_5083_60480
    cover_13723_60480
    cover_22363_60480
    (excluded 31003 60480 7 (by decide +kernel))
    cover_39643_60480
    cover_48283_60480
    cover_56923_60480

theorem cover_41371_43200 : Cover 41371 43200 :=
  split3 41371 43200
    (fixed 41371 129600 90 (by decide +kernel))
    (fixed 84571 129600 180 (by decide +kernel))
    (fixed 127771 129600 36 (by decide +kernel))

theorem cover_6811_8640 : Cover 6811 8640 :=
  split5 6811 8640
    (fixed 6811 43200 5 (by decide +kernel))
    (fixed 15451 43200 120 (by decide +kernel))
    (varying 24091 43200 14455 25920
      [(1,0),(1,0),(1,0),(1,0),(2408,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(79,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(1284,2304)] (by decide +kernel))
    (fixed 32731 43200 15 (by decide +kernel))
    cover_41371_43200

theorem cover_8539_8640 : Cover 8539 8640 :=
  split5 8539 8640
    (fixed 8539 43200 120 (by decide +kernel))
    (fixed 17179 43200 5 (by decide +kernel))
    (fixed 25819 43200 20 (by decide +kernel))
    (fixed 34459 43200 10 (by decide +kernel))
    (varying 43099 43200 8620 8640
      [(4,0),(1,0),(8619,8640)]
      [(24,0),(1,0),(861,864),(99,0),(1,0),(861,864)] (by decide +kernel))

theorem cover_1627_1728 : Cover 1627 1728 :=
  split5 1627 1728
    cover_1627_8640
    (excluded 3355 8640 5 (by decide +kernel))
    cover_5083_8640
    cover_6811_8640
    cover_8539_8640

theorem cover_763_864 : Cover 763 864 :=
  split2 763 864
    cover_763_1728
    cover_1627_1728

theorem cover_187_288 : Cover 187 288 :=
  split3 187 288
    (extra 187 864 (point 187 28 (by decide +kernel)) (varying 1051 864 527 432
      [(1,0),(1,0),(174,144),(1,0),(2,0)]
      [(3,0),(1,0),(42,36),(1,0),(47,0),(4,4),(1,0),(5,0),(1,0),(3,0)] (by decide +kernel)))
    cover_475_864
    cover_763_864

theorem cover_26587_388800 : Cover 26587 388800 :=
  split3 26587 388800
    (fixed 26587 1166400 135 (by decide +kernel))
    (fixed 415387 1166400 216 (by decide +kernel))
    (varying 804187 1166400 643346 933120
      [(1,0),(3,0),(1,0),(8934,12960),(1,0),(1,0),(1,0),(1,0),(3,0)]
      [(1,0),(1,0),(1,0),(3,0),(2,0),(222,324),(1,0),(17,0),(2,0),(16,0),(2,0),(3,0),(2,0),(1,0),(2,4),(16,0),(9,0),(20,0)] (by decide +kernel))

theorem cover_156187_388800 : Cover 156187 388800 :=
  split3 156187 388800
    (fixed 156187 1166400 270 (by decide +kernel))
    (varying 544987 1166400 272489 583200
      [(2,0),(30276,64800),(1,0),(1,0),(4,0)]
      [(4,0),(7569,16200),(13,0),(11,0),(93,200),(2,0),(1,0),(4,0),(10,0),(5,0)] (by decide +kernel))
    (fixed 933787 1166400 216 (by decide +kernel))

theorem cover_285787_388800 : Cover 285787 388800 :=
  split3 285787 388800
    (fixed 285787 1166400 270 (by decide +kernel))
    (fixed 674587 1166400 216 (by decide +kernel))
    (varying 1063387 1166400 531689 583200
      [(2,0),(59076,64800),(1,0),(1,0),(4,0)]
      [(4,0),(14769,16200),(13,0),(11,0),(182,200),(4,0),(13,0),(1,0),(3,0),(3,0)] (by decide +kernel))

theorem cover_26587_129600 : Cover 26587 129600 :=
  split3 26587 129600
    cover_26587_388800
    cover_156187_388800
    cover_285787_388800

theorem cover_199387_259200 : Cover 199387 259200 :=
  split2 199387 259200
    (varying 199387 518400 199363 518400
      [(1,0),(8306,21600),(1,0),(3,0),(1,0),(4,0)]
      [(1,0),(4153,10800),(6,0),(1,0),(5,0),(1,0),(27,75),(1,0),(105,0),(2,0),(1,0),(21,0)] (by decide +kernel))
    (varying 458587 518400 50955 57600
      [(8,0),(1,0),(6368,7200),(2,0),(1,0),(2,0)]
      [(80,0),(1,0),(352,400),(1,0),(6,0),(184,0),(1,0),(21,25),(8,0),(3,0),(1,0),(7,0)] (by decide +kernel))

theorem cover_69787_129600 : Cover 69787 129600 :=
  split2 69787 129600
    (fixed 69787 259200 16 (by decide +kernel))
    cover_199387_259200

theorem cover_112987_259200 : Cover 112987 259200 :=
  split2 112987 259200
    (varying 112987 518400 12555 57600
      [(8,0),(1,0),(1568,7200),(2,0),(1,0),(2,0)]
      [(80,0),(1,0),(86,400),(5,0),(4,0),(20,0),(3,0),(5,25),(8,0),(3,0),(1,0),(7,0)] (by decide +kernel))
    (varying 372187 518400 372163 518400
      [(1,0),(15506,21600),(1,0),(3,0),(1,0),(4,0)]
      [(1,0),(7753,10800),(6,0),(1,0),(5,0),(1,0),(52,75),(1,0),(105,0),(2,0),(1,0),(21,0)] (by decide +kernel))

theorem cover_112987_129600 : Cover 112987 129600 :=
  split2 112987 129600
    cover_112987_259200
    (fixed 242587 259200 16 (by decide +kernel))

theorem cover_26587_43200 : Cover 26587 43200 :=
  split3 26587 43200
    cover_26587_129600
    cover_69787_129600
    cover_112987_129600

theorem cover_667_8640 : Cover 667 8640 :=
  split5 667 8640
    (fixed 667 43200 5 (by decide +kernel))
    (fixed 9307 43200 60 (by decide +kernel))
    (fixed 17947 43200 15 (by decide +kernel))
    cover_26587_43200
    (fixed 35227 43200 15 (by decide +kernel))

theorem cover_194203_302400 : Cover 194203 302400 :=
  split7 194203 302400
    (fixed 194203 2116800 70 (by decide +kernel))
    (fixed 496603 2116800 21 (by decide +kernel))
    (fixed 799003 2116800 7 (by decide +kernel))
    (fixed 1101403 2116800 210 (by decide +kernel))
    (varying 1403803 2116800 360978 544320
      [(3,0),(1,0),(7,0),(1,0),(13368,20160),(1,0),(2,0)]
      [(15,0),(8,0),(9,0),(1,0),(20,32),(3,0),(8,0),(5,0),(2,0),(1411,0),(1,0),(20,32),(4,0),(2,0)] (by decide +kernel))
    (fixed 1706203 2116800 42 (by decide +kernel))
    (fixed 2008603 2116800 21 (by decide +kernel))

theorem cover_12763_60480 : Cover 12763 60480 :=
  split5 12763 60480
    (fixed 12763 302400 10 (by decide +kernel))
    (varying 73243 302400 19532 80640
      [(3,0),(1,0),(2,0),(1,0),(609,2520),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(5,21),(41,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0),(2,0),(19,84),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 133723 302400 40 (by decide +kernel))
    cover_194203_302400
    (varying 254683 302400 67916 80640
      [(3,0),(1,0),(2,0),(1,0),(2121,2520),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(17,21),(1,0),(1,0),(1,0),(1,0),(1,0),(15,0),(2,0),(4,0),(5,0),(1,0),(69,84),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_81883_181440 : Cover 81883 181440 :=
  split5 81883 181440
    (varying 81883 907200 21836 241920
      [(3,0),(1,0),(2,0),(1,0),(681,7560),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(5,63),(1,0),(1,0),(1,0),(1,0),(1,0),(15,0),(2,0),(4,0),(5,0),(1,0),(21,252),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 263323 907200 40 (by decide +kernel))
    (fixed 444763 907200 10 (by decide +kernel))
    (fixed 626203 907200 180 (by decide +kernel))
    (varying 807643 907200 215372 241920
      [(3,0),(1,0),(2,0),(1,0),(6729,7560),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(56,63),(41,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0),(2,0),(223,252),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_21403_60480 : Cover 21403 60480 :=
  split3 21403 60480
    (varying 21403 181440 16647 141120
      [(1,0),(3,0),(1,0),(1,0),(1188,10080),(2,0)]
      [(1,0),(1,0),(1,0),(1,0),(7,0),(2,0),(8,80),(1,0),(30,0),(127,0),(1,0),(150,1280)] (by decide +kernel))
    cover_81883_181440
    (varying 142363 181440 79091 100800
      [(1,0),(1,0),(3,0),(1,0),(3953,5040),(1,0),(3,0)]
      [(3,0),(4,0),(5,0),(1,0),(43,56),(10,0),(23,0),(23,0),(3,0),(10,14),(1,0),(1,0),(1,0),(10,0)] (by decide +kernel))

theorem cover_30043_60480 : Cover 30043 60480 :=
  split7 30043 60480
    (fixed 30043 423360 7 (by decide +kernel))
    (fixed 90523 423360 56 (by decide +kernel))
    (fixed 151003 423360 7 (by decide +kernel))
    (varying 211483 423360 30212 60480
      [(6,0),(1,0),(30211,60480)]
      [(48,0),(1,0),(2157,4320),(195,0),(1,0),(2157,4320)] (by decide +kernel))
    (fixed 271963 423360 14 (by decide +kernel))
    (fixed 332443 423360 28 (by decide +kernel))
    (fixed 392923 423360 56 (by decide +kernel))

theorem cover_280603_302400 : Cover 280603 302400 :=
  split7 280603 302400
    (fixed 280603 2116800 84 (by decide +kernel))
    (fixed 583003 2116800 420 (by decide +kernel))
    (fixed 885403 2116800 7 (by decide +kernel))
    (fixed 1187803 2116800 140 (by decide +kernel))
    (fixed 1490203 2116800 28 (by decide +kernel))
    (fixed 1792603 2116800 140 (by decide +kernel))
    (fixed 2095003 2116800 28 (by decide +kernel))

theorem cover_38683_60480 : Cover 38683 60480 :=
  split5 38683 60480
    (varying 38683 302400 10316 80640
      [(3,0),(1,0),(2,0),(1,0),(321,2520),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(2,21),(1,0),(1,0),(1,0),(1,0),(1,0),(15,0),(2,0),(4,0),(5,0),(1,0),(9,84),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 99163 302400 10 (by decide +kernel))
    (varying 159643 302400 42572 80640
      [(3,0),(1,0),(2,0),(1,0),(1329,2520),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(11,21),(41,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0),(2,0),(43,84),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 220123 302400 40 (by decide +kernel))
    cover_280603_302400

theorem cover_168283_423360 : Cover 168283 423360 :=
  split2 168283 423360
    (fixed 168283 846720 112 (by decide +kernel))
    (fixed 591643 846720 16 (by decide +kernel))

theorem cover_289243_423360 : Cover 289243 423360 :=
  split5 289243 423360
    (fixed 289243 2116800 840 (by decide +kernel))
    (fixed 712603 2116800 35 (by decide +kernel))
    (fixed 1135963 2116800 10 (by decide +kernel))
    (fixed 1559323 2116800 40 (by decide +kernel))
    (fixed 1982683 2116800 210 (by decide +kernel))

theorem cover_47323_60480 : Cover 47323 60480 :=
  split7 47323 60480
    (fixed 47323 423360 56 (by decide +kernel))
    (fixed 107803 423360 21 (by decide +kernel))
    cover_168283_423360
    (fixed 228763 423360 56 (by decide +kernel))
    cover_289243_423360
    (fixed 349723 423360 28 (by decide +kernel))
    (varying 410203 423360 175801 181440
      [(2,0),(2,0),(1,0),(29299,30240),(2,0)]
      [(5,0),(2,0),(4,0),(697,720),(2,0),(2,0),(175,0),(1,0),(2789,2880),(2,0)] (by decide +kernel))

theorem cover_237403_302400 : Cover 237403 302400 :=
  split7 237403 302400
    (fixed 237403 2116800 28 (by decide +kernel))
    (varying 539803 2116800 92538 362880
      [(5,0),(1,0),(4,0),(1,0),(1284,5040),(2,0),(2,0),(2,0)]
      [(34,0),(36,0),(3,12),(30,0),(1,0),(10,0),(1,0),(2,0),(1,0),(5,0),(1,0),(990,3888),(1,0),(1,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 842203 2116800 28 (by decide +kernel))
    (fixed 1144603 2116800 21 (by decide +kernel))
    (fixed 1447003 2116800 168 (by decide +kernel))
    (fixed 1749403 2116800 21 (by decide +kernel))
    (fixed 2051803 2116800 42 (by decide +kernel))

theorem cover_55963_60480 : Cover 55963 60480 :=
  split5 55963 60480
    (fixed 55963 302400 10 (by decide +kernel))
    (varying 116443 302400 31052 80640
      [(3,0),(1,0),(2,0),(1,0),(969,2520),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(8,21),(41,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0),(2,0),(31,84),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 176923 302400 40 (by decide +kernel))
    cover_237403_302400
    (varying 297883 302400 79436 80640
      [(3,0),(1,0),(2,0),(1,0),(2481,2520),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(20,21),(1,0),(1,0),(1,0),(1,0),(1,0),(15,0),(2,0),(4,0),(5,0),(1,0),(81,84),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_4123_8640 : Cover 4123 8640 :=
  split7 4123 8640
    (excluded 4123 60480 7 (by decide +kernel))
    cover_12763_60480
    cover_21403_60480
    cover_30043_60480
    cover_38683_60480
    cover_47323_60480
    cover_55963_60480

theorem cover_5851_8640 : Cover 5851 8640 :=
  split2 5851 8640
    (extra 5851 17280 (point 5851 44 (by decide +kernel)) (varying 23131 17280 4819 3600
      [(4,0),(1,0),(3,0),(1,0),(963,720)]
      [(23,0),(25,0),(3,3),(1,0),(40,0),(2,0),(2,0),(4,0),(63,0),(4,3)] (by decide +kernel)))
    (fixed 14491 17280 16 (by decide +kernel))

theorem cover_7579_8640 : Cover 7579 8640 :=
  split5 7579 8640
    (fixed 7579 43200 5 (by decide +kernel))
    (fixed 16219 43200 15 (by decide +kernel))
    (fixed 24859 43200 10 (by decide +kernel))
    (varying 33499 43200 6700 8640
      [(4,0),(1,0),(6699,8640)]
      [(24,0),(1,0),(669,864),(99,0),(1,0),(669,864)] (by decide +kernel))
    (fixed 42139 43200 60 (by decide +kernel))

theorem cover_667_1728 : Cover 667 1728 :=
  split5 667 1728
    cover_667_8640
    (excluded 2395 8640 5 (by decide +kernel))
    cover_4123_8640
    cover_5851_8640
    cover_7579_8640

theorem cover_10171_43200 : Cover 10171 43200 :=
  split3 10171 43200
    (fixed 10171 129600 180 (by decide +kernel))
    (fixed 53371 129600 180 (by decide +kernel))
    (fixed 96571 129600 360 (by decide +kernel))

theorem cover_1531_8640 : Cover 1531 8640 :=
  split5 1531 8640
    (fixed 1531 43200 120 (by decide +kernel))
    cover_10171_43200
    (fixed 18811 43200 5 (by decide +kernel))
    (varying 27451 43200 16473 25920
      [(1,0),(1,0),(1,0),(1,0),(456,720),(1,0),(11,0)]
      [(2,0),(1,0),(3,0),(2,0),(14,24),(1,0),(4,0),(4,0),(28,0),(2,0),(1,0),(3,6),(7,0),(41,0)] (by decide +kernel))
    (varying 36091 43200 21655 25920
      [(1,0),(1,0),(1,0),(1,0),(3608,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(119,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(1924,2304)] (by decide +kernel))

theorem cover_3259_8640 : Cover 3259 8640 :=
  split5 3259 8640
    (fixed 3259 43200 10 (by decide +kernel))
    (varying 11899 43200 2380 8640
      [(4,0),(1,0),(2379,8640)]
      [(24,0),(1,0),(237,864),(99,0),(1,0),(237,864)] (by decide +kernel))
    (fixed 20539 43200 60 (by decide +kernel))
    (fixed 29179 43200 5 (by decide +kernel))
    (fixed 37819 43200 15 (by decide +kernel))

theorem cover_91387_172800 : Cover 91387 172800 :=
  split2 91387 172800
    (varying 91387 345600 51405 194400
      [(1,0),(1,0),(3,0),(1,0),(1,0),(1903,7200),(3,0)]
      [(3,0),(6,0),(4,0),(2,0),(1,0),(5,25),(1,0),(11,0),(2,0),(2,0),(668,0),(2,0),(6,25),(9,0)] (by decide +kernel))
    (fixed 264187 345600 96 (by decide +kernel))

theorem cover_4987_86400 : Cover 4987 86400 :=
  split2 4987 86400
    (varying 4987 172800 4979 172800
      [(1,0),(622,21600),(2,0),(1,0),(2,0)]
      [(1,0),(310,10800),(1,0),(15,0),(19,675),(2,0),(2,0),(16,0),(1,0),(2,0)] (by decide +kernel))
    cover_91387_172800

theorem cover_48187_604800 : Cover 48187 604800 :=
  split7 48187 604800
    (fixed 48187 4233600 56 (by decide +kernel))
    (fixed 652987 4233600 14 (by decide +kernel))
    (fixed 1257787 4233600 7 (by decide +kernel))
    (fixed 1862587 4233600 105 (by decide +kernel))
    (fixed 2467387 4233600 56 (by decide +kernel))
    (fixed 3072187 4233600 7 (by decide +kernel))
    (fixed 3676987 4233600 28 (by decide +kernel))

theorem cover_134587_604800 : Cover 134587 604800 :=
  split7 134587 604800
    (fixed 134587 4233600 140 (by decide +kernel))
    (fixed 739387 4233600 42 (by decide +kernel))
    (fixed 1344187 4233600 840 (by decide +kernel))
    (fixed 1948987 4233600 21 (by decide +kernel))
    (fixed 2553787 4233600 21 (by decide +kernel))
    (fixed 3158587 4233600 28 (by decide +kernel))
    (fixed 3763387 4233600 28 (by decide +kernel))

theorem cover_220987_604800 : Cover 220987 604800 :=
  split7 220987 604800
    (fixed 220987 4233600 21 (by decide +kernel))
    (fixed 825787 4233600 56 (by decide +kernel))
    (fixed 1430587 4233600 28 (by decide +kernel))
    (fixed 2035387 4233600 70 (by decide +kernel))
    (fixed 2640187 4233600 7 (by decide +kernel))
    (fixed 3244987 4233600 14 (by decide +kernel))
    (fixed 3849787 4233600 168 (by decide +kernel))

theorem cover_307387_604800 : Cover 307387 604800 :=
  split7 307387 604800
    (fixed 307387 4233600 28 (by decide +kernel))
    (fixed 912187 4233600 21 (by decide +kernel))
    (fixed 1516987 4233600 420 (by decide +kernel))
    (fixed 2121787 4233600 56 (by decide +kernel))
    (fixed 2726587 4233600 56 (by decide +kernel))
    (fixed 3331387 4233600 70 (by decide +kernel))
    (fixed 3936187 4233600 35 (by decide +kernel))

theorem cover_393787_604800 : Cover 393787 604800 :=
  split7 393787 604800
    (fixed 393787 4233600 42 (by decide +kernel))
    (fixed 998587 4233600 84 (by decide +kernel))
    (fixed 1603387 4233600 7 (by decide +kernel))
    (fixed 2208187 4233600 70 (by decide +kernel))
    (fixed 2812987 4233600 21 (by decide +kernel))
    (fixed 3417787 4233600 21 (by decide +kernel))
    (fixed 4022587 4233600 35 (by decide +kernel))

theorem cover_480187_604800 : Cover 480187 604800 :=
  split7 480187 604800
    (fixed 480187 4233600 560 (by decide +kernel))
    (fixed 1084987 4233600 84 (by decide +kernel))
    (fixed 1689787 4233600 7 (by decide +kernel))
    (fixed 2294587 4233600 28 (by decide +kernel))
    (fixed 2899387 4233600 28 (by decide +kernel))
    (fixed 3504187 4233600 420 (by decide +kernel))
    (fixed 4108987 4233600 560 (by decide +kernel))

theorem cover_48187_86400 : Cover 48187 86400 :=
  split7 48187 86400
    cover_48187_604800
    cover_134587_604800
    cover_220987_604800
    cover_307387_604800
    cover_393787_604800
    cover_480187_604800
    (excluded 566587 604800 7 (by decide +kernel))

theorem cover_4987_43200 : Cover 4987 43200 :=
  split2 4987 43200
    cover_4987_86400
    cover_48187_86400

theorem cover_4987_8640 : Cover 4987 8640 :=
  split5 4987 8640
    cover_4987_43200
    (fixed 13627 43200 15 (by decide +kernel))
    (fixed 22267 43200 5 (by decide +kernel))
    (fixed 30907 43200 60 (by decide +kernel))
    (fixed 39547 43200 15 (by decide +kernel))

theorem cover_8443_172800 : Cover 8443 172800 :=
  split2 8443 172800
    (extra 8443 345600 (point 8443 13 (by decide +kernel)) (varying 354043 345600 199149 194400
      [(1,0),(1,0),(3,0),(1,0),(1,0),(7375,7200),(3,0)]
      [(3,0),(6,0),(4,0),(2,0),(1,0),(24,25),(1,0),(11,0),(2,0),(2,0),(668,0),(2,0),(25,25),(9,0)] (by decide +kernel)))
    (fixed 181243 345600 96 (by decide +kernel))

theorem cover_8443_86400 : Cover 8443 86400 :=
  split2 8443 86400
    cover_8443_172800
    (varying 94843 172800 94835 172800
      [(1,0),(11854,21600),(2,0),(1,0),(2,0)]
      [(1,0),(5926,10800),(1,0),(15,0),(370,675),(2,0),(2,0),(16,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_8443_43200 : Cover 8443 43200 :=
  split2 8443 43200
    cover_8443_86400
    (fixed 51643 86400 80 (by decide +kernel))

theorem cover_17083_216000 : Cover 17083 216000 :=
  split2 17083 216000
    (extra 17083 432000 (point 17083 17 (by decide +kernel)) (varying 449083 432000 168408 162000
      [(2,0),(1,0),(1,0),(1,0),(3741,3600),(1,0),(2,0),(1,0),(3,0)]
      [(7,0),(9,0),(77,75),(1,0),(5,0),(1,0),(16,0),(1,0),(5,0),(4,0),(1,0),(27,27),(3,0),(1,0),(4,0),(1,0),(3,0),(4,0)] (by decide +kernel)))
    (varying 233083 432000 87408 162000
      [(2,0),(1,0),(1,0),(1,0),(1941,3600),(1,0),(2,0),(1,0),(3,0)]
      [(7,0),(9,0),(40,75),(2,0),(1,0),(4,0),(4,0),(4,0),(1,0),(3,0),(3,0),(14,27),(3,0),(1,0),(4,0),(1,0),(3,0),(4,0)] (by decide +kernel))

theorem cover_17083_43200 : Cover 17083 43200 :=
  split5 17083 43200
    cover_17083_216000
    (varying 60283 216000 60263 216000
      [(1,0),(3013,10800),(6,0),(1,0),(2,0)]
      [(1,0),(1506,5400),(3,0),(13,0),(14,54),(1,0),(147,0),(6,0),(1,0),(3,0)] (by decide +kernel))
    (varying 103483 216000 51744 108000
      [(1,0),(1,0),(10347,21600),(1,0),(4,0)]
      [(3,0),(1,0),(2586,5400),(3,0),(1,0),(4,0),(4,0),(103,216),(4,0),(31,0)] (by decide +kernel))
    (varying 146683 216000 24448 36000
      [(5,0),(1,0),(4888,7200),(1,0),(1,0),(2,0)]
      [(35,0),(1,0),(406,600),(2,0),(8,0),(1,0),(37,0),(16,24),(3,0),(1,0),(2,0),(11,0)] (by decide +kernel))
    (varying 189883 216000 189878 216000
      [(1,0),(37975,43200),(1,0),(1,0),(2,0)]
      [(1,0),(18987,21600),(1,0),(1,0),(4,0),(2,0),(759,864),(13,0),(1,0),(8,0)] (by decide +kernel))

theorem cover_43003_302400 : Cover 43003 302400 :=
  split7 43003 302400
    (fixed 43003 2116800 210 (by decide +kernel))
    (varying 345403 2116800 88818 544320
      [(3,0),(1,0),(7,0),(1,0),(3288,20160),(1,0),(2,0)]
      [(15,0),(8,0),(9,0),(1,0),(4,32),(3,0),(8,0),(5,0),(2,0),(1411,0),(1,0),(4,32),(4,0),(2,0)] (by decide +kernel))
    (fixed 647803 2116800 42 (by decide +kernel))
    (fixed 950203 2116800 21 (by decide +kernel))
    (fixed 1252603 2116800 70 (by decide +kernel))
    (fixed 1555003 2116800 21 (by decide +kernel))
    (fixed 1857403 2116800 7 (by decide +kernel))

theorem cover_86203_302400 : Cover 86203 302400 :=
  split7 86203 302400
    (fixed 86203 2116800 21 (by decide +kernel))
    (fixed 388603 2116800 168 (by decide +kernel))
    (fixed 691003 2116800 21 (by decide +kernel))
    (fixed 993403 2116800 42 (by decide +kernel))
    (fixed 1295803 2116800 28 (by decide +kernel))
    (varying 1598203 2116800 913260 1209600
      [(1,0),(1,0),(2,0),(1,0),(28538,37800),(1,0),(1,0),(1,0),(2,0)]
      [(3,0),(16,0),(509,675),(1,0),(1,0),(3,0),(10,0),(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(2037,2700),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 1900603 2116800 28 (by decide +kernel))

theorem cover_129403_302400 : Cover 129403 302400 :=
  split7 129403 302400
    (fixed 129403 2116800 140 (by decide +kernel))
    (fixed 431803 2116800 28 (by decide +kernel))
    (fixed 734203 2116800 140 (by decide +kernel))
    (fixed 1036603 2116800 28 (by decide +kernel))
    (fixed 1339003 2116800 84 (by decide +kernel))
    (fixed 1641403 2116800 420 (by decide +kernel))
    (fixed 1943803 2116800 7 (by decide +kernel))

theorem cover_172603_302400 : Cover 172603 302400 :=
  split3 172603 302400
    (fixed 172603 907200 180 (by decide +kernel))
    (varying 475003 907200 369447 705600
      [(1,0),(3,0),(1,0),(1,0),(26388,50400),(2,0)]
      [(1,0),(1,0),(1,0),(1,0),(7,0),(2,0),(208,400),(1,0),(30,0),(127,0),(1,0),(3350,6400)] (by decide +kernel))
    (fixed 777403 907200 90 (by decide +kernel))

theorem cover_259003_302400 : Cover 259003 302400 :=
  split7 259003 302400
    (fixed 259003 2116800 56 (by decide +kernel))
    (fixed 561403 2116800 28 (by decide +kernel))
    (fixed 863803 2116800 56 (by decide +kernel))
    (fixed 1166203 2116800 21 (by decide +kernel))
    (varying 1468603 2116800 629401 907200
      [(2,0),(2,0),(1,0),(104899,151200),(2,0)]
      [(5,0),(2,0),(4,0),(2497,3600),(2,0),(2,0),(175,0),(1,0),(9989,14400),(2,0)] (by decide +kernel))
    (fixed 1771003 2116800 35 (by decide +kernel))
    (varying 2073403 2116800 789868 806400
      [(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(24682,25200),(1,0),(3,0)]
      [(6,0),(1,0),(8,0),(7,0),(73,75),(3,0),(9,0),(3,0),(4,0),(7,0),(3,0),(1,0),(1,0),(1,0),(3,0),(73,75),(5,0),(3,0)] (by decide +kernel))

theorem cover_302203_302400 : Cover 302203 302400 :=
  split7 302203 302400
    (fixed 302203 2116800 56 (by decide +kernel))
    (fixed 604603 2116800 56 (by decide +kernel))
    (fixed 907003 2116800 14 (by decide +kernel))
    (fixed 1209403 2116800 7 (by decide +kernel))
    (fixed 1511803 2116800 7 (by decide +kernel))
    (fixed 1814203 2116800 28 (by decide +kernel))
    (varying 2116603 2116800 302372 302400
      [(6,0),(1,0),(302371,302400)]
      [(48,0),(1,0),(21597,21600),(195,0),(1,0),(21597,21600)] (by decide +kernel))

theorem cover_43003_43200 : Cover 43003 43200 :=
  split7 43003 43200
    cover_43003_302400
    cover_86203_302400
    cover_129403_302400
    cover_172603_302400
    (excluded 215803 302400 7 (by decide +kernel))
    cover_259003_302400
    cover_302203_302400

theorem cover_8443_8640 : Cover 8443 8640 :=
  split5 8443 8640
    cover_8443_43200
    cover_17083_43200
    (fixed 25723 43200 40 (by decide +kernel))
    (fixed 34363 43200 10 (by decide +kernel))
    cover_43003_43200

theorem cover_1531_1728 : Cover 1531 1728 :=
  split5 1531 1728
    cover_1531_8640
    cover_3259_8640
    cover_4987_8640
    (excluded 6715 8640 5 (by decide +kernel))
    cover_8443_8640

theorem cover_667_864 : Cover 667 864 :=
  split2 667 864
    cover_667_1728
    cover_1531_1728

theorem cover_28603_777600 : Cover 28603 777600 :=
  split3 28603 777600
    (fixed 28603 2332800 270 (by decide +kernel))
    (fixed 806203 2332800 54 (by decide +kernel))
    (fixed 1583803 2332800 135 (by decide +kernel))

theorem cover_287803_777600 : Cover 287803 777600 :=
  split3 287803 777600
    (varying 287803 2332800 115114 933120
      [(2,0),(1,0),(1,0),(1598,12960),(3,0),(3,0),(1,0),(2,0)]
      [(6,0),(3,0),(1,0),(79,648),(5,0),(3,0),(13,0),(1,0),(2,0),(1,0),(15,128),(21,0),(1,0),(12,0),(3,0),(3,0)] (by decide +kernel))
    (fixed 1065403 2332800 2160 (by decide +kernel))
    (varying 1843003 2332800 921497 1166400
      [(2,0),(102388,129600),(1,0),(1,0),(4,0)]
      [(4,0),(25597,32400),(13,0),(11,0),(315,400),(1,0),(12,0),(3,0),(1,0),(13,0)] (by decide +kernel))

theorem cover_547003_777600 : Cover 547003 777600 :=
  split3 547003 777600
    (fixed 547003 2332800 540 (by decide +kernel))
    (varying 1324603 2332800 264917 466560
      [(5,0),(14717,25920),(1,0),(1,0),(1,0),(1,0),(3,0)]
      [(25,0),(1471,2592),(1,0),(3,0),(55,0),(1,0),(289,512),(1,0),(2,0),(1,0),(4,0),(2,0),(5,0),(3,0)] (by decide +kernel))
    (fixed 2102203 2332800 216 (by decide +kernel))

theorem cover_28603_259200 : Cover 28603 259200 :=
  split3 28603 259200
    cover_28603_777600
    cover_287803_777600
    cover_547003_777600

theorem cover_115003_518400 : Cover 115003 518400 :=
  split2 115003 518400
    (fixed 115003 1036800 160 (by decide +kernel))
    (fixed 633403 1036800 1440 (by decide +kernel))

theorem cover_115003_259200 : Cover 115003 259200 :=
  split2 115003 259200
    cover_115003_518400
    (varying 374203 518400 374195 518400
      [(1,0),(46774,64800),(2,0),(1,0),(2,0)]
      [(1,0),(23386,32400),(1,0),(15,0),(1461,2025),(1,0),(1,0),(1,0),(7,0),(11,0)] (by decide +kernel))

theorem cover_28603_86400 : Cover 28603 86400 :=
  split3 28603 86400
    cover_28603_259200
    cover_115003_259200
    (fixed 201403 259200 9 (by decide +kernel))

theorem cover_28603_43200 : Cover 28603 43200 :=
  split2 28603 43200
    cover_28603_86400
    (fixed 71803 86400 80 (by decide +kernel))

theorem cover_37243_302400 : Cover 37243 302400 :=
  split7 37243 302400
    (fixed 37243 2116800 21 (by decide +kernel))
    (fixed 339643 2116800 35 (by decide +kernel))
    (fixed 642043 2116800 840 (by decide +kernel))
    (varying 944443 2116800 359788 806400
      [(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(11242,25200),(1,0),(3,0)]
      [(6,0),(1,0),(8,0),(7,0),(33,75),(3,0),(9,0),(3,0),(4,0),(7,0),(3,0),(1,0),(1,0),(1,0),(3,0),(33,75),(5,0),(3,0)] (by decide +kernel))
    (fixed 1246843 2116800 56 (by decide +kernel))
    (fixed 1549243 2116800 28 (by decide +kernel))
    (fixed 1851643 2116800 56 (by decide +kernel))

theorem cover_80443_302400 : Cover 80443 302400 :=
  split7 80443 302400
    (fixed 80443 2116800 7 (by decide +kernel))
    (fixed 382843 2116800 7 (by decide +kernel))
    (fixed 685243 2116800 28 (by decide +kernel))
    (fixed 987643 2116800 105 (by decide +kernel))
    (fixed 1290043 2116800 56 (by decide +kernel))
    (fixed 1592443 2116800 56 (by decide +kernel))
    (fixed 1894843 2116800 14 (by decide +kernel))

theorem cover_123643_302400 : Cover 123643 302400 :=
  split7 123643 302400
    (fixed 123643 2116800 84 (by decide +kernel))
    (fixed 426043 2116800 21 (by decide +kernel))
    (fixed 728443 2116800 7 (by decide +kernel))
    (fixed 1030843 2116800 35 (by decide +kernel))
    (fixed 1333243 2116800 210 (by decide +kernel))
    (fixed 1635643 2116800 42 (by decide +kernel))
    (fixed 1938043 2116800 21 (by decide +kernel))

theorem cover_166843_302400 : Cover 166843 302400 :=
  split7 166843 302400
    (fixed 166843 2116800 28 (by decide +kernel))
    (fixed 469243 2116800 105 (by decide +kernel))
    (fixed 771643 2116800 28 (by decide +kernel))
    (fixed 1074043 2116800 21 (by decide +kernel))
    (fixed 1376443 2116800 168 (by decide +kernel))
    (fixed 1678843 2116800 21 (by decide +kernel))
    (fixed 1981243 2116800 42 (by decide +kernel))

theorem cover_512443_2116800 : Cover 512443 2116800 :=
  split3 512443 2116800
    (fixed 512443 6350400 9 (by decide +kernel))
    (fixed 2629243 6350400 2520 (by decide +kernel))
    (fixed 4746043 6350400 504 (by decide +kernel))

theorem cover_1722043_2116800 : Cover 1722043 2116800 :=
  split3 1722043 2116800
    (fixed 1722043 6350400 315 (by decide +kernel))
    (fixed 3838843 6350400 1260 (by decide +kernel))
    (fixed 5955643 6350400 9 (by decide +kernel))

theorem cover_210043_302400 : Cover 210043 302400 :=
  split7 210043 302400
    (fixed 210043 2116800 84 (by decide +kernel))
    cover_512443_2116800
    (fixed 814843 2116800 7 (by decide +kernel))
    (varying 1117243 2116800 478818 907200
      [(2,0),(2,0),(1,0),(53201,100800),(3,0)]
      [(5,0),(2,0),(4,0),(1266,2400),(2,0),(28,0),(1,0),(9,0),(11400,21600),(3,0)] (by decide +kernel))
    (fixed 1419643 2116800 28 (by decide +kernel))
    cover_1722043_2116800
    (fixed 2024443 2116800 28 (by decide +kernel))

theorem cover_253243_302400 : Cover 253243 302400 :=
  split7 253243 302400
    (fixed 253243 2116800 14 (by decide +kernel))
    (fixed 555643 2116800 28 (by decide +kernel))
    (fixed 858043 2116800 70 (by decide +kernel))
    (fixed 1160443 2116800 35 (by decide +kernel))
    (fixed 1462843 2116800 21 (by decide +kernel))
    (fixed 1765243 2116800 7 (by decide +kernel))
    (fixed 2067643 2116800 56 (by decide +kernel))

theorem cover_37243_43200 : Cover 37243 43200 :=
  split7 37243 43200
    cover_37243_302400
    cover_80443_302400
    cover_123643_302400
    cover_166843_302400
    cover_210043_302400
    cover_253243_302400
    (excluded 296443 302400 7 (by decide +kernel))

theorem cover_2683_8640 : Cover 2683 8640 :=
  split5 2683 8640
    (extra 2683 43200 (point 2683 13 (by decide +kernel)) (varying 45883 43200 18352 17280
      [(2,0),(1,0),(1,0),(1528,1440),(1,0),(5,0)]
      [(6,0),(3,0),(1,0),(75,72),(1,0),(2,0),(2,0),(171,0),(8,8),(2,0),(26,0),(2,0)] (by decide +kernel)))
    (fixed 11323 43200 40 (by decide +kernel))
    (fixed 19963 43200 10 (by decide +kernel))
    cover_28603_43200
    cover_37243_43200

theorem cover_427771_518400 : Cover 427771 518400 :=
  split2 427771 518400
    (fixed 427771 1036800 1440 (by decide +kernel))
    (fixed 946171 1036800 96 (by decide +kernel))

theorem cover_168571_259200 : Cover 168571 259200 :=
  split2 168571 259200
    (varying 168571 518400 168563 518400
      [(1,0),(21070,64800),(2,0),(1,0),(2,0)]
      [(1,0),(10534,32400),(1,0),(15,0),(658,2025),(2,0),(2,0),(16,0),(1,0),(2,0)] (by decide +kernel))
    cover_427771_518400

theorem cover_254971_777600 : Cover 254971 777600 :=
  split3 254971 777600
    (fixed 254971 2332800 216 (by decide +kernel))
    (varying 1032571 2332800 619539 1399680
      [(1,0),(1,0),(2,0),(11472,25920),(1,0),(1,0),(1,0),(1,0),(3,0)]
      [(2,0),(1,0),(3,0),(1,0),(1,0),(381,864),(1,0),(6,0),(1,0),(83,0),(1,0),(1,0),(169,384),(2,0),(7,0),(10,0),(1,0),(2,0)] (by decide +kernel))
    (fixed 1810171 2332800 27 (by decide +kernel))

theorem cover_514171_777600 : Cover 514171 777600 :=
  split3 514171 777600
    (fixed 514171 2332800 432 (by decide +kernel))
    (fixed 1291771 2332800 27 (by decide +kernel))
    (fixed 2069371 2332800 135 (by decide +kernel))

theorem cover_773371_777600 : Cover 773371 777600 :=
  split3 773371 777600
    (fixed 773371 2332800 108 (by decide +kernel))
    (varying 1550971 2332800 1550935 2332800
      [(1,0),(43081,64800),(1,0),(1,0),(8,0),(2,0)]
      [(1,0),(21540,32400),(1,0),(1,0),(17,0),(2,0),(65,100),(1,0),(665,0),(1,0),(1,0),(17,0)] (by decide +kernel))
    (fixed 2328571 2332800 270 (by decide +kernel))

theorem cover_254971_259200 : Cover 254971 259200 :=
  split3 254971 259200
    cover_254971_777600
    cover_514171_777600
    cover_773371_777600

theorem cover_82171_86400 : Cover 82171 86400 :=
  split3 82171 86400
    (fixed 82171 259200 9 (by decide +kernel))
    cover_168571_259200
    cover_254971_259200

theorem cover_38971_43200 : Cover 38971 43200 :=
  split2 38971 43200
    (fixed 38971 86400 80 (by decide +kernel))
    cover_82171_86400

theorem cover_4411_8640 : Cover 4411 8640 :=
  split5 4411 8640
    (fixed 4411 43200 5 (by decide +kernel))
    (varying 13051 43200 7833 25920
      [(1,0),(1,0),(1,0),(1,0),(216,720),(1,0),(11,0)]
      [(2,0),(1,0),(3,0),(2,0),(6,24),(1,0),(4,0),(4,0),(28,0),(2,0),(1,0),(1,6),(7,0),(41,0)] (by decide +kernel))
    (varying 21691 43200 13015 25920
      [(1,0),(1,0),(1,0),(1,0),(2168,4320),(2,0)]
      [(2,0),(1,0),(3,0),(2,0),(71,144),(1,0),(6,0),(3,0),(1,0),(6,0),(1,0),(1156,2304)] (by decide +kernel))
    (fixed 30331 43200 120 (by decide +kernel))
    cover_38971_43200

theorem cover_6139_8640 : Cover 6139 8640 :=
  split5 6139 8640
    (fixed 6139 43200 60 (by decide +kernel))
    (fixed 14779 43200 5 (by decide +kernel))
    (fixed 23419 43200 15 (by decide +kernel))
    (fixed 32059 43200 10 (by decide +kernel))
    (varying 40699 43200 8140 8640
      [(4,0),(1,0),(8139,8640)]
      [(24,0),(1,0),(813,864),(99,0),(1,0),(813,864)] (by decide +kernel))

theorem cover_33787_302400 : Cover 33787 302400 :=
  split7 33787 302400
    (fixed 33787 2116800 42 (by decide +kernel))
    (fixed 336187 2116800 28 (by decide +kernel))
    (fixed 638587 2116800 840 (by decide +kernel))
    (fixed 940987 2116800 28 (by decide +kernel))
    (fixed 1243387 2116800 21 (by decide +kernel))
    (fixed 1545787 2116800 140 (by decide +kernel))
    (fixed 1848187 2116800 21 (by decide +kernel))

theorem cover_1891387_2116800 : Cover 1891387 2116800 :=
  split3 1891387 2116800
    (fixed 1891387 6350400 9 (by decide +kernel))
    (fixed 4008187 6350400 315 (by decide +kernel))
    (fixed 6124987 6350400 1260 (by decide +kernel))

theorem cover_76987_302400 : Cover 76987 302400 :=
  split7 76987 302400
    (fixed 76987 2116800 28 (by decide +kernel))
    (fixed 379387 2116800 84 (by decide +kernel))
    (fixed 681787 2116800 420 (by decide +kernel))
    (fixed 984187 2116800 7 (by decide +kernel))
    (varying 1286587 2116800 551394 907200
      [(2,0),(2,0),(1,0),(61265,100800),(3,0)]
      [(5,0),(2,0),(4,0),(1458,2400),(2,0),(28,0),(1,0),(9,0),(13128,21600),(3,0)] (by decide +kernel))
    (fixed 1588987 2116800 28 (by decide +kernel))
    cover_1891387_2116800

theorem cover_120187_302400 : Cover 120187 302400 :=
  split7 120187 302400
    (fixed 120187 2116800 56 (by decide +kernel))
    (fixed 422587 2116800 14 (by decide +kernel))
    (fixed 724987 2116800 28 (by decide +kernel))
    (fixed 1027387 2116800 168 (by decide +kernel))
    (fixed 1329787 2116800 70 (by decide +kernel))
    (fixed 1632187 2116800 21 (by decide +kernel))
    (fixed 1934587 2116800 7 (by decide +kernel))

theorem cover_206587_302400 : Cover 206587 302400 :=
  split7 206587 302400
    (fixed 206587 2116800 21 (by decide +kernel))
    (fixed 508987 2116800 70 (by decide +kernel))
    (fixed 811387 2116800 420 (by decide +kernel))
    (fixed 1113787 2116800 35 (by decide +kernel))
    (fixed 1416187 2116800 56 (by decide +kernel))
    (fixed 1718587 2116800 28 (by decide +kernel))
    (fixed 2020987 2116800 56 (by decide +kernel))

theorem cover_249787_302400 : Cover 249787 302400 :=
  split7 249787 302400
    (fixed 249787 2116800 7 (by decide +kernel))
    (fixed 552187 2116800 7 (by decide +kernel))
    (fixed 854587 2116800 28 (by decide +kernel))
    (fixed 1156987 2116800 105 (by decide +kernel))
    (fixed 1459387 2116800 56 (by decide +kernel))
    (fixed 1761787 2116800 56 (by decide +kernel))
    (fixed 2064187 2116800 14 (by decide +kernel))

theorem cover_292987_302400 : Cover 292987 302400 :=
  split7 292987 302400
    (fixed 292987 2116800 84 (by decide +kernel))
    (fixed 595387 2116800 21 (by decide +kernel))
    (fixed 897787 2116800 7 (by decide +kernel))
    (fixed 1200187 2116800 35 (by decide +kernel))
    (fixed 1502587 2116800 70 (by decide +kernel))
    (fixed 1804987 2116800 42 (by decide +kernel))
    (fixed 2107387 2116800 21 (by decide +kernel))

theorem cover_33787_43200 : Cover 33787 43200 :=
  split7 33787 43200
    cover_33787_302400
    cover_76987_302400
    cover_120187_302400
    (excluded 163387 302400 7 (by decide +kernel))
    cover_206587_302400
    cover_249787_302400
    cover_292987_302400

theorem cover_7867_8640 : Cover 7867 8640 :=
  split5 7867 8640
    (fixed 7867 43200 5 (by decide +kernel))
    (fixed 16507 43200 60 (by decide +kernel))
    (fixed 25147 43200 15 (by decide +kernel))
    cover_33787_43200
    (fixed 42427 43200 15 (by decide +kernel))

theorem cover_955_1728 : Cover 955 1728 :=
  split5 955 1728
    (excluded 955 8640 5 (by decide +kernel))
    cover_2683_8640
    cover_4411_8640
    cover_6139_8640
    cover_7867_8640

theorem cover_1819_8640 : Cover 1819 8640 :=
  split5 1819 8640
    (fixed 1819 43200 15 (by decide +kernel))
    (fixed 10459 43200 10 (by decide +kernel))
    (varying 19099 43200 3820 8640
      [(4,0),(1,0),(3819,8640)]
      [(24,0),(1,0),(381,864),(99,0),(1,0),(381,864)] (by decide +kernel))
    (fixed 27739 43200 60 (by decide +kernel))
    (fixed 36379 43200 5 (by decide +kernel))

theorem cover_55387_604800 : Cover 55387 604800 :=
  split7 55387 604800
    (fixed 55387 4233600 35 (by decide +kernel))
    (fixed 660187 4233600 28 (by decide +kernel))
    (fixed 1264987 4233600 21 (by decide +kernel))
    (fixed 1869787 4233600 420 (by decide +kernel))
    (fixed 2474587 4233600 56 (by decide +kernel))
    (fixed 3079387 4233600 56 (by decide +kernel))
    (fixed 3684187 4233600 70 (by decide +kernel))

theorem cover_141787_604800 : Cover 141787 604800 :=
  split7 141787 604800
    (fixed 141787 4233600 35 (by decide +kernel))
    (fixed 746587 4233600 42 (by decide +kernel))
    (fixed 1351387 4233600 84 (by decide +kernel))
    (fixed 1956187 4233600 7 (by decide +kernel))
    (fixed 2560987 4233600 70 (by decide +kernel))
    (fixed 3165787 4233600 21 (by decide +kernel))
    (fixed 3770587 4233600 21 (by decide +kernel))

theorem cover_228187_604800 : Cover 228187 604800 :=
  split7 228187 604800
    (fixed 228187 4233600 336 (by decide +kernel))
    (fixed 832987 4233600 560 (by decide +kernel))
    (fixed 1437787 4233600 84 (by decide +kernel))
    (fixed 2042587 4233600 7 (by decide +kernel))
    (fixed 2647387 4233600 28 (by decide +kernel))
    (fixed 3252187 4233600 28 (by decide +kernel))
    (fixed 3856987 4233600 420 (by decide +kernel))

theorem cover_400987_604800 : Cover 400987 604800 :=
  split7 400987 604800
    (fixed 400987 4233600 56 (by decide +kernel))
    (fixed 1005787 4233600 14 (by decide +kernel))
    (fixed 1610587 4233600 7 (by decide +kernel))
    (fixed 2215387 4233600 105 (by decide +kernel))
    (fixed 2820187 4233600 56 (by decide +kernel))
    (fixed 3424987 4233600 7 (by decide +kernel))
    (fixed 4029787 4233600 28 (by decide +kernel))

theorem cover_487387_604800 : Cover 487387 604800 :=
  split7 487387 604800
    (fixed 487387 4233600 140 (by decide +kernel))
    (fixed 1092187 4233600 42 (by decide +kernel))
    (fixed 1696987 4233600 840 (by decide +kernel))
    (fixed 2301787 4233600 21 (by decide +kernel))
    (fixed 2906587 4233600 21 (by decide +kernel))
    (fixed 3511387 4233600 28 (by decide +kernel))
    (fixed 4116187 4233600 28 (by decide +kernel))

theorem cover_573787_604800 : Cover 573787 604800 :=
  split7 573787 604800
    (fixed 573787 4233600 21 (by decide +kernel))
    (fixed 1178587 4233600 56 (by decide +kernel))
    (fixed 1783387 4233600 28 (by decide +kernel))
    (fixed 2388187 4233600 70 (by decide +kernel))
    (fixed 2992987 4233600 7 (by decide +kernel))
    (fixed 3597787 4233600 14 (by decide +kernel))
    (fixed 4202587 4233600 168 (by decide +kernel))

theorem cover_55387_86400 : Cover 55387 86400 :=
  split7 55387 86400
    cover_55387_604800
    cover_141787_604800
    cover_228187_604800
    (excluded 314587 604800 7 (by decide +kernel))
    cover_400987_604800
    cover_487387_604800
    cover_573787_604800

theorem cover_12187_43200 : Cover 12187 43200 :=
  split2 12187 43200
    (fixed 12187 86400 16 (by decide +kernel))
    cover_55387_86400

theorem cover_3547_8640 : Cover 3547 8640 :=
  split5 3547 8640
    (fixed 3547 43200 15 (by decide +kernel))
    cover_12187_43200
    (fixed 20827 43200 15 (by decide +kernel))
    (fixed 29467 43200 5 (by decide +kernel))
    (fixed 38107 43200 60 (by decide +kernel))

theorem cover_7003_604800 : Cover 7003 604800 :=
  split7 7003 604800
    (fixed 7003 4233600 35 (by decide +kernel))
    (fixed 611803 4233600 56 (by decide +kernel))
    (fixed 1216603 4233600 56 (by decide +kernel))
    (fixed 1821403 4233600 336 (by decide +kernel))
    (fixed 2426203 4233600 112 (by decide +kernel))
    (fixed 3031003 4233600 28 (by decide +kernel))
    (fixed 3635803 4233600 21 (by decide +kernel))

theorem cover_7003_302400 : Cover 7003 302400 :=
  split2 7003 302400
    cover_7003_604800
    (fixed 309403 604800 16 (by decide +kernel))

theorem cover_50203_302400 : Cover 50203 302400 :=
  split7 50203 302400
    (fixed 50203 2116800 28 (by decide +kernel))
    (varying 352603 2116800 50372 302400
      [(6,0),(1,0),(50371,302400)]
      [(48,0),(1,0),(3597,21600),(195,0),(1,0),(3597,21600)] (by decide +kernel))
    (fixed 655003 2116800 56 (by decide +kernel))
    (fixed 957403 2116800 56 (by decide +kernel))
    (fixed 1259803 2116800 14 (by decide +kernel))
    (fixed 1562203 2116800 7 (by decide +kernel))
    (fixed 1864603 2116800 7 (by decide +kernel))

theorem cover_698203_1512000 : Cover 698203 1512000 :=
  split2 698203 1512000
    (varying 698203 3024000 261828 1134000
      [(2,0),(1,0),(1,0),(1,0),(5817,25200),(1,0),(2,0),(1,0),(3,0)]
      [(7,0),(9,0),(121,525),(9,0),(2,0),(3,0),(2,0),(1,0),(17,0),(43,189),(1,0),(1,0),(2,0),(1,0),(1,0),(2,0),(1,0),(8,0)] (by decide +kernel))
    (fixed 2210203 3024000 16 (by decide +kernel))

theorem cover_1000603_1512000 : Cover 1000603 1512000 :=
  split7 1000603 1512000
    (fixed 1000603 10584000 42 (by decide +kernel))
    (fixed 2512603 10584000 210 (by decide +kernel))
    (fixed 4024603 10584000 21 (by decide +kernel))
    (fixed 5536603 10584000 21 (by decide +kernel))
    (varying 7048603 10584000 335648 504000
      [(20,0),(1,0),(67128,100800),(1,0),(1,0),(2,0)]
      [(440,0),(1,0),(1597,2400),(3,0),(12,0),(13,0),(1,0),(15,0),(1,0),(62,96),(1,0),(124,0)] (by decide +kernel))
    (fixed 8560603 10584000 7 (by decide +kernel))
    (fixed 10072603 10584000 70 (by decide +kernel))

theorem cover_1303003_1512000 : Cover 1303003 1512000 :=
  split2 1303003 1512000
    (varying 1303003 3024000 488628 1134000
      [(2,0),(1,0),(1,0),(1,0),(10857,25200),(1,0),(2,0),(1,0),(3,0)]
      [(7,0),(9,0),(226,525),(9,0),(2,0),(3,0),(2,0),(1,0),(17,0),(81,189),(2,0),(1,0),(1,0),(1,0),(1,0),(1,0),(5,0),(3,0)] (by decide +kernel))
    (fixed 2815003 3024000 16 (by decide +kernel))

theorem cover_93403_302400 : Cover 93403 302400 :=
  split5 93403 302400
    (varying 93403 1512000 93393 1512000
      [(1,0),(9339,151200),(3,0),(3,0)]
      [(1,0),(4669,75600),(2,0),(2,0),(2988,48384),(2,0),(1,0),(41,0)] (by decide +kernel))
    (varying 395803 1512000 395798 1512000
      [(1,0),(79159,302400),(1,0),(1,0),(2,0)]
      [(1,0),(39579,151200),(1,0),(1,0),(4,0),(2,0),(1582,6048),(1,0),(3,0),(31,0)] (by decide +kernel))
    cover_698203_1512000
    cover_1000603_1512000
    cover_1303003_1512000

theorem cover_136603_302400 : Cover 136603 302400 :=
  split7 136603 302400
    (fixed 136603 2116800 28 (by decide +kernel))
    (fixed 439003 2116800 21 (by decide +kernel))
    (fixed 741403 2116800 168 (by decide +kernel))
    (fixed 1043803 2116800 21 (by decide +kernel))
    (fixed 1346203 2116800 42 (by decide +kernel))
    (fixed 1648603 2116800 28 (by decide +kernel))
    (varying 1951003 2116800 334458 362880
      [(5,0),(1,0),(4,0),(1,0),(4644,5040),(2,0),(2,0),(2,0)]
      [(34,0),(36,0),(11,12),(30,0),(1,0),(10,0),(1,0),(2,0),(1,0),(5,0),(1,0),(3582,3888),(1,0),(1,0),(1,0),(2,0)] (by decide +kernel))

theorem cover_179803_302400 : Cover 179803 302400 :=
  split7 179803 302400
    (fixed 179803 2116800 7 (by decide +kernel))
    (fixed 482203 2116800 140 (by decide +kernel))
    (fixed 784603 2116800 28 (by decide +kernel))
    (fixed 1087003 2116800 140 (by decide +kernel))
    (fixed 1389403 2116800 28 (by decide +kernel))
    (fixed 1691803 2116800 84 (by decide +kernel))
    (fixed 1994203 2116800 420 (by decide +kernel))

theorem cover_525403_604800 : Cover 525403 604800 :=
  split7 525403 604800
    (fixed 525403 4233600 336 (by decide +kernel))
    (fixed 1130203 4233600 7 (by decide +kernel))
    (fixed 1735003 4233600 14 (by decide +kernel))
    (fixed 2339803 4233600 35 (by decide +kernel))
    (fixed 2944603 4233600 21 (by decide +kernel))
    (fixed 3549403 4233600 56 (by decide +kernel))
    (fixed 4154203 4233600 28 (by decide +kernel))

theorem cover_223003_302400 : Cover 223003 302400 :=
  split2 223003 302400
    (fixed 223003 604800 16 (by decide +kernel))
    cover_525403_604800

theorem cover_7003_43200 : Cover 7003 43200 :=
  split7 7003 43200
    cover_7003_302400
    cover_50203_302400
    cover_93403_302400
    cover_136603_302400
    cover_179803_302400
    cover_223003_302400
    (excluded 266203 302400 7 (by decide +kernel))

theorem cover_7003_8640 : Cover 7003 8640 :=
  split5 7003 8640
    cover_7003_43200
    (varying 15643 43200 4172 11520
      [(3,0),(1,0),(2,0),(1,0),(129,360),(1,0),(1,0),(1,0),(2,0)]
      [(14,0),(16,0),(1,3),(41,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0),(2,0),(3,12),(1,0),(9,0),(1,0),(2,0)] (by decide +kernel))
    (varying 24283 43200 9712 17280
      [(2,0),(1,0),(1,0),(808,1440),(1,0),(5,0)]
      [(6,0),(3,0),(1,0),(39,72),(1,0),(2,0),(2,0),(171,0),(4,8),(2,0),(26,0),(2,0)] (by decide +kernel))
    (fixed 32923 43200 40 (by decide +kernel))
    (fixed 41563 43200 10 (by decide +kernel))

theorem cover_8731_8640 : Cover 8731 8640 :=
  split2 8731 8640
    (fixed 8731 17280 16 (by decide +kernel))
    (varying 17371 17280 3619 3600
      [(4,0),(1,0),(3,0),(1,0),(723,720)]
      [(23,0),(25,0),(2,3),(1,0),(40,0),(2,0),(2,0),(4,0),(63,0),(3,3)] (by decide +kernel))

theorem cover_1819_1728 : Cover 1819 1728 :=
  split5 1819 1728
    cover_1819_8640
    cover_3547_8640
    (excluded 5275 8640 5 (by decide +kernel))
    cover_7003_8640
    cover_8731_8640

theorem cover_955_864 : Cover 955 864 :=
  split2 955 864
    cover_955_1728
    cover_1819_1728

theorem cover_379_288 : Cover 379 288 :=
  split3 379 288
    (varying 379 864 191 432
      [(1,0),(1,0),(62,144),(1,0),(2,0)]
      [(3,0),(1,0),(14,36),(1,0),(47,0),(1,4),(1,0),(2,0),(1,0),(6,0)] (by decide +kernel))
    cover_667_864
    cover_955_864

theorem cover_187_96 : Cover 187 96 :=
  split3 187 96
    cover_187_288
    (fixed 283 288 3 (by decide +kernel))
    cover_379_288

theorem cover_123_32 : Cover 123 32 :=
  split3 123 32
    (excluded 123 96 3 (by decide +kernel))
    cover_155_96
    cover_187_96

theorem cover_107_16 : Cover 107 16 :=
  split2 107 16
    cover_107_32
    cover_123_32

theorem cover_115_16 : Cover 115 16 :=
  split2 115 16
    (fixed 115 32 8 (by decide +kernel))
    (varying 131 32 33 8
      [(3,0),(1,0),(32,8)]
      [(15,0),(1,0),(3,1),(7,0),(9,0),(4,1)] (by decide +kernel))

theorem cover_107_8 : Cover 107 8 :=
  split2 107 8
    cover_107_16
    cover_115_16

theorem cover_107_4 : Cover 107 4 :=
  split2 107 4
    cover_107_8
    (varying 111 8 56 4
      [(1,0),(1,0),(55,4)]
      [(3,0),(1,0),(13,1),(15,0),(1,0),(13,1)] (by decide +kernel))

theorem cover_107_2 : Cover 107 2 :=
  split2 107 2
    cover_107_4
    (varying 109 4 107 4
      [(1,0),(53,2),(2,0)]
      [(1,0),(26,1),(1,0),(1,0),(107,4),(2,0)] (by decide +kernel))

theorem allClasses : Cover 106 1 :=
  split2 106 1
    (excluded 106 2 2 (by decide +kernel))
    cover_107_2

theorem positive (n : ℕ) (hn : 15 < n) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 106
    · exact initial n hn h
    by_cases hf : Free n
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      simpa using allClasses t (by simpa using hf)
    unfold Free at hf
    push Not at hf
    obtain ⟨d,hd,hu,m,rfl⟩ := hf
    have hm : 15 < m := by
      by_contra! hm
      have := Nat.mul_le_mul hu hm
      omega
    have hlt : m < d*m := by
      have := Nat.mul_le_mul_right m hd
      omega
    exact liftGood d m (by omega) (ih m hlt hm)

end LastZero

theorem OMA.solution : type_of% @OMA.S_oeis_a336090_c2.main := by
  refine ⟨LastZero.boundary, ?_⟩
  intro n hn
  obtain ⟨k,hk,hkn,he⟩ := LastZero.positive n hn
  apply Finset.card_pos.mpr
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hkn⟩, by simpa only [pow_two] using he⟩⟩
