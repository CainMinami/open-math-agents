import OMAStatements.S_oeis_a322055_c2

open OMA.S_oeis_a322055_c2
namespace Knight

/- 编码 0 表示永不点亮，正数 k 表示从第 k-1 代起点亮。 -/
def delay (d c : ℕ) := if c = 0 then 0 else c + d

def period (b : Bool) : ℕ := if b then 6 else 8
def start (b : Bool) : ℕ := if b then 6 else 7

/- 在 x ≥ y ≥ 0 中，以 (2,1) 为公共边。false 对应 (i+2j,j)，
   true 对应 (i+2j,i+j)。表格包含边界带和其后的一个完整周期。
   这些值只是候选首次点亮时间，states 将从初态与八邻域规则验证它们。 -/
def tile : (b : Bool) → Vector (Vector ℕ 7) (start b + period b)
  | true =>
    #v[#v[1,2,3,4,5,6,7],#v[3,0,0,0,7,0,9],#v[5,4,5,0,7,0,9],
     #v[3,4,5,6,7,8,9],#v[5,0,7,0,9,0,11],#v[0,0,7,0,9,0,11],
     #v[5,6,7,8,9,10,11],#v[7,0,9,0,11,0,13],#v[7,0,9,0,11,0,13],
     #v[7,8,9,10,11,12,13],#v[9,0,11,0,13,0,15],#v[9,0,11,0,13,0,15]]
  | false =>
    #v[#v[1,2,3,4,5,6,7],#v[0,3,0,5,0,7,0],#v[3,0,5,0,7,0,9],
     #v[0,0,0,7,0,9,0],#v[3,4,5,6,7,8,9],#v[0,5,0,7,0,9,0],
     #v[0,0,9,0,0,0,13],#v[0,7,0,0,0,11,0],#v[5,6,7,8,9,10,11],
     #v[0,7,0,9,0,11,0],#v[9,8,9,0,13,12,13],#v[0,0,0,11,0,0,0],
     #v[7,8,9,10,11,12,13],#v[0,9,0,11,0,13,0],#v[9,0,13,12,13,0,17]]

def row (b : Bool) (i : ℕ) : Fin (start b + period b) :=
  ⟨i - period b * ((i - start b) / period b), by
    cases b <;> simp [start, period] <;> omega⟩

def col (j : ℕ) : Fin 7 := ⟨j - 4*((j-3)/4), by omega⟩

def birth (b : Bool) (i j : ℕ) : ℕ :=
  let u := (i - start b) / period b
  let v := (j - 3) / 4
  delay (4*(u+v)) (((tile b).get (row b i)).get (col j))

def sector (x y : ℕ) :=
  if 2*y ≤ x then birth false (x-2*y) y else birth true (2*y-x) (x-y)

def code (x y : ℤ) :=
  sector (max x.natAbs y.natAbs) (min x.natAbs y.natAbs)

def lit (t c : ℕ) := decide (0 < c ∧ c ≤ t+1)

/- 最早出现 ON 邻居时，若同时出现至少三个，则以后也无法点亮。
   检查最早时间及其重数，覆盖无邻居和原点两种特殊情形。 -/
def checkCell (x y : ℤ) : Bool :=
  let c := code x y
  let l := around code x y
  let k := l.foldr (fun a m => if a = 0 then m else if m = 0 then a else min a m) 0
  let r := l.countP (· == k)
  decide ((c = 1 ↔ x = 0 ∧ y = 0) ∧
    (c = 1 ∨ l.all (· == 0) = true ∧ c = 0 ∨
     0 < k ∧ l.all (fun a => decide (a = 0 ∨ k ≤ a)) = true ∧
     0 < r ∧ c = (if r ≤ 2 then k+1 else 0)))

def checkRow (i : ℕ) := (List.range 11).all fun j =>
  checkCell (i+2*(j : ℤ)) j && checkCell (i+2*(j : ℤ)) (i+(j : ℤ))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem checked : (List.range 21).all checkRow = true := by decide +kernel

def Step (c : ℕ) (l : List ℕ) : Prop :=
  ∀ t, lit (t+1) c = (lit t c || decide (l.countP (lit t) = 1 ∨ l.countP (lit t) = 2))

def Works (x y : ℤ) : Prop :=
  (code x y = 1 ↔ x = 0 ∧ y = 0) ∧ Step (code x y) (around code x y)

lemma monoCount (k t : ℕ) (h : 0 < k) (ht : k ≤ t+1) (l : List ℕ) :
    l.countP (· == k) ≤ l.countP (lit t) := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.countP_cons, beq_iff_eq, lit, decide_eq_true_eq]
    split_ifs <;> omega

lemma sound (x y : ℤ) (h : checkCell x y = true) : Works x y := by
  unfold checkCell at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  generalize code x y = c, around code x y = l at *
  let k := l.foldr (fun a m => if a = 0 then m else if m = 0 then a else min a m) 0
  have hh : c = 1 ∨ l.all (· == 0) = true ∧ c = 0 ∨
     0 < k ∧ l.all (fun a => decide (a = 0 ∨ k ≤ a)) = true ∧
     0 < l.countP (· == k) ∧ c = (if l.countP (· == k) ≤ 2 then k+1 else 0) := h.2
  clear h
  intro t
  rcases hh with hc | ⟨hl,hc⟩ | ⟨hk,hl,hr,hc⟩
  · simp [hc, lit]
  · have hz : l.countP (lit t) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a ha
      have ha' : a = 0 := by simpa using List.all_eq_true.mp hl a ha
      simp [ha', lit]
    simp [hc, hz, lit]
  · simp only [List.all_eq_true, decide_eq_true_eq] at hl
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, lit, decide_eq_true_eq]
    by_cases he : t+1 < k
    · have hz : l.countP (lit t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro a ha
        have := hl a ha
        simp only [lit, decide_eq_true_eq]
        omega
      split at hc <;> omega
    · have hm := monoCount k t hk (by omega) l
      by_cases ht : k = t+1
      · have heq : l.countP (lit t) = l.countP (· == k) := by
          apply List.countP_congr
          intro a ha
          have := hl a ha
          simp only [lit, decide_eq_true_eq, beq_iff_eq]
          omega
        split at hc <;> omega
      · split at hc <;> omega

lemma base (i j : ℕ) (hi : i < 21) (hj : j < 11) :
    Works (i+2*(j : ℤ)) j ∧ Works (i+2*(j : ℤ)) (i+(j : ℤ)) := by
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [Bool.and_eq_true] at hh
  exact ⟨sound _ _ hh.1, sound _ _ hh.2⟩

lemma stepDelay (c : ℕ) (l : List ℕ) (hc : c ≠ 1) (h : Step c l) :
    Step (delay 4 c) (l.map (delay 4)) := by
  intro t
  rw [List.countP_map]
  by_cases ht : 4 ≤ t
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
    have he (u a : ℕ) : lit (4+u) (delay 4 a) = lit u a := by
      rw [Bool.eq_iff_iff]
      simp only [lit, delay, decide_eq_true_eq]
      split <;> simp only [decide_eq_true_eq] <;> omega
    have hf : lit (4+s) ∘ delay 4 = lit s := funext (he s)
    rw [hf, show 4+s+1 = 4+(s+1) by omega, he, he]
    exact h s
  · have hz : l.countP (lit t ∘ delay 4) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a _
      simp only [Function.comp_apply, lit, decide_eq_true_eq]
      unfold delay
      split <;> omega
    rw [hz]
    rw [Bool.eq_iff_iff]
    simp only [lit, Bool.or_eq_true, decide_eq_true_eq]
    unfold delay
    split <;> omega

lemma translate (x y u v : ℤ) (h : Works x y) (ho : x ≠ 0) (hn : u ≠ 0)
    (tr : ∀ a b : ℤ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 →
      code (u+a) (v+b) = delay 4 (code (x+a) (y+b))) : Works u v := by
  have e : code u v = delay 4 (code x y) := by simpa using tr 0 0 (by decide) (by decide) (by decide) (by decide)
  have el : around code u v = (around code x y).map (delay 4) := by
    simp only [around, List.map_cons, List.map_nil, sub_eq_add_neg]
    simp only [List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals apply tr <;> omega
  unfold Works
  rw [e, el]
  exact ⟨by unfold delay; split <;> omega, stepDelay _ _ (fun hh => ho (h.1.mp hh).1) h.2⟩

lemma delay_add (d c : ℕ) : delay (d+4) c = delay 4 (delay d c) := by
  unfold delay
  split_ifs <;> omega

lemma shiftI (b : Bool) (i j : ℕ) (h : start b ≤ i) :
    birth b (i + period b) j = delay 4 (birth b i j) := by
  have e : (i + period b - start b) / period b = (i - start b) / period b + 1 := by
    cases b <;> simp [start, period] at * <;> omega
  unfold birth
  dsimp only
  have er : row b (i + period b) = row b i := by
    apply Fin.ext
    simp only [row, e, Nat.mul_add, Nat.mul_one]
    omega
  rw [er, e]
  rw [show 4 * ((i - start b) / period b + 1 + (j - 3) / 4) =
    4 * ((i - start b) / period b + (j - 3) / 4) + 4 by omega, delay_add]

lemma shiftJ (b : Bool) (i j : ℕ) (h : 3 ≤ j) :
    birth b i (j + 4) = delay 4 (birth b i j) := by
  unfold birth
  dsimp only
  rw [show (j + 4 - 3) / 4 = (j - 3) / 4 + 1 by omega,
    show col (j+4) = col j by apply Fin.ext; simp only [col]; omega,
    show 4 * ((i - start b) / period b + ((j - 3) / 4 + 1)) =
      4 * ((i - start b) / period b + (j - 3) / 4) + 4 by omega, delay_add]

lemma east (x y : ℤ) (h : 2*(y.natAbs : ℤ) + 7 ≤ x) :
    code (x+8) y = delay 4 (code x y) := by
  unfold code
  rw [max_eq_left (by omega), min_eq_right (by omega),
      max_eq_left (show y.natAbs ≤ x.natAbs by omega), min_eq_right (by omega)]
  unfold sector
  rw [if_pos (by omega), if_pos (by omega),
    show (x+8).natAbs - 2*y.natAbs = (x.natAbs - 2*y.natAbs) + period false by
      simp only [period, Bool.false_eq_true, ↓reduceIte]; omega]
  apply shiftI
  change 7 ≤ _
  omega

lemma diagonal (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : max x y + 6 ≤ 2 * min x y) :
    code (x+6) (y+6) = delay 4 (code x y) := by
  let u := max x.natAbs y.natAbs
  let v := min x.natAbs y.natAbs
  have huv : u + 6 ≤ 2*v := by unfold u v; omega
  have e : max (x+6).natAbs (y+6).natAbs = u+6 := by unfold u; omega
  have f : min (x+6).natAbs (y+6).natAbs = v+6 := by unfold v; omega
  change sector _ _ = delay 4 (sector u v)
  rw [e, f]
  unfold sector
  rw [if_neg (by omega), if_neg (by omega),
    show 2*(v+6)-(u+6) = 2*v-u+period true by change _ = _ + 6; omega,
    show u+6-(v+6) = u-v by omega]
  apply shiftI
  change 6 ≤ _
  omega

lemma wedgeCode (x y : ℤ) (hy : 0 ≤ y) (hxy : y ≤ x) :
    code x y = sector x.toNat y.toNat := by
  unfold code
  congr 1 <;> omega

lemma knight (x y : ℤ) (hy : 3 ≤ y) (hx : y+3 ≤ x) :
    code (x+8) (y+4) = delay 4 (code x y) := by
  rw [wedgeCode _ _ (by omega) (by omega), wedgeCode _ _ (by omega) (by omega)]
  unfold sector
  by_cases h : 2*y ≤ x
  · rw [if_pos (by omega), if_pos (by omega),
      show (x+8).toNat - 2*(y+4).toNat = x.toNat - 2*y.toNat by omega,
      show (y+4).toNat = y.toNat + 4 by omega]
    exact shiftJ _ _ _ (by omega)
  · rw [if_neg (by omega), if_neg (by omega),
      show 2*(y+4).toNat - (x+8).toNat = 2*y.toNat - x.toNat by omega,
      show (x+8).toNat - (y+4).toNat = x.toNat - y.toNat + 4 by omega]
    exact shiftJ _ _ _ (by omega)

/- 三个平移方向分别处理远离公共边的两侧和沿公共边的长条。
   对每个中心连同全部邻居一起平移，直至落入 checked 覆盖的矩形。 -/
lemma wedge (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x) : Works x y := by
  by_cases ha : 2*y + 21 ≤ x
  · apply translate (x-8) y x y (wedge (x-8) y hy (by omega)) (by omega) (by omega)
    intro a b ha₁ ha₂ hb₁ hb₂
    rw [show x+a = x-8+a+8 by omega]
    apply east
    omega
  by_cases hb : x + 20 ≤ 2*y
  · apply translate (x-6) (y-6) x y (wedge (x-6) (y-6) (by omega) (by omega)) (by omega) (by omega)
    intro a b ha₁ ha₂ hb₁ hb₂
    rw [show x+a = x-6+a+6 by omega, show y+b = y-6+b+6 by omega]
    apply diagonal <;> omega
  by_cases hd : 11 ≤ y ∧ y+11 ≤ x
  · apply translate (x-8) (y-4) x y (wedge (x-8) (y-4) (by omega) (by omega)) (by omega) (by omega)
    intro a b ha₁ ha₂ hb₁ hb₂
    rw [show x+a = x-8+a+8 by omega, show y+b = y-4+b+4 by omega]
    apply knight <;> omega
  by_cases he : 2*y ≤ x
  · have hh := (base (x-2*y).toNat y.toNat (by omega) (by omega)).1
    convert hh using 1 <;> omega
  · have hh := (base (2*y-x).toNat (x-y).toNat (by omega) (by omega)).2
    convert hh using 1 <;> omega
termination_by x.toNat
decreasing_by all_goals omega

lemma swap (x y : ℤ) : code y x = code x y := by
  unfold code
  rw [max_comm, min_comm]

lemma neg (x y : ℤ) : code (-x) y = code x y := by simp [code]

lemma swapWorks (x y : ℤ) (h : Works x y) : Works y x := by
  unfold Works at *
  rw [swap x y, and_comm (a := y = 0)]
  refine ⟨h.1, ?_⟩
  intro t
  have e : (around code y x).countP (lit t) = (around code x y).countP (lit t) := by
    simp only [around, List.countP_cons, List.countP_nil, zero_add]
    simp only [swap (x+1) (y+2), swap (x+2) (y+1), swap (x-1) (y+2), swap (x-2) (y+1),
      swap (x+1) (y-2), swap (x+2) (y-1), swap (x-1) (y-2), swap (x-2) (y-1)]
    ac_rfl
  rw [e]
  exact h.2 t

lemma negWorks (x y : ℤ) (h : Works x y) : Works (-x) y := by
  unfold Works at *
  rw [neg, neg_eq_zero]
  refine ⟨h.1, ?_⟩
  intro t
  have e : (around code (-x) y).countP (lit t) = (around code x y).countP (lit t) := by
    simp only [around, List.countP_cons, List.countP_nil, zero_add,
      show -x+1 = -(x-1) by omega, show -x+2 = -(x-2) by omega,
      show -x-1 = -(x+1) by omega, show -x-2 = -(x+2) by omega, neg]
    ac_rfl
  rw [e]
  exact h.2 t

lemma everywhere (x y : ℤ) : Works x y := by
  have aux (u v : ℤ) (hv : 0 ≤ v) : Works u v := by
    have pos (z : ℤ) (hz : 0 ≤ z) : Works z v := by
      rcases le_total v z with h | h
      · exact wedge z v hv h
      · exact swapWorks _ _ (wedge v z hz h)
    by_cases hu : 0 ≤ u
    · exact pos u hu
    · simpa using negWorks _ _ (pos (-u) (by omega))
  by_cases hy : 0 ≤ y
  · exact aux x y hy
  · simpa using swapWorks _ _ (negWorks _ _ (swapWorks _ _ (aux x (-y) (by omega))))

theorem states (n : ℕ) (x y : ℤ) : on n x y = lit n (code x y) := by
  induction n generalizing x y with
  | zero =>
    rw [on, Bool.eq_iff_iff]
    simp only [lit, decide_eq_true_eq]
    rw [← (everywhere x y).1]
    omega
  | succ t ih =>
    have e : around (on t) x y = (around code x y).map (lit t) := by simp [around, ih]
    rw [on, (everywhere x y).2 t, e, ih]
    simp only [List.countP_map, Function.id_comp]

/- 扇区计数。用负代数的零延拓处理初值，w 是四次旋转的总贡献。 -/
open Finset

def value (n : ℕ) (p : ℤ × ℤ) : ℤ := (on n p.1 p.2).toNat

def orbit (n : ℕ) (x y : ℤ) : ℤ :=
  value n (x,y) + value n (-y,x) + value n (-x,-y) + value n (y,-x)

noncomputable def quad (N : ℕ) := (board N).filter fun p => 0 < p.1 ∧ 0 ≤ p.2

def params (N : ℕ) := range (N+1) ×ˢ range (N+1)

set_option maxHeartbeats 1000000 in
lemma four (n : ℕ) :
    a n = value n (0,0) + ∑ p ∈ quad (2*n), orbit n p.1 p.2 := by
  let N := 2*n
  have e₀ : (∑ p ∈ board N, if p = (0,0) then value n p else 0) = value n (0,0) := by
    rw [sum_ite_eq', if_pos]
    simp [board]
  have e₁ : (∑ p ∈ quad N, value n p) =
      ∑ p ∈ board N, if 0 < p.1 ∧ 0 ≤ p.2 then value n p else 0 := sum_filter _ _
  have e₂ : (∑ p ∈ quad N, value n (-p.2,p.1)) =
      ∑ p ∈ board N, if p.1 ≤ 0 ∧ 0 < p.2 then value n p else 0 := by
    rw [← sum_filter]
    apply sum_bij' (ι := ℤ × ℤ) (κ := ℤ × ℤ) (fun p _ => (-p.2,p.1)) (fun p _ => (p.2,-p.1))
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp
    · intro p hp
      simp
    · intros; rfl
  have e₃ : (∑ p ∈ quad N, value n (-p.1,-p.2)) =
      ∑ p ∈ board N, if p.1 < 0 ∧ p.2 ≤ 0 then value n p else 0 := by
    rw [← sum_filter]
    apply sum_bij' (ι := ℤ × ℤ) (κ := ℤ × ℤ) (fun p _ => (-p.1,-p.2)) (fun p _ => (-p.1,-p.2))
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp
    · intro p hp
      simp
    · intros; rfl
  have e₄ : (∑ p ∈ quad N, value n (p.2,-p.1)) =
      ∑ p ∈ board N, if 0 ≤ p.1 ∧ p.2 < 0 then value n p else 0 := by
    rw [← sum_filter]
    apply sum_bij' (ι := ℤ × ℤ) (κ := ℤ × ℤ) (fun p _ => (p.2,-p.1)) (fun p _ => (-p.2,p.1))
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp
    · intro p hp
      simp
    · intros; rfl
  change (∑ p ∈ board N, value n p) = value n (0,0) + ∑ p ∈ quad N, orbit n p.1 p.2
  unfold orbit
  simp only [sum_add_distrib, Prod.mk.eta]
  rw [e₁, e₂, e₃, e₄, ← e₀]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

/- 四个半开扇区分别使用相邻的两条原始射线作为整基。
   双射同时检查每个边界点恰好归入其中一个扇区。 -/
set_option maxHeartbeats 1500000 in
lemma sectors (N : ℕ) (g : ℤ → ℤ → ℤ) :
    (∑ p ∈ quad N, g p.1 p.2) =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        if i+2*j ≤ N then
          ((if i = 0 then 0 else g (i+2*(j : ℤ)) j) +
           (if j = 0 then 0 else g (i+2*(j : ℤ)) (i+(j : ℤ))) +
           (if i = 0 then 0 else g (i+(j : ℤ)) (i+2*(j : ℤ))) +
           (if j = 0 then 0 else g j (i+2*(j : ℤ))))
        else 0 := by
  have e₁ : (∑ p ∈ params N with p.1 ≠ 0 ∧ p.1+2*p.2 ≤ N,
      g (p.1+2*(p.2 : ℤ)) (p.2)) =
      ∑ p ∈ quad N with 2*p.2 < p.1, g p.1 p.2 := by
    apply sum_bij' (ι := ℕ × ℕ) (κ := ℤ × ℤ) (fun p _ => (p.1+2*(p.2 : ℤ),p.2)) (fun p _ => ((p.1-2*p.2).toNat,p.2.toNat))
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      apply Prod.ext <;> dsimp
      omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp
      apply Prod.ext <;> dsimp <;> omega
    · intros; rfl
  have e₂ : (∑ p ∈ params N with p.2 ≠ 0 ∧ p.1+2*p.2 ≤ N,
      g (p.1+2*(p.2 : ℤ)) (p.1+(p.2 : ℤ))) =
      ∑ p ∈ quad N with p.1 ≤ 2*p.2 ∧ p.2 < p.1, g p.1 p.2 := by
    apply sum_bij' (ι := ℕ × ℕ) (κ := ℤ × ℤ) (fun p _ => (p.1+2*(p.2 : ℤ),p.1+(p.2 : ℤ))) (fun p _ => ((2*p.2-p.1).toNat,(p.1-p.2).toNat))
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      apply Prod.ext <;> dsimp <;> omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp
      apply Prod.ext <;> dsimp <;> omega
    · intros; rfl
  have e₃ : (∑ p ∈ params N with p.1 ≠ 0 ∧ p.1+2*p.2 ≤ N,
      g (p.1+(p.2 : ℤ)) (p.1+2*(p.2 : ℤ))) =
      ∑ p ∈ quad N with p.1 ≤ p.2 ∧ p.2 < 2*p.1, g p.1 p.2 := by
    apply sum_bij' (ι := ℕ × ℕ) (κ := ℤ × ℤ) (fun p _ => (p.1+(p.2 : ℤ),p.1+2*(p.2 : ℤ))) (fun p _ => ((2*p.1-p.2).toNat,(p.2-p.1).toNat))
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      apply Prod.ext <;> dsimp <;> omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp
      apply Prod.ext <;> dsimp <;> omega
    · intros; rfl
  have e₄ : (∑ p ∈ params N with p.2 ≠ 0 ∧ p.1+2*p.2 ≤ N,
      g (p.2) (p.1+2*(p.2 : ℤ))) =
      ∑ p ∈ quad N with 2*p.1 ≤ p.2, g p.1 p.2 := by
    apply sum_bij' (ι := ℕ × ℕ) (κ := ℤ × ℤ) (fun p _ => (p.2,p.1+2*(p.2 : ℤ))) (fun p _ => ((p.2-2*p.1).toNat,p.1.toNat))
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      simp only [quad, board, params, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
      omega
    · intro p hp
      apply Prod.ext <;> dsimp
      omega
    · intro p hp
      simp only [quad, board, mem_filter, mem_product, mem_Icc] at hp
      apply Prod.ext <;> dsimp <;> omega
    · intros; rfl
  trans (∑ p ∈ quad N with 2*p.2 < p.1, g p.1 p.2) +
        (∑ p ∈ quad N with p.1 ≤ 2*p.2 ∧ p.2 < p.1, g p.1 p.2) +
        (∑ p ∈ quad N with p.1 ≤ p.2 ∧ p.2 < 2*p.1, g p.1 p.2) +
        (∑ p ∈ quad N with 2*p.1 ≤ p.2, g p.1 p.2)
  · simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have h := (mem_filter.mp hp).2
    split_ifs <;> omega
  · rw [← e₁, ← e₂, ← e₃, ← e₄]
    simp only [sum_filter, params, sum_product, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i+2*j ≤ N
    · simp only [h, and_true, ↓reduceIte, ne_eq, ite_not]
    · simp [h]

def w (t : ℤ) (c : ℕ) : ℤ := if 0 < c ∧ (c : ℤ) ≤ t+1 then 4 else 0

lemma orbitCode (n : ℕ) (x y : ℤ) : orbit n x y = w n (code x y) := by
  have ny (u v : ℤ) : code u (-v) = code u v := by rw [swap, neg, swap]
  simp only [orbit, value, states, neg, ny, swap x y, lit, w]
  by_cases h : 0 < code x y ∧ code x y ≤ n + 1
  · rw [if_pos (by omega), decide_eq_true h]
    rfl
  · rw [if_neg (by omega), decide_eq_false h]
    rfl

lemma codeA (i j : ℕ) : code (i+2*(j : ℤ)) j = birth false i j := by
  rw [wedgeCode _ _ (by omega) (by omega)]
  unfold sector
  rw [if_pos (by omega)]
  congr 1; omega

lemma codeB (i j : ℕ) : code (i+2*(j : ℤ)) (i+(j : ℤ)) = birth true i j := by
  rw [wedgeCode _ _ (by omega) (by omega)]
  unfold sector
  split
  · have hi : i = 0 := by omega
    subst i
    rw [show ((0:ℕ)+(j : ℤ)).toNat = j by omega,
      show ((0:ℕ) + 2*(j : ℤ)).toNat - 2*j = 0 by omega]
    rfl
  · congr 1 <;> omega

def f (b : Bool) (i j : ℕ) (t : ℤ) : ℤ :=
  let z := w t (birth b i j)
  (if j = 0 then 0 else z) + (if i = 0 then 0 else z)

def rect (b : Bool) (m n : ℕ) (t : ℤ) : ℤ :=
  ∑ i ∈ range m, ∑ j ∈ range n, f b i j t

noncomputable def total (t : ℤ) := if 0 ≤ t then a t.toNat else 0
def center (t : ℤ) : ℤ := if 0 ≤ t then 1 else 0

lemma smallTile : ∀ b : Bool, ∀ i : Fin 15, ∀ j : Fin 7,
    birth b i j ≤ 17 ∧ (birth b i j ≠ 0 →
      i.val + 2*j.val + 2 ≤ 2 * birth b i j) := by decide +kernel

lemma bounds (b : Bool) (i j : ℕ) (h : birth b i j ≠ 0) :
    i + 2*j + 2 ≤ 2 * birth b i j := by
  by_cases hi : start b + period b ≤ i
  · obtain ⟨k,hk⟩ : ∃ k, i = k + period b := ⟨i - period b, by omega⟩
    subst i
    rw [shiftI b k j (by omega)] at h ⊢
    unfold delay at h ⊢
    split at h
    · contradiction
    · rename_i hc
      rw [if_neg hc]
      have := bounds b k j hc
      have : period b ≤ 8 := by cases b <;> decide
      omega
  by_cases hj : 7 ≤ j
  · obtain ⟨k,hk⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    subst j
    rw [shiftJ b i k (by omega)] at h ⊢
    unfold delay at h ⊢
    split at h
    · contradiction
    · rename_i hc
      rw [if_neg hc]
      have := bounds b i k hc
      omega
  have hh : start b + period b ≤ 15 := by cases b <;> decide
  exact (smallTile b ⟨i,by omega⟩ ⟨j,by omega⟩).2 h
termination_by i+j
decreasing_by all_goals have : 0 < period b := by cases b <;> decide
              all_goals omega

lemma original (n : ℕ) :
    a n = 1 + rect false (2*n+1) (2*n+1) n + rect true (2*n+1) (2*n+1) n := by
  have ho : on n 0 0 = true := by
    rw [states, show code 0 0 = 1 by decide]
    simp [lit]
  rw [four, sectors (2*n) (orbit n)]
  unfold rect value
  rw [ho, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [orbitCode, swap (i+2*(j : ℤ)) j, swap (i+2*(j : ℤ)) (i+(j : ℤ)),
    codeA, codeB, f]
  split
  · ac_rfl
  · have hz (b : Bool) : w n (birth b i j) = 0 := by
      apply if_neg
      rintro ⟨h₁,h₂⟩
      have := bounds b i j (by omega)
      omega
    simp [hz]

lemma outside (b : Bool) (i j : ℕ) (t : ℤ) (h : 2*t < i ∨ 2*t < j) : f b i j t = 0 := by
  have hz : w t (birth b i j) = 0 := by
    apply if_neg
    rintro ⟨h₁,h₂⟩
    have := bounds b i j (by omega)
    omega
  simp [f, hz]

lemma enlarge (b : Bool) (m n u v : ℕ) (t : ℤ)
    (hm : 2*t < m) (hn : 2*t < n) (hu : m ≤ u) (hv : n ≤ v) :
    rect b m n t = rect b u v t := by
  unfold rect
  trans ∑ i ∈ range m, ∑ j ∈ range v, f b i j t
  · apply sum_congr rfl
    intro i _
    apply sum_subset (range_mono hv)
    intro j _ hj
    simp only [mem_range] at hj
    apply outside
    omega
  · apply sum_subset (range_mono hu)
    intro i _ hi
    simp only [mem_range] at hi
    exact sum_eq_zero fun j _ => outside _ _ _ _ (by omega)

lemma capped (t : ℤ) (N : ℕ) (h : 2*t < N) :
    total t = center t + rect false N N t + rect true N N t := by
  unfold total center
  split
  · rw [original, Int.toNat_of_nonneg (by omega)]
    rw [enlarge false _ _ N N t (by omega) (by omega) (by omega) (by omega),
        enlarge true _ _ N N t (by omega) (by omega) (by omega) (by omega)]
  · have hz (b : Bool) : rect b N N t = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => outside _ _ _ _ (by omega)
    rw [hz, hz, add_zero, add_zero]

lemma wShift (t : ℤ) (c : ℕ) : w t (delay 4 c) = w (t-4) c := by
  unfold w delay
  split_ifs <;> omega

lemma fI (b : Bool) (i j : ℕ) (t : ℤ) (hi : start b ≤ i) :
    f b (i + period b) j t = f b i j (t-4) := by
  have hs : 0 < start b := by cases b <;> decide
  simp only [f, shiftI b i j hi, wShift, show i ≠ 0 by omega, show i + period b ≠ 0 by omega]

lemma fJ (b : Bool) (i j : ℕ) (t : ℤ) (hj : 3 ≤ j) :
    f b i (j+4) t = f b i j (t-4) := by
  simp only [f, shiftJ b i j hj, wShift, show j ≠ 0 by omega, show j+4 ≠ 0 by omega]

def width (b : Bool) := start b + period b

lemma cutI (b : Bool) (N n : ℕ) (t : ℤ) :
    rect b (width b + N) n t - rect b (start b + N) n (t-4) =
    rect b (width b) n t - rect b (start b) n (t-4) := by
  unfold rect
  rw [sum_range_add, sum_range_add _ (start b) N]
  have h (i j : ℕ) : f b (width b+i) j t = f b (start b+i) j (t-4) := by
    rw [show width b+i = start b+i+period b by unfold width; omega]
    exact fI _ _ _ _ (by omega)
  simp only [h]
  abel

lemma cutJ (b : Bool) (m N : ℕ) (t : ℤ) :
    rect b m (7+N) t - rect b m (3+N) (t-4) =
    rect b m 7 t - rect b m 3 (t-4) := by
  unfold rect
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_range_add, sum_range_add _ 3 N]
  have h (j : ℕ) : f b i (7+j) t = f b i (3+j) (t-4) := by
    rw [show 7+j = 3+j+4 by omega]
    exact fJ _ _ _ _ (by omega)
  simp only [h]
  abel

/- 消去两个方向上的周期尾部。 -/
def edge (b : Bool) (t : ℤ) :=
  rect b (width b) 7 t - rect b (start b) 7 (t-4) -
  (rect b (width b) 3 (t-4) - rect b (start b) 3 (t-8))

lemma telescope (b : Bool) (N : ℕ) (t : ℤ) (h : 2*t < N) :
    rect b N N t - 2 * rect b N N (t-4) + rect b N N (t-8) = edge b t := by
  have ex (u v : ℕ) (s : ℤ) (hs : s ≤ t) :
      rect b N N s = rect b (u+N) (v+N) s :=
    enlarge _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have e₁ := cutI b N (7+N) t
  have e₂ := cutI b N (3+N) (t-4)
  have e₃ := cutJ b (width b) N t
  have e₄ := cutJ b (start b) N (t-4)
  rw [← ex _ _ _ (by omega), ← ex _ _ _ (by omega)] at e₁ e₂
  rw [show t-4-4 = t-8 by omega] at e₂ e₄
  unfold edge
  omega

def residue (t : ℤ) :=
  center t - 2*center (t-4) + center (t-8) + edge false t + edge true t

lemma difference (t : ℤ) :
    total t - 2*total (t-4) + total (t-8) = residue t := by
  let N := 2*t.toNat+1
  rw [capped t N (by omega), capped (t-4) N (by omega), capped (t-8) N (by omega)]
  unfold residue
  rw [← telescope false N t (by omega), ← telescope true N t (by omega)]
  ring

lemma stableRect (b : Bool) (m n : ℕ) (hm : m ≤ 15) (hn : n ≤ 7)
    (t : ℤ) (ht : 16 ≤ t) : rect b m n t = rect b m n 16 := by
  unfold rect
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hi hj
  have h : birth b i j ≤ 17 := (smallTile b ⟨i,by omega⟩ ⟨j,by omega⟩).1
  have e : w t (birth b i j) = w 16 (birth b i j) := by
    unfold w
    split_ifs <;> omega
  simp only [f, e]

lemma stableEdge (b : Bool) (t : ℤ) (ht : 24 ≤ t) : edge b t = edge b 24 := by
  have hm : width b ≤ 15 := by cases b <;> decide
  have hn : start b ≤ 15 := by cases b <;> decide
  have aux (m n : ℕ) (hu : m ≤ 15) (hv : n ≤ 7) (d : ℤ) (hd : d ≤ 8) :
      rect b m n (t-d) = rect b m n (24-d) := by
    rw [stableRect _ _ _ hu hv _ (by omega), stableRect b m n hu hv (24-d) (by omega)]
  have e := aux (width b) 7 hm le_rfl 0 (by decide)
  rw [sub_zero, sub_zero] at e
  unfold edge
  rw [e, aux _ _ hn le_rfl 4 (by decide), aux _ 3 hm (by decide) 4 (by decide),
      aux _ 3 hn (by decide) 8 (by decide)]

lemma stable (t : ℤ) (h : 24 ≤ t) : residue t = residue 24 := by
  unfold residue center
  rw [stableEdge false t h, stableEdge true t h]
  split_ifs <;> omega

def numCoeff (n : ℕ) : ℤ :=
  (if n = 0 then 1 else 0) + (if n = 1 then 8 else 0) +
  (if n = 2 then 32 else 0) + (if n = 3 then 32 else 0) +
  (if n = 4 then 70 else 0) + (if n = 5 then 24 else 0) +
  (if n = 6 then 72 else 0) + (if n = 8 then 49 else 0) -
  (if n = 10 then 8 else 0) + (if n = 11 then 16 else 0) -
  (if n = 12 then 8 else 0)

lemma numZero (n : ℕ) (h : 12 < n) : numCoeff n = 0 := by
  unfold numCoeff
  repeat rw [if_neg (by omega)]
  rfl

/- t ≥ 24 时边界上的所有贡献均已稳定。最后取一次普通差分，
   即得到 (1-X)(1-X^4)^2 乘以生成函数后的全部系数。 -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
lemma finitePart : ∀ n : Fin 25,
    residue n.val - residue ((n.val : ℤ)-1) = numCoeff n.val := by decide +kernel

lemma numerator (n : ℕ) : residue n - residue ((n : ℤ)-1) = numCoeff n := by
  by_cases h : n < 25
  · exact finitePart ⟨n,h⟩
  · rw [stable n (by omega), stable ((n : ℤ)-1) (by omega), numZero n (by omega), sub_self]

lemma identity (n : ℕ) :
    total n - 2*total (n-4) + total (n-8) -
      (total (n-1) - 2*total (n-5) + total (n-9)) = numCoeff n := by
  rw [difference, ← numerator n, ← difference ((n : ℤ)-1),
      show (n : ℤ)-1-4 = n-5 by omega, show (n : ℤ)-1-8 = n-9 by omega]

lemma recurrence (n : ℕ) (h : 12 < n) :
    a n = a (n-1) + 2*a (n-4) - 2*a (n-5) - a (n-8) + a (n-9) := by
  have e := identity n
  rw [numZero n h] at e
  have aux (d : ℕ) (hd : d ≤ n) : total ((n : ℤ)-d) = a (n-d) := by
    unfold total
    rw [if_pos (by omega), show ((n : ℤ)-d).toNat = n-d by omega]
  have hn : total n = a n := by simp [total]
  rw [hn] at e
  norm_num at e
  have ea (d : ℤ) (hd : 0 ≤ d) (he : d ≤ 9) : total ((n : ℤ)-d) = a (n-d.toNat) := by
    simpa only [Int.toNat_of_nonneg hd] using aux d.toNat (by omega)
  rw [ea 4 (by decide) (by decide), ea 8 (by decide) (by decide), ea 1 (by decide) (by decide),
      ea 5 (by decide) (by decide), ea 9 (by decide) (by decide)] at e
  change a n - 2*a (n-4) + a (n-8) - (a (n-1) - 2*a (n-5) + a (n-9)) = 0 at e
  linear_combination e

open PowerSeries

lemma shifted (n k : ℕ) : coeff n (PowerSeries.mk a * X^k) = total ((n : ℤ)-k) := by
  rw [coeff_mul_X_pow']
  unfold total
  by_cases h : k ≤ n
  · rw [if_pos h, if_pos (by omega), coeff_mk, show ((n : ℤ)-k).toNat = n-k by omega]
  · rw [if_neg h, if_neg (by omega)]

lemma lhs (n : ℕ) :
    coeff n (PowerSeries.mk a * ((1-X)^3 * (1+X)^2 * (1+X^2)^2)) = numCoeff n := by
  have e : PowerSeries.mk a * ((1-X)^3 * (1+X)^2 * (1+X^2)^2) =
      PowerSeries.mk a * X^0 - (PowerSeries.mk a * X^4 + PowerSeries.mk a * X^4) + PowerSeries.mk a * X^8 -
      (PowerSeries.mk a * X^1 - (PowerSeries.mk a * X^5 + PowerSeries.mk a * X^5) + PowerSeries.mk a * X^9) := by ring
  rw [e]
  simp only [map_sub, map_add, shifted]
  norm_num
  have h := identity n
  linarith

noncomputable def polynomial : PowerSeries ℤ :=
  1 + 8*X + 32*X^2 + 32*X^3 + 70*X^4 + 24*X^5 + 72*X^6 +
    49*X^8 - 8*X^10 + 16*X^11 - 8*X^12

lemma rhs (n : ℕ) : coeff n polynomial = numCoeff n := by
  have e : polynomial = X^0 + (8 : ℕ) • X^1 + (32 : ℕ) • X^2 +
      (32 : ℕ) • X^3 + (70 : ℕ) • X^4 + (24 : ℕ) • X^5 + (72 : ℕ) • X^6 +
      (49 : ℕ) • X^8 - (8 : ℕ) • X^10 + (16 : ℕ) • X^11 - (8 : ℕ) • X^12 := by
    unfold polynomial
    simp only [nsmul_eq_mul]
    norm_num
  rw [e]
  simp only [map_add, map_sub, map_nsmul, coeff_X_pow]
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  norm_num [numCoeff]

end Knight

theorem OMA.solution : type_of% @OMA.S_oeis_a322055_c2.main := by
  refine ⟨Knight.recurrence, ?_⟩
  apply PowerSeries.ext
  intro n
  exact (Knight.lhs n).trans (Knight.rhs n).symm
