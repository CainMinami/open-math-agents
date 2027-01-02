import OMAStatements.S_oeis_a261954_c2

open OMA.S_oeis_a261954_c2 PowerSeries
namespace TriangleGrowth

/- (代数, 中心) 构成一个事件。下表每行从一个事件出发，沿 u、v 方向
各走任意多步。非零方向的一步跨四代，空间平移量为方向向量的 15 倍。
零方向用于单点和射线。下面分别证明互斥性、前驱与扩展的完备性。 -/
abbrev Event := ℕ × Point
structure Fan where
  b : Event
  u : Point
  v : Point
  deriving DecidableEq

def shift (u : Point) (i : ℕ) : Event :=
  (if u = 0 then 0 else 4*i, (15 * (i : ℤ)) • u)

def Fan.ev (f : Fan) (i j : ℕ) : Event := f.b + shift f.u i + shift f.v j

@[simp] lemma shift_zero (u : Point) : shift u 0 = 0 := by simp [shift]
@[simp] lemma zero_shift (i : ℕ) : shift 0 i = 0 := by simp [shift]
lemma shift_add (u : Point) (i j : ℕ) : shift u (i+j) = shift u i + shift u j := by
  by_cases h : u = 0
  · simp [h]
  · simp [shift, h, mul_add, add_smul, Prod.mk_add_mk]

lemma ev_mod (f : Fan) (i j : ℕ) : (f.ev i j).1 % 4 = f.b.1 % 4 := by
  simp only [Fan.ev, shift, Prod.fst_add]
  split_ifs <;> omega

lemma up_ev (f : Fan) (i j : ℕ) : up (f.ev i j).1 = up f.b.1 := by
  simp only [up, ev_mod]
def s0 : Fan := ⟨(0, (0, 0, 0)), (0, 0, 0), (0, 0, 0)⟩
def s1 : Fan := ⟨(1, (-4, 2, 2)), (-1, 1, 0), (-1, 0, 1)⟩
def s2 : Fan := ⟨(1, (2, 2, -4)), (1, 0, -1), (0, 1, -1)⟩
def s3 : Fan := ⟨(1, (2, -4, 2)), (0, -1, 1), (1, -1, 0)⟩
def s4 : Fan := ⟨(2, (-10, 5, 5)), (-1, 1, 0), (-1, 0, 1)⟩
def s5 : Fan := ⟨(2, (5, 5, -10)), (1, 0, -1), (0, 1, -1)⟩
def s6 : Fan := ⟨(2, (5, -10, 5)), (0, -1, 1), (1, -1, 0)⟩
def s7 : Fan := ⟨(3, (-12, 3, 9)), (-1, 1, 0), (-1, 0, 1)⟩
def s8 : Fan := ⟨(3, (3, 9, -12)), (1, 0, -1), (0, 1, -1)⟩
def s9 : Fan := ⟨(3, (9, -12, 3)), (0, -1, 1), (1, -1, 0)⟩
def s10 : Fan := ⟨(3, (-12, 9, 3)), (-1, 1, 0), (-1, 0, 1)⟩
def s11 : Fan := ⟨(3, (9, 3, -12)), (1, 0, -1), (0, 1, -1)⟩
def s12 : Fan := ⟨(3, (3, -12, 9)), (0, -1, 1), (1, -1, 0)⟩
def s13 : Fan := ⟨(4, (0, -15, 15)), (0, -1, 1), (0, 0, 0)⟩
def s14 : Fan := ⟨(4, (-15, 15, 0)), (-1, 1, 0), (0, 0, 0)⟩
def s15 : Fan := ⟨(4, (15, 0, -15)), (1, 0, -1), (0, 0, 0)⟩
def s16 : Fan := ⟨(4, (0, -6, 6)), (0, -1, 1), (0, 0, 0)⟩
def s17 : Fan := ⟨(4, (-6, 6, 0)), (-1, 1, 0), (0, 0, 0)⟩
def s18 : Fan := ⟨(4, (6, 0, -6)), (1, 0, -1), (0, 0, 0)⟩
def s19 : Fan := ⟨(4, (0, 6, -6)), (0, 1, -1), (0, 0, 0)⟩
def s20 : Fan := ⟨(4, (6, -6, 0)), (1, -1, 0), (0, 0, 0)⟩
def s21 : Fan := ⟨(4, (-6, 0, 6)), (-1, 0, 1), (0, 0, 0)⟩
def s22 : Fan := ⟨(4, (0, 15, -15)), (0, 1, -1), (0, 0, 0)⟩
def s23 : Fan := ⟨(4, (15, -15, 0)), (1, -1, 0), (0, 0, 0)⟩
def s24 : Fan := ⟨(4, (-15, 0, 15)), (-1, 0, 1), (0, 0, 0)⟩
def s25 : Fan := ⟨(5, (8, -4, -4)), (1, -1, 0), (1, 0, -1)⟩
def s26 : Fan := ⟨(5, (-4, -4, 8)), (-1, 0, 1), (0, -1, 1)⟩
def s27 : Fan := ⟨(5, (-4, 8, -4)), (0, 1, -1), (-1, 1, 0)⟩
def s28 : Fan := ⟨(5, (17, -13, -4)), (1, -1, 0), (1, 0, -1)⟩
def s29 : Fan := ⟨(5, (-13, -4, 17)), (-1, 0, 1), (0, -1, 1)⟩
def s30 : Fan := ⟨(5, (-4, 17, -13)), (0, 1, -1), (-1, 1, 0)⟩
def s31 : Fan := ⟨(5, (17, -4, -13)), (1, -1, 0), (1, 0, -1)⟩
def s32 : Fan := ⟨(5, (-4, -13, 17)), (-1, 0, 1), (0, -1, 1)⟩
def s33 : Fan := ⟨(5, (-13, 17, -4)), (0, 1, -1), (-1, 1, 0)⟩
def s34 : Fan := ⟨(6, (-16, 5, 11)), (-1, 1, 0), (-1, 0, 1)⟩
def s35 : Fan := ⟨(6, (5, 11, -16)), (1, 0, -1), (0, 1, -1)⟩
def s36 : Fan := ⟨(6, (11, -16, 5)), (0, -1, 1), (1, -1, 0)⟩
def s37 : Fan := ⟨(6, (-16, 11, 5)), (-1, 1, 0), (-1, 0, 1)⟩
def s38 : Fan := ⟨(6, (11, 5, -16)), (1, 0, -1), (0, 1, -1)⟩
def s39 : Fan := ⟨(6, (5, -16, 11)), (0, -1, 1), (1, -1, 0)⟩
def s40 : Fan := ⟨(6, (11, -10, -1)), (1, -1, 0), (1, 0, -1)⟩
def s41 : Fan := ⟨(6, (-10, -1, 11)), (-1, 0, 1), (0, -1, 1)⟩
def s42 : Fan := ⟨(6, (-1, 11, -10)), (0, 1, -1), (-1, 1, 0)⟩
def s43 : Fan := ⟨(6, (11, -1, -10)), (1, -1, 0), (1, 0, -1)⟩
def s44 : Fan := ⟨(6, (-1, -10, 11)), (-1, 0, 1), (0, -1, 1)⟩
def s45 : Fan := ⟨(6, (-10, 11, -1)), (0, 1, -1), (-1, 1, 0)⟩
def s46 : Fan := ⟨(6, (20, -10, -10)), (1, -1, 0), (1, 0, -1)⟩
def s47 : Fan := ⟨(6, (-10, -10, 20)), (-1, 0, 1), (0, -1, 1)⟩
def s48 : Fan := ⟨(6, (-10, 20, -10)), (0, 1, -1), (-1, 1, 0)⟩
def s49 : Fan := ⟨(7, (-18, 9, 9)), (-1, 1, 0), (-1, 0, 1)⟩
def s50 : Fan := ⟨(7, (9, 9, -18)), (1, 0, -1), (0, 1, -1)⟩
def s51 : Fan := ⟨(7, (9, -18, 9)), (0, -1, 1), (1, -1, 0)⟩
def s52 : Fan := ⟨(7, (24, -12, -12)), (1, -1, 0), (1, 0, -1)⟩
def s53 : Fan := ⟨(7, (-12, -12, 24)), (-1, 0, 1), (0, -1, 1)⟩
def s54 : Fan := ⟨(7, (-12, 24, -12)), (0, 1, -1), (-1, 1, 0)⟩
def s55 : Fan := ⟨(8, (-30, 15, 15)), (-1, 1, 0), (-1, 0, 1)⟩
def s56 : Fan := ⟨(8, (15, 15, -30)), (1, 0, -1), (0, 1, -1)⟩
def s57 : Fan := ⟨(8, (15, -30, 15)), (0, -1, 1), (1, -1, 0)⟩
def s58 : Fan := ⟨(8, (-21, 6, 15)), (-1, 1, 0), (-1, 0, 1)⟩
def s59 : Fan := ⟨(8, (6, 15, -21)), (1, 0, -1), (0, 1, -1)⟩
def s60 : Fan := ⟨(8, (15, -21, 6)), (0, -1, 1), (1, -1, 0)⟩
def s61 : Fan := ⟨(8, (-21, 15, 6)), (-1, 1, 0), (-1, 0, 1)⟩
def s62 : Fan := ⟨(8, (15, 6, -21)), (1, 0, -1), (0, 1, -1)⟩
def s63 : Fan := ⟨(8, (6, -21, 15)), (0, -1, 1), (1, -1, 0)⟩
def s64 : Fan := ⟨(8, (21, -15, -6)), (1, -1, 0), (1, 0, -1)⟩
def s65 : Fan := ⟨(8, (-15, -6, 21)), (-1, 0, 1), (0, -1, 1)⟩
def s66 : Fan := ⟨(8, (-6, 21, -15)), (0, 1, -1), (-1, 1, 0)⟩
def s67 : Fan := ⟨(8, (21, -6, -15)), (1, -1, 0), (1, 0, -1)⟩
def s68 : Fan := ⟨(8, (-6, -15, 21)), (-1, 0, 1), (0, -1, 1)⟩
def s69 : Fan := ⟨(8, (-15, 21, -6)), (0, 1, -1), (-1, 1, 0)⟩
def s70 : Fan := ⟨(8, (30, -15, -15)), (1, -1, 0), (1, 0, -1)⟩
def s71 : Fan := ⟨(8, (-15, -15, 30)), (-1, 0, 1), (0, -1, 1)⟩
def s72 : Fan := ⟨(8, (-15, 30, -15)), (0, 1, -1), (-1, 1, 0)⟩
def fans : List Fan := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72]

def occurs (t : Event) : Prop := ∃ f ∈ fans, ∃ i j, f.ev i j = t

abbrev planar (p : Point) := p.1 + p.2.1 + p.2.2 = 0
abbrev outward (a u v : ℤ) :=
  (0 ≤ a → 0 ≤ u ∧ 0 ≤ v) ∧ (a ≤ 0 → u ≤ 0 ∧ v ≤ 0)
abbrev regular (f : Fan) :=
  planar f.b.2 ∧ planar f.u ∧ planar f.v ∧
  outward f.b.2.1 f.u.1 f.v.1 ∧ outward f.b.2.2.1 f.u.2.1 f.v.2.1 ∧
  outward f.b.2.2.2 f.u.2.2 f.v.2.2 ∧ (f.u = 0 → f.v = 0) ∧ (f.v ≠ 0 → f.u ≠ f.v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma reg : ∀ f ∈ fans, regular f := by decide +kernel

/- 若两块内部相交，每个坐标差的绝对值至多 6，故由模 15 的余数唯一确定。
再利用每个坐标沿其初始符号向外移动，排除不同扇区间的伪交点。 -/
def res (a b : ℤ) := (a - b + 7) % 15 - 7
def delta (p q : Point) : Point := (res p.1 q.1, res p.2.1 q.2.1, res p.2.2 q.2.2)
abbrev possible (a b : ℤ) :=
  (0 ≤ a → b ≤ 0 → a-b ≤ res a b) ∧ (a ≤ 0 → 0 ≤ b → res a b ≤ a-b)

local instance (n m : ℕ) (p q : Point) : Decidable (overlap n p m q) := by
  unfold overlap inside
  dsimp only
  infer_instance

abbrev apart (f g : Fan) :=
  let p := f.b.2
  let q := g.b.2
  ¬ (planar (delta p q) ∧ overlap f.b.1 (delta p q) g.b.1 0 ∧
    possible p.1 q.1 ∧ possible p.2.1 q.2.1 ∧ possible p.2.2 q.2.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma separated : fans.Pairwise apart := by decide +kernel

abbrev goes (a x : ℤ) := x % 15 = a % 15 ∧ (0 ≤ a → a ≤ x) ∧ (a ≤ 0 → x ≤ a)

lemma travels {a u v : ℤ} (h : outward a u v) (i j : ℕ) :
    goes a (a + 15 * (i : ℤ) * u + 15 * (j : ℤ) * v) := by
  rw [mul_assoc, mul_assoc 15 (j : ℤ)]
  refine ⟨by omega, fun ha => ?_, fun ha => ?_⟩
  · have h1 := mul_nonneg (Int.natCast_nonneg i) (h.1 ha).1
    have h2 := mul_nonneg (Int.natCast_nonneg j) (h.1 ha).2
    omega
  · have h1 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) (h.2 ha).1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg j) (h.2 ha).2
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma motion {f : Fan} (hf : f ∈ fans) (i j : ℕ) :
    let p := (f.ev i j).2
    planar p ∧ goes f.b.2.1 p.1 ∧ goes f.b.2.2.1 p.2.1 ∧ goes f.b.2.2.2 p.2.2 := by
  obtain ⟨hb, hu, hv, hx, hy, hz, _⟩ := reg f hf
  refine ⟨?_, travels hx i j, travels hy i j, travels hz i j⟩
  unfold planar at *
  change f.b.2.1 + 15 * (i : ℤ) * f.u.1 + 15 * (j : ℤ) * f.v.1 +
    (f.b.2.2.1 + 15 * (i : ℤ) * f.u.2.1 + 15 * (j : ℤ) * f.v.2.1) +
    (f.b.2.2.2 + 15 * (i : ℤ) * f.u.2.2 + 15 * (j : ℤ) * f.v.2.2) = 0
  linear_combination hb + 15 * (i : ℤ) * hu + 15 * (j : ℤ) * hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma near {a b x y : ℤ} (hx : goes a x) (hy : goes b y) (h : |x-y| ≤ 6) :
    x-y = res a b ∧ possible a b := by
  unfold goes at hx hy
  unfold possible res
  rw [abs_le] at h
  have e : x-y = (a-b+7)%15-7 := by omega
  exact ⟨e, by constructor <;> intro ha hb <;> omega⟩

lemma bounds {n m : ℕ} {p q : Point} (hp : planar p) (hq : planar q)
    (h : overlap n p m q) :
    |p.1-q.1| ≤ 6 ∧ |p.2.1-q.2.1| ≤ 6 ∧ |p.2.2-q.2.2| ≤ 6 := by
  simp only [overlap, inside, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    abs_lt, abs_le, planar] at *
  split_ifs at h <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma collide {f g : Fan} (hf : f ∈ fans) (hg : g ∈ fans) {i j k l : ℕ}
    (h : overlap (f.ev i j).1 (f.ev i j).2 (g.ev k l).1 (g.ev k l).2) :
    (f.ev i j).2 - (g.ev k l).2 = delta f.b.2 g.b.2 ∧ ¬ apart f g := by
  obtain ⟨hp, hx, hy, hz⟩ := motion hf i j
  obtain ⟨hq, hX, hY, hZ⟩ := motion hg k l
  obtain ⟨a,b,c⟩ := bounds hp hq h
  obtain ⟨e,ex⟩ := near hx hX a
  obtain ⟨d,ey⟩ := near hy hY b
  obtain ⟨r,ez⟩ := near hz hZ c
  have E : (f.ev i j).2 - (g.ev k l).2 = delta f.b.2 g.b.2 :=
    Prod.ext e (Prod.ext d r)
  refine ⟨E, fun ha => ha ⟨?_, ?_, ex, ey, ez⟩⟩
  · rw [← E]
    simp only [planar, Prod.fst_sub, Prod.snd_sub] at *
    omega
  · simp only [overlap, up_ev, E, sub_zero] at h ⊢
    exact h

lemma flip_overlap {n m : ℕ} {p q : Point} (h : overlap n p m q) : overlap m q n p := by
  cases a : up n <;> cases b : up m <;>
    simp [overlap, a, b, inside, abs_lt] at h ⊢ <;> omega

def weight (p q : Point) : ℤ :=
  p.1.sign*q.1 + p.2.1.sign*q.2.1 + p.2.2.sign*q.2.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wt : ∀ f ∈ fans, weight f.b.2 f.u = (if f.u = 0 then 0 else 2) ∧
    weight f.b.2 f.v = (if f.v = 0 then 0 else 2) := by decide +kernel

lemma wt_add (p q r : Point) : weight p (q+r) = weight p q + weight p r := by
  simp only [weight, Prod.fst_add, Prod.snd_add]
  ring

lemma wt_shift (p u : Point) (i : ℕ) (h : weight p u = if u = 0 then 0 else 2) :
    2 * weight p (shift u i).2 = 15 * ((shift u i).1 : ℤ) := by
  have e : weight p (shift u i).2 = 15 * (i : ℤ) * weight p u := by
    simp only [weight, shift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e, h]
  by_cases hu : u = 0 <;> simp [shift, hu]
  ring

lemma clock_eq {f : Fan} (hf : f ∈ fans) (i j : ℕ) :
    2 * weight f.b.2 (f.ev i j).2 = 2 * weight f.b.2 f.b.2 +
    15 * (((f.ev i j).1 : ℤ) - f.b.1) := by
  simp only [Fan.ev, Prod.fst_add, Prod.snd_add, Nat.cast_add, wt_add]
  linarith [wt_shift _ _ i (wt f hf).1, wt_shift _ _ j (wt f hf).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma collision_time {t r : Event} (ht : occurs t) (hr : occurs r)
    (h : overlap t.1 t.2 r.1 r.2) : t.1 = r.1 := by
  obtain ⟨f,hf,i,j,rfl⟩ := ht
  obtain ⟨g,hg,k,l,rfl⟩ := hr
  have e : f = g := by
    have hh : ∀ ⦃a⦄, a ∈ fans → ∀ ⦃b⦄, b ∈ fans → (a = b ∨ apart a b ∨ apart b a) :=
      List.Pairwise.forall_of_forall_of_flip (R := fun a b => a = b ∨ apart a b ∨ apart b a)
        (fun _ _ => Or.inl rfl) (separated.imp fun h' => Or.inr (Or.inl h'))
          (separated.imp fun h' => Or.inr (Or.inr h'))
    rcases hh hf hg with h'|h'|h'
    · exact h'
    · exact ((collide hf hg h).2 h').elim
    · exact ((collide hg hf (flip_overlap h)).2 h').elim
  subst g
  have he := (collide hf hf h).1
  have hd : delta f.b.2 f.b.2 = 0 := by simp [delta, res]
  rw [hd, sub_eq_zero] at he
  have h1 := clock_eq hf i j
  rw [he] at h1
  have h2 := clock_eq hf k l
  omega

/- 每个位置既要说明它从哪一块生成，又要解释它的三个候选后继。
后继要么也在表中，要么给出一块严格早于它的、会与它重叠的三角形。 -/
def dx (d : ℤ) : Point := (2*d,-d,-d)
def dy (d : ℤ) : Point := (-d,2*d,-d)
def dz (d : ℤ) : Point := (-d,-d,2*d)
def child (t : Event) (dir : ℤ → Point) : Event :=
  (t.1 + 1, t.2 + dir (stride (t.1 + 1)))
abbrev leads (p t : Event) := t = child p dx ∨ t = child p dy ∨ t = child p dz
abbrev accounts (q t : Event) := t = q ∨ q.1 < t.1 ∧ overlap t.1 t.2 q.1 q.2
def good (t : Event) : Prop :=
  (t = 0 ∨ ∃ p, occurs p ∧ leads p t) ∧
  ∀ r, leads t r → ∃ q, occurs q ∧ accounts q r

def works (f : Fan) := ∀ i j, good (f.ev i j)

def spanAt (f : Fan) (i j : ℕ) := shift f.u i + shift f.v j
abbrev accepts (g : Fan) (u : Point) := u = 0 ∨ u = g.u ∨ u = g.v

lemma slide {g : Fan} {u : Point} (h : accepts g u) (i j k : ℕ) :
    ∃ a b, g.ev a b = g.ev i j + shift u k := by
  rcases h with rfl|rfl|rfl
  · exact ⟨i,j,by simp⟩
  · exact ⟨i+k,j,by simp only [Fan.ev, shift_add]; ac_rfl⟩
  · exact ⟨i,j+k,by simp only [Fan.ev, shift_add, add_assoc]⟩

def covers (f : Fan) (t : Event) := ∀ i j, occurs (t + spanAt f i j)
lemma cover (f g : Fan) (a b : ℕ) (hg : g ∈ fans)
    (h : accepts g f.u ∧ accepts g f.v) : covers f (g.ev a b) := by
  intro i j
  obtain ⟨x,y,e⟩ := slide h.1 a b i
  obtain ⟨v,w,d⟩ := slide h.2 x y j
  exact ⟨g,hg,v,w,by rw [d,e,spanAt,add_assoc]⟩

lemma periodic (f : Fan) (i j n : ℕ) :
    up (n+(spanAt f i j).1) = up n ∧ stride (n+(spanAt f i j).1) = stride n := by
  have h : (spanAt f i j).1 % 4 = 0 := by
    simp only [spanAt, shift, Prod.fst_add]
    split_ifs <;> omega
  simp only [stride, up, show (n+(spanAt f i j).1)%4 = n%4 by omega,
    show (n+(spanAt f i j).1)%2 = n%2 by omega]
  exact ⟨trivial,rfl⟩

lemma child_add (f : Fan) (i j : ℕ) (t : Event) (dir : ℤ → Point) :
    child (t + spanAt f i j) dir = child t dir + spanAt f i j := by
  simp only [child, Prod.fst_add, Prod.snd_add,
    show t.1 + (spanAt f i j).1 + 1 = t.1 + 1 + (spanAt f i j).1 by omega,
    (periodic f i j _).2]
  exact Prod.ext rfl (add_right_comm _ _ _)

lemma account_add (f : Fan) (i j : ℕ) {q t : Event} (h : accounts q t) :
    accounts (q + spanAt f i j) (t + spanAt f i j) := by
  rcases h with rfl|⟨h1,h2⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨Nat.add_lt_add_right h1 _, ?_⟩
    simp only [overlap, Prod.fst_add, Prod.snd_add, (periodic f i j _).1,
      add_sub_add_right_eq_sub] at *
    exact h2

lemma certify (f : Fan) {p x y z : Event}
    (hp : covers f p) (hx : covers f x) (hy : covers f y) (hz : covers f z)
    (h : ((f.b = 0 ∧ f.u = 0 ∧ f.v = 0) ∨ leads p f.b) ∧
      accounts x (child f.b dx) ∧ accounts y (child f.b dy) ∧ accounts z (child f.b dz)) :
    works f := by
  intro i j
  rw [show f.ev i j = f.b + spanAt f i j by simp [Fan.ev, spanAt, add_assoc]]
  constructor
  · rcases h.1 with ⟨a,b,c⟩|h'
    · left
      simp [spanAt,a,b,c]
    · right
      refine ⟨_,hp i j,?_⟩
      simp only [leads, child_add]
      exact h'.imp (fun e => congrArg (· + spanAt f i j) e)
        (Or.imp (fun e => congrArg (· + spanAt f i j) e) (fun e => congrArg (· + spanAt f i j) e))
  · intro r hr
    rcases hr with rfl|rfl|rfl
    · rw [child_add]
      exact ⟨_,hx i j,account_add f i j h.2.1⟩
    · rw [child_add]
      exact ⟨_,hy i j,account_add f i j h.2.2.1⟩
    · rw [child_add]
      exact ⟨_,hz i j,account_add f i j h.2.2.2⟩

def edgeU (f : Fan) : Fan := { f with u := 0 }
def restU (f : Fan) : Fan := { f with b := f.b + shift f.u 1 }
def edgeV (f : Fan) : Fan := { f with v := 0 }
def restV (f : Fan) : Fan := { f with b := f.b + shift f.v 1 }

lemma splitU (f : Fan) (a : works (edgeU f)) (b : works (restU f)) : works f := by
  rintro (_|i) j
  · simpa [Fan.ev, edgeU] using a 0 j
  · rw [show f.ev (i+1) j = (restU f).ev i j by
      simp only [Fan.ev, restU, shift_add]; ac_rfl]
    exact b i j

lemma splitV (f : Fan) (a : works (edgeV f)) (b : works (restV f)) : works f := by
  rintro i (_|j)
  · simpa [Fan.ev, edgeV] using a i 0
  · rw [show f.ev i (j+1) = (restV f).ev i j by
      simp only [Fan.ev, restV, shift_add]; ac_rfl]
    exact b i j

/- 下列证书依次列出前驱、沿三条轴扩展的目标或阻挡者。
若边界上的证书和内部不同，先按相应参数为零或为正拆分。 -/
lemma m0 : s0 ∈ fans := by decide +kernel
lemma m1 : s1 ∈ fans := by decide +kernel
lemma m2 : s2 ∈ fans := by decide +kernel
lemma m3 : s3 ∈ fans := by decide +kernel
lemma m4 : s4 ∈ fans := by decide +kernel
lemma m5 : s5 ∈ fans := by decide +kernel
lemma m6 : s6 ∈ fans := by decide +kernel
lemma m7 : s7 ∈ fans := by decide +kernel
lemma m8 : s8 ∈ fans := by decide +kernel
lemma m9 : s9 ∈ fans := by decide +kernel
lemma m10 : s10 ∈ fans := by decide +kernel
lemma m11 : s11 ∈ fans := by decide +kernel
lemma m12 : s12 ∈ fans := by decide +kernel
lemma m13 : s13 ∈ fans := by decide +kernel
lemma m14 : s14 ∈ fans := by decide +kernel
lemma m15 : s15 ∈ fans := by decide +kernel
lemma m16 : s16 ∈ fans := by decide +kernel
lemma m17 : s17 ∈ fans := by decide +kernel
lemma m18 : s18 ∈ fans := by decide +kernel
lemma m19 : s19 ∈ fans := by decide +kernel
lemma m20 : s20 ∈ fans := by decide +kernel
lemma m21 : s21 ∈ fans := by decide +kernel
lemma m22 : s22 ∈ fans := by decide +kernel
lemma m23 : s23 ∈ fans := by decide +kernel
lemma m24 : s24 ∈ fans := by decide +kernel
lemma m25 : s25 ∈ fans := by decide +kernel
lemma m26 : s26 ∈ fans := by decide +kernel
lemma m27 : s27 ∈ fans := by decide +kernel
lemma m28 : s28 ∈ fans := by decide +kernel
lemma m29 : s29 ∈ fans := by decide +kernel
lemma m30 : s30 ∈ fans := by decide +kernel
lemma m31 : s31 ∈ fans := by decide +kernel
lemma m32 : s32 ∈ fans := by decide +kernel
lemma m33 : s33 ∈ fans := by decide +kernel
lemma m34 : s34 ∈ fans := by decide +kernel
lemma m35 : s35 ∈ fans := by decide +kernel
lemma m36 : s36 ∈ fans := by decide +kernel
lemma m37 : s37 ∈ fans := by decide +kernel
lemma m38 : s38 ∈ fans := by decide +kernel
lemma m39 : s39 ∈ fans := by decide +kernel
lemma m40 : s40 ∈ fans := by decide +kernel
lemma m41 : s41 ∈ fans := by decide +kernel
lemma m42 : s42 ∈ fans := by decide +kernel
lemma m43 : s43 ∈ fans := by decide +kernel
lemma m44 : s44 ∈ fans := by decide +kernel
lemma m45 : s45 ∈ fans := by decide +kernel
lemma m46 : s46 ∈ fans := by decide +kernel
lemma m47 : s47 ∈ fans := by decide +kernel
lemma m48 : s48 ∈ fans := by decide +kernel
lemma m49 : s49 ∈ fans := by decide +kernel
lemma m50 : s50 ∈ fans := by decide +kernel
lemma m51 : s51 ∈ fans := by decide +kernel
lemma m52 : s52 ∈ fans := by decide +kernel
lemma m53 : s53 ∈ fans := by decide +kernel
lemma m54 : s54 ∈ fans := by decide +kernel
lemma m55 : s55 ∈ fans := by decide +kernel
lemma m56 : s56 ∈ fans := by decide +kernel
lemma m57 : s57 ∈ fans := by decide +kernel
lemma m58 : s58 ∈ fans := by decide +kernel
lemma m59 : s59 ∈ fans := by decide +kernel
lemma m60 : s60 ∈ fans := by decide +kernel
lemma m61 : s61 ∈ fans := by decide +kernel
lemma m62 : s62 ∈ fans := by decide +kernel
lemma m63 : s63 ∈ fans := by decide +kernel
lemma m64 : s64 ∈ fans := by decide +kernel
lemma m65 : s65 ∈ fans := by decide +kernel
lemma m66 : s66 ∈ fans := by decide +kernel
lemma m67 : s67 ∈ fans := by decide +kernel
lemma m68 : s68 ∈ fans := by decide +kernel
lemma m69 : s69 ∈ fans := by decide +kernel
lemma m70 : s70 ∈ fans := by decide +kernel
lemma m71 : s71 ∈ fans := by decide +kernel
lemma m72 : s72 ∈ fans := by decide +kernel

lemma w0 : works s0 :=
  (certify s0
    (cover s0 s0 0 0 m0 (by decide +kernel))
    (cover s0 s1 0 0 m1 (by decide +kernel))
    (cover s0 s3 0 0 m3 (by decide +kernel))
    (cover s0 s2 0 0 m2 (by decide +kernel)) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma w1 : works s1 :=
  (splitU s1
  (splitV (edgeU s1)
  (certify (edgeV (edgeU s1))
    (cover (edgeV (edgeU s1)) s0 0 0 m0 (by decide +kernel))
    (cover (edgeV (edgeU s1)) s4 0 0 m4 (by decide +kernel))
    (cover (edgeV (edgeU s1)) s3 0 0 m3 (by decide +kernel))
    (cover (edgeV (edgeU s1)) s2 0 0 m2 (by decide +kernel)) (by decide +kernel))
  (certify (restV (edgeU s1))
    (cover (restV (edgeU s1)) s24 0 0 m24 (by decide +kernel))
    (cover (restV (edgeU s1)) s4 0 1 m4 (by decide +kernel))
    (cover (restV (edgeU s1)) s29 0 0 m29 (by decide +kernel))
    (cover (restV (edgeU s1)) s34 0 0 m34 (by decide +kernel)) (by decide +kernel)))
  (splitV (restU s1)
  (certify (edgeV (restU s1))
    (cover (edgeV (restU s1)) s14 0 0 m14 (by decide +kernel))
    (cover (edgeV (restU s1)) s4 1 0 m4 (by decide +kernel))
    (cover (edgeV (restU s1)) s37 0 0 m37 (by decide +kernel))
    (cover (edgeV (restU s1)) s33 0 0 m33 (by decide +kernel)) (by decide +kernel))
  (certify (restV (restU s1))
    (cover (restV (restU s1)) s55 0 0 m55 (by decide +kernel))
    (cover (restV (restU s1)) s4 1 1 m4 (by decide +kernel))
    (cover (restV (restU s1)) s37 0 1 m37 (by decide +kernel))
    (cover (restV (restU s1)) s34 1 0 m34 (by decide +kernel)) (by decide +kernel))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma w2 : works s2 :=
  (splitU s2
  (splitV (edgeU s2)
  (certify (edgeV (edgeU s2))
    (cover (edgeV (edgeU s2)) s0 0 0 m0 (by decide +kernel))
    (cover (edgeV (edgeU s2)) s1 0 0 m1 (by decide +kernel))
    (cover (edgeV (edgeU s2)) s3 0 0 m3 (by decide +kernel))
    (cover (edgeV (edgeU s2)) s5 0 0 m5 (by decide +kernel)) (by decide +kernel))
  (certify (restV (edgeU s2))
    (cover (restV (edgeU s2)) s22 0 0 m22 (by decide +kernel))
    (cover (restV (edgeU s2)) s30 0 0 m30 (by decide +kernel))
    (cover (restV (edgeU s2)) s35 0 0 m35 (by decide +kernel))
    (cover (restV (edgeU s2)) s5 0 1 m5 (by decide +kernel)) (by decide +kernel)))
  (splitV (restU s2)
  (certify (edgeV (restU s2))
    (cover (edgeV (restU s2)) s15 0 0 m15 (by decide +kernel))
    (cover (edgeV (restU s2)) s38 0 0 m38 (by decide +kernel))
    (cover (edgeV (restU s2)) s31 0 0 m31 (by decide +kernel))
    (cover (edgeV (restU s2)) s5 1 0 m5 (by decide +kernel)) (by decide +kernel))
  (certify (restV (restU s2))
    (cover (restV (restU s2)) s56 0 0 m56 (by decide +kernel))
    (cover (restV (restU s2)) s38 0 1 m38 (by decide +kernel))
    (cover (restV (restU s2)) s35 1 0 m35 (by decide +kernel))
    (cover (restV (restU s2)) s5 1 1 m5 (by decide +kernel)) (by decide +kernel))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma w3 : works s3 :=
  (splitU s3
  (splitV (edgeU s3)
  (certify (edgeV (edgeU s3))
    (cover (edgeV (edgeU s3)) s0 0 0 m0 (by decide +kernel))
    (cover (edgeV (edgeU s3)) s1 0 0 m1 (by decide +kernel))
    (cover (edgeV (edgeU s3)) s6 0 0 m6 (by decide +kernel))
    (cover (edgeV (edgeU s3)) s2 0 0 m2 (by decide +kernel)) (by decide +kernel))
  (certify (restV (edgeU s3))
    (cover (restV (edgeU s3)) s23 0 0 m23 (by decide +kernel))
    (cover (restV (edgeU s3)) s36 0 0 m36 (by decide +kernel))
    (cover (restV (edgeU s3)) s6 0 1 m6 (by decide +kernel))
    (cover (restV (edgeU s3)) s28 0 0 m28 (by decide +kernel)) (by decide +kernel)))
  (splitV (restU s3)
  (certify (edgeV (restU s3))
    (cover (edgeV (restU s3)) s13 0 0 m13 (by decide +kernel))
    (cover (edgeV (restU s3)) s32 0 0 m32 (by decide +kernel))
    (cover (edgeV (restU s3)) s6 1 0 m6 (by decide +kernel))
    (cover (edgeV (restU s3)) s39 0 0 m39 (by decide +kernel)) (by decide +kernel))
  (certify (restV (restU s3))
    (cover (restV (restU s3)) s57 0 0 m57 (by decide +kernel))
    (cover (restV (restU s3)) s36 1 0 m36 (by decide +kernel))
    (cover (restV (restU s3)) s6 1 1 m6 (by decide +kernel))
    (cover (restV (restU s3)) s39 0 1 m39 (by decide +kernel)) (by decide +kernel))))

lemma w4 : works s4 :=
  (certify s4
    (cover s4 s1 0 0 m1 (by decide +kernel))
    (cover s4 s1 0 0 m1 (by decide +kernel))
    (cover s4 s10 0 0 m10 (by decide +kernel))
    (cover s4 s7 0 0 m7 (by decide +kernel)) (by decide +kernel))

lemma w5 : works s5 :=
  (certify s5
    (cover s5 s2 0 0 m2 (by decide +kernel))
    (cover s5 s11 0 0 m11 (by decide +kernel))
    (cover s5 s8 0 0 m8 (by decide +kernel))
    (cover s5 s2 0 0 m2 (by decide +kernel)) (by decide +kernel))

lemma w6 : works s6 :=
  (certify s6
    (cover s6 s3 0 0 m3 (by decide +kernel))
    (cover s6 s9 0 0 m9 (by decide +kernel))
    (cover s6 s3 0 0 m3 (by decide +kernel))
    (cover s6 s12 0 0 m12 (by decide +kernel)) (by decide +kernel))

lemma w7 : works s7 :=
  (splitU s7
  (certify (edgeU s7)
    (cover (edgeU s7) s4 0 0 m4 (by decide +kernel))
    (cover (edgeU s7) s21 0 0 m21 (by decide +kernel))
    (cover (edgeU s7) s10 0 0 m10 (by decide +kernel))
    (cover (edgeU s7) s24 0 0 m24 (by decide +kernel)) (by decide +kernel))
  (certify (restU s7)
    (cover (restU s7) s4 1 0 m4 (by decide +kernel))
    (cover (restU s7) s61 0 0 m61 (by decide +kernel))
    (cover (restU s7) s10 1 0 m10 (by decide +kernel))
    (cover (restU s7) s55 0 0 m55 (by decide +kernel)) (by decide +kernel)))

lemma w8 : works s8 :=
  (splitU s8
  (certify (edgeU s8)
    (cover (edgeU s8) s5 0 0 m5 (by decide +kernel))
    (cover (edgeU s8) s11 0 0 m11 (by decide +kernel))
    (cover (edgeU s8) s22 0 0 m22 (by decide +kernel))
    (cover (edgeU s8) s19 0 0 m19 (by decide +kernel)) (by decide +kernel))
  (certify (restU s8)
    (cover (restU s8) s5 1 0 m5 (by decide +kernel))
    (cover (restU s8) s11 1 0 m11 (by decide +kernel))
    (cover (restU s8) s56 0 0 m56 (by decide +kernel))
    (cover (restU s8) s62 0 0 m62 (by decide +kernel)) (by decide +kernel)))

lemma w9 : works s9 :=
  (splitU s9
  (certify (edgeU s9)
    (cover (edgeU s9) s6 0 0 m6 (by decide +kernel))
    (cover (edgeU s9) s23 0 0 m23 (by decide +kernel))
    (cover (edgeU s9) s20 0 0 m20 (by decide +kernel))
    (cover (edgeU s9) s12 0 0 m12 (by decide +kernel)) (by decide +kernel))
  (certify (restU s9)
    (cover (restU s9) s6 1 0 m6 (by decide +kernel))
    (cover (restU s9) s57 0 0 m57 (by decide +kernel))
    (cover (restU s9) s63 0 0 m63 (by decide +kernel))
    (cover (restU s9) s12 1 0 m12 (by decide +kernel)) (by decide +kernel)))

lemma w10 : works s10 :=
  (splitV s10
  (certify (edgeV s10)
    (cover (edgeV s10) s4 0 0 m4 (by decide +kernel))
    (cover (edgeV s10) s17 0 0 m17 (by decide +kernel))
    (cover (edgeV s10) s14 0 0 m14 (by decide +kernel))
    (cover (edgeV s10) s7 0 0 m7 (by decide +kernel)) (by decide +kernel))
  (certify (restV s10)
    (cover (restV s10) s4 0 1 m4 (by decide +kernel))
    (cover (restV s10) s58 0 0 m58 (by decide +kernel))
    (cover (restV s10) s55 0 0 m55 (by decide +kernel))
    (cover (restV s10) s7 0 1 m7 (by decide +kernel)) (by decide +kernel)))

lemma w11 : works s11 :=
  (splitV s11
  (certify (edgeV s11)
    (cover (edgeV s11) s5 0 0 m5 (by decide +kernel))
    (cover (edgeV s11) s15 0 0 m15 (by decide +kernel))
    (cover (edgeV s11) s8 0 0 m8 (by decide +kernel))
    (cover (edgeV s11) s18 0 0 m18 (by decide +kernel)) (by decide +kernel))
  (certify (restV s11)
    (cover (restV s11) s5 0 1 m5 (by decide +kernel))
    (cover (restV s11) s56 0 0 m56 (by decide +kernel))
    (cover (restV s11) s8 0 1 m8 (by decide +kernel))
    (cover (restV s11) s59 0 0 m59 (by decide +kernel)) (by decide +kernel)))

lemma w12 : works s12 :=
  (splitV s12
  (certify (edgeV s12)
    (cover (edgeV s12) s6 0 0 m6 (by decide +kernel))
    (cover (edgeV s12) s9 0 0 m9 (by decide +kernel))
    (cover (edgeV s12) s16 0 0 m16 (by decide +kernel))
    (cover (edgeV s12) s13 0 0 m13 (by decide +kernel)) (by decide +kernel))
  (certify (restV s12)
    (cover (restV s12) s6 0 1 m6 (by decide +kernel))
    (cover (restV s12) s9 0 1 m9 (by decide +kernel))
    (cover (restV s12) s60 0 0 m60 (by decide +kernel))
    (cover (restV s12) s57 0 0 m57 (by decide +kernel)) (by decide +kernel)))

lemma w13 : works s13 :=
  (certify s13
    (cover s13 s12 0 0 m12 (by decide +kernel))
    (cover s13 s32 0 0 m32 (by decide +kernel))
    (cover s13 s3 1 0 m3 (by decide +kernel))
    (cover s13 s12 0 0 m12 (by decide +kernel)) (by decide +kernel))

lemma w14 : works s14 :=
  (certify s14
    (cover s14 s10 0 0 m10 (by decide +kernel))
    (cover s14 s1 1 0 m1 (by decide +kernel))
    (cover s14 s10 0 0 m10 (by decide +kernel))
    (cover s14 s33 0 0 m33 (by decide +kernel)) (by decide +kernel))

lemma w15 : works s15 :=
  (certify s15
    (cover s15 s11 0 0 m11 (by decide +kernel))
    (cover s15 s11 0 0 m11 (by decide +kernel))
    (cover s15 s31 0 0 m31 (by decide +kernel))
    (cover s15 s2 1 0 m2 (by decide +kernel)) (by decide +kernel))

lemma w16 : works s16 :=
  (certify s16
    (cover s16 s12 0 0 m12 (by decide +kernel))
    (cover s16 s26 0 0 m26 (by decide +kernel))
    (cover s16 s6 0 0 m6 (by decide +kernel))
    (cover s16 s3 0 0 m3 (by decide +kernel)) (by decide +kernel))

lemma w17 : works s17 :=
  (certify s17
    (cover s17 s10 0 0 m10 (by decide +kernel))
    (cover s17 s4 0 0 m4 (by decide +kernel))
    (cover s17 s1 0 0 m1 (by decide +kernel))
    (cover s17 s27 0 0 m27 (by decide +kernel)) (by decide +kernel))

lemma w18 : works s18 :=
  (certify s18
    (cover s18 s11 0 0 m11 (by decide +kernel))
    (cover s18 s2 0 0 m2 (by decide +kernel))
    (cover s18 s25 0 0 m25 (by decide +kernel))
    (cover s18 s5 0 0 m5 (by decide +kernel)) (by decide +kernel))

lemma w19 : works s19 :=
  (certify s19
    (cover s19 s8 0 0 m8 (by decide +kernel))
    (cover s19 s27 0 0 m27 (by decide +kernel))
    (cover s19 s2 0 0 m2 (by decide +kernel))
    (cover s19 s5 0 0 m5 (by decide +kernel)) (by decide +kernel))

lemma w20 : works s20 :=
  (certify s20
    (cover s20 s9 0 0 m9 (by decide +kernel))
    (cover s20 s3 0 0 m3 (by decide +kernel))
    (cover s20 s6 0 0 m6 (by decide +kernel))
    (cover s20 s25 0 0 m25 (by decide +kernel)) (by decide +kernel))

lemma w21 : works s21 :=
  (certify s21
    (cover s21 s7 0 0 m7 (by decide +kernel))
    (cover s21 s4 0 0 m4 (by decide +kernel))
    (cover s21 s26 0 0 m26 (by decide +kernel))
    (cover s21 s1 0 0 m1 (by decide +kernel)) (by decide +kernel))

lemma w22 : works s22 :=
  (certify s22
    (cover s22 s8 0 0 m8 (by decide +kernel))
    (cover s22 s30 0 0 m30 (by decide +kernel))
    (cover s22 s8 0 0 m8 (by decide +kernel))
    (cover s22 s2 0 1 m2 (by decide +kernel)) (by decide +kernel))

lemma w23 : works s23 :=
  (certify s23
    (cover s23 s9 0 0 m9 (by decide +kernel))
    (cover s23 s9 0 0 m9 (by decide +kernel))
    (cover s23 s3 0 1 m3 (by decide +kernel))
    (cover s23 s28 0 0 m28 (by decide +kernel)) (by decide +kernel))

lemma w24 : works s24 :=
  (certify s24
    (cover s24 s7 0 0 m7 (by decide +kernel))
    (cover s24 s1 0 1 m1 (by decide +kernel))
    (cover s24 s29 0 0 m29 (by decide +kernel))
    (cover s24 s7 0 0 m7 (by decide +kernel)) (by decide +kernel))

lemma w25 : works s25 :=
  (splitU s25
  (certify (edgeU s25)
    (cover (edgeU s25) s18 0 0 m18 (by decide +kernel))
    (cover (edgeU s25) s2 0 0 m2 (by decide +kernel))
    (cover (edgeU s25) s40 0 0 m40 (by decide +kernel))
    (cover (edgeU s25) s43 0 0 m43 (by decide +kernel)) (by decide +kernel))
  (certify (restU s25)
    (cover (restU s25) s64 0 0 m64 (by decide +kernel))
    (cover (restU s25) s28 0 0 m28 (by decide +kernel))
    (cover (restU s25) s40 1 0 m40 (by decide +kernel))
    (cover (restU s25) s43 1 0 m43 (by decide +kernel)) (by decide +kernel)))

lemma w26 : works s26 :=
  (splitU s26
  (certify (edgeU s26)
    (cover (edgeU s26) s16 0 0 m16 (by decide +kernel))
    (cover (edgeU s26) s41 0 0 m41 (by decide +kernel))
    (cover (edgeU s26) s44 0 0 m44 (by decide +kernel))
    (cover (edgeU s26) s3 0 0 m3 (by decide +kernel)) (by decide +kernel))
  (certify (restU s26)
    (cover (restU s26) s65 0 0 m65 (by decide +kernel))
    (cover (restU s26) s41 1 0 m41 (by decide +kernel))
    (cover (restU s26) s44 1 0 m44 (by decide +kernel))
    (cover (restU s26) s29 0 0 m29 (by decide +kernel)) (by decide +kernel)))

lemma w27 : works s27 :=
  (splitU s27
  (certify (edgeU s27)
    (cover (edgeU s27) s17 0 0 m17 (by decide +kernel))
    (cover (edgeU s27) s45 0 0 m45 (by decide +kernel))
    (cover (edgeU s27) s1 0 0 m1 (by decide +kernel))
    (cover (edgeU s27) s42 0 0 m42 (by decide +kernel)) (by decide +kernel))
  (certify (restU s27)
    (cover (restU s27) s66 0 0 m66 (by decide +kernel))
    (cover (restU s27) s45 1 0 m45 (by decide +kernel))
    (cover (restU s27) s30 0 0 m30 (by decide +kernel))
    (cover (restU s27) s42 1 0 m42 (by decide +kernel)) (by decide +kernel)))

lemma w28 : works s28 :=
  (splitV s28
  (certify (edgeV s28)
    (cover (edgeV s28) s23 0 0 m23 (by decide +kernel))
    (cover (edgeV s28) s40 0 0 m40 (by decide +kernel))
    (cover (edgeV s28) s3 0 1 m3 (by decide +kernel))
    (cover (edgeV s28) s46 0 0 m46 (by decide +kernel)) (by decide +kernel))
  (certify (restV s28)
    (cover (restV s28) s70 0 0 m70 (by decide +kernel))
    (cover (restV s28) s40 0 1 m40 (by decide +kernel))
    (cover (restV s28) s31 1 0 m31 (by decide +kernel))
    (cover (restV s28) s46 0 1 m46 (by decide +kernel)) (by decide +kernel)))

lemma w29 : works s29 :=
  (splitV s29
  (certify (edgeV s29)
    (cover (edgeV s29) s24 0 0 m24 (by decide +kernel))
    (cover (edgeV s29) s1 0 1 m1 (by decide +kernel))
    (cover (edgeV s29) s47 0 0 m47 (by decide +kernel))
    (cover (edgeV s29) s41 0 0 m41 (by decide +kernel)) (by decide +kernel))
  (certify (restV s29)
    (cover (restV s29) s71 0 0 m71 (by decide +kernel))
    (cover (restV s29) s32 1 0 m32 (by decide +kernel))
    (cover (restV s29) s47 0 1 m47 (by decide +kernel))
    (cover (restV s29) s41 0 1 m41 (by decide +kernel)) (by decide +kernel)))

lemma w30 : works s30 :=
  (splitV s30
  (certify (edgeV s30)
    (cover (edgeV s30) s22 0 0 m22 (by decide +kernel))
    (cover (edgeV s30) s48 0 0 m48 (by decide +kernel))
    (cover (edgeV s30) s42 0 0 m42 (by decide +kernel))
    (cover (edgeV s30) s2 0 1 m2 (by decide +kernel)) (by decide +kernel))
  (certify (restV s30)
    (cover (restV s30) s72 0 0 m72 (by decide +kernel))
    (cover (restV s30) s48 0 1 m48 (by decide +kernel))
    (cover (restV s30) s42 0 1 m42 (by decide +kernel))
    (cover (restV s30) s33 1 0 m33 (by decide +kernel)) (by decide +kernel)))

lemma w31 : works s31 :=
  (splitU s31
  (certify (edgeU s31)
    (cover (edgeU s31) s15 0 0 m15 (by decide +kernel))
    (cover (edgeU s31) s43 0 0 m43 (by decide +kernel))
    (cover (edgeU s31) s46 0 0 m46 (by decide +kernel))
    (cover (edgeU s31) s2 1 0 m2 (by decide +kernel)) (by decide +kernel))
  (certify (restU s31)
    (cover (restU s31) s70 0 0 m70 (by decide +kernel))
    (cover (restU s31) s43 1 0 m43 (by decide +kernel))
    (cover (restU s31) s46 1 0 m46 (by decide +kernel))
    (cover (restU s31) s28 0 1 m28 (by decide +kernel)) (by decide +kernel)))

lemma w32 : works s32 :=
  (splitU s32
  (certify (edgeU s32)
    (cover (edgeU s32) s13 0 0 m13 (by decide +kernel))
    (cover (edgeU s32) s47 0 0 m47 (by decide +kernel))
    (cover (edgeU s32) s3 1 0 m3 (by decide +kernel))
    (cover (edgeU s32) s44 0 0 m44 (by decide +kernel)) (by decide +kernel))
  (certify (restU s32)
    (cover (restU s32) s71 0 0 m71 (by decide +kernel))
    (cover (restU s32) s47 1 0 m47 (by decide +kernel))
    (cover (restU s32) s29 0 1 m29 (by decide +kernel))
    (cover (restU s32) s44 1 0 m44 (by decide +kernel)) (by decide +kernel)))

lemma w33 : works s33 :=
  (splitU s33
  (certify (edgeU s33)
    (cover (edgeU s33) s14 0 0 m14 (by decide +kernel))
    (cover (edgeU s33) s1 1 0 m1 (by decide +kernel))
    (cover (edgeU s33) s45 0 0 m45 (by decide +kernel))
    (cover (edgeU s33) s48 0 0 m48 (by decide +kernel)) (by decide +kernel))
  (certify (restU s33)
    (cover (restU s33) s72 0 0 m72 (by decide +kernel))
    (cover (restU s33) s30 0 1 m30 (by decide +kernel))
    (cover (restU s33) s45 1 0 m45 (by decide +kernel))
    (cover (restU s33) s48 1 0 m48 (by decide +kernel)) (by decide +kernel)))

lemma w34 : works s34 :=
  (certify s34
    (cover s34 s1 0 1 m1 (by decide +kernel))
    (cover s34 s7 0 0 m7 (by decide +kernel))
    (cover s34 s49 0 0 m49 (by decide +kernel))
    (cover s34 s1 0 1 m1 (by decide +kernel)) (by decide +kernel))

lemma w35 : works s35 :=
  (certify s35
    (cover s35 s2 0 1 m2 (by decide +kernel))
    (cover s35 s50 0 0 m50 (by decide +kernel))
    (cover s35 s2 0 1 m2 (by decide +kernel))
    (cover s35 s8 0 0 m8 (by decide +kernel)) (by decide +kernel))

lemma w36 : works s36 :=
  (certify s36
    (cover s36 s3 0 1 m3 (by decide +kernel))
    (cover s36 s3 0 1 m3 (by decide +kernel))
    (cover s36 s9 0 0 m9 (by decide +kernel))
    (cover s36 s51 0 0 m51 (by decide +kernel)) (by decide +kernel))

lemma w37 : works s37 :=
  (certify s37
    (cover s37 s1 1 0 m1 (by decide +kernel))
    (cover s37 s10 0 0 m10 (by decide +kernel))
    (cover s37 s1 1 0 m1 (by decide +kernel))
    (cover s37 s49 0 0 m49 (by decide +kernel)) (by decide +kernel))

lemma w38 : works s38 :=
  (certify s38
    (cover s38 s2 1 0 m2 (by decide +kernel))
    (cover s38 s2 1 0 m2 (by decide +kernel))
    (cover s38 s50 0 0 m50 (by decide +kernel))
    (cover s38 s11 0 0 m11 (by decide +kernel)) (by decide +kernel))

lemma w39 : works s39 :=
  (certify s39
    (cover s39 s3 1 0 m3 (by decide +kernel))
    (cover s39 s51 0 0 m51 (by decide +kernel))
    (cover s39 s12 0 0 m12 (by decide +kernel))
    (cover s39 s3 1 0 m3 (by decide +kernel)) (by decide +kernel))

lemma w40 : works s40 :=
  (splitV s40
  (certify (edgeV s40)
    (cover (edgeV s40) s25 0 0 m25 (by decide +kernel))
    (cover (edgeV s40) s23 0 0 m23 (by decide +kernel))
    (cover (edgeV s40) s20 0 0 m20 (by decide +kernel))
    (cover (edgeV s40) s9 0 0 m9 (by decide +kernel)) (by decide +kernel))
  (certify (restV s40)
    (cover (restV s40) s25 0 1 m25 (by decide +kernel))
    (cover (restV s40) s28 0 1 m28 (by decide +kernel))
    (cover (restV s40) s25 0 1 m25 (by decide +kernel))
    (cover (restV s40) s52 0 0 m52 (by decide +kernel)) (by decide +kernel)))

lemma w41 : works s41 :=
  (splitV s41
  (certify (edgeV s41)
    (cover (edgeV s41) s26 0 0 m26 (by decide +kernel))
    (cover (edgeV s41) s21 0 0 m21 (by decide +kernel))
    (cover (edgeV s41) s7 0 0 m7 (by decide +kernel))
    (cover (edgeV s41) s24 0 0 m24 (by decide +kernel)) (by decide +kernel))
  (certify (restV s41)
    (cover (restV s41) s26 0 1 m26 (by decide +kernel))
    (cover (restV s41) s26 0 1 m26 (by decide +kernel))
    (cover (restV s41) s53 0 0 m53 (by decide +kernel))
    (cover (restV s41) s29 0 1 m29 (by decide +kernel)) (by decide +kernel)))

lemma w42 : works s42 :=
  (splitV s42
  (certify (edgeV s42)
    (cover (edgeV s42) s27 0 0 m27 (by decide +kernel))
    (cover (edgeV s42) s8 0 0 m8 (by decide +kernel))
    (cover (edgeV s42) s22 0 0 m22 (by decide +kernel))
    (cover (edgeV s42) s19 0 0 m19 (by decide +kernel)) (by decide +kernel))
  (certify (restV s42)
    (cover (restV s42) s27 0 1 m27 (by decide +kernel))
    (cover (restV s42) s54 0 0 m54 (by decide +kernel))
    (cover (restV s42) s30 0 1 m30 (by decide +kernel))
    (cover (restV s42) s27 0 1 m27 (by decide +kernel)) (by decide +kernel)))

lemma w43 : works s43 :=
  (splitU s43
  (certify (edgeU s43)
    (cover (edgeU s43) s25 0 0 m25 (by decide +kernel))
    (cover (edgeU s43) s15 0 0 m15 (by decide +kernel))
    (cover (edgeU s43) s11 0 0 m11 (by decide +kernel))
    (cover (edgeU s43) s18 0 0 m18 (by decide +kernel)) (by decide +kernel))
  (certify (restU s43)
    (cover (restU s43) s25 1 0 m25 (by decide +kernel))
    (cover (restU s43) s31 1 0 m31 (by decide +kernel))
    (cover (restU s43) s52 0 0 m52 (by decide +kernel))
    (cover (restU s43) s25 1 0 m25 (by decide +kernel)) (by decide +kernel)))

lemma w44 : works s44 :=
  (splitU s44
  (certify (edgeU s44)
    (cover (edgeU s44) s26 0 0 m26 (by decide +kernel))
    (cover (edgeU s44) s12 0 0 m12 (by decide +kernel))
    (cover (edgeU s44) s16 0 0 m16 (by decide +kernel))
    (cover (edgeU s44) s13 0 0 m13 (by decide +kernel)) (by decide +kernel))
  (certify (restU s44)
    (cover (restU s44) s26 1 0 m26 (by decide +kernel))
    (cover (restU s44) s53 0 0 m53 (by decide +kernel))
    (cover (restU s44) s26 1 0 m26 (by decide +kernel))
    (cover (restU s44) s32 1 0 m32 (by decide +kernel)) (by decide +kernel)))

lemma w45 : works s45 :=
  (splitU s45
  (certify (edgeU s45)
    (cover (edgeU s45) s27 0 0 m27 (by decide +kernel))
    (cover (edgeU s45) s17 0 0 m17 (by decide +kernel))
    (cover (edgeU s45) s14 0 0 m14 (by decide +kernel))
    (cover (edgeU s45) s10 0 0 m10 (by decide +kernel)) (by decide +kernel))
  (certify (restU s45)
    (cover (restU s45) s27 1 0 m27 (by decide +kernel))
    (cover (restU s45) s27 1 0 m27 (by decide +kernel))
    (cover (restU s45) s33 1 0 m33 (by decide +kernel))
    (cover (restU s45) s54 0 0 m54 (by decide +kernel)) (by decide +kernel)))

lemma w46 : works s46 :=
  (certify s46
    (cover s46 s28 0 0 m28 (by decide +kernel))
    (cover s46 s52 0 0 m52 (by decide +kernel))
    (cover s46 s31 0 0 m31 (by decide +kernel))
    (cover s46 s28 0 0 m28 (by decide +kernel)) (by decide +kernel))

lemma w47 : works s47 :=
  (certify s47
    (cover s47 s29 0 0 m29 (by decide +kernel))
    (cover s47 s32 0 0 m32 (by decide +kernel))
    (cover s47 s29 0 0 m29 (by decide +kernel))
    (cover s47 s53 0 0 m53 (by decide +kernel)) (by decide +kernel))

lemma w48 : works s48 :=
  (certify s48
    (cover s48 s30 0 0 m30 (by decide +kernel))
    (cover s48 s30 0 0 m30 (by decide +kernel))
    (cover s48 s54 0 0 m54 (by decide +kernel))
    (cover s48 s33 0 0 m33 (by decide +kernel)) (by decide +kernel))

lemma w49 : works s49 :=
  (certify s49
    (cover s49 s34 0 0 m34 (by decide +kernel))
    (cover s49 s4 0 0 m4 (by decide +kernel))
    (cover s49 s61 0 0 m61 (by decide +kernel))
    (cover s49 s58 0 0 m58 (by decide +kernel)) (by decide +kernel))

lemma w50 : works s50 :=
  (certify s50
    (cover s50 s35 0 0 m35 (by decide +kernel))
    (cover s50 s62 0 0 m62 (by decide +kernel))
    (cover s50 s59 0 0 m59 (by decide +kernel))
    (cover s50 s5 0 0 m5 (by decide +kernel)) (by decide +kernel))

lemma w51 : works s51 :=
  (certify s51
    (cover s51 s36 0 0 m36 (by decide +kernel))
    (cover s51 s60 0 0 m60 (by decide +kernel))
    (cover s51 s6 0 0 m6 (by decide +kernel))
    (cover s51 s63 0 0 m63 (by decide +kernel)) (by decide +kernel))

lemma w52 : works s52 :=
  (certify s52
    (cover s52 s46 0 0 m46 (by decide +kernel))
    (cover s52 s70 0 0 m70 (by decide +kernel))
    (cover s52 s67 0 0 m67 (by decide +kernel))
    (cover s52 s64 0 0 m64 (by decide +kernel)) (by decide +kernel))

lemma w53 : works s53 :=
  (certify s53
    (cover s53 s47 0 0 m47 (by decide +kernel))
    (cover s53 s68 0 0 m68 (by decide +kernel))
    (cover s53 s65 0 0 m65 (by decide +kernel))
    (cover s53 s71 0 0 m71 (by decide +kernel)) (by decide +kernel))

lemma w54 : works s54 :=
  (certify s54
    (cover s54 s48 0 0 m48 (by decide +kernel))
    (cover s54 s66 0 0 m66 (by decide +kernel))
    (cover s54 s72 0 0 m72 (by decide +kernel))
    (cover s54 s69 0 0 m69 (by decide +kernel)) (by decide +kernel))

lemma w55 : works s55 :=
  (certify s55
    (cover s55 s7 1 0 m7 (by decide +kernel))
    (cover s55 s1 1 1 m1 (by decide +kernel))
    (cover s55 s10 0 1 m10 (by decide +kernel))
    (cover s55 s7 1 0 m7 (by decide +kernel)) (by decide +kernel))

lemma w56 : works s56 :=
  (certify s56
    (cover s56 s8 1 0 m8 (by decide +kernel))
    (cover s56 s11 0 1 m11 (by decide +kernel))
    (cover s56 s8 1 0 m8 (by decide +kernel))
    (cover s56 s2 1 1 m2 (by decide +kernel)) (by decide +kernel))

lemma w57 : works s57 :=
  (certify s57
    (cover s57 s9 1 0 m9 (by decide +kernel))
    (cover s57 s9 1 0 m9 (by decide +kernel))
    (cover s57 s3 1 1 m3 (by decide +kernel))
    (cover s57 s12 0 1 m12 (by decide +kernel)) (by decide +kernel))

lemma w58 : works s58 :=
  (certify s58
    (cover s58 s10 0 1 m10 (by decide +kernel))
    (cover s58 s4 0 1 m4 (by decide +kernel))
    (cover s58 s1 0 1 m1 (by decide +kernel))
    (cover s58 s34 0 0 m34 (by decide +kernel)) (by decide +kernel))

lemma w59 : works s59 :=
  (certify s59
    (cover s59 s11 0 1 m11 (by decide +kernel))
    (cover s59 s2 0 1 m2 (by decide +kernel))
    (cover s59 s35 0 0 m35 (by decide +kernel))
    (cover s59 s5 0 1 m5 (by decide +kernel)) (by decide +kernel))

lemma w60 : works s60 :=
  (certify s60
    (cover s60 s12 0 1 m12 (by decide +kernel))
    (cover s60 s36 0 0 m36 (by decide +kernel))
    (cover s60 s6 0 1 m6 (by decide +kernel))
    (cover s60 s3 0 1 m3 (by decide +kernel)) (by decide +kernel))

lemma w61 : works s61 :=
  (certify s61
    (cover s61 s7 1 0 m7 (by decide +kernel))
    (cover s61 s4 1 0 m4 (by decide +kernel))
    (cover s61 s37 0 0 m37 (by decide +kernel))
    (cover s61 s1 1 0 m1 (by decide +kernel)) (by decide +kernel))

lemma w62 : works s62 :=
  (certify s62
    (cover s62 s8 1 0 m8 (by decide +kernel))
    (cover s62 s38 0 0 m38 (by decide +kernel))
    (cover s62 s2 1 0 m2 (by decide +kernel))
    (cover s62 s5 1 0 m5 (by decide +kernel)) (by decide +kernel))

lemma w63 : works s63 :=
  (certify s63
    (cover s63 s9 1 0 m9 (by decide +kernel))
    (cover s63 s3 1 0 m3 (by decide +kernel))
    (cover s63 s6 1 0 m6 (by decide +kernel))
    (cover s63 s39 0 0 m39 (by decide +kernel)) (by decide +kernel))

lemma w64 : works s64 :=
  (certify s64
    (cover s64 s52 0 0 m52 (by decide +kernel))
    (cover s64 s28 0 0 m28 (by decide +kernel))
    (cover s64 s25 1 0 m25 (by decide +kernel))
    (cover s64 s46 0 0 m46 (by decide +kernel)) (by decide +kernel))

lemma w65 : works s65 :=
  (certify s65
    (cover s65 s53 0 0 m53 (by decide +kernel))
    (cover s65 s26 1 0 m26 (by decide +kernel))
    (cover s65 s47 0 0 m47 (by decide +kernel))
    (cover s65 s29 0 0 m29 (by decide +kernel)) (by decide +kernel))

lemma w66 : works s66 :=
  (certify s66
    (cover s66 s54 0 0 m54 (by decide +kernel))
    (cover s66 s48 0 0 m48 (by decide +kernel))
    (cover s66 s30 0 0 m30 (by decide +kernel))
    (cover s66 s27 1 0 m27 (by decide +kernel)) (by decide +kernel))

lemma w67 : works s67 :=
  (certify s67
    (cover s67 s52 0 0 m52 (by decide +kernel))
    (cover s67 s31 0 0 m31 (by decide +kernel))
    (cover s67 s46 0 0 m46 (by decide +kernel))
    (cover s67 s25 0 1 m25 (by decide +kernel)) (by decide +kernel))

lemma w68 : works s68 :=
  (certify s68
    (cover s68 s53 0 0 m53 (by decide +kernel))
    (cover s68 s47 0 0 m47 (by decide +kernel))
    (cover s68 s26 0 1 m26 (by decide +kernel))
    (cover s68 s32 0 0 m32 (by decide +kernel)) (by decide +kernel))

lemma w69 : works s69 :=
  (certify s69
    (cover s69 s54 0 0 m54 (by decide +kernel))
    (cover s69 s27 0 1 m27 (by decide +kernel))
    (cover s69 s33 0 0 m33 (by decide +kernel))
    (cover s69 s48 0 0 m48 (by decide +kernel)) (by decide +kernel))

lemma w70 : works s70 :=
  (certify s70
    (cover s70 s52 0 0 m52 (by decide +kernel))
    (cover s70 s52 0 0 m52 (by decide +kernel))
    (cover s70 s31 1 0 m31 (by decide +kernel))
    (cover s70 s28 0 1 m28 (by decide +kernel)) (by decide +kernel))

lemma w71 : works s71 :=
  (certify s71
    (cover s71 s53 0 0 m53 (by decide +kernel))
    (cover s71 s32 1 0 m32 (by decide +kernel))
    (cover s71 s29 0 1 m29 (by decide +kernel))
    (cover s71 s53 0 0 m53 (by decide +kernel)) (by decide +kernel))

lemma w72 : works s72 :=
  (certify s72
    (cover s72 s54 0 0 m54 (by decide +kernel))
    (cover s72 s30 0 1 m30 (by decide +kernel))
    (cover s72 s54 0 0 m54 (by decide +kernel))
    (cover s72 s33 1 0 m33 (by decide +kernel)) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma valid : ∀ f ∈ fans, works f := by
  simp only [fans, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72⟩

lemma complete {t : Event} (ht : occurs t) : good t := by
  obtain ⟨f,hf,i,j,rfl⟩ := ht
  exact valid f hf i j

lemma step_iff {n : ℕ} {q p : Point} :
    leads (n,q) (n+1,p) ↔ adjacent (n+1) q p := by
  simp [leads, child, adjacent, dx, dy, dz]

lemma parent_time {q t : Event} (h : leads q t) : t.1 = q.1 + 1 := by
  rcases h with rfl|rfl|rfl <;> rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exact_growth (n : ℕ) (p : Point) : p ∈ generation n ↔ occurs (n,p) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero =>
      rw [generation, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact ⟨s0,m0,0,0,by simp [Fan.ev,s0]⟩
      · intro ht
        rcases (complete ht).1 with h|⟨q,_,hq⟩
        · exact congrArg Prod.snd h
        · have hh : 0 = q.1 + 1 := parent_time hq
          omega
    | succ n =>
      rw [generation]
      constructor
      · rintro ⟨⟨q,hq,h⟩,free⟩
        have hp := (ih n (by omega) q).mp hq
        obtain ⟨⟨k,z⟩,hz,he|⟨hk,hit⟩⟩ := (complete hp).2 (n+1,p) (step_iff.mpr h)
        · exact he.symm ▸ hz
        · exact (free k hk z ((ih k hk z).mpr hz) hit).elim
      · intro ht
        constructor
        · rcases (complete ht).1 with h|⟨⟨m,q⟩,hq,hlead⟩
          · have h0 : n+1 = 0 := congrArg Prod.fst h
            omega
          · have e : n+1 = m+1 := parent_time hlead
            obtain rfl : n = m := Nat.succ.inj e
            exact ⟨q,(ih n (by omega) q).mpr hq,step_iff.mp hlead⟩
        · intro m hm q hq hhit
          exact (Nat.ne_of_lt hm) (collision_time ht ((ih m hm q).mp hq) hhit).symm

/- 在第 n 代，每个二维族只需枚举 i+j=(n-b)/4 的解。
射线只取 j=0。用单射和各族的互斥性证明此枚举没有重复。 -/
def width (f : Fan) (n : ℕ) : ℕ :=
  if f.u = 0 then (if n = f.b.1 then 1 else 0)
  else if f.b.1 ≤ n ∧ n % 4 = f.b.1 % 4 then
    if f.v = 0 then 1 else (n-f.b.1)/4 + 1
  else 0

def pos (f : Fan) (n j : ℕ) : Point := (f.ev ((n-f.b.1)/4-j) j).2
def row (n : ℕ) (f : Fan) := (List.range (width f n)).map (pos f n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row_time {f : Fan} (hf : f ∈ fans) {n j : ℕ} (hj : j < width f n) :
    (f.ev ((n-f.b.1)/4-j) j).1 = n := by
  have h := (reg f hf).2.2.2.2.2.2.1
  simp only [Fan.ev, shift, Prod.fst_add]
  unfold width at hj
  split_ifs at * <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_row {f : Fan} (hf : f ∈ fans) (n : ℕ) (p : Point) :
    p ∈ row n f ↔ ∃ i j, f.ev i j = (n,p) := by
  simp only [row, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,j,Prod.ext (row_time hf hj) rfl⟩
  · rintro ⟨i,j,e⟩
    have ht : (f.ev i j).1 = n := congrArg Prod.fst e
    have hp : (f.ev i j).2 = p := congrArg Prod.snd e
    have h := (reg f hf).2.2.2.2.2.2.1
    by_cases hu : f.u = 0
    · have hv := h hu
      simp only [Fan.ev, hu, hv, zero_shift, add_zero] at ht hp
      exact ⟨0, by simp [width, hu, ht], by simpa [pos, Fan.ev, hu, hv] using hp⟩
    by_cases hv : f.v = 0
    · simp [Fan.ev, shift, hu, hv] at ht
      refine ⟨0, by simp [width, hu, hv, show f.b.1 ≤ n by omega, show n%4 = f.b.1%4 by omega], ?_⟩
      unfold pos
      rw [show (n-f.b.1)/4-0 = i by omega]
      simpa [Fan.ev,hv] using hp
    · simp [Fan.ev, shift, hu, hv] at ht
      refine ⟨j, by simp [width, hu, hv, show f.b.1 ≤ n by omega, show n%4 = f.b.1%4 by omega]; omega, ?_⟩
      unfold pos
      rw [show (n-f.b.1)/4-j = i by omega]
      exact hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma row_nodup {f : Fan} (hf : f ∈ fans) (n : ℕ) : (row n f).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj e
  rw [List.mem_range] at hi hj
  by_cases hv : f.v = 0
  · unfold width at hi hj
    split_ifs at * <;> omega
  have hne := (reg f hf).2.2.2.2.2.2.2 hv
  have hu : f.u ≠ 0 := fun h => hv ((reg f hf).2.2.2.2.2.2.1 h)
  let k := (n-f.b.1)/4
  have hi' : i ≤ k := by
    simp [width,hu,hv] at hi
    unfold k
    split at hi <;> omega
  have hj' : j ≤ k := by
    simp [width,hu,hv] at hj
    unfold k
    split at hj <;> omega
  have expr (l : ℕ) (hl : l ≤ k) :
      pos f n l = f.b.2 + (15 * (k : ℤ)) • f.u + (15 * (l : ℤ)) • (f.v - f.u) := by
    change f.b.2 + (15 * ((k-l : ℕ) : ℤ)) • f.u + (15 * (l : ℤ)) • f.v = _
    rw [Nat.cast_sub hl, mul_sub, sub_smul, smul_sub]
    abel
  rw [expr i hi',expr j hj',add_right_inj,smul_left_inj (sub_ne_zero.mpr (Ne.symm hne))] at e
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma count_eq (n : ℕ) : a n = (fans.map (fun f => width f n)).sum := by
  let L := fans.flatMap (row n)
  have hs : generation n = (↑L.toFinset : Set Point) := by
    ext p
    rw [exact_growth, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap]
    exact exists_congr fun f => and_congr_right fun hf => (mem_row hf n p).symm
  have nd : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun f hf => row_nodup hf n, ?_⟩
    have stronger : fans.Pairwise (fun f g => f ∈ fans ∧ g ∈ fans ∧ apart f g) := by
      rw [List.pairwise_iff_get]
      intro i j hij
      exact ⟨List.get_mem _ _,List.get_mem _ _,separated.rel_get_of_lt hij⟩
    refine stronger.imp ?_
    intro f g h
    obtain ⟨hf,hg,ha⟩ := h
    apply List.disjoint_iff_ne.mpr
    rintro p hp q hq rfl
    obtain ⟨i,j,e⟩ := (mem_row hf n p).mp hp
    obtain ⟨k,l,d⟩ := (mem_row hg n p).mp hq
    exact (collide (i:=i) (j:=j) (k:=k) (l:=l) hf hg (by rw [e,d]; simp [overlap])).2 ha
  rw [a, hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
  simp only [L, List.length_flatMap, row, List.length_map, List.length_range]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma first (n : ℕ) (h : n ≤ 14) :
    a n = [1,3,3,6,12,15,21,18,30,27,39,30,48,39,57].getD n 0 := by
  rw [count_eq]
  interval_cases n <;> decide +kernel

/- 各二维族每隔四代多一个位置。同奇偶的两个余数类具有相同的总增量。 -/
def gain (f : Fan) (k : ℕ) := if f.v ≠ 0 ∧ f.b.1 % 4 = k then 1 else 0

lemma grow (f : Fan) (hf : f.u = 0 → f.v = 0) (n : ℕ) (h : f.b.1 + 4 < n) :
    width f n = width f (n-4) + gain f (n%4) := by
  have d : (n-f.b.1)/4 = (n-4-f.b.1)/4 + 1 := by
    rw [show n - f.b.1 = n-4-f.b.1+4 by omega, Nat.add_div_right _ (by decide)]
  have r : (n-4)%4 = n%4 := by omega
  by_cases hu : f.u = 0
  · simp [width, gain, hu, hf hu, show n ≠ f.b.1 by omega, show n-4 ≠ f.b.1 by omega]
  by_cases hv : f.v = 0
  · simp [width, gain, hu, hv, r, show f.b.1 ≤ n by omega, show f.b.1 ≤ n-4 by omega]
  by_cases hk : n%4 = f.b.1%4
  · simp [width, gain, hu, hv, d, r, hk, show f.b.1 ≤ n by omega, show f.b.1 ≤ n-4 by omega]
  · simp [width, gain, hu, hv, r, hk, Ne.symm hk]

lemma growth_sum (n : ℕ) (hn : 12 < n) :
    a n = a (n-4) + (fans.map (fun f => gain f (n%4))).sum := by
  have hb : ∀ f ∈ fans, f.b.1 ≤ 8 ∧ (f.u = 0 → f.v = 0) := by decide +kernel
  simp only [count_eq]
  revert hb
  induction fans with
  | nil => simp
  | cons f fs ih =>
    intro hb
    rw [List.forall_mem_cons] at hb
    simp only [List.map_cons, List.sum_cons]
    rw [grow f hb.1.2 n (by omega), ih hb.2]
    ac_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma gains (k : ℕ) (hk : k < 4) :
    (fans.map (fun f => gain f k)).sum = if k%2 = 0 then 18 else 12 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma recurrence (n : ℕ) (hn : 6 < n) :
    a n + a (n-6) = a (n-2) + a (n-4) := by
  by_cases h : n ≤ 14
  · rw [first n h, first (n-6) (by omega), first (n-2) (by omega), first (n-4) (by omega)]
    interval_cases n <;> decide
  have e := growth_sum n (by omega)
  have d := growth_sum (n-2) (by omega)
  rw [gains _ (by omega)] at e
  rw [gains _ (by omega), show (n-2)%4%2 = n%4%2 by omega,
    show n-2-4 = n-6 by omega] at d
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coef_num (n : ℕ) :
    coeff n (7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 :
        PowerSeries ℚ) =
    (if n = 6 then 7 else 0) + (if n = 5 then 6 else 0) +
    (if n = 4 then 8 else 0) + (if n = 3 then 3 else 0) +
    (if n = 2 then 2 else 0) + (if n = 1 then 3 else 0) + (if n = 0 then 1 else 0) := by
  have aux (k m : ℕ) :
      coeff n ((k : PowerSeries ℚ) * X ^ m) = if n = m then (k : ℚ) else 0 := by
    rw [← nsmul_eq_mul, map_nsmul, coeff_X_pow]
    split <;> simp
  simp only [map_add, coeff_one]
  rw [show (3 * X : PowerSeries ℚ) = 3 * X ^ 1 by rw [pow_one]]
  have a6 := aux 7 6
  norm_num only [Nat.cast_ofNat] at a6
  have a5 := aux 6 5
  norm_num only [Nat.cast_ofNat] at a5
  have a4 := aux 8 4
  norm_num only [Nat.cast_ofNat] at a4
  have a3 := aux 3 3
  norm_num only [Nat.cast_ofNat] at a3
  have a2 := aux 2 2
  norm_num only [Nat.cast_ofNat] at a2
  have a1 := aux 3 1
  norm_num only [Nat.cast_ofNat] at a1
  rw [a6,a5,a4,a3,a2,a1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma gf :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 := by
  rw [show ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) : PowerSeries ℚ) =
    1 - X ^ 2 - X ^ 4 + X ^ 6 by ring, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  rw [coef_num]
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk]
  by_cases h : n ≤ 6
  · interval_cases n <;> norm_num [List.getD, first 0 (by decide), first 1 (by decide), first 2 (by decide), first 3 (by decide), first 4 (by decide), first 5 (by decide), first 6 (by decide)]
  · have r : (a n : ℚ) + a (n-6) = a (n-2) + a (n-4) := by
      exact_mod_cast recurrence n (by omega)
    split_ifs <;> first | omega | linarith

end TriangleGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a261954_c2.main := by
  refine ⟨TriangleGrowth.gf, ?_⟩
  intro n hn
  have h := TriangleGrowth.recurrence n hn
  omega
