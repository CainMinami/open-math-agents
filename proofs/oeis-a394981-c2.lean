import OMAStatements.S_oeis_a394981_c2

/-!
改编自 Swapnil Thapaliya 的 Four tilings from one: a bijection for OEIS A394981
及其 Lean 源码，https://aixiv.online/abs/2612.11866v1
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
本版合并模块，拆分题面与证明，并调整命名空间与入口。
-/

namespace OMA.S_oeis_a394981_c2
variable {m : ℕ}

abbrev Margins (m : ℕ) := Fin m → Bool → ℕ

def gap (g : Margins m) (r : Fin m) := g r false + g r true

structure Rows (e : ℕ) (g : Margins m) : Prop where
  bounds (r : Fin m) : e ≤ gap g r ∧ gap g r < m + e
  unique : Function.Injective (gap g)

theorem Rows.exists_gap {e : ℕ} {g : Margins m} (h : Rows e g)
    (k : ℕ) (lo : e ≤ k) (hi : k < m+e) : ∃ r, gap g r = k := by
  let f : Fin m → Fin m := fun r => ⟨gap g r - e, by have := h.bounds r; omega⟩
  have hinj : Function.Injective f := by
    intro r s he
    have he' : gap g r - e = gap g s - e := congrArg Fin.val he
    have := h.bounds r
    have := h.bounds s
    apply h.unique
    omega
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hinj ⟨k - e, by omega⟩
  have hr' : gap g r - e = k - e := congrArg Fin.val hr
  have := h.bounds r
  exact ⟨r, by omega⟩

structure Bar where
  side : Bool
  depth : ℕ
  width : ℕ
  top : ℕ
  bot : ℕ

theorem Bar.ext {u v : Bar} :
    u.side = v.side → u.depth = v.depth → u.width = v.width → u.top = v.top → u.bot = v.bot → u = v := by
  cases u
  cases v
  simp_all

def Bar.Shape (b : Bar) (m k : ℕ) : Prop :=
  (b.width = k ∧ b.top + b.bot + 1 = m) ∨
  (b.width = 1 ∧ b.top + b.bot + k = m)

def Bar.hits (b : Bar) (r : Fin m) : Prop :=
  b.top ≤ r.val ∧ b.bot ≤ r.rev.val

def Bar.Fits (b : Bar) (g : Margins m) : Prop :=
  ∀ r : Fin m, b.hits r → b.depth + b.width ≤ g r b.side

def Bar.Apart (b c : Bar) : Prop :=
  b.side = c.side → b.depth + b.width ≤ c.depth ∨ c.depth + c.width ≤ b.depth

def Bar.Separated (m : ℕ) (b c : Bar) : Prop :=
  ∀ r : Fin m, b.hits r → c.hits r → b.Apart c

theorem Bar.Shape.positive {b : Bar} {k : ℕ} (h : b.Shape m (k+1)) : 0 < b.width := by
  unfold Shape at h
  omega

theorem Bar.Shape.occupied {b : Bar} {k : ℕ} (h : b.Shape m (k+1)) :
    ∃ r : Fin m, b.hits r := by
  unfold Shape at h
  refine ⟨⟨b.top, by omega⟩, ?_⟩
  simp only [hits, Fin.val_rev]
  omega

abbrev Shorts (m : ℕ) := Fin (m-1) → Bar

structure Board (m : ℕ) where
  g : Margins m
  small : Shorts m

theorem Grid.Layout.ext {u v : Grid.Layout m} :
    u.long = v.long → u.short = v.short → u = v := by
  cases u
  cases v
  simp_all

theorem Grid.Rect.ext {u v : Grid.Rect} :
    u.x = v.x → u.w = v.w → u.top = v.top → u.bot = v.bot → u = v := by
  cases u
  cases v
  simp_all

theorem Board.ext {u v : Board m} :
    u.g = v.g → u.small = v.small → u = v := by
  cases u
  cases v
  simp_all

structure Good (e : ℕ) (a : Board m) : Prop where
  rows : Rows e a.g
  shape (i) : (a.small i).Shape m (i.val+1)
  fits (i) : (a.small i).Fits a.g
  disjoint (i j) : i ≠ j → Bar.Separated m (a.small i) (a.small j)

structure Extra (a : Board m) (b : Bar) : Prop where
  shape : b.Shape m m
  fits : b.Fits a.g
  disjoint (i) : Bar.Separated m (a.small i) b

abbrev OddTiling (m : ℕ) := {a : Board m // Good 0 a}
abbrev EvenTiling (m : ℕ) := {p : Board m × Bar // Good 1 p.1 ∧ Extra p.1 p.2}

end OMA.S_oeis_a394981_c2

namespace OMA.S_oeis_a394981_c2
variable {m : ℕ}

/-- Fill a margin of size m on side s in row r. -/
def cross (r : Fin m) (s : Bool) : Bar := ⟨s, 0, m, r.val, r.rev.val⟩

@[simp] theorem cross_hits (r t : Fin m) (s : Bool) :
    (cross r s).hits t ↔ t = r := by
  simp only [Bar.hits, cross, Fin.val_rev, Fin.ext_iff]
  omega

def setRow (a : Board m) (r : Fin m) (s : Bool) (k : ℕ) : Board m :=
  { a with g := fun t u => if t = r then (if u = s then k else 0) else a.g t u }

@[simp] theorem gap_setRow (a : Board m) (r t : Fin m) (s : Bool) (k : ℕ) :
    gap (setRow a r s k).g t = if t = r then k else gap a.g t := by
  cases s <;> by_cases h : t = r <;> simp [gap, setRow, h]

theorem gap_side (g : Margins m) (r : Fin m) (s : Bool) :
    gap g r = g r s + g r (!s) := by
  cases s <;> simp [gap, Nat.add_comm]

theorem Good.no_hits {a : Board m} (h : Good 0 a) {r : Fin m}
    (hr : gap a.g r = 0) (i) : ¬(a.small i).hits r := by
  intro hi
  have hf := h.fits i r hi
  have hp := (h.shape i).positive
  rw [gap_side a.g r (a.small i).side] at hr
  omega

theorem reframe {a : Board m} {e d : ℕ} (h : Good e a) (r : Fin m) (s : Bool)
    (k : ℕ) (hr : ∀ i, ¬(a.small i).hits r)
    (hk : d ≤ k ∧ k < m+d)
    (ht : ∀ t, t ≠ r → d ≤ gap a.g t ∧ gap a.g t < m+d ∧ gap a.g t ≠ k) :
    Good d (setRow a r s k) := by
  refine ⟨⟨?_, ?_⟩, h.shape, ?_, h.disjoint⟩
  · intro t
    rw [gap_setRow]
    split
    · exact hk
    · rename_i hn
      exact ⟨(ht t hn).1, (ht t hn).2.1⟩
  · intro x y he
    simp only [gap_setRow] at he
    split at he <;> split at he
    · grind
    · rename_i _ hy
      exact ((ht y hy).2.2 he.symm).elim
    · rename_i hx _
      exact ((ht x hx).2.2 he).elim
    · exact h.rows.unique he
  · intro i t hit
    have hn : t ≠ r := by rintro rfl; exact hr i hit
    simpa only [setRow, hn, ↓reduceIte] using h.fits i t hit

theorem add_cross {a : Board m} (h : Good 0 a) {r : Fin m}
    (hr : gap a.g r = 0) (s : Bool) :
    Good 1 (setRow a r s m) ∧ Extra (setRow a r s m) (cross r s) := by
  have := r.isLt
  refine ⟨reframe h r s m (h.no_hits hr) (by omega) ?_, ⟨?_, ?_, ?_⟩⟩
  · intro t hn
    have hb := h.rows.bounds t
    have hne : gap a.g t ≠ 0 := fun he => hn (h.rows.unique (he.trans hr.symm))
    omega
  · left
    refine ⟨rfl, ?_⟩
    change r.val + r.rev.val + 1 = m
    rw [Fin.val_rev]
    omega
  · intro t hit
    rw [cross_hits] at hit
    subst t
    simp [cross, setRow]
  · intro i t hi hit
    rw [cross_hits] at hit
    subst t
    exact (h.no_hits hr i hi).elim

theorem strip_cross {a : Board m} (h : Good 1 a) {r : Fin m} {s : Bool}
    (hb : Extra a (cross r s)) :
    Good 0 (setRow a r s 0) ∧ setRow (setRow a r s 0) r s m = a := by
  have := r.isLt
  have hf := hb.fits r ((cross_hits r r s).mpr rfl)
  have hg := h.rows.bounds r
  rw [gap_side a.g r s] at hg
  simp only [cross] at hf
  have he : gap a.g r = m := by rw [gap_side a.g r s]; omega
  have hn : ∀ i, ¬(a.small i).hits r := by
    intro i hi
    have hp := (h.shape i).positive
    have ha := h.fits i r hi
    have hd := hb.disjoint i r hi ((cross_hits r r s).mpr rfl)
    unfold Bar.Apart at hd
    simp only [cross] at hd
    by_cases hs : (a.small i).side = s
    · rw [hs] at ha
      specialize hd hs
      omega
    · have hs' : (a.small i).side = !s := by cases s <;> simp_all
      rw [hs'] at ha
      omega
  constructor
  · apply reframe h r s 0 hn (by omega)
    intro t ht
    have hbt := h.rows.bounds t
    have hne : gap a.g t ≠ m := fun eq => ht (h.rows.unique (eq.trans he.symm))
    omega
  · refine Board.ext ?_ rfl
    funext t u
    by_cases ht : t = r
    · subst t
      by_cases hu : u = s
      · subst u
        simp [setRow]
        omega
      · have hu' : u = !s := by cases s <;> cases u <;> simp_all
        rw [hu']
        simp [setRow]
        omega
    · simp [setRow, ht]

theorem undo_cross {a : Board m} {r : Fin m} (hr : gap a.g r = 0) (s : Bool) :
    setRow (setRow a r s m) r s 0 = a := by
  refine Board.ext ?_ rfl
  funext t u
  by_cases ht : t = r
  · subst t
    rw [gap_side a.g r u] at hr
    simp [setRow]
    omega
  · simp [setRow, ht]

end OMA.S_oeis_a394981_c2

namespace OMA.S_oeis_a394981_c2
variable {m : ℕ}

/-- Insert a full column at side s. -/
def column (_m : ℕ) (s : Bool) : Bar := ⟨s, 0, 1, 0, 0⟩

@[simp] theorem column_hits (r : Fin m) (s : Bool) : (column m s).hits r := by
  simp [column, Bar.hits]

def step (s u : Bool) : ℕ := if u = s then 1 else 0

def shift (s : Bool) (b : Bar) : Bar :=
  { b with depth := b.depth + step s b.side }

def pad (a : Board m) (s : Bool) : Board m :=
  ⟨fun r u => a.g r u + step s u, fun i => shift s (a.small i)⟩

def trim (a : Board m) (s : Bool) : Board m :=
  ⟨fun r u => a.g r u - step s u,
   fun i => { a.small i with depth := (a.small i).depth - step s (a.small i).side }⟩

@[simp] theorem gap_pad (a : Board m) (s : Bool) (r : Fin m) :
    gap (pad a s).g r = gap a.g r + 1 := by
  cases s <;> simp [pad, gap, step] <;> omega

theorem shift_apart (s : Bool) (b c : Bar) :
    (shift s b).Apart (shift s c) ↔ b.Apart c := by
  simp only [Bar.Apart, shift]
  by_cases h : b.side = c.side
  · simp only [h, true_implies]
    omega
  · simp [h]

theorem pad_good (a : Board m) (s : Bool) : Good 1 (pad a s) ↔ Good 0 a := by
  have rows : Rows 1 (pad a s).g ↔ Rows 0 a.g := by
    constructor
    · intro h
      constructor
      · intro r
        have hb := h.bounds r
        rw [gap_pad] at hb
        omega
      · intro x y he
        exact h.unique (by simp only [gap_pad, he])
    · intro h
      constructor
      · intro r
        have hb := h.bounds r
        rw [gap_pad]
        omega
      · intro x y he
        simp only [gap_pad, Nat.add_right_cancel_iff] at he
        exact h.unique he
  have fits (i) : ((pad a s).small i).Fits (pad a s).g ↔ (a.small i).Fits a.g := by
    simp only [Bar.Fits, Bar.hits, pad, shift]
    constructor <;> intro h r hr <;> specialize h r hr <;> omega
  have sep (i j) : Bar.Separated m ((pad a s).small i) ((pad a s).small j) ↔
      Bar.Separated m (a.small i) (a.small j) := by
    simp only [Bar.Separated, pad, shift_apart]
    rfl
  exact ⟨fun h => ⟨rows.mp h.rows, h.shape, fun i => (fits i).mp (h.fits i),
           fun i j hij => (sep i j).mp (h.disjoint i j hij)⟩,
         fun h => ⟨rows.mpr h.rows, h.shape, fun i => (fits i).mpr (h.fits i),
           fun i j hij => (sep i j).mpr (h.disjoint i j hij)⟩⟩

theorem add_column (a : Board m) (s : Bool) : Extra (pad a s) (column m s) := by
  refine ⟨Or.inr ⟨rfl, by simp [column]⟩, ?_, ?_⟩
  · intro r _
    simp [column, pad, step]
  · intro i r _ _ hs
    right
    change (a.small i).side = s at hs
    simp [column, pad, shift, step, hs]

@[simp] theorem undo_column (a : Board m) (s : Bool) : trim (pad a s) s = a := by
  simp [trim, pad, shift]

theorem strip_column {a : Board m} (h : Good 1 a) {s : Bool} (hb : Extra a (column m s)) :
    pad (trim a s) s = a := by
  apply Board.ext
  · funext r u
    have hf := hb.fits r (column_hits r s)
    simp only [column] at hf
    simp only [pad, trim, step]
    split
    · subst u; omega
    · omega
  · funext i
    have hp := (h.shape i).positive
    obtain ⟨r, hr⟩ := (h.shape i).occupied
    have hd := hb.disjoint i r hr (column_hits r s)
    simp only [Bar.Apart, column] at hd
    apply Bar.ext <;> try rfl
    simp only [pad, trim, shift, step]
    by_cases hs : (a.small i).side = s
    · specialize hd hs
      simp only [hs, ↓reduceIte]
      omega
    · simp [hs]

end OMA.S_oeis_a394981_c2

namespace OMA.S_oeis_a394981_c2
noncomputable section
variable {m : ℕ}

/-- The m-bar is either an outside column or fills the unique gap m. -/
theorem classify (hm : 2 ≤ m) {a : Board m} {b : Bar} (h : Good 1 a) (hb : Extra a b) :
    b = column m b.side ∨ ∃ r : Fin m, b = cross r b.side := by
  rcases hb.shape with ⟨hw, ht⟩ | ⟨hw, ht⟩
  · let r : Fin m := ⟨b.top, by omega⟩
    have hr : b.top = r.val := rfl
    have hr' : b.bot = r.rev.val := by rw [Fin.val_rev]; omega
    have hf := hb.fits r ⟨hr.le, hr'.le⟩
    have hg := h.rows.bounds r
    rw [gap_side _ _ b.side] at hg
    exact Or.inr ⟨r, Bar.ext rfl (by change b.depth = 0; omega) hw hr hr'⟩
  · obtain ⟨r, hr⟩ := h.rows.exists_gap 1 le_rfl (by omega)
    rw [gap_side _ _ b.side] at hr
    have hf := hb.fits r (by unfold Bar.hits; omega)
    left
    apply Bar.ext <;> simp only [column] <;> omega

def homeRow (hm : 2 ≤ m) (a : OddTiling m) : Fin m :=
  (a.property.rows.exists_gap 0 le_rfl (by omega)).choose

theorem home_gap (hm : 2 ≤ m) (a : OddTiling m) : gap a.val.g (homeRow hm a) = 0 :=
  (a.property.rows.exists_gap 0 le_rfl (by omega)).choose_spec

/-- The first bit selects a row or column insertion and the second selects its side. -/
def extend (hm : 2 ≤ m) : (Bool × Bool) × OddTiling m → EvenTiling m
  | ((false, s), a) => ⟨(pad a.val s, column m s),
      (pad_good _ _).mpr a.property, add_column _ _⟩
  | ((true, s), a) => ⟨(setRow a.val (homeRow hm a) s m, cross (homeRow hm a) s),
      add_cross a.property (home_gap hm a) s⟩

theorem extend_onto (hm : 2 ≤ m) : Function.Surjective (extend hm) := by
  rintro ⟨⟨a,b⟩, h, hb⟩
  change Good 1 a at h
  change Extra a b at hb
  rcases classify hm h hb with he | ⟨r, he⟩
  · rw [he] at hb
    have hp := strip_column h hb
    have ht : Good 0 (trim a b.side) := (pad_good _ b.side).mp (hp.symm ▸ h : Good 1 _)
    refine ⟨((false, b.side), ⟨_, ht⟩), Subtype.ext ?_⟩
    exact Prod.ext hp he.symm
  · rw [he] at hb
    obtain ⟨ht, ha⟩ := strip_cross h hb
    let c : OddTiling m := ⟨_, ht⟩
    have hr : homeRow hm c = r := by
      apply c.property.rows.unique
      rw [home_gap]
      simp [c]
    refine ⟨((true, b.side), c), Subtype.ext ?_⟩
    change (setRow c.val (homeRow hm c) b.side m, cross (homeRow hm c) b.side) = (a,b)
    rw [hr]
    exact Prod.ext ha he.symm

theorem extend_injective (hm : 2 ≤ m) : Function.Injective (extend hm) := by
  rintro ⟨⟨v,s⟩,a⟩ ⟨⟨w,t⟩,c⟩ he
  have h₁ := congrArg (fun p : EvenTiling m => p.val.1) he
  have h₂ := congrArg (fun p : EvenTiling m => p.val.2) he
  have hs : s = t := by
    cases v <;> cases w <;> exact congrArg Bar.side h₂
  subst t
  have hw := congrArg Bar.width h₂
  cases v <;> cases w <;> simp only [extend, column, cross] at hw
  · have eq : pad a.val s = pad c.val s := h₁
    have ac : a = c := Subtype.ext (by simpa using congrArg (fun x => trim x s) eq)
    rw [ac]
  · omega
  · omega
  · have eq : setRow a.val (homeRow hm a) s m = setRow c.val (homeRow hm c) s m := h₁
    have hr : homeRow hm a = homeRow hm c := Fin.ext (congrArg Bar.top h₂)
    have ac : a = c := by
      apply Subtype.ext
      calc
        a.val = setRow (setRow a.val (homeRow hm a) s m) (homeRow hm a) s 0 :=
          (undo_cross (home_gap hm a) s).symm
        _ = c.val := by rw [eq, hr, undo_cross (home_gap hm c)]
    rw [ac]

def fourChoices (hm : 2 ≤ m) : ((Bool × Bool) × OddTiling m) ≃ EvenTiling m :=
  Equiv.ofBijective (extend hm) ⟨extend_injective hm, extend_onto hm⟩

theorem oriented_count (hm : 2 ≤ m) : Nat.card (EvenTiling m) = 4 * Nat.card (OddTiling m) := by
  rw [← Nat.card_congr (fourChoices hm), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end
end OMA.S_oeis_a394981_c2

namespace OMA.S_oeis_a394981_c2



def combine (p q : Flip) : Flip := (xor p.1 q.1, xor p.2 q.2)

structure Reflections (α : Type) where
  act : Flip → α → α
  unit (a) : act (false,false) a = a
  comp (p q a) : act p (act q a) = act (combine p q) a

namespace Reflections
variable {α : Type} (R : Reflections α)

theorem invol (p : Flip) (a : α) : R.act p (R.act p a) = a := by
  rw [R.comp, show combine p p = (false,false) by
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl, R.unit]

def orbits : Setoid α where
  r a b := ∃ p, R.act p a = b
  iseqv := by
    refine ⟨fun a => ⟨(false,false), R.unit a⟩, ?_, ?_⟩
    · rintro a b ⟨p, rfl⟩
      exact ⟨p, R.invol p a⟩
    · rintro a b c ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨combine q p, (R.comp q p a).symm⟩

noncomputable def count := Nat.card (Quotient R.orbits)

theorem card_eq (free : ∀ a, Function.Injective (fun p => R.act p a)) :
    Nat.card α = 4 * R.count := by
  let f : Flip × Quotient R.orbits → α := fun x => R.act x.1 x.2.out
  have hf (p : Flip) (q : Quotient R.orbits) : Quotient.mk R.orbits (f (p,q)) = q :=
    (Quotient.sound (s := R.orbits) (a := q.out) (b := f (p,q)) ⟨p, rfl⟩).symm.trans
      (Quotient.out_eq q)
  have hinj : Function.Injective f := by
    rintro ⟨p,q⟩ ⟨u,v⟩ he
    have hq : q = v := by rw [← hf p q, he, hf]
    subst v
    exact Prod.ext (free q.out he) rfl
  have hsurj : Function.Surjective f := by
    intro a
    let q := Quotient.mk R.orbits a
    have he : Quotient.mk R.orbits q.out = Quotient.mk R.orbits a := Quotient.out_eq q
    obtain ⟨p, hp⟩ := Quotient.exact he
    exact ⟨(p,q), hp⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_prod]
  unfold Flip count
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end Reflections
end OMA.S_oeis_a394981_c2

namespace OMA.S_oeis_a394981_c2
variable {m : ℕ}

def row (p : Flip) (r : Fin m) : Fin m := if p.1 then r.rev else r

def side (p : Flip) (s : Bool) : Bool := if p.2 then !s else s

@[simp] theorem row_twice (p : Flip) (r : Fin m) : row p (row p r) = r := by
  unfold row
  split <;> simp

@[simp] theorem side_twice (p : Flip) (s : Bool) : side p (side p s) = s := by
  unfold side
  split <;> simp

def mirror (p : Flip) (b : Bar) : Bar :=
  ⟨side p b.side, b.depth, b.width, if p.1 then b.bot else b.top,
    if p.1 then b.top else b.bot⟩

def reflect (p : Flip) (a : Board m) : Board m :=
  ⟨fun r u => a.g (row p r) (side p u), fun i => mirror p (a.small i)⟩

@[simp] theorem mirror_unit (b : Bar) : mirror (false,false) b = b := rfl

theorem mirror_comp (p q : Flip) (b : Bar) :
    mirror p (mirror q b) = mirror (combine p q) b := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;>
    simp [mirror, side, combine]

theorem reflect_comp (p q : Flip) (a : Board m) :
    reflect p (reflect q a) = reflect (combine p q) a := by
  apply Board.ext
  · funext r u
    rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;>
      simp [reflect, row, side, combine]
  · funext i
    exact mirror_comp p q _

theorem gap_reflect (p : Flip) (a : Board m) (r : Fin m) :
    gap (reflect p a).g r = gap a.g (row p r) := by
  unfold gap reflect side
  dsimp
  split <;> simp [Nat.add_comm]

theorem hits_mirror (p : Flip) (b : Bar) (r : Fin m) :
    (mirror p b).hits r ↔ b.hits (row p r) := by
  simp only [Bar.hits, mirror, row]
  split <;> simp [and_comm]

theorem mirror_shape (p : Flip) {b : Bar} {k : ℕ} (h : b.Shape m k) :
    (mirror p b).Shape m k := by
  unfold Bar.Shape at *
  simp only [mirror]
  split <;> omega

theorem mirror_fits (p : Flip) {b : Bar} {a : Board m} (h : b.Fits a.g) :
    (mirror p b).Fits (reflect p a).g := by
  intro r hr
  rw [hits_mirror] at hr
  simp only [mirror, reflect, side_twice]
  exact h _ hr

theorem mirror_sep (p : Flip) {b c : Bar} (h : Bar.Separated m b c) :
    Bar.Separated m (mirror p b) (mirror p c) := by
  intro r hb hc hs
  have he : side p b.side = side p c.side := hs
  have eq : b.side = c.side := by simpa using congrArg (side p) he
  exact h _ ((hits_mirror p _ _).mp hb) ((hits_mirror p _ _).mp hc) eq

theorem reflect_good (p : Flip) {a : Board m} {e : ℕ} (h : Good e a) :
    Good e (reflect p a) := by
  refine ⟨⟨?_, ?_⟩, fun i => mirror_shape p (h.shape i),
    fun i => mirror_fits p (h.fits i), fun i j ne => mirror_sep p (h.disjoint i j ne)⟩
  · intro r
    rw [gap_reflect]
    exact h.rows.bounds _
  · intro r t he
    rw [gap_reflect, gap_reflect] at he
    simpa using congrArg (row p) (h.rows.unique he)

theorem reflect_extra (p : Flip) {a : Board m} {b : Bar} (h : Extra a b) :
    Extra (reflect p a) (mirror p b) :=
  ⟨mirror_shape p h.shape, mirror_fits p h.fits, fun i => mirror_sep p (h.disjoint i)⟩

/-- Row reversal changes the row of every uniquely sized long bar off the
midline. The two margins with sum one distinguish the horizontal directions. -/
theorem reflect_free (hm : 2 ≤ m) {a : Board m} {e : ℕ} (h : Good e a) (he : e ≤ 1)
    {p q : Flip} (eq : reflect p a = reflect q a) : p = q := by
  have rows_eq (r : Fin m) : row p r = row q r := by
    apply h.rows.unique
    rw [← gap_reflect, ← gap_reflect, eq]
  have hp : p.1 = q.1 := by
    let z : Fin m := ⟨0, by omega⟩
    have hz : z.rev ≠ z := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [Fin.val_rev] at hval
      change m - (0+1) = 0 at hval
      omega
    have hh := rows_eq z
    unfold row at hh
    cases h₁ : p.1 <;> cases h₂ : q.1 <;> simp [h₁, h₂, hz, Ne.symm hz] at hh ⊢
  obtain ⟨r, hr⟩ := h.rows.exists_gap 1 he (by omega)
  have hs : a.g r (side p false) = a.g r (side q false) := by
    have hh := congrArg (fun b : Board m => b.g (row p r) false) eq
    simp only [reflect, ← rows_eq, row_twice] at hh
    exact hh
  apply Prod.ext hp
  have hne : a.g r false ≠ a.g r true := by unfold gap at hr; omega
  unfold side at hs
  cases h₁ : p.2 <;> cases h₂ : q.2 <;> simp [h₁, h₂, hne, Ne.symm hne] at hs ⊢

def oddReflection (m : ℕ) : Reflections (OddTiling m) where
  act p a := ⟨reflect p a.val, reflect_good p a.property⟩
  unit _ := rfl
  comp p q a := Subtype.ext (reflect_comp p q a.val)

def evenReflection (m : ℕ) : Reflections (EvenTiling m) where
  act p a := ⟨(reflect p a.val.1, mirror p a.val.2),
    reflect_good p a.property.1, reflect_extra p a.property.2⟩
  unit _ := rfl
  comp p q a := Subtype.ext (Prod.ext (reflect_comp p q a.val.1) (mirror_comp p q a.val.2))

end OMA.S_oeis_a394981_c2

namespace OMA.S_oeis_a394981_c2.Grid
variable {m e : ℕ}

variable {f : Fin m → Rect} {g : Margins m}

theorem horizontal (hm : 2 ≤ m) (h : Long e f) (i : Fin m) :
    (f i).w = length e i ∧ (f i).top + (f i).bot + 1 = m := by
  rcases (h.valid i).2 with hon | ⟨hw, ht⟩
  · exact hon
  unfold length span at ht
  let z : Fin m := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  have hi : i ≠ z := by intro he; have := congrArg Fin.val he; omega
  have hv := h.valid z
  unfold Rect.Valid length span at hv
  let r : Fin m := ⟨(f z).top, by omega⟩
  have hr : r.val = (f z).top := rfl
  have ha := h.apart i z hi r (by unfold Rect.hits; omega)
    (by unfold Rect.hits; rw [Fin.val_rev]; omega)
  have hb := (h.valid i).1
  unfold span at hb
  omega

theorem hits_single {b : Rect} (hb : b.top + b.bot + 1 = m) (r : Fin m) :
    b.hits r ↔ b.top = r.val := by
  unfold Rect.hits
  rw [Fin.val_rev]
  omega

theorem row_unique (hm : 2 ≤ m) (h : Long e f) {i j : Fin m}
    (he : (f i).top = (f j).top) : i = j := by
  have hi := horizontal hm h i
  have hj := horizontal hm h j
  let r : Fin m := ⟨(f i).top, by omega⟩
  by_contra hn
  have ha := h.apart i j hn r ((hits_single hi.2 r).mpr rfl)
    ((hits_single hj.2 r).mpr he.symm)
  have hbi := (h.valid i).1
  have hbj := (h.valid j).1
  unfold length span at hi hj
  unfold span at hbi hbj
  omega

def block (e : ℕ) (g : Margins m) (r : Fin m) : Rect :=
  ⟨g r false, span m e - gap g r, r.val, r.rev.val⟩

def Draws (e : ℕ) (g : Margins m) (f : Fin m → Rect) : Prop :=
  ∀ i r, gap g r = i.val + e → f i = block e g r

theorem index_at (h : Rows e g) (r : Fin m) : ∃ i : Fin m, gap g r = i.val + e := by
  have := h.bounds r
  exact ⟨⟨gap g r - e, by omega⟩, by simp only; omega⟩

theorem at_index (h : Rows e g) (i : Fin m) : ∃ r, gap g r = i.val + e :=
  h.exists_gap _ (by omega) (by omega)

theorem encode_long (hm : 2 ≤ m) (h : Long e f) : ∃ g, Rows e g ∧ Draws e g f := by
  let t : Fin m → Fin m := fun i => ⟨(f i).top, by have := horizontal hm h i; omega⟩
  have ti : Function.Injective t := fun _ _ he => row_unique hm h (congrArg Fin.val he)
  have ts := Finite.surjective_of_injective ti
  choose u hu using ts
  let g : Margins m := fun r s =>
    if s then span m e - ((f (u r)).x + (f (u r)).w) else (f (u r)).x
  have hg (r : Fin m) : gap g r = (u r).val + e := by
    have hv := (h.valid (u r)).1
    have hw := (horizontal hm h (u r)).1
    simp only [gap, g, Bool.false_eq_true, ↓reduceIte]
    unfold length span at hw
    unfold span at hv ⊢
    omega
  refine ⟨g, ⟨fun r => by rw [hg]; omega, ?_⟩, ?_⟩
  · intro r s he
    rw [hg, hg] at he
    have eq : u r = u s := Fin.ext (by omega)
    exact (hu r).symm.trans ((congrArg t eq).trans (hu s))
  · intro i r he
    have eq : u r = i := Fin.ext (by have := hg r; omega)
    subst i
    have ht : (f (u r)).top = r.val := congrArg Fin.val (hu r)
    have hv := horizontal hm h (u r)
    apply Rect.ext
    · rfl
    · simp only [block, hg]; exact hv.1
    · exact ht
    · simp only [block, Fin.val_rev]; omega

theorem draw_long (h : Rows e g) : ∃ f, Draws e g f := by
  choose r hr using at_index h
  refine ⟨fun i => block e g (r i), ?_⟩
  intro i t ht
  rw [h.unique (ht.trans (hr i).symm)]

theorem long_valid (h : Rows e g) (d : Draws e g f) : Long e f := by
  constructor
  · intro i
    obtain ⟨r,hr⟩ := at_index h i
    rw [d i r hr]
    refine ⟨?_, Or.inl ⟨by simp only [block, length, hr], ?_⟩⟩
    · simp only [block, span]
      unfold gap at hr ⊢
      omega
    · simp only [block, Fin.val_rev]; omega
  · intro i j ne r
    obtain ⟨u,hu⟩ := at_index h i
    obtain ⟨v,hv⟩ := at_index h j
    rw [d i u hu, d j v hv]
    intro hil hjl
    simp only [Rect.hits, block, Fin.val_rev] at hil hjl
    have he : u = v := Fin.ext (by omega)
    subst v
    exact (ne (Fin.ext (by omega))).elim

theorem draws_unique {g' : Margins m} (h : Rows e g) (d : Draws e g f)
    (h' : Rows e g') (d' : Draws e g' f) : g = g' := by
  funext r s
  obtain ⟨i,hi⟩ := index_at h r
  obtain ⟨u,hu⟩ := at_index h' i
  have he := (d i r hi).symm.trans (d' i u hu)
  have heq : r = u := Fin.ext (congrArg Rect.top he)
  subst u
  have hx : g r false = g' r false := congrArg Rect.x he
  unfold gap at hi hu
  cases s <;> omega

end OMA.S_oeis_a394981_c2.Grid

namespace OMA.S_oeis_a394981_c2.Grid
variable {m e k : ℕ} {g : Margins m} {f : Fin m → Rect} {b c : Bar} {q : Rect}

def place (m e : ℕ) (b : Bar) : Rect :=
  ⟨if b.side then span m e - (b.depth + b.width) else b.depth,
   b.width, b.top, b.bot⟩

def readBar (m e : ℕ) (q : Rect) : Bar :=
  let right := m + e ≤ q.x
  ⟨decide right, if right then span m e - (q.x + q.w) else q.x, q.w, q.top, q.bot⟩

theorem clear_iff (h : Rows e g) (d : Draws e g f) :
    (∀ i, Rect.Clear m q (f i)) ↔
    ∀ r : Fin m, q.hits r → q.x + q.w ≤ g r false ∨ q.x + g r true ≥ span m e := by
  constructor
  · intro ha r hr
    obtain ⟨i,hi⟩ := index_at h r
    have hc := ha i
    rw [d i r hi] at hc
    specialize hc r hr ⟨le_rfl, le_rfl⟩
    simp only [block, gap, span] at hc
    unfold gap at hi
    unfold span
    omega
  · intro ha i
    obtain ⟨r,hr⟩ := at_index h i
    rw [d i r hr]
    intro t ht hl
    have he : r = t := by
      simp only [Rect.hits, block, Fin.val_rev] at hl
      exact Fin.ext (by omega)
    subst t
    specialize ha r ht
    simp only [block, gap, span]
    unfold gap at hr
    unfold span at ha
    omega

theorem shallow (h : Rows e g) (hs : b.Shape m (k+1)) (hf : b.Fits g) :
    b.depth + b.width < m + e := by
  obtain ⟨r,hr⟩ := hs.occupied
  have hb := (h.bounds r).2
  unfold gap at hb
  specialize hf r hr
  cases he : b.side <;> rw [he] at hf <;> omega

theorem place_ok (h : Rows e g) (d : Draws e g f) (hs : b.Shape m (k+1)) (hf : b.Fits g) :
    Space e f (place m e b) (k+1) ∧ readBar m e (place m e b) = b := by
  have hb := shallow h hs hf
  have hp := hs.positive
  refine ⟨⟨⟨?_, hs⟩, (clear_iff h d).mpr ?_⟩, ?_⟩
  · simp only [place, span]
    split <;> omega
  · intro r hr
    specialize hf r hr
    simp only [place]
    split
    · rename_i he
      rw [he] at hf
      right
      omega
    · rename_i he
      rw [Bool.eq_false_iff.mpr he] at hf
      exact Or.inl hf
  · cases he : b.side
    · have hn : ¬ m + e ≤ b.depth := by omega
      apply Bar.ext <;> simp [readBar, place, he, hn]
    · have hy : m + e ≤ span m e - (b.depth + b.width) := by unfold span; omega
      apply Bar.ext <;> simp [readBar, place, he, hy]
      unfold span
      omega

theorem read_ok (h : Rows e g) (d : Draws e g f) (hq : Space e f q (k+1)) :
    ((readBar m e q).Shape m (k+1) ∧ (readBar m e q).Fits g) ∧
      place m e (readBar m e q) = q := by
  have hv := hq.1.1
  refine ⟨⟨hq.1.2, ?_⟩, ?_⟩
  · intro r hr
    have hc := (clear_iff h d).mp hq.2 r hr
    have hb := (h.bounds r).2
    unfold gap at hb
    unfold span at hc hv
    by_cases hs : m + e ≤ q.x <;> simp [readBar, hs, span] <;> omega
  · apply Rect.ext <;> try rfl
    by_cases hs : m + e ≤ q.x <;> simp [readBar, place, hs]
    omega

theorem place_clear (hb : b.depth + b.width < m+e) (hc : c.depth + c.width < m+e) :
    Rect.Clear m (place m e b) (place m e c) ↔ Bar.Separated m b c := by
  unfold Rect.Clear Bar.Separated
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  cases h₁ : b.side <;> cases h₂ : c.side <;>
    simp [place, Bar.Apart, h₁, h₂, span] <;> omega

end OMA.S_oeis_a394981_c2.Grid

namespace OMA.S_oeis_a394981_c2.Grid
noncomputable section
variable {m e : ℕ}

variable {a : Board m} {l : Layout m}

def render (h : Good e a) : Layout m :=
  ⟨(draw_long h.rows).choose, fun i => place m e (a.small i)⟩

theorem draws (h : Good e a) : Draws e a.g (render h).long :=
  (draw_long h.rows).choose_spec

theorem rendered (h : Good e a) : Legal e (render h) := by
  refine ⟨long_valid h.rows (draws h), fun i =>
    (place_ok h.rows (draws h) (h.shape i) (h.fits i)).1, ?_⟩
  intro i j ne
  exact (place_clear (shallow h.rows (h.shape i) (h.fits i))
    (shallow h.rows (h.shape j) (h.fits j))).mpr (h.disjoint i j ne)

theorem render_inj {a' : Board m} (h : Good e a) (h' : Good e a')
    (eq : render h = render h') : a = a' := by
  have hd := draws h
  rw [eq] at hd
  refine Board.ext (draws_unique h.rows hd h'.rows (draws h')) ?_
  funext i
  have hl : place m e (a.small i) = place m e (a'.small i) :=
    congrArg (fun l => l.short i) eq
  rw [← (place_ok h.rows (draws h) (h.shape i) (h.fits i)).2, hl]
  exact (place_ok h'.rows (draws h') (h'.shape i) (h'.fits i)).2

theorem render_onto (hm : 2 ≤ m) (hl : Legal e l) :
    ∃ (a : Board m) (h : Good e a), render h = l := by
  obtain ⟨g, hg, hd⟩ := encode_long hm hl.long
  let a : Board m := ⟨g, fun i => readBar m e (l.short i)⟩
  have readAt (i) := read_ok hg hd (hl.short i)
  have small (i) : place m e (a.small i) = l.short i := (readAt i).2
  have bounds (i) : (a.small i).depth + (a.small i).width < m+e :=
    shallow hg (readAt i).1.1 (readAt i).1.2
  have h : Good e a := by
    refine ⟨hg, fun i => (readAt i).1.1, fun i => (readAt i).1.2, ?_⟩
    intro i j ne
    apply (place_clear (bounds i) (bounds j)).mp
    rw [small, small]
    exact hl.apart i j ne
  refine ⟨a, h, Layout.ext ?_ (funext small)⟩
  funext i
  obtain ⟨r,hr⟩ := at_index hg i
  exact (draws h i r hr).trans (hd i r hr).symm

def oddGridEquiv (hm : 2 ≤ m) : OddTiling m ≃ OddGrid m := by
  apply Equiv.ofBijective (fun a => ⟨render a.property, rendered a.property⟩)
  constructor
  · intro a b he
    exact Subtype.ext (render_inj a.property b.property (congrArg Subtype.val he))
  · rintro ⟨l,hl⟩
    obtain ⟨a,h,eq⟩ := render_onto hm hl
    exact ⟨⟨a,h⟩, Subtype.ext eq⟩

theorem last_iff (hm : 2 ≤ m) (h : Good 1 a) {b : Bar} :
    Extra a b ↔ Last (render h) (place m 1 b) ∧ readBar m 1 (place m 1 b) = b := by
  have hm' : m-1+1 = m := by omega
  constructor
  · intro hb
    have hs : b.Shape m (m-1+1) := by rw [hm']; exact hb.shape
    have hp := place_ok h.rows (draws h) hs hb.fits
    rw [hm'] at hp
    refine ⟨⟨hp.1, ?_⟩, hp.2⟩
    intro i
    exact (place_clear (shallow h.rows (h.shape i) (h.fits i))
      (shallow h.rows hs hb.fits)).mpr (hb.disjoint i)
  · rintro ⟨hl, he⟩
    have hs : Space 1 (render h).long (place m 1 b) (m-1+1) := by rw [hm']; exact hl.space
    have hp := (read_ok h.rows (draws h) hs).1
    rw [he] at hp
    refine ⟨by rw [hm'] at hp; exact hp.1, hp.2, ?_⟩
    intro i
    exact (place_clear (shallow h.rows (h.shape i) (h.fits i))
      (shallow h.rows hp.1 hp.2)).mp (hl.apart i)

def evenGridEquiv (hm : 2 ≤ m) : EvenTiling m ≃ EvenGrid m := by
  apply Equiv.ofBijective (fun a =>
    ⟨(render a.property.1, place m 1 a.val.2), rendered a.property.1,
      ((last_iff hm a.property.1).mp a.property.2).1⟩)
  constructor
  · intro a b he
    have hl : render a.property.1 = render b.property.1 := congrArg (fun t => t.val.1) he
    have hp : place m 1 a.val.2 = place m 1 b.val.2 := congrArg (fun t => t.val.2) he
    refine Subtype.ext (Prod.ext (render_inj a.property.1 b.property.1 hl) ?_)
    rw [← ((last_iff hm a.property.1).mp a.property.2).2, hp]
    exact ((last_iff hm b.property.1).mp b.property.2).2
  · rintro ⟨⟨l,q⟩, hl, hq⟩
    change Legal 1 l at hl
    change Last l q at hq
    obtain ⟨a,h,eq⟩ := render_onto hm hl
    subst l
    have hs : Space 1 (render h).long q (m-1+1) := by
      rw [show m-1+1 = m by omega]
      exact hq.space
    have hp := (read_ok h.rows (draws h) hs).2
    have hb : Extra a (readBar m 1 q) := (last_iff hm h).mpr (by rw [hp]; exact ⟨hq,rfl⟩)
    exact ⟨⟨(a,_),h,hb⟩, Subtype.ext (Prod.ext rfl hp)⟩

end
end OMA.S_oeis_a394981_c2.Grid

namespace OMA.S_oeis_a394981_c2.Grid
variable {m e : ℕ} {a : Board m}

theorem flip_place (p : Flip) {b : Bar} (hb : b.depth + b.width < m+e) :
    place m e (mirror p b) = flipRect m e p (place m e b) := by
  apply Rect.ext <;> try rfl
  cases h : p.2 <;> cases hs : b.side <;>
    simp [place, mirror, side, flipRect, span, h, hs]
  omega

theorem flip_block (p : Flip) (h : Rows e a.g) (r : Fin m) :
    block e (reflect p a).g r = flipRect m e p (block e a.g (row p r)) := by
  have hb := (h.bounds (row p r)).2
  unfold gap at hb
  apply Rect.ext
  · simp only [flipRect, block, reflect, side, gap, span]
    cases hp : p.2 <;> simp
    omega
  · simp only [block, gap_reflect, flipRect]
  · cases hp : p.1 <;> simp [flipRect, block, row, hp]
  · cases hp : p.1 <;> simp [flipRect, block, row, hp]

theorem flip_render (p : Flip) (h : Good e a) :
    render (reflect_good p h) = flipLayout e p (render h) := by
  apply Layout.ext
  · funext i
    obtain ⟨r,hr⟩ := at_index (reflect_good p h).rows i
    rw [draws (reflect_good p h) i r hr, flip_block p h.rows]
    rw [gap_reflect] at hr
    simp only [flipLayout, draws h i _ hr]
  · funext i
    exact flip_place p (shallow h.rows (h.shape i) (h.fits i))

theorem odd_quotient (hm : 2 ≤ m) :
    Nat.card (Quot (@sameOdd m)) = (oddReflection m).count := by
  symm
  apply Nat.card_congr
  refine Quot.congr (ra := (oddReflection m).orbits.r) (rb := sameOdd)
    (oddGridEquiv hm) ?_
  intro x y
  apply exists_congr
  intro p
  rw [← (oddGridEquiv hm).injective.eq_iff, Subtype.ext_iff]
  change render (reflect_good p x.property) = render y.property ↔
    flipLayout 0 p (render x.property) = render y.property
  rw [flip_render]

theorem even_quotient (hm : 2 ≤ m) :
    Nat.card (Quot (@sameEven m)) = (evenReflection m).count := by
  symm
  apply Nat.card_congr
  refine Quot.congr (ra := (evenReflection m).orbits.r) (rb := sameEven)
    (evenGridEquiv hm) ?_
  intro x y
  apply exists_congr
  intro p
  rw [← (evenGridEquiv hm).injective.eq_iff, Subtype.ext_iff]
  have hs : x.val.2.Shape m (m-1+1) := by
    rw [show m-1+1 = m by omega]
    exact x.property.2.shape
  have hb := shallow x.property.1.rows hs x.property.2.fits
  change (render (reflect_good p x.property.1), place m 1 (mirror p x.val.2)) =
    (evenGridEquiv hm y).val ↔
    (flipLayout 1 p (render x.property.1), flipRect m 1 p (place m 1 x.val.2)) =
    (evenGridEquiv hm y).val
  rw [flip_render, flip_place p hb]

end OMA.S_oeis_a394981_c2.Grid

namespace OMA.S_oeis_a394981_c2.Grid
variable {m e : ℕ}

private abbrev Code (m e : ℕ) :=
  Fin (span m e + 1) × Fin (span m e + 1) × Fin (m+1) × Fin (m+1)

private def code {b : Rect} {k : ℕ} (h : b.Valid m e k) : Code m e := by
  unfold Rect.Valid at h
  exact (⟨b.x, by omega⟩, ⟨b.w, by omega⟩, ⟨b.top, by omega⟩, ⟨b.bot, by omega⟩)

private theorem code_inj {b c : Rect} {k j : ℕ} (h : b.Valid m e k) (h' : c.Valid m e j)
    (he : code h = code h') : b = c := by
  simp only [code, Prod.mk.injEq, Fin.mk.injEq] at he
  exact Rect.ext he.1 he.2.1 he.2.2.1 he.2.2.2

private def pack {l : Layout m} (h : Legal e l) :
    (Fin m → Code m e) × (Fin (m-1) → Code m e) :=
  (fun i => code (h.long.valid i), fun i => code (h.short i).1)

private theorem pack_inj {l l' : Layout m} (h : Legal e l) (h' : Legal e l')
    (he : pack h = pack h') : l = l' :=
  Layout.ext (funext fun i => code_inj (h.long.valid i) (h'.long.valid i)
      (congrFun (congrArg Prod.fst he) i))
    (funext fun i => code_inj (h.short i).1 (h'.short i).1
      (congrFun (congrArg Prod.snd he) i))

instance finiteOdd : Finite (OddGrid m) :=
  Finite.of_injective (fun a : OddGrid m => pack a.property)
    fun a b he => Subtype.ext (pack_inj a.property b.property he)

instance finiteEven : Finite (EvenGrid m) :=
  Finite.of_injective (fun a : EvenGrid m => (pack a.property.1, code a.property.2.space.1))
    fun a b he => Subtype.ext (Prod.ext
      (pack_inj a.property.1 b.property.1 (congrArg Prod.fst he))
      (code_inj a.property.2.space.1 b.property.2.space.1 (congrArg Prod.snd he)))

end OMA.S_oeis_a394981_c2.Grid

namespace OMA.S_oeis_a394981_c2
open Grid

theorem factor_four {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (Quot (@sameEven m)) = 4 * Nat.card (Quot (@sameOdd m)) := by
  rw [even_quotient hm, odd_quotient hm]
  have ho := (oddReflection m).card_eq fun a _ _ h =>
    reflect_free hm a.property (by decide) (congrArg Subtype.val h)
  have he := (evenReflection m).card_eq fun a _ _ h =>
    reflect_free hm a.property.1 (by decide) (congrArg (fun x => x.val.1) h)
  have hc := oriented_count hm
  omega

end OMA.S_oeis_a394981_c2

open OMA.S_oeis_a394981_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a394981_c2.main := by
  intro n hn hodd
  have h : (n+1) % 2 ≠ 1 := by omega
  have hn' : n ≠ 0 := by omega
  simp only [count, hn', Nat.succ_ne_zero, h, hodd, ↓reduceIte]
  exact factor_four (by omega)
