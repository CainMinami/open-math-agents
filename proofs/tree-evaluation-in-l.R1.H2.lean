import OMAReductions.R_tree_evaluation_in_l_R1
-- Credit: @Zac0dev

open OMA.S_tree_evaluation_in_l OMA.R_tree_evaluation_in_l_R1
namespace Track
noncomputable section

/- A column is drawn from a finite alphabet. The occupied columns form an
initial segment. Products interleave tracks, sums store a control tag. -/
class Tape (A : Type) where
  sym : Type
  [fin : Finite sym]
  cell : A → ℕ → sym
  nil : sym
  len : A → ℕ
  spec : ∀ a n, cell a n = nil ↔ len a ≤ n

instance symFinite (A : Type) [Tape A] : Finite (Tape.sym A) := Tape.fin (A := A)
open Tape
variable {A B C D F : Type} [Tape A] [Tape B] [Tape C]

instance : Tape (A × B) where
  sym := sym A × sym B
  cell p i := (cell p.1 i, cell p.2 i)
  nil := (nil, nil)
  len p := max (len p.1) (len p.2)
  spec := by simp [spec]

instance : Tape (A ⊕ B) where
  sym := Option (sym A ⊕ sym B)
  cell s i := match s with
    | .inl a => if i = 0 ∨ i < len a then some (.inl (cell a i)) else none
    | .inr b => if i = 0 ∨ i < len b then some (.inr (cell b i)) else none
  nil := none
  len := Sum.elim (fun a => max 1 (len a)) (fun b => max 1 (len b))
  spec := by
    rintro (a|b) n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split <;> simp <;> omega

instance : Tape (List Bool) where
  sym := Option Bool
  cell l i := l[i]?
  nil := none
  len := List.length
  spec := by simp

instance : Tape ℕ where
  sym := Option Bool
  cell n i := n.bits[i]?
  nil := none
  len n := n.bits.length
  spec := by simp

structure Box (F : Type) where
  val : F

instance [Finite F] : Tape (Box F) where
  sym := Option F
  cell a i := if i = 0 then some a.val else none
  nil := none
  len _ := 1
  spec := by intro a n; cases n <;> simp

structure Ix where
  l : ℕ
  r : ℕ
  zero : l = 0 ↔ r = 0
instance : Zero Ix := ⟨⟨0,0,Iff.rfl⟩⟩
def Same (n : Ix) (a b : A) := cell a n.l = cell b n.r
def Near (n : Ix) (a b : A) := (n.l = 1 ↔ n.r = 1) ∧
  ∀ i : Ix, i = 0 ∨ i = n ∨ (i.l + 1 = n.l ∧ i.r + 1 = n.r) ∨
    (i.l = n.l + 1 ∧ i.r = n.r + 1) → Same i a b
def Point (f : A → B) := ∀ ⦃n a b⦄, Same n a b → Same n (f a) (f b)
def Local (f : A → B) := ∀ ⦃n a b⦄, Near n a b → Same n (f a) (f b)
def Fit (k : ℕ) (a : A) := len a ≤ k

@[simp] lemma fit_prod {k : ℕ} {a : A} {b : B} :
    Fit k (a,b) ↔ Fit k a ∧ Fit k b := max_le_iff

lemma fitL {k : ℕ} (hk : 0 < k) {a : A} (h : Fit k a) : Fit k (Sum.inl (β := B) a) :=
  max_le hk h
lemma fitR {k : ℕ} (hk : 0 < k) {b : B} (h : Fit k b) : Fit k (Sum.inr (α := A) b) :=
  max_le hk h

variable {n : Ix} {a a' : A} {b b' : B}
lemma Same.fst (h : Same n (a,b) (a',b')) : Same n a a' := congrArg Prod.fst h
lemma Same.snd (h : Same n (a,b) (a',b')) : Same n b b' := congrArg Prod.snd h
lemma Same.pair (h : Same n a a') (g : Same n b b') : Same n (a,b) (a',b') :=
  Prod.ext h g
lemma Near.fst (h : Near n (a,b) (a',b')) : Near n a a' := ⟨h.1,fun i e => (h.2 i e).fst⟩
lemma Near.snd (h : Near n (a,b) (a',b')) : Near n b b' := ⟨h.1,fun i e => (h.2 i e).snd⟩
lemma Near.top (h : Near n a a') : Same 0 a a' := h.2 0 (.inl rfl)
lemma Near.here (h : Near n a a') : Same n a a' := h.2 n (by simp)
@[simp] lemma sameL : Same n (Sum.inl (β := B) a) (.inl a') ↔ Same n a a' := by
  have hz := n.zero
  change (if n.l = 0 ∨ n.l < len a then some (Sum.inl (β := sym B) (cell a n.l)) else none) =
    (if n.r = 0 ∨ n.r < len a' then some (.inl (cell a' n.r)) else none) ↔ cell a n.l = cell a' n.r
  split <;> split <;> simp
  · intro e; have := (spec a n.l).mp (e.trans ((spec a' n.r).mpr (by omega))); omega
  · intro e; have := (spec a' n.r).mp (e.symm.trans ((spec a n.l).mpr (by omega))); omega
  · rw [(spec a n.l).mpr (by omega), (spec a' n.r).mpr (by omega)]

@[simp] lemma sameR : Same n (Sum.inr (α := A) b) (.inr b') ↔ Same n b b' := by
  have hz := n.zero
  change (if n.l = 0 ∨ n.l < len b then some (Sum.inr (α := sym A) (cell b n.l)) else none) =
    (if n.r = 0 ∨ n.r < len b' then some (.inr (cell b' n.r)) else none) ↔ cell b n.l = cell b' n.r
  split <;> split <;> simp
  · intro e; have := (spec b n.l).mp (e.trans ((spec b' n.r).mpr (by omega))); omega
  · intro e; have := (spec b' n.r).mp (e.symm.trans ((spec b n.l).mpr (by omega))); omega
  · rw [(spec b n.l).mpr (by omega), (spec b' n.r).mpr (by omega)]

lemma casesNear {P : (A ⊕ B) → (A ⊕ B) → Prop} {s t : A ⊕ B}
    (h : Near n s t) (l : ∀ a a', Near n a a' → P (.inl a) (.inl a'))
    (r : ∀ b b', Near n b b' → P (.inr b) (.inr b')) : P s t := by
  have e := h.top
  cases s <;> cases t
  · exact l _ _ ⟨h.1,fun i p => sameL.mp (h.2 i p)⟩
  · change some (Sum.inl (β := sym B) _) = some (.inr _) at e
    cases e
  · change some (Sum.inr (α := sym A) _) = some (.inl _) at e
    cases e
  · exact r _ _ ⟨h.1,fun i p => sameR.mp (h.2 i p)⟩

/- The choice to return and the input motion must depend only on the top
column and input symbol. A column update may also see its two neighbors. -/
structure Block (A B : Type) [Tape A] [Tape B] where
  W : Type
  [inst : Tape W]
  start : A → W
  point : Point start
  small : ∀ k, 0 < k → ∀ a, Fit k a → Fit k (start a)
  step : Option Bool → W → (W ⊕ B) × Move
  uniform : ∀ u n w w', Near n w w' →
    Same n (step u w).1 (step u w').1
  control : ∀ u w w', Same 0 w w' → (step u w).2 = (step u w').2 ∧
    (step u w).1.isLeft = (step u w').1.isLeft

instance blockTape (p : Block A B) : Tape p.W := p.inst

structure Env (D : Type) where
  x : D → List Bool
  k : D → ℕ
  pos : ∀ d, 0 < k d

inductive Path (p : Block A B) (x : List Bool) (k : ℕ) :
    ℕ → (p.W ⊕ B) → ℕ → B → Prop
  | done (j b) : Fit k b → Path p x k j (.inr b) j b
  | more {i w j b} : Fit k w →
      Path p x k ((p.step x[i]? w).2.apply i) (p.step x[i]? w).1 j b →
      Path p x k i (.inl w) j b

def Calc (e : Env D) (i : D → ℕ) (a : D → A) (j : D → ℕ) (b : D → B) :=
  ∃ p : Block A B, ∀ d, Fit (e.k d) (a d) →
    Path p (e.x d) (e.k d) (i d) (.inl (p.start (a d))) (j d) (b d)


lemma casesTop {P : (A ⊕ B) → (A ⊕ B) → Prop} {s t : A ⊕ B}
    (h : Same 0 s t) (l : ∀ a a', Same 0 a a' → P (.inl a) (.inl a'))
    (r : ∀ b b', Same 0 b b' → P (.inr b) (.inr b')) : P s t := by
  cases s <;> cases t
  · exact l _ _ (sameL.mp h)
  · change some (Sum.inl (β := sym B) _) = some (.inr _) at h
    cases h
  · change some (Sum.inr (α := sym A) _) = some (.inl _) at h
    cases h
  · exact r _ _ (sameR.mp h)

lemma splitOut {P : (A ⊕ B) → (A ⊕ B) → Prop} {s t : A ⊕ B}
    (h : Same n s t) (g : s.isLeft = t.isLeft)
    (l : ∀ a a', Same n a a' → P (.inl a) (.inl a'))
    (r : ∀ b b', Same n b b' → P (.inr b) (.inr b')) : P s t := by
  cases s <;> cases t
  · exact l _ _ (sameL.mp h)
  · cases g
  · cases g
  · exact r _ _ (sameR.mp h)

variable {e : Env D} {i j l : D → ℕ} {u : D → A} {v : D → B} {z : D → C}

lemma atom (e : Env D) (i : D → ℕ) (u : D → A)
    (f : Option Bool → A → B) (m : Option Bool → A → Move)
    (hf : ∀ r, Local (f r)) (hm : ∀ r a a', Same 0 a a' → m r a = m r a')
    (hs : ∀ d, Fit (e.k d) (u d) → Fit (e.k d) (f (e.x d)[i d]? (u d))) :
    Calc e i u (fun d => (m (e.x d)[i d]? (u d)).apply (i d))
      (fun d => f (e.x d)[i d]? (u d)) :=
  ⟨{ W := A, start := id, point := @fun _ _ _ h => h, small := fun _ _ _ h => h
     step := fun r a => (.inr (f r a),m r a)
     uniform := fun r _ _ _ h => sameR.mpr (hf r h)
     control := fun r a a' h => ⟨hm r a a' h,rfl⟩ },
   fun d h => .more h (.done _ _ (hs d h))⟩

lemma pureC (f : A → B) (hf : Local f)
    (hs : ∀ d, Fit (e.k d) (u d) → Fit (e.k d) (f (u d))) :
    Calc e i u i (fun d => f (u d)) :=
  atom e i u (fun _ => f) (fun _ _ => .stay) (fun _ => hf) (by intros; rfl) hs

def seqB (p : Block A B) (q : Block B C) : Block A C where
  W := p.W ⊕ q.W
  start a := .inl (p.start a)
  point := @fun _ _ _ h => sameL.mpr (p.point h)
  small := fun k hk a h => fitL hk (p.small k hk a h)
  step r := Sum.elim
    (fun w => (.inl (Sum.map id q.start (p.step r w).1), (p.step r w).2))
    (fun w => (Sum.map Sum.inr id (q.step r w).1, (q.step r w).2))
  uniform := by
    intro r n w w' h
    apply casesNear h
    · intro a b g
      apply sameL.mpr
      apply splitOut (P := fun x y => Same n (Sum.map id q.start x) (Sum.map id q.start y)) (p.uniform r n a b g) (p.control r a b g.top).2
      · exact fun _ _ t => sameL.mpr t
      · exact fun _ _ t => sameR.mpr (q.point t)
    · intro a b g
      apply splitOut (P := fun x y => Same n (Sum.map (Sum.inr (α := p.W)) id x) (Sum.map Sum.inr id y)) (q.uniform r n a b g) (q.control r a b g.top).2
      · exact fun _ _ t => sameL.mpr (sameR.mpr t)
      · exact fun _ _ t => sameR.mpr t
  control := by
    intro r w w' h
    apply casesTop h
    · exact fun a b g => ⟨(p.control r a b g).1,rfl⟩
    · intro a b g
      simpa [Sum.isLeft_map] using q.control r a b g

lemma Calc.trans (h : Calc e i u j v) (g : Calc e j v l z) : Calc e i u l z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨seqB p q, fun d hd => ?_⟩
  have right {j s l c} (r : Path q (e.x d) (e.k d) j s l c) :
      Path (seqB p q) (e.x d) (e.k d) j (Sum.map Sum.inr id s) l c := by
    induction r with
    | done _ _ f => exact .done _ _ f
    | more f _ ih => exact .more (fitR (e.pos d) f) ih
  have left {i s j b} (r : Path p (e.x d) (e.k d) i s j b)
      (t : Fit (e.k d) b → Path q (e.x d) (e.k d) j (.inl (q.start b)) (l d) (z d)) :
      Path (seqB p q) (e.x d) (e.k d) i (.inl (Sum.map id q.start s)) (l d) (z d) := by
    induction r with
    | done _ _ f => exact right (t f)
    | more f _ ih => exact .more (fitL (e.pos d) f) (ih t)
  exact left (hp d hd) (hq d)

def carry (p : Block A B) (C : Type) [Tape C] : Block (A × C) (B × C) where
  W := p.W × C
  start a := (p.start a.1,a.2)
  point := @fun _ _ _ h => (p.point h.fst).pair h.snd
  small := fun k hk a h => fit_prod.mpr ⟨p.small k hk _ (fit_prod.mp h).1,(fit_prod.mp h).2⟩
  step r w := (Sum.map (·,w.2) (·,w.2) (p.step r w.1).1,(p.step r w.1).2)
  uniform := by
    rintro r n ⟨a,c⟩ ⟨b,d⟩ h
    apply splitOut (P := fun x y => Same n (Sum.map (·,c) (·,c) x) (Sum.map (·,d) (·,d) y)) (p.uniform r n a b h.fst) (p.control r a b h.top.fst).2
    · exact fun _ _ t => sameL.mpr (t.pair h.here.snd)
    · exact fun _ _ t => sameR.mpr (t.pair h.here.snd)
  control := by
    rintro r ⟨a,c⟩ ⟨b,d⟩ h
    simpa [Sum.isLeft_map] using p.control r a b h.fst

lemma Calc.keep (h : Calc e i u j v) (z : D → C) :
    Calc e i (fun d => (u d,z d)) j (fun d => (v d,z d)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨carry p C, fun d hd => ?_⟩
  obtain ⟨ha,hc⟩ := fit_prod.mp hd
  have aux {i s j b} (r : Path p (e.x d) (e.k d) i s j b) :
      Path (carry p C) (e.x d) (e.k d) i (Sum.map (·,z d) (·,z d) s) j (b,z d) := by
    induction r with
    | done _ _ f => exact .done _ _ (fit_prod.mpr ⟨f,hc⟩)
    | more f _ ih => exact .more (fit_prod.mpr ⟨f,hc⟩) ih
  exact aux (hp d ha)

lemma swapC : Calc e i (fun d => (u d,v d)) i (fun d => (v d,u d)) :=
  pureC Prod.swap (@fun _ _ _ h => h.here.snd.pair h.here.fst)
    (fun _ h => fit_prod.mpr (fit_prod.mp h).symm)

lemma Calc.pair (h : Calc e i u j v) (g : Calc e j u l z) :
    Calc e i u l (fun d => (v d,z d)) :=
  (pureC (fun a => (a,a)) (@fun _ _ _ t => t.here.pair t.here)
    (fun _ t => fit_prod.mpr ⟨t,t⟩)).trans <|
      (h.keep u).trans <| swapC.trans <| (g.keep v).trans swapC

lemma Calc.fst (h : Calc e i u j (fun d => (v d,z d))) : Calc e i u j v :=
  h.trans (pureC Prod.fst (@fun _ _ _ t => t.here.fst) (fun _ t => (fit_prod.mp t).1))
lemma Calc.snd (h : Calc e i u j (fun d => (v d,z d))) : Calc e i u j z :=
  h.trans (pureC Prod.snd (@fun _ _ _ t => t.here.snd) (fun _ t => (fit_prod.mp t).2))
lemma selfC : Calc e i u i u := pureC id (@fun _ _ _ t => t.here) (fun _ t => t)


structure Test (A : Type) [Tape A] where
  run : Option Bool → A → Bool
  ok : ∀ r a b, Same 0 a b → run r a = run r b

def loopB (t : Test A) (p : Block A A) : Block A A where
  W := A ⊕ p.W
  start := Sum.inl
  point := @fun _ _ _ h => sameL.mpr h
  small := fun _ hk _ h => fitL hk h
  step r := Sum.elim
    (fun a => (if t.run r a then .inl (.inr (p.start a)) else .inr a, .stay))
    (fun w => (.inl (Sum.swap (p.step r w).1), (p.step r w).2))
  uniform := by
    intro r n w w' h
    apply casesNear h
    · intro a b g
      simp only [Sum.elim_inl, t.ok r a b g.top]
      split
      · exact sameL.mpr (sameR.mpr (p.point g.here))
      · exact sameR.mpr g.here
    · intro a b g
      apply sameL.mpr
      apply splitOut (P := fun x y => Same n x.swap y.swap)
        (p.uniform r n a b g) (p.control r a b g.top).2
      · exact fun _ _ z => sameR.mpr z
      · exact fun _ _ z => sameL.mpr z
  control := by
    intro r w w' h
    apply casesTop h
    · intro a b g
      simp only [Sum.elim_inl, t.ok r a b g]
      split <;> simp
    · exact fun a b g => ⟨(p.control r a b g).1,rfl⟩

def Env.pull {T : Type} (e : Env D) (f : T → D) : Env T :=
  ⟨fun t => e.x (f t),fun t => e.k (f t),fun t => e.pos (f t)⟩

lemma Calc.pull {T : Type} (h : Calc e i u j v) (f : T → D) :
    Calc (e.pull f) (fun t => i (f t)) (fun t => u (f t))
      (fun t => j (f t)) (fun t => v (f t)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun t => hp (f t)⟩

lemma loopC {T : Type} (test : Test A) (f : T → D)
    {s s' : T → ℕ} {a b : T → A} {y : D → A}
    (body : Calc (e.pull f) s a s' b)
    (proof : ∀ d, Fit (e.k d) (u d) → ∀ (P : ℕ → A → Prop),
      (test.run (e.x d)[j d]? (y d) = false → P (j d) (y d)) →
      (∀ t, f t = d → test.run (e.x d)[s t]? (a t) = true →
        P (s' t) (b t) → P (s t) (a t)) → P (i d) (u d)) :
    Calc e i u j y := by
  obtain ⟨p,hp⟩ := body
  refine ⟨loopB test p, fun d hd => ?_⟩
  refine proof d hd (fun m w => Fit (e.k d) w →
    Path (loopB test p) (e.x d) (e.k d) m (.inl (.inl w)) (j d) (y d)) ?_ ?_ hd
  · intro h hw
    apply Path.more (fitL (e.pos d) hw)
    simp only [loopB,Sum.elim_inl, h, Bool.false_eq_true, if_false, Move.apply]
    exact .done _ _ hw
  · rintro t rfl h ih hw
    apply Path.more (fitL (e.pos _) hw)
    simp only [loopB,Sum.elim_inl, h, if_true, Move.apply]
    have aux {m w l c} (r : Path p (e.x (f t)) (e.k (f t)) m w l c)
        (tail : Fit (e.k (f t)) c →
          Path (loopB test p) (e.x (f t)) (e.k (f t)) l (.inl (.inl c)) (j (f t)) (y (f t))) :
        Path (loopB test p) (e.x (f t)) (e.k (f t)) m (.inl w.swap) (j (f t)) (y (f t)) := by
      induction r with
      | done _ _ g => exact tail g
      | more g _ recH => exact .more (fitR (e.pos _) g) (recH tail)
    exact aux (hp t hw) ih

lemma Calc.bound (h : Calc e i u j v) (d : D) (a : Fit (e.k d) (u d)) :
    Fit (e.k d) (v d) := by
  obtain ⟨p,hp⟩ := h
  have aux {m w l c} (r : Path p (e.x d) (e.k d) m w l c) : Fit (e.k d) c := by
    induction r with
    | done _ _ g => exact g
    | more _ _ ih => exact ih
  exact aux (hp d a)

lemma Calc.map (h : Calc e i u j v) (f : B → C) (hf : Local f)
    (hs : ∀ d, Fit (e.k d) (v d) → Fit (e.k d) (f (v d))) :
    Calc e i u j (fun d => f (v d)) := h.trans (pureC f hf hs)

lemma Calc.left {w : D → B × C} (h : Calc e i u j w) :
    Calc e i u j (fun d => (w d).1) := h.fst
lemma Calc.right {w : D → B × C} (h : Calc e i u j w) :
    Calc e i u j (fun d => (w d).2) := h.snd

lemma Calc.congr {v' : D → B} (h : Calc e i u j v) (g : ∀ d, v d = v' d) :
    Calc e i u j v' := funext g ▸ h

lemma constC (b : B) (hs : ∀ d, Fit (e.k d) b)
    (h : ∀ n : Ix, Same n b b) : Calc e i u i (fun _ => b) :=
  pureC (fun _ => b) (by intro n _ _ _; exact h n) (fun d _ => hs d)

lemma boxC [Finite F] (f : Option Bool → A → F)
    (hf : ∀ r a b, Same 0 a b → f r a = f r b) :
    Calc e i u i (fun d => Box.mk (f (e.x d)[i d]? (u d))) := by
  apply atom e i u (fun r a => Box.mk (f r a)) (fun _ _ => .stay)
  · intro r n a b h
    change (if n.l = 0 then some (f r a) else none) = (if n.r = 0 then some (f r b) else none)
    simp only [n.zero,hf r a b h.top]
  · intros; rfl
  · exact fun d _ => e.pos d

lemma Same.box [Finite F] {a b : Box F} (h : Same 0 a b) : a.val = b.val :=
  Option.some.inj h

lemma Calc.select {w : D → Box Bool} {b c : D → B}
    (h : Calc e i u i w) (g : Calc e i u i b) (l : Calc e i u i c) :
    Calc e i u i (fun d => if (w d).val then b d else c d) := by
  apply (h.pair (g.pair l)).map (fun p => if p.1.val then p.2.1 else p.2.2)
  · intro n a a' z
    dsimp only
    rw [z.top.fst.box]
    split
    · exact z.here.snd.fst
    · exact z.here.snd.snd
  · intro d hd
    simp only [fit_prod] at hd
    split <;> tauto


abbrev Bits := List Bool

lemma tailLocal : Local (List.tail : Bits → Bits) := by
  intro n a b h
  change a.tail[n.l]? = b.tail[n.r]?
  rw [List.getElem?_tail,List.getElem?_tail]
  exact h.2 ⟨n.l+1,n.r+1,by simp⟩ (by simp)

lemma consSame {x y : Bool} {a b : Bits} (h : Near n a b) (e : x = y) :
    Same n (x::a) (y::b) := by
  change (x::a)[n.l]? = (y::b)[n.r]?
  have hz := n.zero
  have ho := h.1
  cases hl : n.l with
  | zero => simp [(hz.mp hl),e]
  | succ i =>
    cases hr : n.r with
    | zero => omega
    | succ j => exact h.2 ⟨i,j,by omega⟩ (by simp [hl,hr])

lemma emptyEq {a b : A} (h : Same 0 a b) : len a = 0 ↔ len b = 0 := by
  simp only [← Nat.le_zero, ← spec]
  change cell a 0 = cell b 0 at h
  rw [h]

def nz (A : Type) [Tape A] : Test A :=
  ⟨fun _ a => decide (len a ≠ 0), by
    intro r a b h
    simp only [ne_eq,emptyEq h]⟩
def Test.first (t : Test A) (B : Type) [Tape B] : Test (A × B) :=
  ⟨fun r p => t.run r p.1, fun r _ _ h => t.ok r _ _ h.fst⟩

lemma nilC : Calc e i u i (fun _ => ([] : Bits)) :=
  constC [] (by intro; exact Nat.zero_le _) (by intro n; rfl)

lemma Calc.cons {b : D → Bits} (h : Calc e i u i b) (x : Bool)
    (hs : ∀ d, (b d).length < e.k d) : Calc e i u i (fun d => x :: b d) :=
  h.map (x :: ·) (by intro n a a' g; exact consSame g rfl) (fun d _ => hs d)

lemma Calc.bits {m : D → ℕ} (h : Calc e i u i m) :
    Calc e i u i (fun d => (m d).bits) :=
  h.map Nat.bits (by intro n a b g; exact g.here) (fun _ g => g)

lemma revC (e : Env D) (i : D → ℕ) (a : D → Bits) :
    Calc e i a i (fun d => (a d).reverse) := by
  let T := {p : D × Bool × Bits × Bits // p.2.2.2.length < e.k p.1}
  let f : T → D := fun t => t.val.1
  let x : T → Bool := fun t => t.val.2.1
  let b : T → Bits := fun t => t.val.2.2.1
  let c : T → Bits := fun t => t.val.2.2.2
  have step : Calc (e.pull f) (fun t => i (f t)) (fun t => (x t :: b t,c t))
      (fun t => i (f t)) (fun t => (b t,x t :: c t)) := by
    let g : Bits × Bits → Bits × Bits := fun p => (p.1.tail,p.1.headD false :: p.2)
    have hg : Local g := by
      intro n p q h
      apply (tailLocal h.fst).pair
      apply consSame h.snd
      have ht : p.1[0]? = q.1[0]? := h.top.fst
      simpa [List.headD_eq_head?_getD, List.head?_eq_getElem?] using congrArg (fun r : Option Bool => r.getD false) ht
    exact pureC g hg (fun t h => fit_prod.mpr ⟨Nat.le_of_succ_le (fit_prod.mp h).1,t.property⟩)
  have loop : Calc e i (fun d => (a d,([] : Bits))) i (fun d => (([] : Bits),(a d).reverse)) := by
    apply loopC ((nz Bits).first Bits) f step
    intro d hd P stop more
    have aux (l r : Bits) (eq : l.reverse ++ r = (a d).reverse) :
        P (i d) (l,r) := by
      induction l generalizing r with
      | nil =>
        simp at eq
        subst r
        exact stop rfl
      | cons y ys ih =>
        have h := congrArg List.length eq
        simp at h
        have ha : (a d).length ≤ e.k d := (fit_prod.mp hd).1
        exact more ⟨(d,y,ys,r),by dsimp; omega⟩ rfl rfl (ih _ (by simpa using eq))
    exact aux _ _ (by simp)
  exact ((selfC.pair nilC).trans loop).snd

lemma fitNat {k m : ℕ} : Fit k m ↔ m < 2^k := by
  change m.bits.length ≤ k ↔ _
  rw [Nat.size_eq_bits_len,Nat.size_le]

lemma fitMono {k m n : ℕ} (h : Fit k n) (g : m ≤ n) : Fit k m :=
  fitNat.mpr (g.trans_lt (fitNat.mp h))

lemma zeroC : Calc e i u i (fun _ => (0 : ℕ)) :=
  constC 0 (fun _ => fitNat.mpr (by positivity)) (by intro n; rfl)


lemma headEq {a b : Bits} (h : Same 0 a b) : a.headD false = b.headD false := by
  have ht : a[0]? = b[0]? := h
  simpa [List.headD_eq_head?_getD,List.head?_eq_getElem?] using
    congrArg (fun r : Option Bool => r.getD false) ht

inductive Assemble (k : ℕ) (g : Bool → A → A) (a : A) : Bits → A → Prop
  | base : Assemble k g a [] a
  | push {l : Bits} {v : A} (b : Bool) : Assemble k g a l v → Fit k (g b v) →
      Assemble k g a (b::l) (g b v)

lemma assembleC {w : D → Bits} {y : D → B} (g : Bool → B → B)
    (step : ∀ {T : Type} (E : Env T) (j : T → ℕ) (b : T → Bool) (v : T → B),
      (∀ t, Fit (E.k t) (g (b t) (v t))) →
      Calc E j (fun t => (Box.mk (b t),v t)) j (fun t => g (b t) (v t)))
    (input : Calc e i u i w) (init : Calc e i u i v)
    (spec : ∀ d, Assemble (e.k d) g (v d) (w d) (y d)) :
    Calc e i u i y := by
  let T := {p : D × Bool × Bits × B // Fit (e.k p.1) (g p.2.1 p.2.2.2)}
  let f : T → D := fun t => t.val.1
  let x : T → Bool := fun t => t.val.2.1
  let b : T → Bits := fun t => t.val.2.2.1
  let c : T → B := fun t => t.val.2.2.2
  let E := e.pull f
  let j := fun t => i (f t)
  let a := fun t => (x t :: b t,c t)
  have h : Calc E j a j a := selfC
  have ht : Calc E j a j b := h.left.map List.tail tailLocal
    (fun _ h => Nat.le_of_succ_le h)
  have hb : Calc E j a j (fun t => Box.mk (x t)) :=
    boxC (fun _ p => p.1.headD false) (fun _ _ _ h => headEq h.fst)
  have body := ht.pair ((hb.pair h.right).trans (step E j x c (fun t => t.property)))
  have loop : Calc e i (fun d => ((w d).reverse,v d)) i (fun d => (([] : Bits),y d)) := by
    apply loopC ((nz Bits).first B) f body
    intro d _ P stop more
    have aux {l r} (h : Assemble (e.k d) g (v d) l r) (s : Bits)
        (hr : P (i d) (s,r)) : P (i d) (l.reverse ++ s,v d) := by
      induction h generalizing s with
      | base => exact hr
      | @push l r x _ h ih =>
        rw [List.reverse_cons,List.append_assoc]
        exact ih (x::s) (more ⟨(d,x,s,r),h⟩ rfl rfl hr)
    simpa using aux (spec d) [] (stop rfl)
  exact (((input.trans (revC e i w)).pair init).trans loop).right

lemma consBit {a b : ℕ} (h : Near n a b) (x : Bool) :
    Same n (Nat.bit x a) (Nat.bit x b) := by
  have hz : a = 0 ↔ b = 0 := by
    have hh := emptyEq h.top
    change a.bits.length = 0 ↔ b.bits.length = 0 at hh
    simp only [Nat.size_eq_bits_len,← Nat.le_zero, Nat.size_le,pow_zero,Nat.lt_one_iff] at hh
    omega
  by_cases e : a = 0
  · have f := hz.mp e
    subst a b
    cases x
    · rfl
    · change (Nat.bits 1)[n.l]? = (Nat.bits 1)[n.r]?
      rw [Nat.one_bits]
      exact consSame (a := []) (b := []) ⟨h.1,by intros; rfl⟩ rfl
  change (Nat.bit x a).bits[n.l]? = (Nat.bit x b).bits[n.r]?
  rw [Nat.bits_append_bit _ _ (by tauto),Nat.bits_append_bit _ _ (by tauto)]
  exact consSame (a := a.bits) (b := b.bits) ⟨h.1,h.2⟩ rfl

def adj (up : Bool) (m : ℕ) := if up then m+1 else m-1
def digits (up b : Bool) (p : ℕ × ℕ) :=
  (Nat.bit b p.1, if b = up then Nat.bit (!b) p.2 else Nat.bit (!b) p.1)

lemma digits_ok (up b : Bool) (m : ℕ) (h : m = 0 → b = true) :
    digits up b (m,adj up m) = (Nat.bit b m, adj up (Nat.bit b m)) := by
  cases up <;> cases b <;> simp [digits,adj,Nat.bit_val] at * <;> omega

lemma adjC {m : D → ℕ} (h : Calc e i u i m) (up : Bool)
    (hs : ∀ d, Fit (e.k d) (max (m d) (adj up (m d)))) :
    Calc e i u i (fun d => adj up (m d)) := by
  have base : Calc e i u i (fun _ => (0,adj up 0)) := by
    apply zeroC.pair
    apply constC
    · intro d
      cases up
      · exact fitNat.mpr (by simp [adj])
      · change (Nat.bits 1).length ≤ e.k d
        rw [Nat.one_bits]; exact e.pos d
    · intro n
      cases up
      · rfl
      · change (Nat.bits 1)[n.l]? = (Nat.bits 1)[n.r]?
        rw [Nat.one_bits]
        cases hl : n.l <;> cases hr : n.r <;> simp <;> have := n.zero <;> omega
  have out : Calc e i u i (fun d => (m d,adj up (m d))) := by
    apply assembleC (digits up) _ h.bits base
    · intro d
      suffices ∀ a : ℕ, Fit (e.k d) (max a (adj up a)) →
          Assemble (e.k d) (digits up) (0,adj up 0) a.bits (a,adj up a) from this _ (hs d)
      intro a
      induction a using Nat.strong_induction_on with
      | h a ih =>
        intro ha
        by_cases az : a = 0
        · subst a; exact .base
        have lt := Nat.binaryRec_decreasing az
        have cond : a.div2 = 0 → a.bodd = true := by
          have := Nat.bit_bodd_div2 a
          rw [Nat.bit_val] at this
          cases hb : a.bodd <;> simp [hb] at this ⊢
          omega
        have eq := digits_ok up _ _ cond
        rw [Nat.bit_bodd_div2] at eq
        have ht := ih a.div2 lt (fitMono ha (by cases up <;> simp [adj] <;> omega))
        have hb : a.bits = a.bodd :: a.div2.bits :=
          (congrArg Nat.bits (Nat.bit_bodd_div2 a).symm).trans (Nat.bits_append_bit _ _ cond)
        rw [hb]
        have hf : Fit (e.k d) (digits up a.bodd (a.div2,adj up a.div2)) := by
          rw [eq]
          exact fit_prod.mpr ⟨fitMono ha (le_max_left ..),fitMono ha (le_max_right ..)⟩
        exact eq ▸ Assemble.push a.bodd ht hf
    · intro T E j b v hf
      apply pureC (fun p : Box Bool × ℕ × ℕ => digits up p.1.val p.2)
      · intro n a a' z
        dsimp only [digits]
        rw [z.top.fst.box]
        apply (consBit z.snd.fst _).pair
        split
        · exact consBit z.snd.snd _
        · exact consBit z.snd.fst _
      · exact fun t _ => hf t
  exact out.right


variable {m k : D → ℕ}

lemma Calc.succ (h : Calc e i u i m) (hs : ∀ d, Fit (e.k d) (m d + 1)) :
    Calc e i u i (fun d => m d + 1) :=
  adjC h true (fun d => fitMono (hs d) (by simp [adj]))

lemma Calc.pred (h : Calc e i u i m) :
    Calc e i u i (fun d => m d - 1) := by
  let T := {d // Fit (e.k d) (u d)}
  obtain ⟨p,hp⟩ := adjC (h.pull (Subtype.val : T → D)) false
    (fun t => fitMono (h.bound t.val t.property) (by simp [adj]))
  exact ⟨p,fun d hd => hp ⟨d,hd⟩ hd⟩

lemma countC (V : D → ℕ → B) (hm : Calc e i u i m)
    (start : Calc e i u i (fun d => V d 0))
    (step : ∀ {T : Type} (f : T → D) (r : T → ℕ), (∀ t, r t < m (f t)) →
      let E := e.pull f
      let j := fun t => i (f t)
      let a := fun t => (u (f t),V (f t) (r t))
      Calc E j a j (fun t => V (f t) (r t+1))) :
    Calc e i u i (fun d => V d (m d)) := by
  let T := {p : D × ℕ // p.2 < m p.1}
  let f := fun t : T => t.val.1
  let r := fun t : T => t.val.2
  let a := fun t => (m (f t) - r t,u (f t),V (f t) (r t))
  let j := fun t => i (f t)
  have h : Calc (e.pull f) j a j a := selfC
  have body := h.left.pred.pair (h.right.left.pair
    (h.right.trans (step f r (fun t => t.property))))
  have loop : Calc e i (fun d => (m d,u d,V d 0)) i
      (fun d => ((0 : ℕ),u d,V d (m d))) := by
    apply loopC ((nz ℕ).first (A × B)) f body
    intro d _ P stop more
    have aux (l : ℕ) (hl : l ≤ m d) : P (i d) (m d-l,u d,V d l) := by
      induction hl using Nat.decreasingInduction with
      | self => rw [Nat.sub_self]; exact stop rfl
      | of_succ l hl ih =>
        refine more ⟨(d,l),hl⟩ rfl ?_ ?_
        · change decide (len (m d-l) ≠ 0) = true
          apply decide_eq_true
          intro he
          have hh : Fit 0 (m d-l) := he.le
          have := fitNat.mp hh
          simp at this
          omega
        · exact ih
    exact aux 0 (Nat.zero_le _)
  exact ((hm.pair (selfC.pair start)).trans loop).right.right

lemma Calc.sub (h : Calc e i u i m) (g : Calc e i u i k) :
    Calc e i u i (fun d => m d - k d) :=
  countC (fun d n => m d - n) g h (by
    intro T f r hr
    exact (selfC (e := e.pull f) (i := fun t => i (f t))
      (u := fun t => (u (f t),m (f t)-r t))).right.pred)

lemma Calc.add (h : Calc e i u i m) (g : Calc e i u i k)
    (hs : ∀ d, Fit (e.k d) (m d+k d)) : Calc e i u i (fun d => m d+k d) :=
  countC (fun d n => m d+n) g h (by
    intro T f r hr
    exact (selfC (e := e.pull f) (i := fun t => i (f t))
      (u := fun t => (u (f t),m (f t)+r t))).right.succ
        (fun t => fitMono (hs _) (Nat.add_le_add_left (hr t) _)))

lemma Calc.mul (h : Calc e i u i m) (g : Calc e i u i k)
    (hs : ∀ d, Fit (e.k d) (m d*k d)) : Calc e i u i (fun d => m d*k d) := by
  apply countC (fun d n => m d*n) g
  · simpa using (zeroC (e := e) (i := i) (u := u))
  intro T f r hr
  have t := selfC (e := e.pull f) (i := fun t => i (f t))
    (u := fun t => (u (f t),m (f t)*r t))
  simp only [Nat.mul_succ]
  exact t.right.add (t.left.trans (h.pull f)) (fun x => fitMono (hs _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (hr x)))

lemma zero_iff (a : ℕ) : len a = 0 ↔ a = 0 := by
  change a.bits.length = 0 ↔ _
  rw [Nat.size_eq_bits_len,← Nat.le_zero,Nat.size_le]
  simp

lemma Calc.eq (h : Calc e i u i m) (g : Calc e i u i k) :
    Calc e i u i (fun d => Box.mk (decide (m d = k d))) := by
  have r := (h.sub g).pair (g.sub h)
  refine (r.trans (boxC (fun _ p => decide (len p = 0))
    (by intro _ a b z; simp only [emptyEq z]))).congr ?_
  intro d
  change Box.mk (decide (max (len (m d - k d)) (len (k d - m d)) = 0)) = _
  congr 1
  apply decide_eq_decide.mpr
  have := zero_iff (m d - k d)
  have := zero_iff (k d - m d)
  omega

lemma codeC {a : D → Bits} (h : Calc e i u i m) (g : Calc e i u i a)
    (hs : ∀ d, Fit (e.k d) (code (m d) ++ a d)) :
    Calc e i u i (fun d => code (m d) ++ a d) := by
  let op := fun (x : Bool) (l : Bits) => true :: x :: l
  have hl (d) : ((m d).bits.flatMap (fun b => [true,b])).length + (2 + (a d).length) ≤ e.k d := by
    have ht : (code (m d) ++ a d).length ≤ e.k d := hs d
    simpa [code, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht
  have init := (g.cons false (fun d => by have := hl d; omega)).cons false
    (fun d => by have := hl d; simp; omega)
  apply assembleC op _ h.bits init
  · intro d
    rw [code,List.append_assoc]
    have ht : (code (m d) ++ a d).length ≤ e.k d := hs d
    rw [code,List.append_assoc] at ht
    generalize (m d).bits = l at ht ⊢
    suffices ∀ l : Bits, (l.flatMap (fun b => [true,b]) ++ ([false,false] ++ a d)).length ≤ e.k d →
        Assemble (e.k d) op (false::false::a d) l
          (l.flatMap (fun b => [true,b]) ++ ([false,false] ++ a d)) by
      apply this
      exact (by assumption)
    intro l
    induction l with
    | nil => exact fun _ => .base
    | cons b l ih =>
      intro ht
      exact .push b (ih (by simp at ht ⊢; omega)) ht
  · intro T E j b v hv
    have mid : Calc E j (fun t => (Box.mk (b t),v t)) j (fun t => b t :: v t) := by
      apply pureC (fun p : Box Bool × Bits => p.1.val :: p.2)
      · intro n a a' z; exact consSame z.snd z.top.fst.box
      · exact fun t _ => Nat.le_of_succ_le (hv t)
    exact mid.cons true (fun t => hv t)


/- Serializing a finite work alphabet onto the binary tape. -/
abbrev Device (S X : Type) := S → Option Bool → X → Bool ⊕ (S × X × Move × Move)

inductive Wins {S X : Type} (p : Device S X) (x : Bits) (k : ℕ) (b : Bool) :
    S → ℕ → (ℕ → X) → ℕ → Prop
  | halt {s i w j} : j ≤ k → p s x[i]? (w j) = .inl b → Wins p x k b s i w j
  | tick {s i w j t a m r} : j ≤ k → p s x[i]? (w j) = .inr (t,a,m,r) →
      Wins p x k b t (m.apply i) (Function.update w j a) (r.apply j) → Wins p x k b s i w j

variable {S X : Type} {p : Device S X} {x : Bits} {K : ℕ} {res : Bool}

lemma Wins.go {s t : S} {i j : ℕ} {w : ℕ → X} {m r : Move} (h : j ≤ K)
    (eq : p s x[i]? (w j) = .inr (t,w j,m,r))
    (next : Wins p x K res t (m.apply i) w (r.apply j)) : Wins p x K res s i w j := by
  apply Wins.tick h eq
  simpa using next

lemma machineC [Finite S] (p : Device S Bool) (s : S) (c : ℕ) (L : Bits → Prop)
    (ok : ∀ x, ∃ b, (b = true ↔ L x) ∧
      Wins p x (c * (Nat.clog 2 (x.length+2)+1)) b s 0 (fun _ => false) 0) : InL L := by
  obtain ⟨q,⟨f⟩⟩ := Finite.exists_equiv_fin S
  let M : Machine q := ⟨f s,fun a r b =>
    Sum.map id (fun z => (f z.1,z.2)) (p (f.symm a) r b)⟩
  refine ⟨q,M,c,fun x => ?_⟩
  obtain ⟨b,hb,h⟩ := ok x
  generalize c * (Nat.clog 2 (x.length+2)+1) = k at *
  have aux {a i w j} (g : Wins p x k b a i w j) :
      ∃ t m, M.run x t ⟨f a,i,w,j⟩ = some (b,m) ∧ m ≤ k := by
    induction g with
    | @halt a i w j hj eq =>
      exact ⟨1,j,by simp [Machine.run,Machine.step,M,eq],hj⟩
    | @tick a i w j t v m r hj eq _ ih =>
      obtain ⟨l,u,h1,h2⟩ := ih
      refine ⟨l+1,max j u,?_,max_le hj h2⟩
      simp only [Machine.run,Machine.step,M,Equiv.symm_apply_apply,eq,Sum.map_inr]
      change (M.run x l _).map _ = _
      rw [h1]
      rfl
  obtain ⟨t,m,hm,hk⟩ := aux h
  exact ⟨t,b,m,hm,hb,hk⟩

instance : Finite Move := by
  apply Finite.of_surjective (fun z : Bool × Bool =>
    if z.1 then Move.left else if z.2 then .right else .stay)
  rintro (_|_|_)
  · exact ⟨(true,true),rfl⟩
  · exact ⟨(false,false),rfl⟩
  · exact ⟨(false,true),rfl⟩

abbrev Serial (S X : Type) (N : ℕ) :=
  (S × Fin (N+1) × (Fin N → Bool)) ⊕ (S × X × Move × Fin (N+1)) ⊕ (S × Move × Fin (N+1))

def ix (N i : ℕ) : Fin (N+1) := ⟨min i N,by omega⟩
lemma ix_eq {N i : ℕ} (h : i ≤ N) : (ix N i).val = i := min_eq_left h

variable {N : ℕ}
def readS (N : ℕ) (s : S) : Serial S X N := .inl (s,ix N 0,fun _ => false)

def serial (p : Device S X) (enc : X → Fin N → Bool) (dec : (Fin N → Bool) → X) :
    Device (Serial S X N) Bool
  | .inl (s,i,a),r,b =>
    if h : i.val < N then
      .inr (.inl (s,ix N (i.val+1),Function.update a ⟨i.val,h⟩ b),b,.stay,.right)
    else (p s r (dec a)).map id (fun z =>
      (.inr (.inl (z.1,z.2.1,z.2.2.2,ix N N)),b,z.2.2.1,.stay))
  | .inr (.inl (s,a,m,i)),_,b =>
    if h : i.val < N then
      .inr (if i.val = 0 then .inr (.inr (s,m,ix N N))
        else .inr (.inl (s,a,m,ix N (i.val-1))),
        enc a ⟨i.val,h⟩,.stay,if i.val = 0 then .stay else .left)
    else .inr (.inr (.inl (s,a,m,ix N (N-1))),b,.stay,.left)
  | .inr (.inr (s,m,i)),_,b =>
    if i.val = 0 then .inr (readS N s,b,.stay,.stay)
    else .inr (.inr (.inr (s,m,ix N (i.val-1))),b,.stay,m)


section
variable (enc : X → Fin N → Bool) (dec : (Fin N → Bool) → X)

def shift : Move → ℕ → ℕ → ℕ
  | .left,j,n => j-n
  | .stay,j,_ => j
  | .right,j,n => j+n

lemma serialMove {s : S} {w : ℕ → Bool} {i j : ℕ} (r : Move)
    (hj : j*N+N ≤ K) (next : Wins (serial p enc dec) x K res (readS N s) i w (r.apply j * N)) :
    Wins (serial p enc dec) x K res (.inr (.inr (s,r,ix N N))) i w (j*N) := by
  have hdest : shift r (j*N) N = r.apply j * N := by
    cases r <;> simp [shift,Move.apply,Nat.sub_mul,add_mul]
  rw [← hdest] at next
  have aux (l a : ℕ) (h : l+a=N) :
      Wins (serial p enc dec) x K res (.inr (.inr (s,r,ix N l))) i w (shift r (j*N) a) := by
    have hb : shift r (j*N) a ≤ K := by cases r <;> simp [shift] <;> omega
    induction l generalizing a with
    | zero =>
      have : a = N := by omega
      subst a
      refine Wins.go (t := readS N s) (m := .stay) (r := .stay) hb ?_ next
      simp [serial,ix]
    | succ l ih =>
      refine Wins.go (t := .inr (.inr (s,r,ix N l))) (m := .stay) (r := r) hb ?_ ?_
      · simp [serial,ix_eq (show l+1 ≤ N by omega)]
      · have he : r.apply (shift r (j*N) a) = shift r (j*N) (a+1) := by
          cases r <;> simp [shift,Move.apply,Nat.add_assoc,Nat.sub_sub]
        rw [he]
        apply ih _ (by omega)
        cases r <;> simp [shift] <;> omega
  simpa [show shift r (j*N) 0 = j*N by cases r <;> simp [shift]] using aux N 0 rfl

def Represents (v : ℕ → X) (w : ℕ → Bool) :=
  ∀ j (l : Fin N), w (j*N+l.val) = enc (v j) l

lemma serialWrite (hn : 0 < N) {s : S} {v : ℕ → X} {w : ℕ → Bool} {i j : ℕ}
    (r : Move) (a : X) (hj : j*N+N ≤ K) (h : Represents enc v w)
    (next : ∀ w', Represents enc (Function.update v j a) w' →
      Wins (serial p enc dec) x K res (readS N s) i w' (r.apply j * N)) :
    Wins (serial p enc dec) x K res (.inr (.inl (s,a,r,ix N N))) i w (j*N+N) := by
  have aux (l : ℕ) (hl : l < N) (u : ℕ → Bool)
      (hu : ∀ k (b : Fin N), u (k*N+b.val) =
        if k = j ∧ l < b.val then enc a b else enc (v k) b) :
      Wins (serial p enc dec) x K res (.inr (.inl (s,a,r,ix N l))) i u (j*N+l) := by
    induction l using Nat.strong_induction_on generalizing u with
    | h l ih =>
      let u' := Function.update u (j*N+l) (enc a ⟨l,hl⟩)
      have he (k : ℕ) (b : Fin N) : u' (k*N+b.val) =
          if k = j ∧ l ≤ b.val then enc a b else enc (v k) b := by
        by_cases e : k*N+b.val = j*N+l
        · have hk : k = j := by
            rcases lt_trichotomy k j with t|t|t
            · have := Nat.mul_le_mul_right N t
              rw [Nat.succ_mul] at this
              omega
            · exact t
            · have := Nat.mul_le_mul_right N t
              rw [Nat.succ_mul] at this
              omega
          subst k
          have hb : b = ⟨l,hl⟩ := Fin.ext (by simp; omega)
          subst b
          simp [u']
        · unfold u'
          rw [Function.update_of_ne e,hu]
          split <;> split <;> first | rfl | (exfalso; apply e; grind)
      cases l with
      | zero =>
        refine Wins.tick (t := .inr (.inr (s,r,ix N N))) (a := enc a ⟨0,hl⟩)
          (m := .stay) (r := .stay) (by omega) ?_ ?_
        · simp [serial,ix_eq,hn]
        · apply serialMove enc dec r hj
          apply next u'
          intro k b
          rw [he]
          by_cases g : k = j <;> simp [g]
      | succ l =>
        refine Wins.tick (t := .inr (.inl (s,a,r,ix N l))) (a := enc a ⟨l+1,hl⟩)
          (m := .stay) (r := .left) (by omega) ?_ ?_
        · simp [serial,ix_eq hl.le,hl]
        · rw [Move.apply,show j*N+(l+1)-1 = j*N+l by omega]
          exact ih l (by omega) (by omega) u' he
  refine Wins.go (t := .inr (.inl (s,a,r,ix N (N-1)))) (m := .stay) (r := .left) hj ?_ ?_
  · simp [serial,ix_eq]
  · rw [Move.apply,show j*N+N-1 = j*N+(N-1) by omega]
    apply aux _ (by omega)
    intro k b
    rw [h]
    simp only [if_neg (show ¬(k = j ∧ N-1 < b.val) by omega)]
end


lemma serialWins (enc : X → Fin N → Bool) (dec : (Fin N → Bool) → X)
    (hd : Function.LeftInverse dec enc) (hn : 0 < N) {s : S} {i j : ℕ} {v : ℕ → X}
    (h : Wins p x K res s i v j) (w : ℕ → Bool) (hw : Represents enc v w) :
    Wins (serial p enc dec) x ((K+1)*N) res (readS N s) i w (j*N) := by
  have scan {s : S} {i j : ℕ} {v : ℕ → X} {w : ℕ → Bool} (hj : j ≤ K)
      (hw : Represents enc v w)
      (endp : Wins (serial p enc dec) x ((K+1)*N) res
        (.inl (s,ix N N,enc (v j))) i w (j*N+N)) :
      Wins (serial p enc dec) x ((K+1)*N) res (readS N s) i w (j*N) := by
    have aux (l : ℕ) (hl : l ≤ N) (a : Fin N → Bool)
        (ha : ∀ b : Fin N, b.val < l → a b = enc (v j) b) :
        Wins (serial p enc dec) x ((K+1)*N) res (.inl (s,ix N l,a)) i w (j*N+l) := by
      induction hl using Nat.decreasingInduction generalizing a with
      | self =>
        rw [show a = enc (v j) from funext fun b => ha b b.isLt]
        exact endp
      | of_succ l hl ih =>
        have hb : j*N+l ≤ (K+1)*N := by
          rw [Nat.succ_mul]; exact Nat.add_le_add (Nat.mul_le_mul_right N hj) (by omega)
        refine Wins.go (t := .inl (s,ix N (l+1),Function.update a ⟨l,hl⟩ (w (j*N+l))))
          (m := .stay) (r := .right) hb ?_ ?_
        · simp [serial,ix_eq (show l ≤ N by omega),show l < N from hl]
        · apply ih
          intro b h
          by_cases e : b = ⟨l,hl⟩
          · subst b; rw [Function.update_self]; exact hw j ⟨l,hl⟩
          · rw [Function.update_of_ne e]
            exact ha _ (by have : b.val ≠ l := fun g => e (Fin.ext g); omega)
    exact aux 0 (Nat.zero_le _) _ (by simp)
  induction h generalizing w with
  | halt hj eq =>
    apply scan hj hw
    apply Wins.halt (by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right N hj) _)
    simp [serial,ix_eq,hd _,eq]
  | @tick s i v j t a m r hj eq _ ih =>
    apply scan hj hw
    have hb : j*N+N ≤ (K+1)*N := by
      rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right N hj) _
    refine Wins.go (t := .inr (.inl (t,a,r,ix N N))) (m := m) (r := .stay) hb ?_
      (serialWrite enc dec hn r a hb hw ih)
    simp [serial,ix_eq,hd _,eq]

lemma finiteC [Finite S] [Finite X] (p : Device S X) (s : S) (blank : X) (c : ℕ)
    (L : Bits → Prop) (ok : ∀ x, ∃ b, (b = true ↔ L x) ∧
      Wins p x (c * (Nat.clog 2 (x.length+2)+1)) b s 0 (fun _ => blank) 0) : InL L := by
  classical
  obtain ⟨n,⟨f⟩⟩ := Finite.exists_equiv_fin X
  have hn : 0 < n := Nat.zero_lt_of_lt (f blank).isLt
  let enc : X → Fin n → Bool := fun a b => decide (a ≠ blank ∧ f a = b)
  have inj : Function.Injective enc := by
    intro a b h
    by_cases ha : a = blank
    · by_contra ne
      have := congrFun h (f b)
      simp [enc,ha,show b ≠ blank by grind] at this
    · have := congrFun h (f a)
      simp [enc,ha] at this
      exact this.2.symm
  let _ : Nonempty X := ⟨blank⟩
  apply machineC (serial p enc (Function.invFun enc)) (readS n s) ((c+1)*n) L
  intro x
  obtain ⟨b,hb,h⟩ := ok x
  refine ⟨b,hb,?_⟩
  have aux := serialWins enc _ (Function.leftInverse_invFun inj) hn h (fun _ => false)
    (by intro j l; simp [enc])
  have mono {S X : Type} {p : Device S X} {s i w j k l} (r : Wins p x k b s i w j) (g : k ≤ l) :
      Wins p x l b s i w j := by
    induction r with
    | halt hj eq => exact .halt (hj.trans g) eq
    | tick hj eq _ ih => exact .tick (hj.trans g) eq ih
  rw [zero_mul] at aux
  apply mono aux
  rw [mul_right_comm (c+1),add_mul c 1,one_mul]
  apply Nat.mul_le_mul_right
  omega


/- A sweep reads a window of three columns, writes its center and
remembers the old center. A marker at the origin guides the return. -/
abbrev Window (X : Type) := Bool × Bool × X × X × X
def window (w : ℕ → X) (j : ℕ) : Window X :=
  (decide (j = 0), decide (j = 1), w (j-1), w j, w (j+1))

lemma nearOf {a b : A} {j k : ℕ} (ht : Same 0 a b)
    (h : window (cell a) j = window (cell b) k) :
    ∃ n : Ix, n.l = j ∧ n.r = k ∧ Near n a b := by
  simp [window] at h
  obtain ⟨hz,ho,hp,hc,hn⟩ := h
  refine ⟨⟨j,k,hz⟩,rfl,rfl,ho,?_⟩
  rintro t (rfl|rfl|⟨h1,h2⟩|⟨h1,h2⟩)
  · exact ht
  · exact hc
  · change t.l+1 = j at h1
    change t.r+1 = k at h2
    rwa [← h1,← h2,Nat.add_sub_cancel,Nat.add_sub_cancel] at hp
  · unfold Same
    rw [h1,h2]
    exact hn

def factor {Y Z : Type} (f : X → Y) (g : X → Z) (z : Z) (y : Y) : Z := by
  classical
  exact if h : ∃ x, f x = y then g h.choose else z

lemma factor_eq {Y Z : Type} (f : X → Y) (g : X → Z) (z : Z) (x : X)
    (h : ∀ a b, f a = f b → g a = g b) : factor f g z (f x) = g x := by
  unfold factor
  rw [dif_pos (show ∃ a, f a = f x from ⟨x,rfl⟩)]
  exact h _ _ (Exists.choose_spec (show ∃ a, f a = f x from ⟨x,rfl⟩))

abbrev Plan := Block ℕ (Box Bool)
abbrev Row (p : Plan) := p.W ⊕ Box Bool
abbrev Col (p : Plan) := sym (Row p)

def verdict (p : Plan) (u : Option Bool) (x : Col p) : Bool ⊕ Move :=
  factor (fun s : Row p => cell s 0)
    (Sum.elim (fun w => Sum.inr (p.step u w).2) (fun b => .inl b.val)) (.inl false) x

lemma verdict_eq (p : Plan) (u : Option Bool) (s : Row p) :
    verdict p u (cell s 0) = Sum.elim (fun w => Sum.inr (p.step u w).2)
      (fun b => Sum.inl b.val) s := by
  apply factor_eq
  intro a b h
  apply casesTop (show Same 0 a b from h)
  · exact fun _ _ z => congrArg Sum.inr (p.control _ _ _ z).1
  · exact fun _ _ z => congrArg Sum.inl z.box

def rule (p : Plan) (u : Option Bool) (top : Col p) (r : Window (Col p)) : Col p :=
  factor (fun t : p.W × ℕ =>
    (cell (Sum.inl (β := Box Bool) t.1) 0,window (cell (Sum.inl (β := Box Bool) t.1)) t.2))
    (fun t => cell (p.step u t.1).1 t.2) nil (top,r)

lemma rule_eq (p : Plan) (u : Option Bool) (w : p.W) (j : ℕ) :
    let s : Row p := .inl w
    rule p u (cell s 0) (window (cell s) j) = cell (p.step u w).1 j := by
  apply factor_eq (x := (w,j))
  rintro ⟨a,i⟩ ⟨b,k⟩ h
  obtain ⟨ht,hw⟩ := Prod.mk.inj h
  obtain ⟨n,hn,hm,g⟩ := nearOf (A := Row p) (a := .inl a) (b := .inl b) ht hw
  have e := p.uniform u n a b ⟨g.1,fun t h => sameL.mp (g.2 t h)⟩
  unfold Same at e
  rw [hn,hm] at e
  exact e

abbrev Args (X : Type) := X × Bool × Bool × X
abbrev Sweep (X : Type) :=
  (Unit ⊕ Unit) ⊕ Args X ⊕ (Args X × X) ⊕ (Args X × X)
def boot : Sweep X := .inl (.inl ())
def back : Sweep X := .inl (.inr ())
def mark (w : ℕ → X) (j : ℕ) := (decide (j = 0),w j)
def args (w : ℕ → X) (j : ℕ) : Args X :=
  (w 0,decide (j = 0),decide (j = 1),w (j-1))

def sweep (p : Plan) (empty : Bool) : Device (Sweep (Col p)) (Bool × Col p) := by
  classical
  exact fun s u a => match s with
    | .inl (.inl _) => if u = none then .inl empty else
        .inr (back,(true,cell (Sum.inl (β := Box Bool) (p.start 0)) 0),.stay,.stay)
    | .inl (.inr _) =>
      if a.1 then (verdict p u a.2).map id
        (fun _ => (.inr (.inl (a.2,true,false,a.2)),a,.stay,.stay))
      else .inr (back,a,.stay,.left)
    | .inr (.inl t) => .inr (.inr (.inr (.inl (t,a.2))),a,.stay,.right)
    | .inr (.inr (.inl (t,_))) => .inr (.inr (.inr (.inr (t,a.2))),a,.stay,.left)
    | .inr (.inr (.inr ((top,z,o,prev),next))) =>
      let y := (z,rule p u top (z,o,prev,a.2,next))
      if z = false ∧ o = false ∧ a.2 = nil then
        .inr (back,y,(verdict p u top).getRight?.getD .stay,.left)
      else .inr (.inr (.inl (top,false,z,a.2)),y,.stay,.right)


lemma sweepStep (p : Plan) (empty : Bool) (i : ℕ) (w : p.W)
    (hs : len (Sum.inl (β := Box Bool) w) + 1 ≤ K) (hk : 3 ≤ K)
    (next : Wins (sweep p empty) x K res back ((p.step x[i]? w).2.apply i)
      (mark (cell (p.step x[i]? w).1)) 0) :
    Wins (sweep p empty) x K res back i (mark (cell (Sum.inl (β := Box Bool) w))) 0 := by
  classical
  let a : Row p := .inl w
  let b := (p.step x[i]? w).1
  let r := (p.step x[i]? w).2
  let m := max 2 (len a)
  have hm : m+1 ≤ K := by change len a + 1 ≤ K at hs; unfold m; omega
  have end0 (j : ℕ) (hj : m < j) : cell b j = nil := by
    let l := j+len b+1
    have hj' : len a + 1 ≤ j := by unfold m at hj; omega
    have h2 : 2 < j := by unfold m at hj; omega
    have eq : window (cell a) j = window (cell a) l := by
      have z (k) (h : len a ≤ k) : cell a k = nil := (spec _ _).mpr h
      simp only [window,z (j-1) (by omega),z j (by omega),z (j+1) (by omega),
        z (l-1) (by unfold l; omega),z l (by unfold l; omega),z (l+1) (by unfold l; omega)]
      simp [show j ≠ 0 by omega,show j ≠ 1 by omega,show l ≠ 0 by unfold l; omega,
        show l ≠ 1 by unfold l; omega]
    have h : cell b j = cell b l := by
      rw [show cell b j = _ from (rule_eq p x[i]? w j).symm,
          show cell b l = _ from (rule_eq p x[i]? w l).symm]
      change rule _ _ _ (window (cell a) j) = rule _ _ _ (window (cell a) l)
      rw [eq]
    exact h.trans ((spec b l).mpr (by unfold l; omega))
  have ret (j : ℕ) (hj : j ≤ K) :
      Wins (sweep p empty) x K res back (r.apply i) (mark (cell b)) j := by
    induction j with
    | zero => exact next
    | succ j ih =>
      refine Wins.go (t := back) (m := .stay) (r := .left) hj ?_ (ih (by omega))
      simp [back,sweep,mark]
  have scan (j : ℕ) (hj : j ≤ m) (v : ℕ → Bool × Col p)
      (hv : ∀ k, v k = if k < j then mark (cell b) k else mark (cell a) k) :
      Wins (sweep p empty) x K res (.inr (.inl (args (cell a) j))) i v j := by
    induction hj using Nat.decreasingInduction generalizing v with
    | self =>
      have h2 : 2 ≤ m := le_max_left _ _
      have ca : cell a m = nil := (spec _ _).mpr (le_max_right ..)
      have he : Function.update v m (mark (cell b) m) = mark (cell b) := by
        funext l
        by_cases e : l = m
        · subst l; simp
        rw [Function.update_of_ne e,hv]
        split
        · rfl
        · simp [mark,end0 l (by omega),(spec a l).mpr (by unfold m at *; omega)]
      refine Wins.go (t := .inr (.inr (.inl (args (cell a) m,(v m).2))))
        (m := .stay) (r := .right) (by omega) rfl ?_
      refine Wins.go (t := .inr (.inr (.inr (args (cell a) m,(v (m+1)).2))))
        (m := .stay) (r := .left) hm rfl ?_
      refine Wins.tick (a := mark (cell b) m) (t := back) (m := r) (r := .left) (by exact Nat.le_of_succ_le hm) ?_ ?_
      · have hvd : verdict p x[i]? (cell a 0) = .inr r := verdict_eq p x[i]? a
        have hr : rule p x[i]? (cell a 0) (window (cell a) m) = cell b m := rule_eq _ _ _ _
        simp only [sweep,args,Move.apply,Nat.add_sub_cancel,hv,lt_self_iff_false,
          Nat.not_succ_lt_self,if_false,mark,hvd,back]
        unfold window at hr
        rw [hr]
        simp [ca,show m ≠ 0 by omega,show m ≠ 1 by omega]
      · rw [show (Move.left.apply (Move.right.apply m)) = m by rfl,he]
        exact ret _ (by simp [Move.apply]; omega)
    | of_succ j hj ih =>
      refine Wins.go (t := .inr (.inr (.inl (args (cell a) j,(v j).2))))
        (m := .stay) (r := .right) (by omega) rfl ?_
      refine Wins.go (t := .inr (.inr (.inr (args (cell a) j,(v (j+1)).2))))
        (m := .stay) (r := .left) (by change j+1 ≤ K; omega) rfl ?_
      refine Wins.tick (a := mark (cell b) j) (t := .inr (.inl (args (cell a) (j+1))))
        (m := .stay) (r := .right) (by change j ≤ K; omega) ?_ ?_
      · have hr : rule p x[i]? (cell a 0) (window (cell a) j) = cell b j := rule_eq _ _ _ _
        have ne : ¬(j ≠ 0 ∧ j ≠ 1 ∧ cell a j = nil) := by
          rw [spec]; unfold m at hj; omega
        simp only [sweep,args,Move.apply,Nat.add_sub_cancel,hv,lt_self_iff_false,
          Nat.not_succ_lt_self,if_false,mark]
        unfold window at hr
        rw [hr]
        simp [ne]
      · apply ih
        intro l
        by_cases g : l = j
        · subst l; simp [Move.apply]
        rw [Function.update_of_ne (show l ≠ Move.left.apply (Move.right.apply j) from g),hv]
        split <;> split <;> first | rfl | omega
  refine Wins.go (t := .inr (.inl (args (cell a) 0))) (m := .stay) (r := .stay)
    (Nat.zero_le _) ?_ (scan 0 (Nat.zero_le _) _ (by simp [a]))
  simp [back,sweep,mark,args,verdict_eq,a]


def lg (x : Bits) := Nat.clog 2 (x.length+2) + 1
abbrev Inputs := {x : Bits // x ≠ []}

lemma compile (c : ℕ) (L : Bits → Prop) (e : Env Inputs)
    (ex : ∀ d, e.x d = d.val) (ek : ∀ d, e.k d = c * lg d.val)
    (b : Inputs → Box Bool) (hb : ∀ d, (b d).val = true ↔ L d.val)
    (runC : Calc e (fun _ => 0) (fun _ => (0 : ℕ)) (fun _ => 0) b) : InL L := by
  classical
  obtain ⟨p,hp⟩ := runC
  let emp := decide (L [])
  apply finiteC (sweep p emp) boot (false,nil) (c+3) L
  intro x
  by_cases hx : x = []
  · subst x
    exact ⟨emp,decide_eq_true_iff,.halt (Nat.zero_le _) rfl⟩
  let d : Inputs := ⟨x,hx⟩
  let K := (c+3)*lg x
  have hk : e.k d+3 ≤ K := by
    rw [ek]
    change c*lg x+3 ≤ (c+3)*lg x
    rw [add_mul]
    unfold lg
    omega
  have run {i s j y} (h : Path p x (e.k d) i s j y) :
      Wins (sweep p emp) x K y.val back i (mark (cell s)) 0 := by
    induction h with
    | done j b g =>
      apply Wins.halt (Nat.zero_le _)
      simp [back,sweep,mark,verdict_eq]
    | more g _ ih =>
      apply sweepStep _ _ _ _ _ (by omega) ih
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (fitL (e.pos d) g) (by omega))
  have h := hp d (fitNat.mpr (by positivity))
  rw [ex] at h
  refine ⟨(b d).val,hb d,?_⟩
  let a : Row p := .inl (p.start 0)
  have e0 : Function.update (fun _ : ℕ => (false,(nil : Col p))) 0 (true,cell a 0) =
      mark (cell a) := by
    have ha : Fit 1 a := fitL (by decide) (p.small 1 (by decide) _ (fitNat.mpr (by decide)))
    funext i
    cases i with
    | zero => simp [mark]
    | succ i => simp [mark,(spec a (i+1)).mpr (ha.trans (by omega))]
  refine Wins.tick (t := back) (a := (true,cell a 0)) (m := .stay) (r := .stay)
    (Nat.zero_le _) ?_ ?_
  · have h0 : x[0]? ≠ none := by simpa using hx
    simp [boot,sweep,h0,a]
  · rw [e0]
    exact run h


lemma Calc.box [Finite F] (h : Calc e i u i v) (f : Option Bool → B → F)
    (hf : ∀ r a b, Same 0 a b → f r a = f r b) :
    Calc e i u i (fun d => Box.mk (f (e.x d)[i d]? (v d))) :=
  h.trans (boxC f hf)

lemma Calc.drop {a : D → Bits} (h : Calc e i u i a) (g : Calc e i u i m) :
    Calc e i u i (fun d => (a d).drop (m d)) := by
  apply countC (fun d n => (a d).drop n) g h
  intro T f r _
  have t := selfC (e := e.pull f) (i := fun t => i (f t))
    (u := fun t => (u (f t),(a (f t)).drop (r t)))
  exact (t.right.map List.tail tailLocal (fun _ h => le_trans (show (List.tail _).length ≤ _ from List.length_tail.le.trans (Nat.sub_le _ _)) h)).congr
    (fun d => by simp)

lemma motion (e : Env D) (i : D → ℕ) (u : D → A)
    (f : A → Move) (hf : ∀ a b, Same 0 a b → f a = f b) :
    Calc e i u (fun d => (f (u d)).apply (i d)) u :=
  atom e i u (fun _ => id) (fun _ => f) (by intro _ _ _ _ h; exact h.here)
    (fun _ => hf) (fun _ h => h)

lemma lengthC (hs : ∀ d, Fit (e.k d) (e.x d).length) :
    Calc e (fun _ => 0) u (fun _ => 0) (fun d => (e.x d).length) := by
  let T := {p : D × ℕ // p.2 < (e.x p.1).length}
  let f : T → D := fun t => t.val.1
  let l : T → ℕ := fun t => t.val.2
  let E := e.pull f
  have step := (selfC (e := E) (i := l) (u := l)).succ (fun t => fitMono (hs _) t.property)
  have right := step.trans (motion E l _ (fun _ => .right) (by intros; rfl))
  let n := fun d => (e.x d).length
  have scan : Calc e (fun _ => 0) (fun _ => (0 : ℕ)) n n := by
    apply loopC ⟨fun r _ => r.isSome,by intros; rfl⟩ f right
    intro d _ P stop more
    have aux (j : ℕ) (hj : j ≤ n d) : P j j := by
      induction hj using Nat.decreasingInduction with
      | self => exact stop (by simp [n])
      | of_succ j hj ih => exact more ⟨(d,j),hj⟩ rfl (by simp [l,hj,n] at *) ih
    exact aux _ (Nat.zero_le _)
  let l' := fun t => l t + 1
  have left := (selfC (e := E) (i := l') (u := l')).pred.trans
    (motion E l' _ (fun _ => .left) (by intros; rfl))
  have rewind : Calc e n n (fun _ => 0) (fun _ => (0 : ℕ)) := by
    apply loopC (nz ℕ) f left
    intro d _ P stop more
    have aux (j : ℕ) (hj : j ≤ n d) : P j j := by
      induction j with
      | zero => exact stop rfl
      | succ j ih =>
        refine more ⟨(d,j),hj⟩ rfl ?_ (ih (by omega))
        change decide (len (j+1 : ℕ) ≠ 0) = true
        simp [zero_iff]
    exact aux _ le_rfl
  exact (zeroC.trans scan).trans ((selfC.pair selfC).trans (rewind.keep n)).right

/- Only the part of the virtual input position up to the first blank
is stored. Farther excursions take place on the real input tape. -/
def index (p x : Bits) (i : ℕ) := min i (p.length + x.length)
def pos (p : Bits) (i : ℕ) := i - p.length
def realMove (m : Move) (tail : Bits) :=
  match m with
  | .right => if tail.isEmpty then Move.right else .stay
  | .left => Move.left
  | .stay => Move.stay

lemma move_pos (p x : Bits) (i : ℕ) (m : Move) :
    (realMove m (p.drop (index p x i))).apply (pos p i) = pos p (m.apply i) := by
  cases m <;> simp [realMove,pos,Move.apply,List.isEmpty_iff,index] <;>
    first | omega | (split <;> try simp [Move.apply])
  all_goals split at * <;> first | contradiction | omega

lemma index_move (p x : Bits) (hx : x ≠ []) (i : ℕ) (m : Move) :
    (if x[pos p i]? = none ∧ x[pos p (m.apply i)]? = none then index p x i
      else m.apply (index p x i)) = index p x (m.apply i) := by
  have h : 0 < x.length := List.length_pos_iff.mpr hx
  cases m <;> simp [pos,index,Move.apply] <;> split <;> omega


lemma virtualRead (p x : Bits) (i : ℕ) :
    ((p.drop (index p x i)).head?.or x[pos p i]?) = (p ++ x)[i]? := by
  rw [List.head?_eq_getElem?, List.getElem?_drop,Nat.add_zero]
  by_cases h : i < p.length
  · rw [List.getElem?_append_left h,show index p x i = i by unfold index; omega,
      List.getElem?_eq_getElem h]
    rfl
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by unfold index; omega)]
  rfl

def candidate (m : Move) (j l r : ℕ) :=
  match m with
  | .left => l
  | .stay => j
  | .right => r

lemma headC (e : Env D) (p : D → Bits) (j : D → ℕ) (r : D → Move)
    (hx : ∀ d, e.x d ≠ []) (hs : ∀ d, Fit (e.k d) (index (p d) (e.x d) (j d)+1)) :
    Calc e (fun d => pos (p d) (j d))
      (fun d => (Box.mk (r d),p d,index (p d) (e.x d) (j d)))
      (fun d => pos (p d) ((r d).apply (j d)))
      (fun d => index (p d) (e.x d) ((r d).apply (j d))) := by
  let i := fun d => pos (p d) (j d)
  let k := fun d => index (p d) (e.x d) (j d)
  let a := fun d => (Box.mk (r d),p d,k d)
  have t : Calc e i a i a := selfC
  have num := t.right.right
  have cand : Calc e i a i (fun d => (r d).apply (k d)) := by
    refine ((t.left.pair (num.pair (num.pred.pair (num.succ hs)))).map
      (fun v => candidate v.1.val v.2.1 v.2.2.1 v.2.2.2) ?_ ?_).congr ?_
    · intro n a b h
      dsimp only
      rw [h.top.fst.box]
      cases b.1.val
      · exact h.here.snd.snd.fst
      · exact h.here.snd.fst
      · exact h.here.snd.snd.snd
    · intro d h
      simp only [fit_prod] at h
      dsimp only [a] at h ⊢
      cases r d <;> simp only [candidate] <;> tauto
    · intro d; dsimp only [a]; cases r d <;> rfl
  have cmd := (t.left.pair (t.right.left.drop num)).box
    (fun u v => (realMove v.1.val v.2,u)) (by
      intro u a b h
      dsimp only [realMove]
      rw [h.fst.box]
      have hh : a.2.isEmpty = b.2.isEmpty := by
        have he : a.2.length = 0 ↔ b.2.length = 0 := emptyEq h.snd
        cases h1 : a.2 <;> cases h2 : b.2 <;> simp_all only [List.length_nil,
          List.length_cons, List.isEmpty_cons, List.isEmpty_nil,Nat.succ_ne_zero,iff_false,
          false_iff,not_true_eq_false]
      rw [hh])
  have pack := cmd.pair (num.pair cand)
  have go := pack.trans (motion e i _ (fun v => v.1.val.1) (fun _ _ h => congrArg Prod.fst h.fst.box))
  simp only [a,k,i,move_pos] at go
  let select := fun (u : Option Bool) (v : Box (Move × Option Bool) × ℕ × ℕ) =>
    if v.1.val.2 = none ∧ u = none then v.2.1 else v.2.2
  refine (go.trans (atom e _ _ select (fun _ _ => .stay) ?_ (by intros; rfl) ?_)).congr ?_
  · intro u n a b h
    unfold select
    rw [h.top.fst.box]
    split
    · exact h.here.snd.fst
    · exact h.here.snd.snd
  · intro d h
    unfold select
    split
    · exact (fit_prod.mp (fit_prod.mp h).2).1
    · exact (fit_prod.mp (fit_prod.mp h).2).2
  · intro d
    exact index_move _ _ (hx d) _ _


abbrev Zip := Bits × Bits
def contents (a : Zip) (n : ℕ) := (a.1.reverse ++ a.2)[n]?.getD false
def storeBit (a : Zip) (b : Bool) : Zip := (a.1,b :: a.2.tail)
def slide (a : Zip) : Move → Zip
  | .left => if a.1.isEmpty then a else (a.1.tail,a.1.headD false :: a.2)
  | .stay => a
  | .right => (a.2.headD false :: a.1,a.2.tail)

lemma current (a : Zip) : contents a a.1.length = a.2.headD false := by
  simp [contents,List.getElem?_append_right,List.headD_eq_head?_getD,List.head?_eq_getElem?]

lemma written (a : Zip) (b : Bool) :
    contents (storeBit a b) = Function.update (contents a) a.1.length b := by
  funext j
  by_cases hj : j = a.1.length
  · subst j
    rw [Function.update_self]
    exact current (storeBit a b)
  rw [Function.update_of_ne hj]
  unfold contents storeBit
  dsimp only
  by_cases hl : j < a.1.length
  · rw [List.getElem?_append_left (by simpa),List.getElem?_append_left (by simpa)]
  rw [List.getElem?_append_right (by simpa using le_of_not_gt hl),
      List.getElem?_append_right (by simpa using le_of_not_gt hl),List.length_reverse]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show j - a.1.length ≠ 0 by omega)
  rw [hi,List.getElem?_cons_succ,List.getElem?_tail]

lemma shifted (a : Zip) (b : Bool) (m : Move) :
    let v := storeBit a b
    let w := slide v m
    contents w = contents v ∧ w.1.length = m.apply a.1.length ∧
    w.1.length + w.2.length = v.1.length + v.2.length := by
  rcases a with ⟨l,r⟩
  dsimp only
  constructor
  · funext j
    cases m <;> cases l <;> simp [contents,slide,storeBit, List.append_assoc]
  · cases m <;> cases l <;> simp [slide,storeBit,Move.apply] <;> omega


lemma isEmptyEq {a b : Bits} (h : Same 0 a b) : a.isEmpty = b.isEmpty := by
  have he : a.length = 0 ↔ b.length = 0 := emptyEq h
  cases a <;> cases b <;> simp_all

lemma slideLocal (m : Move) : Local (fun a => slide a m) := by
  intro n a b h
  cases m with
  | stay => exact h.here
  | right => exact (consSame h.fst (headEq h.top.snd)).pair (tailLocal h.snd)
  | left =>
    dsimp only [slide]
    rw [isEmptyEq h.top.fst]
    split
    · exact h.here
    · exact (tailLocal h.fst).pair (consSame h.snd (headEq h.top.fst))

def Tiny (k : ℕ) (a : Zip) := a.1.length < k ∧ a.1.length+a.2.length ≤ k
lemma stored {a : Zip} (h : Tiny K a) (b : Bool) :
    (storeBit a b).1.length + (storeBit a b).2.length ≤ K := by
  unfold Tiny at h
  simp [storeBit]
  omega

variable {q : ℕ}
abbrev Mode (q : ℕ) := Fin q ⊕ Bool
abbrev Cmd (q : ℕ) := Mode q × Bool × Move × Move
abbrev DataS (q : ℕ) := Bits × ℕ × Box (Mode q) × Zip

def delta (M : Machine q) (s : Mode q) (u : Option Bool) (b : Bool) : Cmd q :=
  match s with
  | .inr v => (.inr v,false,.left,.stay)
  | .inl t => match M.δ t u b with
    | .inl v => (.inr v,false,.stay,.stay)
    | .inr (y,c,m,r) => (.inl y,c,m,r)

def changeZip (a : Zip) (c : Cmd q) : Zip :=
  if c.1.isLeft then slide (storeBit a c.2.1) c.2.2.2 else ([],[])

lemma workC {a : D → Zip} {c : D → Cmd q}
    (h : Calc e i u i a) (g : Calc e i u i (fun d => Box.mk (c d)))
    (hs : ∀ d, Tiny (e.k d) (a d)) :
    Calc e i u i (fun d => changeZip (a d) (c d)) := by
  have st : Calc e i u i (fun d => storeBit (a d) (c d).2.1) := by
    apply (h.pair g).map (fun p => storeBit p.1 p.2.val.2.1)
    · intro n a b z
      apply z.here.fst.fst.pair
      change (a.2.val.2.1 :: a.1.2.tail)[n.l]? = (b.2.val.2.1 :: b.1.2.tail)[n.r]?
      have hh : a.1.2[n.l]? = b.1.2[n.r]? := z.here.fst.snd
      have := n.zero
      rw [z.top.snd.box]
      cases hl : n.l <;> cases hr : n.r <;> first | rfl | omega | simpa [hl,hr] using hh
    · intro d _
      have h := stored (hs d) (c d).2.1
      exact fit_prod.mpr ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩
  apply (st.pair g).map (fun p => if p.2.val.1.isLeft then slide p.1 p.2.val.2.2.2 else ([],[]))
  · intro n a b z
    dsimp only
    rw [z.top.snd.box]
    split
    · exact slideLocal _ z.fst
    · exact (show Same n ([] : Bits) [] from rfl).pair rfl
  · intro d _
    dsimp only
    split
    · have h := (shifted (a d) (c d).2.1 (c d).2.2.2).2.2.le.trans (stored (hs d) _)
      exact fit_prod.mpr ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h⟩
    · exact fit_prod.mpr ⟨Nat.zero_le _,Nat.zero_le _⟩

def frame (p x : Bits) (j : ℕ) (s : Mode q) (a : Zip) : DataS q :=
  (p,index p x j,Box.mk s,a)

def advance (p x : Bits) (j : ℕ) (c : Cmd q) (a : Zip) :=
  frame p x (c.2.2.1.apply j) c.1 (changeZip a c)

lemma simStep (M : Machine q) (e : Env D) (p : D → Bits) (j : D → ℕ)
    (s : D → Mode q) (a : D → Zip) (hx : ∀ d, e.x d ≠ [])
    (hs : ∀ d, Fit (e.k d) (index (p d) (e.x d) (j d)+1))
    (ha : ∀ d, Tiny (e.k d) (a d)) :
    let c := fun d => delta M (s d) (p d ++ e.x d)[j d]? ((a d).2.headD false)
    Calc e (fun d => pos (p d) (j d)) (fun d => frame (p d) (e.x d) (j d) (s d) (a d))
      (fun d => pos (p d) ((c d).2.2.1.apply (j d)))
      (fun d => advance (p d) (e.x d) (j d) (c d) (a d)) := by
  intro c
  let i := fun d => pos (p d) (j d)
  let v := fun d => frame (p d) (e.x d) (j d) (s d) (a d)
  have t : Calc e i v i v := selfC
  have cc : Calc e i v i (fun d => Box.mk (c d)) := by
    refine (((t.left.drop t.right.left).pair t.right.right).box
      (fun u y => delta M y.2.1.val (y.1.head?.or u) (y.2.2.2.headD false)) ?_).congr ?_
    · intro u a b h
      have hh : a.1[0]? = b.1[0]? := h.fst
      simp only [h.snd.fst.box,List.head?_eq_getElem?,hh,headEq h.snd.snd.snd]
    · intro d
      simp only [i,v,frame,virtualRead,c]
  have wo := workC t.right.right.right cc ha
  have tail := t.left.pair ((cc.box (fun _ a => a.val.1)
    (by intro _ _ _ h; rw [h.box])).pair wo)
  have ins := (cc.box (fun _ a => a.val.2.2.1)
    (by intro _ _ _ h; rw [h.box])).pair (t.left.pair t.right.left)
  have go := (ins.pair tail).trans ((headC e p j (fun d => (c d).2.2.1) hx hs).keep _)
  exact go.map (fun t => (t.2.1,t.1,t.2.2))
    (by intro n a b h; exact h.here.snd.fst.pair (h.here.fst.pair h.here.snd.snd))
    (by intros; simp only [fit_prod] at *; tauto)


def running (q : ℕ) : Test (DataS q) where
  run _ v := v.2.2.1.val.isLeft || decide (len v.2.1 ≠ 0)
  ok := by
    intro r a b h
    simp only [h.snd.snd.fst.box,ne_eq,emptyEq h.snd.fst]

lemma traceOracle (M : Machine q) (p x : Bits) (hx : x ≠ []) (k : ℕ)
    (b : Bool) (t m : ℕ) (run : M.run (p ++ x) t M.init = some (b,m)) (hk : m < k)
    (P : ℕ → DataS q → Prop)
    (stop : P 0 (frame p x 0 (.inr b) ([],[])))
    (step : ∀ j s a, Tiny k a →
      (running q).run x[pos p j]? (frame p x j s a) = true →
      let c := delta M s (p ++ x)[j]? (a.2.headD false)
      P (pos p (c.2.2.1.apply j)) (advance p x j c a) →
      P (pos p j) (frame p x j s a)) :
    P 0 (frame p x 0 (.inl M.start) ([],[])) := by
  have rewind (j : ℕ) : P (pos p j) (frame p x j (.inr b) ([],[])) := by
    induction j with
    | zero => simpa [pos] using stop
    | succ j ih =>
      refine step (j+1) (.inr b) ([],[]) (by simp [Tiny]; omega) ?_ ih
      have h : 0 < x.length := List.length_pos_iff.mpr hx
      change (false || decide (len (index p x (j+1)) ≠ 0)) = true
      simp only [Bool.false_or,decide_eq_true_iff,ne_eq,zero_iff]
      unfold index
      omega
  have aux (n : ℕ) (s : Fin q) (j : ℕ) (a : Zip) (l : ℕ)
      (ha : a.1.length + a.2.length ≤ k)
      (hr : M.run (p ++ x) n ⟨s,j,contents a,a.1.length⟩ = some (b,l))
      (hl : l < k) : P (pos p j) (frame p x j (.inl s) a) := by
    induction n generalizing s j a l with
    | zero => simp [Machine.run] at hr
    | succ n ih =>
      rw [Machine.run,Machine.step] at hr
      simp only [current] at hr
      cases he : M.δ s (p ++ x)[j]? (a.2.headD false) with
      | inl v =>
        simp only [he,Option.some.injEq,Prod.mk.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        refine step j (.inl s) a ⟨hl,ha⟩ rfl ?_
        simp only [delta,he]
        exact rewind j
      | inr y =>
        rcases y with ⟨s',v,mi,mw⟩
        simp only [he] at hr
        cases hr' : M.run (p ++ x) n
            ⟨s',mi.apply j,Function.update (contents a) a.1.length v,mw.apply a.1.length⟩ with
        | none => simp [hr'] at hr
        | some o =>
          rcases o with ⟨b',l'⟩
          simp [hr'] at hr
          obtain ⟨rfl,rfl⟩ := hr
          have ht : Tiny k a := ⟨by omega,ha⟩
          refine step j (.inl s) a ht rfl ?_
          simp only [delta,he]
          obtain ⟨hc,hh,hs⟩ := shifted a v mw
          rw [written] at hc
          rw [← hc,← hh] at hr'
          exact ih _ _ _ l' (hs.le.trans (stored ht v)) hr' (by omega)
  have init : contents ([],[]) = fun _ => false := by funext i; simp [contents]
  have g := aux t M.start 0 ([],[]) m (by simp) (by rw [init]; exact run) hk
  simpa [pos] using g

lemma oracleC (M : Machine q) (e : Env D) (p : D → Bits) (b : D → Bool)
    (hx : ∀ d, e.x d ≠ [])
    (hs : ∀ d, Fit (e.k d) ((p d).length + (e.x d).length + 1))
    (hr : ∀ d, ∃ t m, M.run (p d ++ e.x d) t M.init = some (b d,m) ∧ m < e.k d) :
    Calc e (fun _ => 0) p (fun _ => 0) (fun d => Box.mk (b d)) := by
  let T := {v : D × ℕ × Mode q × Zip // Tiny (e.k v.1) v.2.2.2}
  let f := fun t : T => t.val.1
  let j := fun t : T => t.val.2.1
  let s := fun t : T => t.val.2.2.1
  let a := fun t : T => t.val.2.2.2
  have body := simStep M (e.pull f) (fun t => p (f t)) j s a (fun t => hx _)
    (fun t => fitMono (hs (f t)) (Nat.succ_le_succ (min_le_right ..))) (fun t => t.property)
  let init := fun d => frame (p d) (e.x d) 0 (.inl M.start) ([],[])
  have loop : Calc e (fun _ => 0) init (fun _ => 0)
      (fun d => frame (p d) (e.x d) 0 (.inr (b d) : Mode q) ([],[])) := by
    apply loopC (running q) f body
    intro d _ P stop more
    obtain ⟨l,m,h,hk⟩ := hr d
    refine traceOracle M _ _ (hx d) _ _ l m h hk P (stop ?_) ?_
    · simp [running,frame,index,zero_iff]
    · exact fun j s a ht g => more ⟨(d,j,s,a),ht⟩ rfl g
  have start : Calc e (fun _ => 0) p (fun _ => 0) init := by
    simp only [init,frame,index,zero_min]
    exact selfC.pair (zeroC.pair ((boxC (fun _ _ => (Sum.inl M.start : Mode q))
      (by intros; rfl)).pair (nilC.pair nilC)))
  exact (start.trans loop).right.right.left.box (fun _ y => y.val.getRight?.getD false)
    (by intro _ _ _ h; rw [h.box])


/- Numerical bounds for every query, including its five codewords. -/
def side (c : ℕ) (x : Bits) := (x.length+2)^c
def width (c : ℕ) := 10*(c+2)
def factorK (c d : ℕ) := (d+1)*(width c+3)+1

structure Room (c d : ℕ) (e : Env D) : Prop where
  nonempty : ∀ t, e.x t ≠ []
  size : ∀ t, e.k t = factorK c d * lg (e.x t)

variable {c d : ℕ}
lemma Room.pull {T : Type} (r : Room c d e) (f : T → D) : Room c d (e.pull f) :=
  ⟨fun t => r.nonempty (f t),fun t => r.size (f t)⟩

lemma lgPos (x : Bits) : 1 ≤ lg x := Nat.succ_pos _
lemma basePow (x : Bits) : x.length + 2 < 2 ^ lg x := by
  unfold lg
  rw [pow_succ]
  have := Nat.le_pow_clog (b := 2) (by decide) (x.length+2)
  omega

lemma sidePos (c : ℕ) (x : Bits) : 0 < side c x := by unfold side; positivity

lemma sidePow (c : ℕ) (x : Bits) : side c x < 2^((c+1)*lg x) := by
  calc
    side c x ≤ (2^lg x)^c := Nat.pow_le_pow_left (basePow x).le _
    _ < _ := by
      rw [← pow_mul, mul_comm (lg x),Nat.succ_mul]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_add_of_pos_right (lgPos x))

lemma Room.lower (r : Room c d e) (t : D) :
    (width c+3)*lg (e.x t) ≤ e.k t := by
  rw [r.size,factorK]
  apply Nat.mul_le_mul_right
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)) (Nat.le_succ _)

lemma Room.sideFit (r : Room c d e) (t : D) : Fit (e.k t) (side c (e.x t)) := by
  apply fitNat.mpr
  refine (sidePow c _).trans_le (Nat.pow_le_pow_right (by decide) (le_trans ?_ (r.lower t)))
  exact Nat.mul_le_mul_right _ (by unfold width; omega)

lemma Room.baseFit (r : Room c d e) (t : D) : Fit (e.k t) ((e.x t).length+2) :=
  fitNat.mpr ((basePow _).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (r.lower t))))

lemma sideC (r : Room c d e) :
    Calc e (fun _ => 0) u (fun _ => 0) (fun t => side c (e.x t)) := by
  have hn : Calc e (fun _ => 0) u (fun _ => 0) (fun t => (e.x t).length) :=
    lengthC (fun t => fitMono (r.baseFit t) (by omega))
  have h := (hn.succ (fun t => fitMono (r.baseFit t) (by omega))).succ r.baseFit
  suffices ∀ j : ℕ, j ≤ c → Calc e (fun _ => 0) u (fun _ => 0)
      (fun t => ((e.x t).length+2)^j) from this _ le_rfl
  intro j hj
  induction j with
  | zero =>
    simp only [pow_zero]
    exact zeroC.succ (fun t => fitMono (r.baseFit t) (by omega))
  | succ j ih =>
    simp only [pow_succ]
    exact (ih (by omega)).mul h (fun t => fitMono (r.sideFit t)
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hj))

abbrev PairN := ℕ × ℕ
abbrev Gates := List (PairN → PairN)
abbrev RelG := Bits → ℕ → Gates → Prop
def query (i : ℕ) (a b : PairN) := code i ++ code a.1 ++ code a.2 ++ code b.1 ++ code b.2
def Inside (n : ℕ) (a : PairN) := a.1 < n ∧ a.2 < n

lemma query_len {i : ℕ} {a b : PairN} (hi : i < side c x) (ha : Inside (side c x) a)
    (hb : Inside (side c x) b) : (query i a b).length ≤ width c * lg x := by
  have h (m : ℕ) (hm : m < side c x) : (code m).length ≤ 2*((c+2)*lg x) := by
    have h1 := Nat.size_le.mpr (hm.trans (sidePow c x))
    have := lgPos x
    simp [code,Nat.size_eq_bits_len,Nat.succ_mul] at *
    omega
  unfold query width
  simp only [List.length_append,mul_assoc]
  have := h _ hi
  have := h _ ha.1
  have := h _ ha.2
  have := h _ hb.1
  have := h _ hb.2
  omega

lemma Room.extra (r : Room c d e) (t : D) (p : Bits)
    (hp : p.length ≤ width c * lg (e.x t)) :
    Fit (e.k t) (p.length + (e.x t).length + 1) ∧ d * lg (p ++ e.x t) < e.k t := by
  let x := e.x t
  have z : (p ++ x).length + 2 ≤ 2^(width c*lg x+lg x) := by
    rw [pow_add,List.length_append]
    have a : width c*lg x < 2^(width c*lg x) := Nat.lt_pow_self (by decide)
    have b := basePow x
    change p.length ≤ width c*lg x at hp
    nlinarith [Nat.mul_le_mul (show p.length+1 ≤ 2^(width c*lg x) by omega) b.le]
  have l := Nat.clog_le_of_le_pow z
  have hlg := lgPos x
  constructor
  · apply fitNat.mpr
    rw [List.length_append] at z
    refine lt_of_lt_of_le (lt_of_lt_of_le (by change p.length+x.length+1 < p.length+x.length+2; omega) z) ?_
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ (r.lower t)
    change width c * lg x + lg x ≤ (width c+3)*lg x
    rw [add_mul]
    omega
  · rw [r.size,factorK,add_mul,one_mul,Nat.succ_mul,add_mul,mul_assoc]
    have h : lg (p ++ x) ≤ (width c+3)*lg x := by
      change Nat.clog 2 ((p ++ x).length + 2)+1 ≤ _
      rw [add_mul]
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left d h) (by
      change d * ((width c+3)*lg x) < d * ((width c+3)*lg x) + (width c+3)*lg x + lg x
      omega)


open scoped Classical
def graph (R : RelG) (x : Bits) (i : ℕ) (a b : PairN) :=
  ∃ v p, R x v p ∧ if i = 0 then b.1 = v ∧ b.2 = p.length
    else ∃ g, p[i-1]? = some g ∧ g a = b

def language (R : RelG) (z : Bits) :=
  ∃ x v p i a t u r, R x v p ∧
    z = code i ++ code a ++ code t ++ code u ++ code r ++ x ∧
    if i = 0 then u = v ∧ r = p.length else ∃ g, p[i-1]? = some g ∧ g (a,t) = (u,r)

lemma decoded (R : RelG) (x : Bits) (i : ℕ) (a b : PairN) :
    language R (query i a b ++ x) ↔ graph R x i a b := by
  constructor
  · rintro ⟨y,v,p,j,l,m,u,r,h,e,g⟩
    simp only [query,List.append_assoc] at e
    obtain ⟨rfl,e1⟩ := code_inj _ _ _ _ e
    obtain ⟨rfl,e2⟩ := code_inj _ _ _ _ e1
    obtain ⟨rfl,e3⟩ := code_inj _ _ _ _ e2
    obtain ⟨rfl,e4⟩ := code_inj _ _ _ _ e3
    obtain ⟨rfl,rfl⟩ := code_inj _ _ _ _ e4
    exact ⟨v,p,h,g⟩
  · rintro ⟨v,p,h,g⟩
    exact ⟨x,v,p,i,a.1,a.2,b.1,b.2,h,rfl,g⟩

def Oracle (R : RelG) (d : ℕ) :=
  ∃ (q : ℕ) (M : Machine q), ∀ z : Bits, ∃ t b m,
    M.run z t M.init = some (b,m) ∧ (b = true ↔ language R z) ∧ m ≤ d * lg z

abbrev Eval (e : Env D) (u : D → A) (v : D → B) :=
  Calc e (fun _ => 0) u (fun _ => 0) v

variable {R : RelG} {a b : D → PairN}

lemma queryC (o : Oracle R d) (r : Room c d e)
    (mi : Eval e u m) (ca : Eval e u a) (cb : Eval e u b)
    (hi : ∀ t, m t < side c (e.x t))
    (ha : ∀ t, Inside (side c (e.x t)) (a t)) (hb : ∀ t, Inside (side c (e.x t)) (b t)) :
    Eval e u (fun t => Box.mk (decide (graph R (e.x t) (m t) (a t) (b t)))) := by
  let p := fun t => query (m t) (a t) (b t)
  have h (t) : (p t).length ≤ width c * lg (e.x t) := query_len (hi t) (ha t) (hb t)
  have hf (t) : (p t).length ≤ e.k t :=
    (h t).trans ((Nat.mul_le_mul_right _ (Nat.le_add_right _ 3)).trans (r.lower t))
  have ep : Eval e u p := by
    simp only [p,query,List.append_assoc]
    apply codeC mi
    · apply codeC ca.left
      · apply codeC ca.right
        · apply codeC cb.left
          · simpa using codeC cb.right (nilC (e := e) (i := fun _ => 0) (u := u))
              (by
                intro t
                change List.length (α := Bool) _ ≤ _
                have := hf t
                simp only [p,query,List.length_append,List.length_nil] at *
                omega)
          all_goals
            intro t
            change List.length (α := Bool) _ ≤ _
            have := hf t
            simp only [p,query,List.length_append] at *
            omega
        · intro t
          change List.length (α := Bool) _ ≤ _
          have := hf t
          simp only [p,query,List.length_append] at *
          omega
      · intro t
        change List.length (α := Bool) _ ≤ _
        have := hf t
        simp only [p,query,List.length_append] at *
        omega
    · intro t
      simpa only [p,query,List.append_assoc] using (show Fit (e.k t) (p t) from hf t)
  obtain ⟨q,M,hm⟩ := o
  apply ep.trans (oracleC M e p _ r.nonempty (fun t => (r.extra t _ (h t)).1) _)
  intro t
  obtain ⟨l,y,k,hr,hy,hk⟩ := hm (p t ++ e.x t)
  have eq : y = decide (graph R (e.x t) (m t) (a t) (b t)) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff]
    exact hy.trans (decoded ..)
  exact ⟨l,k,eq ▸ hr,hk.trans_lt (r.extra t _ (h t)).2⟩


/- Counted loops with an explicit index track. -/
lemma indexedC (V : D → ℕ → B) (hm : Eval e u m) (bound : ∀ t, Fit (e.k t) (m t))
    (base : Eval e u (fun t => V t 0))
    (step : ∀ {T : Type} (f : T → D) (j : T → ℕ), (∀ t, j t < m (f t)) →
      Eval (e.pull f) (fun t => (u (f t), j t, V (f t) (j t))) (fun t => V (f t) (j t+1))) :
    Eval e u (fun t => V t (m t)) := by
  have h : Eval e u (fun t => (m t,V t (m t))) := by
    apply countC (fun t j => (j,V t j)) hm (zeroC.pair base)
    intro T f j hj
    have a := selfC (e := e.pull f) (i := fun _ => 0)
      (u := fun t => (u (f t), j t, V (f t) (j t)))
    exact (a.right.left.succ (fun t => fitMono (bound _) (hj t))).pair (step f j hj)
  exact h.right

abbrev Hit := Box Bool × PairN
def miss : Hit := (⟨false⟩,0,0)
def scan (f : ℕ → Hit) : ℕ → Hit
  | 0 => miss
  | n+1 => if (f n).1.val then f n else scan f n

lemma scanC (r : Room c d e) (F : D → ℕ → Hit)
    (step : ∀ {T : Type} (f : T → D) (j : T → ℕ), (∀ t, j t < side c (e.x (f t))) →
      Eval (e.pull f) (fun t => (u (f t), j t)) (fun t => F (f t) (j t))) :
    Eval e u (fun t => scan (F t) (side c (e.x t))) := by
  apply indexedC (fun t => scan (F t)) (sideC r) r.sideFit
  · exact (boxC (fun _ _ => false) (by intros; rfl)).pair (zeroC.pair zeroC)
  intro T f j hj
  have a := selfC (e := e.pull f) (i := fun _ => 0)
    (u := fun t => (u (f t),j t,scan (F (f t)) (j t)))
  have h := (a.left.pair a.right.left).trans (step f j hj)
  exact h.left.select h a.right.right

def search (n : ℕ) (P : PairN → Prop) :=
  scan (fun a => scan (fun b => (Box.mk (decide (P (a,b))),a,b)) n) n

def lookup (R : RelG) (c : ℕ) (x : Bits) (i : ℕ) (a : PairN) :=
  search (side c x) (graph R x i a)

lemma lookupC (o : Oracle R d) (r : Room c d e)
    (mi : Eval e u m) (ca : Eval e u a)
    (hi : ∀ t, m t < side c (e.x t)) (ha : ∀ t, Inside (side c (e.x t)) (a t)) :
    Eval e u (fun t => lookup R c (e.x t) (m t) (a t)) := by
  unfold lookup search
  apply scanC r
  intro T f j hj
  apply scanC (r.pull f)
  intro U g k hk
  let Z := fun t => ((u (f (g t)),j (g t)),k t)
  have z := selfC (e := (e.pull f).pull g) (i := fun _ => 0) (u := Z)
  have pair := z.left.right.pair z.right
  exact (queryC o ((r.pull f).pull g) (z.left.left.trans ((mi.pull f).pull g))
    (z.left.left.trans ((ca.pull f).pull g)) pair (fun _ => hi _) (fun _ => ha _)
    (fun t => ⟨hj _,hk t⟩)).pair pair


lemma scan_spec (f : ℕ → Hit) (n : ℕ) :
    (scan f n = miss ∧ ∀ j < n, (f j).1.val = false) ∨
    ∃ j < n, (f j).1.val = true ∧ scan f n = f j := by
  induction n with
  | zero => exact .inl ⟨rfl,by simp⟩
  | succ n ih =>
    rw [scan]
    cases h : (f n).1.val with
    | true => exact .inr ⟨n,by omega,h,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,if_false]
      rcases ih with ⟨e,g⟩ | ⟨j,hj,g,e⟩
      · exact .inl ⟨e,fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
          (g j) (fun eq => eq.symm ▸ h)⟩
      · exact .inr ⟨j,by omega,g,e⟩

lemma search_spec (n : ℕ) (P : PairN → Prop) :
    (search n P = miss ∧ ∀ b, Inside n b → ¬ P b) ∨
    ∃ b, Inside n b ∧ P b ∧ search n P = (Box.mk true,b) := by
  let f := fun a b => (Box.mk (decide (P (a,b))),a,b)
  rcases scan_spec (fun a => scan (f a) n) n with ⟨h,g⟩ | ⟨a,ha,g,h⟩
  · left
    refine ⟨h,?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩ hp
    rcases scan_spec (f a) n with ⟨_,t⟩ | ⟨j,_,t,e⟩
    · simpa [f,hp] using t b hb
    · have l := g a ha
      rw [e,t] at l
      contradiction
  · right
    rcases scan_spec (f a) n with ⟨t,_⟩ | ⟨b,hb,t,e⟩
    · rw [t] at g
      cases g
    · have hp : P (a,b) := of_decide_eq_true t
      refine ⟨(a,b),⟨ha,hb⟩,hp,h.trans (e.trans ?_)⟩
      simp [f,hp]

lemma lookup_inside (R : RelG) (c : ℕ) (x : Bits) (i : ℕ) (a : PairN) :
    Inside (side c x) (lookup R c x i a).2 := by
  unfold lookup
  rcases search_spec (side c x) (graph R x i a) with ⟨h,_⟩ | ⟨b,g,_,h⟩
  · rw [h]
    exact ⟨sidePos ..,sidePos ..⟩
  · rw [h]; exact g

def UniqueR (R : RelG) := ∀ x v p y q, R x v p → R x y q → v = y ∧ p = q

lemma lookup_value (un : UniqueR R) {v : ℕ} {p : Gates} (h : R x v p)
    (c i : ℕ) (a : PairN) (g : PairN → PairN) (hg : p[i]? = some g) :
    (lookup R c x (i+1) a).2 = if Inside (side c x) (g a) then g a else (0,0) := by
  unfold lookup
  rcases search_spec (side c x) (graph R x (i+1) a) with ⟨e,t⟩ | ⟨b,hb,⟨y,q,r,z⟩,e⟩
  · rw [e,if_neg]
    · rfl
    · exact fun h' => t _ h' ⟨v,p,h,by simp [hg]⟩
  · obtain ⟨rfl,rfl⟩ := un _ _ _ _ _ h r
    simp [hg] at z
    subst b
    rw [e,if_pos hb]

def iter (R : RelG) (c : ℕ) (x : Bits) : ℕ → PairN
  | 0 => (0,0)
  | i+1 => (lookup R c x (i+1) (iter R c x i)).2

lemma iter_inside (R : RelG) (c : ℕ) (x : Bits) (i : ℕ) :
    Inside (side c x) (iter R c x i) := by
  cases i
  · exact ⟨sidePos ..,sidePos ..⟩
  · exact lookup_inside ..

def clipped (n : ℕ) (a : PairN) (g : PairN → PairN) :=
  if (g a).1 < n ∧ (g a).2 < n then g a else (0,0)

lemma iter_eq (un : UniqueR R) {v : ℕ} {p : Gates} (h : R x v p) (c : ℕ) :
    iter R c x p.length = p.foldl (clipped (side c x)) (0,0) := by
  suffices ∀ l s : Gates, p = l ++ s →
      iter R c x l.length = l.foldl (clipped (side c x)) (0,0) by
    exact this p [] (by simp)
  intro l
  induction l using List.reverseRecOn with
  | nil => intros; rfl
  | append_singleton l g ih =>
    intro s hs
    have hg : p[l.length]? = some g := by
      rw [hs,List.append_assoc,List.getElem?_append_right le_rfl]
      simp
    rw [List.length_append,List.length_singleton,iter,lookup_value un h _ _ _ _ hg,
      ih (g::s) (by simpa using hs),List.foldl_append,List.foldl_cons,List.foldl_nil]
    have sameIf {P : Prop} {d₁ d₂ : Decidable P} {a b : PairN} :
        @ite PairN P d₁ a b = @ite PairN P d₂ a b := by
      rw [Subsingleton.elim d₁ d₂]
    exact sameIf

def header (R : RelG) (c : ℕ) (x : Bits) := lookup R c x 0 (0,0)
def decision (R : RelG) (c : ℕ) (x : Bits) :=
  let h := header R c x
  h.1.val && decide ((iter R c x h.2.2).1 = h.2.1)

def target (R : RelG) (c : ℕ) (x : Bits) :=
  ∃ v p, R x v p ∧ v < side c x ∧ p.length < side c x ∧
    (p.foldl (clipped (side c x)) (0,0)).1 = v

lemma decision_ok (un : UniqueR R) (c : ℕ) (x : Bits) :
    decision R c x = true ↔ target R c x := by
  unfold decision header lookup
  rcases search_spec (side c x) (graph R x 0 (0,0)) with ⟨e,t⟩ | ⟨b,hb,⟨v,p,h,z⟩,e⟩
  · rw [e]
    constructor
    · intro h; cases h
    · rintro ⟨v,p,h,hv,hp,_⟩
      exact (t (v,p.length) ⟨hv,hp⟩ ⟨v,p,h,by simp⟩).elim
  · rw [if_pos rfl] at z
    obtain ⟨ha,hl⟩ := z
    rw [e]
    simp only [Bool.true_and,decide_eq_true_iff,ha,hl,iter_eq un h]
    rw [Inside,ha,hl] at hb
    constructor
    · exact fun r => ⟨v,p,h,hb.1,hb.2,r⟩
    · rintro ⟨y,q,g,_,_,res⟩
      obtain ⟨rfl,rfl⟩ := un _ _ _ _ _ h g
      exact res

lemma decisionC (o : Oracle R d) (r : Room c d e) :
    Eval e u (fun t => Box.mk (decision R c (e.x t))) := by
  let n := fun t => header R c (e.x t)
  have h : Eval e u n := lookupC o r zeroC (zeroC.pair zeroC)
    (fun _ => sidePos ..) (fun _ => ⟨sidePos ..,sidePos ..⟩)
  have hl (t) : (n t).2.2 < side c (e.x t) :=
    (lookup_inside R c (e.x t) 0 (0,0)).2
  have out : Eval e u (fun t => iter R c (e.x t) (n t).2.2) := by
    apply indexedC (fun t => iter R c (e.x t)) h.right.right
      (fun t => fitMono (r.sideFit t) (hl t).le) (zeroC.pair zeroC)
    intro T f j hj
    have a := selfC (e := e.pull f) (i := fun _ => 0)
      (u := fun t => (u (f t), j t, iter R c (e.x (f t)) (j t)))
    have hi (t) : j t+1 < side c (e.x (f t)) := lt_of_le_of_lt (hj t) (hl _)
    exact (lookupC o (r.pull f) (a.right.left.succ
      (fun t => fitMono (r.sideFit _) (hi t).le)) a.right.right hi
      (fun _ => iter_inside ..)).right
  exact (h.left.pair (out.left.eq h.right.left)).box
    (fun _ a => a.1.val && a.2.val) (by intro _ _ _ z; rw [z.fst.box,z.snd.box])

lemma solution (R : RelG) (un : UniqueR R) (h : InL (language R)) (c : ℕ) :
    InL (target R c) := by
  obtain ⟨q,M,d,hm⟩ := h
  let e : Env Inputs := ⟨Subtype.val,fun t => factorK c d * lg t.val,
    fun t => Nat.mul_pos (Nat.succ_pos _) (lgPos _)⟩
  have r : Room c d e := ⟨fun t => t.property,fun _ => rfl⟩
  have o : Oracle R d := ⟨q,M,hm⟩
  exact compile (factorK c d) _ e (fun _ => rfl) (fun _ => rfl)
    (fun t => Box.mk (decision R c t.val)) (fun _ => decision_ok un c _) (decisionC o r)

end
end Track

theorem OMA.solution : OMA.R_tree_evaluation_in_l_R1.H2 := by
  intro R un h c
  exact Track.solution R un h c

