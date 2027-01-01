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
abbrev DataS (q : ℕ) := ℕ × ℕ × Box (Mode q) × Zip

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

lemma lgPos (x : Bits) : 1 ≤ lg x := Nat.succ_pos _
lemma basePow (x : Bits) : x.length + 2 < 2 ^ lg x := by
  unfold lg
  rw [pow_succ]
  have := Nat.le_pow_clog (b := 2) (by decide) (x.length+2)
  omega

def side (c : ℕ) (x : Bits) := (x.length+2)^c
lemma sidePos (c : ℕ) (x : Bits) : 0 < side c x := by unfold side; positivity

lemma sidePow (c : ℕ) (x : Bits) : side c x < 2^((c+1)*lg x) := by
  calc
    side c x ≤ (2^lg x)^c := Nat.pow_le_pow_left (basePow x).le _
    _ < _ := by
      rw [← pow_mul, mul_comm (lg x),Nat.succ_mul]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_add_of_pos_right (lgPos x))

abbrev Eval (e : Env D) (u : D → A) (v : D → B) :=
  Calc e (fun _ => 0) u (fun _ => 0) v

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


open scoped Classical

/- Contexts carry parameters whose total width is logarithmic. A calculation
can be reused at any larger width, including inside an indexed loop. -/
namespace Space
variable {T U : Type} {x : D → Bits} {a : D → A} {b : D → B}
def Small (x : D → Bits) (a : D → A) :=
  ∃ c : ℕ, ∀ t, Fit (c * lg (x t)) (a t)

lemma Small.pull (h : Small x a) (f : T → D) :
    Small (fun t => x (f t)) (fun t => a (f t)) := by
  obtain ⟨c,g⟩ := h
  exact ⟨c,fun t => g (f t)⟩

lemma Small.pair (h : Small x a) (g : Small x b) :
    Small x (fun t => (a t,b t)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, fun t => fit_prod.mpr ?_⟩
  rw [add_mul]
  exact ⟨le_trans (hc t) (Nat.le_add_right ..),le_trans (hd t) (Nat.le_add_left ..)⟩

lemma Small.le (h : Small x m) (g : ∀ t, k t ≤ m t) : Small x k := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun t => fitMono (hc t) (g t)⟩

lemma smallConst (x : D → Bits) (n : ℕ) : Small x (fun _ => n) :=
  ⟨len n,fun _ => Nat.le_mul_of_pos_right _ (lgPos _)⟩

lemma smallLen (x : D → Bits) : Small x (fun t => (x t).length) :=
  ⟨1,fun t => fitNat.mpr (by dsimp only; rw [one_mul]; have := basePow (x t); omega)⟩

lemma Small.add (h : Small x m) (g : Small x k) : Small x (fun t => m t+k t) := by
  obtain ⟨c,hc⟩ := h.pair g
  refine ⟨c+1,fun t => fitNat.mpr ?_⟩
  obtain ⟨a,b⟩ := fit_prod.mp (hc t)
  have ha := fitNat.mp a
  have hb := fitNat.mp b
  rw [add_mul,one_mul,pow_add]
  have := Nat.pow_le_pow_right (n := 2) (by decide) (lgPos (x t))
  exact lt_of_lt_of_le (show m t+k t < 2^(c*lg (x t))*2 by omega) (Nat.mul_le_mul_left _ this)

lemma Small.mul (h : Small x m) (g : Small x k) : Small x (fun t => m t*k t) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, fun t => fitNat.mpr ?_⟩
  rw [add_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (fitNat.mp (hc t)) (fitNat.mp (hd t))

structure Ctx (D A : Type) [Tape A] where
  x : D → Bits
  ne : ∀ t, x t ≠ []
  u : D → A
  sm : Small x u

variable {Γ : Ctx D A} {Δ : Ctx T B} {Ξ : Ctx U C}
def Ctx.env (Γ : Ctx D A) (n : ℕ) : Env D :=
  ⟨Γ.x,fun t => (n+1)*lg (Γ.x t),fun _ => Nat.mul_pos (Nat.succ_pos _) (lgPos _)⟩

def R (Γ : Ctx D A) (v : D → B) :=
  ∃ c : ℕ, ∀ n ≥ c, Eval (Γ.env n) Γ.u v

lemma Small.fit (h : Small Γ.x b) :
    ∃ c : ℕ, ∀ n ≥ c, ∀ t, Fit ((Γ.env n).k t) (b t) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n hn t => le_trans (hc t) (Nat.mul_le_mul_right _ (hn.trans (Nat.le_succ _)))⟩

lemma R.sm (h : R Γ b) : Small Γ.x b := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := Γ.sm.fit
  exact ⟨c+d+1,fun t => (hc (c+d) (by omega)).bound t (hd _ (by omega) t)⟩

lemma R.congr {v : D → B} (h : R Γ b) (g : ∀ t, b t = v t) : R Γ v := funext g ▸ h

lemma R.pair {v : D → C} (h : R Γ b) (g : R Γ v) :
    R Γ (fun t => (b t,v t)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  exact ⟨c+d,fun n hn => (hc n (by omega)).pair (hd n (by omega))⟩

lemma R.fst {w : D → B × C} (h : R Γ w) : R Γ (fun t => (w t).1) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n hn => (hc n hn).left⟩
lemma R.snd {w : D → B × C} (h : R Γ w) : R Γ (fun t => (w t).2) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n hn => (hc n hn).right⟩

structure Link (Δ : Ctx T B) (Γ : Ctx D A) (f : T → D) : Prop where
  same : ∀ t, Δ.x t = Γ.x (f t)
  inp : R Δ (fun t => Γ.u (f t))

lemma R.lift {f : T → D} {v : D → C} (h : R Γ v) (l : Link Δ Γ f) :
    R Δ (fun t => v (f t)) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := l.inp
  refine ⟨c+d,fun n hn => (hd n (by omega)).trans ?_⟩
  have he : Δ.env n = (Γ.env n).pull f := by
    unfold Ctx.env Env.pull
    simp only [funext l.same]
  rw [he]
  exact (hc n (by omega)).pull f

lemma Link.comp {f : T → D} {g : U → T} (l : Link Δ Γ f) (s : Link Ξ Δ g) :
    Link Ξ Γ (fun t => f (g t)) :=
  ⟨fun t => (s.same t).trans (l.same _),l.inp.lift s⟩

lemma input (Γ : Ctx D A) : R Γ Γ.u := ⟨0,fun _ _ => selfC⟩
lemma refl (Γ : Ctx D A) : Link Γ Γ id := ⟨fun _ => rfl,input Γ⟩

def Ctx.pull (Γ : Ctx D A) (f : T → D) : Ctx T A :=
  ⟨_,fun _ => Γ.ne _,_,Γ.sm.pull f⟩
lemma via (Γ : Ctx D A) (f : T → D) : Link (Γ.pull f) Γ f :=
  ⟨fun _ => rfl,input _⟩

lemma R.sub (h : R Γ m) (g : R Γ k) : R Γ (fun t => m t-k t) := by
  obtain ⟨c,hc⟩ := h.pair g
  exact ⟨c,fun n hn => (hc n hn).left.sub (hc n hn).right⟩

lemma R.add (h : R Γ m) (g : R Γ k) : R Γ (fun t => m t+k t) := by
  obtain ⟨d,hd⟩ := (h.sm.add g.sm).fit
  obtain ⟨c,hc⟩ := h.pair g
  exact ⟨c+d,fun n hn => (hc n (by omega)).left.add (hc n (by omega)).right (hd n (by omega))⟩

lemma R.mul (h : R Γ m) (g : R Γ k) : R Γ (fun t => m t*k t) := by
  obtain ⟨d,hd⟩ := (h.sm.mul g.sm).fit
  obtain ⟨c,hc⟩ := h.pair g
  exact ⟨c+d,fun n hn => (hc n (by omega)).left.mul (hc n (by omega)).right (hd n (by omega))⟩

lemma num (Γ : Ctx D A) (n : ℕ) : R Γ (fun _ => n) := by
  induction n with
  | zero => exact ⟨0,fun _ _ => zeroC⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := (smallConst Γ.x (n+1)).fit
    exact ⟨c+d,fun l hl => (hc l (by omega)).succ (hd l (by omega))⟩

lemma size (Γ : Ctx D A) : R Γ (fun t => (Γ.x t).length) := by
  obtain ⟨c,hc⟩ := (smallLen Γ.x).fit
  exact ⟨c,fun n hn => lengthC (hc n hn)⟩


def truth (p : Prop) := Box.mk (decide p)
abbrev Dec (Γ : Ctx D A) (P : D → Prop) := R Γ (fun t => truth (P t))
variable {P Q : D → Prop}

lemma R.box [Finite F] {v : D → Box F} {Y : Type} [Finite Y] (h : R Γ v) (f : F → Y) :
    R Γ (fun t => Box.mk (f (v t).val)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n hn => (hc n hn).box (fun _ w => f w.val) (by intro _ a b e; rw [e.box])⟩

lemma flag (Γ : Ctx D A) [Finite F] (v : F) : R Γ (fun _ => Box.mk v) :=
  ⟨0,fun _ _ => boxC (fun _ _ => v) (by intros; rfl)⟩

lemma R.eq (h : R Γ m) (g : R Γ k) : Dec Γ (fun t => m t = k t) := by
  obtain ⟨c,hc⟩ := h.pair g
  exact ⟨c,fun n hn => ((hc n hn).left.eq (hc n hn).right).congr (fun _ => by simp [truth])⟩

lemma Dec.iff (h : Dec Γ P) (e : ∀ t, P t ↔ Q t) : Dec Γ Q :=
  (funext fun t => propext (e t)) ▸ h
lemma Dec.up {f : T → D} (h : Dec Γ P) (l : Link Δ Γ f) : Dec Δ (fun t => P (f t)) :=
  R.lift (f := f) h l

lemma Dec.ite (h : Dec Γ P) {v : D → B} (a : R Γ b) (g : R Γ v) :
    R Γ (fun t => if P t then b t else v t) := by
  obtain ⟨c,hc⟩ := R.pair h (a.pair g)
  refine ⟨c,fun n hn => ?_⟩
  have r := hc n hn
  exact (r.left.select r.right.left r.right.right).congr (by intro t; simp [truth])

lemma Dec.not (h : Dec Γ P) : Dec Γ (fun t => ¬ P t) :=
  (R.box h Bool.not).congr (by intro t; simp [truth])
lemma Dec.and (h : Dec Γ P) (g : Dec Γ Q) : Dec Γ (fun t => P t ∧ Q t) :=
  (h.ite g (flag Γ false)).congr (by intro t; by_cases e : P t <;> simp [truth,e])
lemma Dec.or (h : Dec Γ P) (g : Dec Γ Q) : Dec Γ (fun t => P t ∨ Q t) :=
  (h.ite (flag Γ true) g).congr (by intro t; by_cases e : P t <;> simp [truth,e])
lemma known (Γ : Ctx D A) (p : Prop) : Dec Γ (fun _ => p) := flag Γ (decide p)
lemma R.le (h : R Γ m) (g : R Γ k) : Dec Γ (fun t => m t ≤ k t) :=
  ((h.sub g).eq (num Γ 0)).iff (fun _ => by omega)
lemma R.lt (h : R Γ m) (g : R Γ k) : Dec Γ (fun t => m t < k t) :=
  (g.le h).not.iff (fun _ => by omega)


lemma R.iter (h : R Γ m) (V : D → ℕ → B)
    (base : R Γ (fun t => V t 0))
    (bound : ∃ c : ℕ, ∀ t, ∀ j < m t, Fit (c*lg (Γ.x t)) (V t j))
    (step : ∀ {T Y : Type} [Tape Y] {Δ : Ctx T Y} {f : T → D}, Link Δ Γ f →
      ∀ {i : T → ℕ}, R Δ i → (∀ t, i t < m (f t)) →
        R Δ (fun t => V (f t) (i t)) → R Δ (fun t => V (f t) (i t+1))) :
    R Γ (fun t => V t (m t)) := by
  let J := {p : D × ℕ // p.2 < m p.1}
  let f := fun t : J => t.val.1
  let j := fun t : J => t.val.2
  have hj : ∀ t, j t < m (f t) := fun t => t.property
  obtain ⟨c,hc⟩ := bound
  let E : Ctx J (A × ℕ × B) := ⟨fun t => Γ.x (f t),fun _ => Γ.ne _,
    fun t => (Γ.u (f t),j t,V (f t) (j t)), (Γ.sm.pull f).pair
      (((h.sm.pull f).le (fun t => (hj t).le)).pair ⟨c,fun t => hc _ _ (hj t)⟩)⟩
  have L : Link E Γ f := ⟨fun _ => rfl,(input E).fst⟩
  obtain ⟨a,ha⟩ := step L (input E).snd.fst hj (input E).snd.snd
  obtain ⟨b,hb⟩ := h.sm.fit
  obtain ⟨d,hd⟩ := h.pair base
  refine ⟨a+b+d,fun n hn => ?_⟩
  have r := hd n (by omega)
  apply indexedC V r.left (hb n (by omega)) r.right
  intro T g i hi
  exact (ha n (by omega)).pull (fun t => (⟨(g t,i t),hi t⟩ : J))

lemma R.all (h : R Γ m) (p : D → ℕ → Prop)
    (test : ∀ {T Y : Type} [Tape Y] {Δ : Ctx T Y} {f : T → D}, Link Δ Γ f →
      ∀ {i : T → ℕ}, R Δ i → (∀ t, i t < m (f t)) → Dec Δ (fun t => p (f t) (i t))) :
    Dec Γ (fun t => ∀ j < m t, p t j) := by
  apply h.iter (fun t n => truth (∀ j < n, p t j))
  · exact (known Γ True).iff (by simp)
  · exact ⟨1,fun t _ _ => by rw [one_mul]; exact lgPos _⟩
  intro T Y _ Δ f l i hi lt prev
  exact (Dec.and prev (test l hi lt)).iff (fun _ => Nat.forall_lt_succ_right.symm)

lemma R.ex (h : R Γ m) (p : D → ℕ → Prop)
    (test : ∀ {T Y : Type} [Tape Y] {Δ : Ctx T Y} {f : T → D}, Link Δ Γ f →
      ∀ {i : T → ℕ}, R Δ i → (∀ t, i t < m (f t)) → Dec Δ (fun t => p (f t) (i t))) :
    Dec Γ (fun t => ∃ j < m t, p t j) :=
  (h.all (fun t j => ¬ p t j) (by intro T Y _ Δ f l i hi lt; exact (test l hi lt).not)).not.iff (by simp)

lemma R.recover (h : R Γ m) (le : ∀ t, k t ≤ m t)
    (test : ∀ {T Y : Type} [Tape Y] {Δ : Ctx T Y} {f : T → D}, Link Δ Γ f →
      ∀ {i : T → ℕ}, R Δ i → (∀ t, i t < m (f t)) → Dec Δ (fun t => k (f t) = i t)) :
    R Γ k := by
  suffices R Γ (fun t => min (k t) (m t)) from this.congr (fun t => min_eq_left (le t))
  apply h.iter (fun t n => min (k t) n)
  · simpa using num Γ 0
  · obtain ⟨c,hc⟩ := h.sm
    exact ⟨c,fun t _ hj => fitMono (hc t) ((min_le_right ..).trans hj.le)⟩
  intro T Y _ Δ f l i hi lt prev
  exact (((prev.lt hi).or (test l hi lt)).ite prev (hi.add (num Δ 1))).congr
    (fun t => by split <;> omega)

/- Conditional execution on a restricted family of inputs. -/
lemma guardC [Finite F] {p : D → Bool} {v : D → F} (defaultVal : F)
    (h : Calc e i u i (fun t => Box.mk (p t)))
    (body : let f := (Subtype.val : {t // p t = true} → D)
      Calc (e.pull f) (fun t => i (f t)) (fun t => u (f t)) (fun t => i (f t))
        (fun t => Box.mk (v (f t)))) :
    Calc e i u i (fun t => Box.mk (if p t then v t else defaultVal)) := by
  let f := (Subtype.val : {t // p t = true} → D)
  let start := fun t => (Box.mk (p t),u t,Box.mk defaultVal)
  let out := fun t => (Box.mk false,u t,Box.mk (if p t then v t else defaultVal))
  let run : Test (Box Bool × A × Box F) :=
    ⟨fun _ w => w.1.val,fun _ _ _ g => g.fst.box⟩
  have step := selfC (e := e.pull f) (i := fun t => i (f t)) (u := fun t => start (f t))
  have b : Calc (e.pull f) (fun t => i (f t)) (fun t => start (f t))
      (fun t => i (f t)) (fun t => out (f t)) := by
    refine ((boxC (fun _ _ => false) (by intros; rfl)).pair
      (step.right.left.pair (step.right.left.trans body))).congr ?_
    intro t
    simp only [out,f,t.property,if_true,start]
  have loop : Calc e i start i out := by
    apply loopC run f b
    intro t _ P stop more
    by_cases g : p t = true
    · exact more ⟨t,g⟩ rfl g (stop rfl)
    · simpa [start,out,g] using stop rfl
  exact ((h.pair (selfC.pair (boxC (fun _ _ => defaultVal) (by intros; rfl)))).trans loop).right.right

lemma Dec.guard (h : Dec Γ P) (Q : D → Prop)
    (g : ∀ {T : Type} {f : T → D}, (∀ t, P (f t)) → Dec (Γ.pull f) (fun t => Q (f t))) :
    Dec Γ (fun t => P t ∧ Q t) := by
  let f := (Subtype.val : {t // decide (P t) = true} → D)
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g (f := f) (fun t => of_decide_eq_true t.property)
  refine ⟨c+d,fun n hn => ?_⟩
  exact (guardC (v := fun t => decide (Q t)) false (hc n (by omega)) (hd n (by omega))).congr
    (fun t => by by_cases e : P t <;> simp [truth,e])


lemma R.div (h : R Γ m) (g : R Γ k) (pos : ∀ t, 0 < k t) :
    R Γ (fun t => m t / k t) := by
  apply h.recover (fun t => Nat.div_le_self ..)
  intro T Y _ Δ f l i hi _
  exact (((hi.mul (g.lift l)).le (h.lift l)).and
    ((h.lift l).lt ((hi.add (num Δ 1)).mul (g.lift l)))).iff (fun t => by
      rw [← Nat.le_div_iff_mul_le (pos _),← Nat.div_lt_iff_lt_mul (pos _)]
      omega)

lemma R.mod (h : R Γ m) (g : R Γ k) (pos : ∀ t, 0 < k t) :
    R Γ (fun t => m t % k t) :=
  (h.sub (g.mul (h.div g pos))).congr (fun _ => (Nat.mod_eq_sub_mul_div ..).symm)

lemma R.pow (h : R Γ m) (a : ℕ) (ha : 0 < a) (sm : Small Γ.x (fun t => a^m t)) :
    R Γ (fun t => a^m t) := by
  apply h.iter (fun _ j => a^j)
  · simpa using num Γ 1
  · obtain ⟨c,hc⟩ := sm
    exact ⟨c,fun t _ hj => fitMono (hc t) (Nat.pow_le_pow_right ha hj.le)⟩
  intro T Y _ Δ f l i hi _ prev
  exact (prev.mul (num Δ a)).congr (fun _ => (pow_succ ..).symm)

lemma seek (e : Env D) (m : D → ℕ) :
    Calc e (fun _ => 0) m (fun _ => 0) (fun t => Box.mk (e.x t)[m t]?) := by
  let J := {t // Fit (e.k t) (m t)}
  let f := (Subtype.val : J → D)
  let E := e.pull f
  let N := fun t => m (f t)
  let S := {p : J × ℕ // p.2 < N p.1}
  let g := fun t : S => t.val.1
  let l := fun t : S => t.val.2
  have right : Calc E (fun _ => 0) N N (fun _ => (0 : ℕ)) := by
    let a := fun t => N (g t)-l t
    have r := (selfC (e := E.pull g) (i := l) (u := a)).pred.trans
      (motion _ l _ (fun _ => .right) (by intros; rfl))
    apply loopC (nz ℕ) g r
    intro d _ P stop more
    have aux (j) (hj : j ≤ N d) : P j (N d-j) := by
      induction hj using Nat.decreasingInduction with
      | self => rw [Nat.sub_self]; exact stop rfl
      | of_succ j hj ih =>
        refine more ⟨(d,j),hj⟩ rfl ?_ ?_
        · change decide (len (N d-j) ≠ 0) = true
          simp only [decide_eq_true_iff,ne_eq,zero_iff]; omega
        · exact ih
    exact aux 0 (Nat.zero_le _)
  have left : Calc E N N (fun _ => 0) (fun _ => (0 : ℕ)) := by
    let j := fun t => l t + 1
    have r := (selfC (e := E.pull g) (i := j) (u := j)).pred.trans
      (motion _ j _ (fun _ => .left) (by intros; rfl))
    apply loopC (nz ℕ) g r
    intro d _ P stop more
    have aux (j) (hj : j ≤ N d) : P j j := by
      induction j with
      | zero => exact stop rfl
      | succ j ih =>
        refine more ⟨(d,j),hj⟩ rfl ?_ (ih (by omega))
        change decide (len (j+1 : ℕ) ≠ 0) = true
        simp [zero_iff]
    exact aux _ le_rfl
  have go := (selfC.pair selfC).trans (right.keep N)
  have ret := go.trans ((selfC.right.pair (boxC (fun r _ => r) (by intros; rfl))).trans
    (left.keep _))
  obtain ⟨p,hp⟩ := ret.right
  exact ⟨p,fun t h => hp ⟨t,h⟩ h⟩


variable {y w : D → Bits}
structure View (Γ : Ctx D A) (y : D → Bits) : Prop where
  length : R Γ (fun t => (y t).length)
  read : ∀ {T Y : Type} [Tape Y] {Δ : Ctx T Y} {f : T → D}, Link Δ Γ f →
    ∀ {i : T → ℕ}, R Δ i → R Δ (fun t => Box.mk (y (f t))[i t]?)

lemma View.lift {f : T → D} (h : View Γ y) (l : Link Δ Γ f) :
    View Δ (fun t => y (f t)) :=
  ⟨h.length.lift l,by intro _ _ _ _ _ r _ hi; exact h.read (l.comp r) hi⟩

lemma source (Γ : Ctx D A) : View Γ Γ.x := by
  refine ⟨size Γ,?_⟩
  intro T Y _ Δ f l i hi
  obtain ⟨c,hc⟩ := hi
  refine ⟨c,fun n hn => ((hc n hn).trans (seek _ _)).congr ?_⟩
  intro t
  simp [Ctx.env,l.same]

lemma View.drop (h : View Γ y) (g : R Γ m) : View Γ (fun t => (y t).drop (m t)) := by
  refine ⟨(h.length.sub g).congr (by simp),?_⟩
  intro T Y _ Δ f l i hi
  exact (h.read l ((g.lift l).add hi)).congr (by simp)

lemma View.take (h : View Γ y) (g : R Γ m) : View Γ (fun t => (y t).take (m t)) := by
  refine ⟨((g.le h.length).ite g h.length).congr (by simp [min_def]),?_⟩
  intro T Y _ Δ f l i hi
  exact ((hi.lt (g.lift l)).ite (h.read l hi) (flag Δ none)).congr
    (by intro t; simp [List.getElem?_take,apply_ite Box.mk])

lemma View.append (h : View Γ y) (g : View Γ w) : View Γ (fun t => y t ++ w t) := by
  refine ⟨(h.length.add g.length).congr (by simp),?_⟩
  intro T Y _ Δ f l i hi
  have n := h.length.lift l
  refine ((hi.lt n).ite (h.read l hi) (g.read l (hi.sub n))).congr ?_
  intro t
  split
  · rw [List.getElem?_append_left (by assumption)]
  · rw [List.getElem?_append_right (by omega)]

lemma R.view (h : R Γ y) : View Γ y := by
  have H : R Γ (fun t => (y t).length) := by
    obtain ⟨c,hc⟩ := h.sm
    have sm : Small Γ.x (fun t => (y t).length) :=
      ⟨c,fun t => fitNat.mpr (lt_of_le_of_lt (hc t) (Nat.lt_pow_self (by decide)))⟩
    obtain ⟨d,hd⟩ := sm.fit
    obtain ⟨a,ha⟩ := h
    refine ⟨a+d,fun n hn => ?_⟩
    let e := Γ.env n
    let J := {p : D × ℕ // p.2 < (y p.1).length}
    let f := fun t : J => t.val.1
    let j := fun t : J => t.val.2
    let v := fun t => ((y (f t)).drop (j t),j t)
    have r := selfC (e := e.pull f) (i := fun _ => 0) (u := v)
    have step := (r.left.map List.tail tailLocal (fun _ g =>
      le_trans (List.length_tail.le.trans (Nat.sub_le ..)) g)).pair
      (r.right.succ (fun t => fitMono (hd n (by omega) _) t.property))
    have loop : Eval e (fun t => (y t,(0 : ℕ)))
        (fun t => (([] : Bits),(y t).length)) := by
      apply loopC ((nz Bits).first ℕ) f step
      intro t _ P stop more
      have aux (i) (hi : i ≤ (y t).length) : P 0 ((y t).drop i,i) := by
        induction hi using Nat.decreasingInduction with
        | self => simp; exact stop rfl
        | of_succ i hi ih =>
          refine more ⟨(t,i),hi⟩ rfl ?_ ?_
          · change decide (((y t).drop i).length ≠ 0) = true
            simp; omega
          · simpa [v,f,j] using ih
      exact aux 0 (Nat.zero_le _)
    exact (((ha n (by omega)).pair zeroC).trans loop).right
  refine ⟨H,?_⟩
  intro T Y _ Δ f l i hi
  obtain ⟨c,hc⟩ := (h.lift l).pair hi
  refine ⟨c,fun n hn => ?_⟩
  have g := hc n hn
  exact ((g.left.drop g.right).box (fun _ a => a.head?)
    (by intro _ a b e; rw [List.head?_eq_getElem?,List.head?_eq_getElem?]; exact e)).congr
      (by simp [List.head?_eq_getElem?])

lemma codeLen (a : ℕ) : (code a).length = 2*a.bits.length + 2 := by
  simp [code,List.length_flatMap,List.map_const',List.sum_replicate,mul_comm]

lemma R.code (h : R Γ m) : View Γ (fun t => OMA.S_tree_evaluation_in_l.code (m t)) := by
  apply R.view
  obtain ⟨c,hc⟩ := h.sm
  have sm : Small Γ.x (fun t => OMA.S_tree_evaluation_in_l.code (m t) ++ []) := by
    refine ⟨2*c+2,fun t => ?_⟩
    change (_ ++ ([] : Bits)).length ≤ _
    rw [List.append_nil,codeLen,add_mul,mul_assoc]
    have hh : (m t).bits.length ≤ c * lg (Γ.x t) := hc t
    have := lgPos (Γ.x t)
    omega
  obtain ⟨d,hd⟩ := sm.fit
  obtain ⟨a,ha⟩ := h
  exact ⟨a+d,fun n hn => (codeC (ha n (by omega)) nilC (hd n (by omega))).congr (by simp)⟩


lemma Dec.same (h : Dec Γ P) (g : Dec Γ Q) : Dec Γ (fun t => P t ↔ Q t) :=
  ((h.and g).or (h.not.and g.not)).iff (by intro; tauto)

lemma ofBox {v : D → F} [Finite F] (h : R Γ (fun t => Box.mk (v t))) (p : F → Prop) :
    Dec Γ (fun t => p (v t)) := h.box (fun a => decide (p a))

def Wide (Γ : Ctx D A) (m : D → ℕ) :=
  (∃ n : D → ℕ, R Γ n ∧ ∀ t, m t < 2^n t) ∧
  ∀ {T Y : Type} [Tape Y] {Δ : Ctx T Y} {f : T → D}, Link Δ Γ f →
    ∀ {i : T → ℕ}, R Δ i → Dec Δ (fun t => (m (f t)).testBit (i t) = true)

lemma Wide.lift {f : T → D} (h : Wide Γ m) (l : Link Δ Γ f) :
    Wide Δ (fun t => m (f t)) := by
  obtain ⟨⟨n,r,b⟩,g⟩ := h
  exact ⟨⟨_,r.lift l,fun _ => b _⟩,by intro _ _ _ _ _ s _ hi; exact g (l.comp s) hi⟩

lemma bitSome (n i : ℕ) : n.bits[i]? = some true ↔ n.testBit i = true := by
  rw [Nat.testBit_eq_inth]
  by_cases h : i < n.bits.length
  · simp [List.getI,List.getD,h]
  · simp [List.getI,List.getD,h]

lemma R.wide (h : R Γ m) : Wide Γ m := by
  obtain ⟨c,hc⟩ := h
  have v : View Γ (fun t => (m t).bits) := R.view ⟨c,fun n hn => (hc n hn).bits⟩
  refine ⟨⟨_,v.length,fun t => fitNat.mp (le_refl (len (m t)))⟩,?_⟩
  intro T Y _ Δ f l i hi
  exact (ofBox (v.read l hi) (· = some true)).iff (fun _ => bitSome ..)

lemma Wide.eq (h : Wide Γ m) (g : Wide Γ k) : Dec Γ (fun t => m t = k t) := by
  obtain ⟨n,r,b⟩ := h.1
  obtain ⟨o,s,c⟩ := g.1
  refine ((r.add s).all (fun t i => (m t).testBit i = (k t).testBit i) ?_).iff ?_
  · intro T Y _ Δ f l i hi _
    exact ((h.2 l hi).same (g.2 l hi)).iff (by simp)
  intro t
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases p : i < n t + o t
    · exact e i p
    rw [Nat.testBit_eq_false_of_lt ((b t).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_eq_false_of_lt ((c t).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro e; simp [e]

lemma Wide.lt (h : Wide Γ m) (g : Wide Γ k) : Dec Γ (fun t => m t < k t) := by
  obtain ⟨n,r,b⟩ := h.1
  obtain ⟨o,s,c⟩ := g.1
  let L := fun t => n t + o t
  let p := fun t i => (m t).testBit i ≠ true ∧ (k t).testBit i = true ∧
    ∀ j < L t, ¬ i < j ∨ (m t).testBit j = (k t).testBit j
  refine ((r.add s).ex p ?_).iff ?_
  · intro T Y _ Δ f l i hi _
    refine ((h.2 l hi).not.and ((g.2 l hi).and ?_))
    apply ((r.add s).lift l).all
    intro U Z _ Ξ a e j hj _
    exact ((hi.lift e).lt hj).not.or
      (((h.2 (l.comp e) hj).same (g.2 (l.comp e) hj)).iff (by simp))
  intro t
  have high (i) (hi : L t ≤ i) : (m t).testBit i = (k t).testBit i := by
    unfold L at hi
    rw [Nat.testBit_eq_false_of_lt ((b t).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_eq_false_of_lt ((c t).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  constructor
  · rintro ⟨i,_,a,d,e⟩
    apply Nat.lt_of_testBit i (by simpa using a) d
    intro j hj
    exact (lt_or_ge j (L t)).elim (fun z => (e j z).resolve_left (not_not.mpr hj)) (high j)
  intro lt
  let S := (Finset.range (L t)).filter fun i => (m t).testBit i ≠ (k t).testBit i
  have ne : S.Nonempty := by
    by_contra hn
    apply lt.ne
    apply Nat.eq_of_testBit_eq
    intro i
    by_contra e
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge (fun a =>
      e (high _ a))),e⟩⟩
  let i := S.max' ne
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  have eq (j) (hj : i < j) : (m t).testBit j = (k t).testBit j := by
    by_contra a
    exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_not_ge (fun z => a (high j z))),a⟩))
  refine ⟨i,Finset.mem_range.mp hi,?_,?_,fun j _ => or_iff_not_imp_left.mpr
    (fun z => eq j (by simpa using z))⟩
  · intro a
    exact lt.asymm (Nat.lt_of_testBit i (by cases z : (k t).testBit i <;> grind) a
      (fun j hj => (eq j hj).symm))
  · change (m t).testBit i ≠ (k t).testBit i at he
    by_contra! a
    exact lt.asymm (Nat.lt_of_testBit i (by simpa using a) (by grind) (fun j hj => (eq j hj).symm))

lemma Wide.small (h : Wide Γ m) (g : R Γ k) (le : ∀ t, m t ≤ k t) : R Γ m := by
  apply g.recover le
  intro T Y _ Δ f l i hi _
  exact (h.lift l).eq hi.wide


lemma rem_step (a i b : ℕ) :
    (2*((a/2^(i+1))%b) + (if a.testBit i = true then 1 else 0)) % b = a/2^i%b := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  have e : (if decide (a/2^i%2 = 1) then 1 else 0) = a/2^i%2 := by
    split <;> simp_all
  rw [e,Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod,Nat.div_add_mod]

lemma Wide.rem (h : Wide Γ m) (g : R Γ k) (b : ℕ) (hb : 0 < b) :
    R Γ (fun t => m t / 2^k t % b) := by
  obtain ⟨n,r,lt⟩ := h.1
  let V := fun t j => m t / 2^(k t + (n t-j)) % b
  suffices R Γ (fun t => V t (n t)) from this.congr (by simp [V])
  apply r.iter V
  · refine (num Γ 0).congr ?_
    intro t
    simp [V,Nat.div_eq_of_lt ((lt t).trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left (n t) (k t))))]
  · obtain ⟨c,hc⟩ := smallConst Γ.x b
    exact ⟨c,fun t _ _ => fitMono (hc t) (Nat.mod_lt _ hb).le⟩
  intro T Y _ Δ f l i hi hi' prev
  have j := (g.lift l).add ((r.lift l).sub (hi.add (num Δ 1)))
  have bit := (h.2 l j).ite (num Δ 1) (num Δ 0)
  refine ((((num Δ 2).mul prev).add bit).mod (num Δ b) (fun _ => hb)).congr ?_
  intro t
  unfold V
  rw [show k (f t) + (n (f t)-i t) = k (f t) + (n (f t)-(i t+1)) + 1 by
    have := hi' t; omega]
  convert! rem_step (m (f t)) (k (f t) + (n (f t)-(i t+1))) b using 3; congr 1

lemma Wide.mod (h : Wide Γ m) (b : ℕ) (hb : 0 < b) : R Γ (fun t => m t%b) :=
  (h.rem (num Γ 0) b hb).congr (by simp)

lemma Wide.div (h : Wide Γ m) (b : ℕ) (hb : 0 < b) : Wide Γ (fun t => m t/b) := by
  obtain ⟨n,r,lt⟩ := h.1
  refine ⟨⟨_,r,fun t => lt_of_le_of_lt (Nat.div_le_self ..) (lt t)⟩,?_⟩
  intro T Y _ Δ f l i hi
  have g := (h.lift l).rem hi (b*2) (by omega)
  refine ((g.div (num Δ b) (fun _ => hb)).eq (num Δ 1)).iff ?_
  intro t
  rw [Nat.mod_mul_right_div_self,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm b]


/- A field scanner. On malformed strings the span is still bounded.
Only a canonical field may contribute to an accepted parse. -/
def span : Bits → ℕ
  | true :: _ :: y => span y + 1
  | _ => 0

def marked (y : Bits) (i : ℕ) := y[2*i]? = some true ∧ y[2*i+1]?.isSome = true

lemma span_le (y : Bits) : span y ≤ y.length := by
  induction y using span.induct <;> simp_all [span]; omega

lemma marked_iff (y : Bits) (n : ℕ) : (∀ i < n, marked y i) ↔ n ≤ span y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    cases y with
    | nil => simp [marked,span]; exact ⟨n,le_rfl⟩
    | cons a y =>
      cases y with
      | nil => simp [marked,span]; exact ⟨n,le_rfl⟩
      | cons b y =>
        cases a with
        | false =>
          simp [span]
          exact ⟨0, Nat.zero_le _,by simp [marked]⟩
        | true =>
          rw [span,Nat.succ_le_succ_iff,← ih]
          constructor
          · intro h i hi
            simpa [marked,Nat.mul_succ,add_assoc] using h (i+1) (Nat.succ_lt_succ hi)
          · rintro h (_|i) hi
            · simp [marked]
            · simpa [marked,Nat.mul_succ,add_assoc] using h i (Nat.lt_of_succ_lt_succ hi)

lemma View.span (h : View Γ y) : R Γ (fun t => Space.span (y t)) := by
  have test {T B : Type} [Tape B] {Δ : Ctx T B} {f : T → D} (l : Link Δ Γ f)
      {i : T → ℕ} (hi : R Δ i) : Dec Δ (fun t => i t ≤ Space.span (y (f t))) := by
    refine (hi.all (fun t j => marked (y (f t)) j) ?_).iff (fun _ => marked_iff ..)
    intro U Z _ Ξ g s j hj _
    have a := (num Ξ 2).mul hj
    exact (ofBox (h.read (l.comp s) a) (· = some true)).and
      (ofBox (h.read (l.comp s) (a.add (num Ξ 1))) (fun v => v.isSome = true))
  apply h.length.recover (fun _ => span_le _)
  intro T Y _ Δ f l i hi _
  exact ((test l hi).and (test l (hi.add (num Δ 1))).not).iff (by intro; omega)

def ok (y : Bits) :=
  y[2*span y]? = some false ∧ y[2*span y+1]? = some false ∧
    (span y = 0 ∨ y[2*span y-1]? = some true)

lemma View.ok (h : View Γ y) : Dec Γ (fun t => Space.ok (y t)) := by
  have n := (num Γ 2).mul h.span
  exact (ofBox (h.read (refl Γ) n) (· = some false)).and
    ((ofBox (h.read (refl Γ) (n.add (num Γ 1))) (· = some false)).and
      ((h.span.eq (num Γ 0)).or (ofBox (h.read (refl Γ) (n.sub (num Γ 1))) (· = some true))))

lemma code_bit (a : Bool) (n : ℕ) (h : n = 0 → a = true) :
    code (Nat.bit a n) = true :: a :: code n := by
  simp [code,Nat.bits_append_bit _ _ h]

lemma span_code (n : ℕ) (y : Bits) : span (code n ++ y) = n.bits.length := by
  unfold code
  generalize n.bits = l
  induction l <;> simp_all [span]

lemma ok_cons (a : Bool) (y : Bits) :
    ok (true :: a :: y) ↔ ok y ∧ (span y = 0 → a = true) := by
  unfold ok
  rw [span,Nat.mul_succ]
  cases h : span y with
  | zero => simp [and_assoc]
  | succ n =>
    rw [show 2*(n+1)+2-1 = 2*(n+1)-1+2 by omega]
    simp [add_assoc]

lemma ok_code (n : ℕ) (y : Bits) : ok (code n ++ y) := by
  induction n using Nat.binaryRec' with
  | zero => simp [ok,code,span]
  | bit a n hn ih =>
    rw [code_bit _ _ hn,List.cons_append,List.cons_append,ok_cons,span_code]
    exact ⟨ih,fun e => hn ((zero_iff _).mp e)⟩

lemma ok_exists (y : Bits) (h : ok y) : ∃ n w, y = code n ++ w := by
  induction y using span.induct with
  | case1 a y ih =>
    obtain ⟨g,k⟩ := (ok_cons a y).mp h
    obtain ⟨n,w,rfl⟩ := ih g
    refine ⟨Nat.bit a n,w,?_⟩
    rw [code_bit _ _ (by rintro rfl; exact k (span_code 0 w))]
    rfl
  | case2 y e =>
    have hs : span y = 0 := by rw [span]; exact e
    simp only [ok,hs,mul_zero,zero_add] at h
    cases y with
    | nil => simp at h
    | cons a y =>
      cases y with
      | nil => simp at h
      | cons b y =>
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨0,y,rfl⟩

def val (y : Bits) := if h : ok y then (ok_exists y h).choose else 0
lemma val_code (n : ℕ) (y : Bits) : val (code n ++ y) = n := by
  rw [val,dif_pos (ok_code n y)]
  obtain ⟨w,e⟩ := (ok_exists _ (ok_code n y)).choose_spec
  exact (code_inj _ _ _ _ e).1.symm

lemma payload (n i : ℕ) (y : Bits) (hi : i < n.bits.length) :
    (code n ++ y)[2*i+1]? = n.bits[i]? := by
  unfold code
  generalize n.bits = l at *
  induction l generalizing i with
  | nil => simp at hi
  | cons b l ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [Nat.mul_succ,add_assoc] using ih i (by simpa using hi)

lemma View.val (h : View Γ y) : Wide Γ (fun t => Space.val (y t)) := by
  refine ⟨⟨_,h.span,?_⟩,?_⟩
  · intro t
    by_cases e : Space.ok (y t)
    · obtain ⟨n,w,hw⟩ := ok_exists _ e
      dsimp only
      rw [hw,val_code,span_code]
      exact fitNat.mp (le_refl (len n))
    simp [Space.val,e]
  intro T Y _ Δ f l i hi
  have a := h.lift l
  refine (a.ok.and ((hi.lt a.span).and (ofBox
    (h.read l (((num Δ 2).mul hi).add (num Δ 1))) (· = some true)))).iff ?_
  intro t
  by_cases e : Space.ok (y (f t))
  · obtain ⟨n,w,hw⟩ := ok_exists _ e
    simp only [hw,val_code,span_code,ok_code,true_and]
    by_cases g : i t < n.bits.length
    · rw [payload _ _ _ g,bitSome]; simp [g]
    · rw [Nat.testBit_eq_false_of_lt (fitNat.mp (show Fit (i t) n from le_of_not_gt g))]
      simp [g]
  simp [Space.val,e]


def rest (y : Bits) := y.drop (2*span y + 2)
def tailAt (y : Bits) (n : ℕ) := rest^[n] y
def field (y : Bits) (n : ℕ) := val (tailAt y n)
def chunk (y : Bits) (n : ℕ) := y.take (y.length - (tailAt y n).length)

lemma rest_code (n : ℕ) (y : Bits) : rest (code n ++ y) = y := by
  rw [rest,span_code,← codeLen,List.drop_left]

lemma tail_add (y : Bits) (i j : ℕ) : tailAt y (i+j) = tailAt (tailAt y i) j := by
  rw [add_comm,tailAt,Function.iterate_add_apply]; rfl

lemma tail_drop (y : Bits) (n : ℕ) :
    y.drop (y.length - (tailAt y n).length) = tailAt y n ∧ (tailAt y n).length ≤ y.length := by
  induction n with
  | zero => simp [tailAt]
  | succ n ih =>
    rw [tail_add]
    change y.drop (y.length - (rest (tailAt y n)).length) = rest (tailAt y n) ∧ (rest (tailAt y n)).length ≤ _
    unfold rest
    rw [List.length_drop]
    constructor
    · generalize 2 * span (tailAt y n) + 2 = k
      by_cases e : k ≤ (tailAt y n).length
      · rw [show y.length-((tailAt y n).length-k) = y.length-(tailAt y n).length+k by omega,
          ← List.drop_drop,ih.1]
      simp [Nat.sub_eq_zero_of_le (le_of_not_ge e),List.drop_eq_nil_of_le (le_of_not_ge e)]
    · omega

lemma View.tail (h : View Γ y) (r : R Γ m) : View Γ (fun t => tailAt (y t) (m t)) := by
  have len : R Γ (fun t => (tailAt (y t) (m t)).length) := by
    apply r.iter (fun t i => (tailAt (y t) i).length) h.length
    · obtain ⟨c,hc⟩ := h.length.sm
      exact ⟨c,fun t j _ => fitMono (hc t) (tail_drop _ j).2⟩
    intro T B _ Δ f l i hi _ prev
    have v : View Δ (fun t => tailAt (y (f t)) (i t)) := by
      have g := h.lift l
      have s := g.drop (g.length.sub prev)
      simpa only [funext (fun t => (tail_drop (y (f t)) (i t)).1)] using s
    exact (prev.sub (((num Δ 2).mul v.span).add (num Δ 2))).congr
      (by intro t; rw [tail_add]; exact List.length_drop.symm)
  have s := h.drop (h.length.sub len)
  simpa only [funext (fun t => (tail_drop (y t) (m t)).1)] using s

lemma View.chunk (h : View Γ y) (r : R Γ m) : View Γ (fun t => Space.chunk (y t) (m t)) :=
  h.take (h.length.sub (h.tail r).length)

lemma View.field (h : View Γ y) (r : R Γ m) : Wide Γ (fun t => Space.field (y t) (m t)) :=
  (h.tail r).val

def Valid (y : Bits) (n k : ℕ) := ∀ i < n, ok (tailAt y i) ∧ field y i < k

lemma View.valid (h : View Γ y) (r : R Γ m) (g : Wide Γ k) :
    Dec Γ (fun t => Valid (y t) (m t) (k t)) := by
  apply r.all
  intro T B _ Δ f l i hi _
  have v := (h.lift l).tail hi
  exact v.ok.and (v.val.lt (g.lift l))

lemma valid_add (y : Bits) (n m k : ℕ) :
    Valid y (n+m) k ↔ Valid y n k ∧ Valid (tailAt y n) m k := by
  unfold Valid field
  simp only [← tail_add]
  constructor
  · exact fun h => ⟨fun i hi => h _ (by omega),fun i hi => h _ (by omega)⟩
  · rintro ⟨a,b⟩ i hi
    by_cases e : i < n
    · exact a _ e
    · simpa [Nat.add_sub_of_le (le_of_not_gt e)] using b (i-n) (by omega)

lemma valid_one (y : Bits) (k : ℕ) : Valid y 1 k ↔ ok y ∧ val y < k := by
  simp [Valid,field,tailAt]

/- A fixed width in fields, independent of bit lengths. -/
structure Format (k n : ℕ) (emit : ℕ → Bits → Bits) : Prop where
  build : ∀ y, Valid y n k → y = emit 0 y ++ tailAt y n
  shift : ∀ i y, emit i y = emit 0 (tailAt y i)

lemma unitFmt (k : ℕ) : Format k 1 (fun i y => code (field y i)) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro y h
  obtain ⟨a,w,rfl⟩ := ok_exists _ ((valid_one ..).mp h).1
  change _ = code (val (code a ++ w)) ++ rest _
  rw [val_code,rest_code]

lemma Format.repeat {n k : ℕ} {emit : ℕ → Bits → Bits} (g : Format k n emit) (m : ℕ) :
    Format k (m*n) (fun i y => (List.range m).flatMap fun j => emit (i+j*n) y) := by
  constructor
  · intro y h
    simp only [zero_add]
    induction m with
    | zero => simp [tailAt]
    | succ m ih =>
      rw [Nat.succ_mul,valid_add] at h
      rw [Nat.succ_mul,tail_add,List.range_succ,List.flatMap_append,List.flatMap_singleton,
        List.append_assoc,g.shift (m*n),← g.build _ h.2]
      exact ih h.1
  · intro i y
    apply List.flatMap_congr
    intro j _
    rw [g.shift (i+j*n),zero_add,g.shift (j*n),tail_add]

lemma Format.part {n k : ℕ} {emit : ℕ → Bits → Bits} (g : Format k n emit)
    {y : Bits} (h : Valid y n k) : chunk y n = emit 0 y := by
  have e := g.build _ h
  have L := congrArg List.length e
  rw [List.length_append] at L
  unfold chunk
  rw [show y.length - (tailAt y n).length = (emit 0 y).length by omega]
  exact (congrArg (List.take (emit 0 y).length) e).trans List.take_left


/- Beyond the virtual string, move the physical head to represent unbounded
excursions across blanks. Within the string the physical head is at zero. -/
def index (p x : Bits) (i : ℕ) := min i (p.length + x.length)
def pos (p : Bits) (i : ℕ) := i - p.length
def realMove (m : Move) (empty : Bool) :=
  match m with
  | .right => if empty then Move.right else .stay
  | .left => Move.left
  | .stay => Move.stay

lemma move_pos (p x : Bits) (i : ℕ) (m : Move) :
    (realMove m (decide (p.length ≤ index p x i))).apply (pos p i) = pos p (m.apply i) := by
  cases m <;> simp [realMove,pos,Move.apply,index] <;>
    first | omega | (split <;> try simp [Move.apply])
  all_goals split at * <;> first | contradiction | omega

lemma index_move (p x : Bits) (hx : x ≠ []) (i : ℕ) (m : Move) :
    (if x[pos p i]? = none ∧ x[pos p (m.apply i)]? = none then index p x i
      else m.apply (index p x i)) = index p x (m.apply i) := by
  have h : 0 < x.length := List.length_pos_iff.mpr hx
  cases m <;> simp [pos,index,Move.apply] <;> split <;> omega


def candidate (m : Move) (j l r : ℕ) :=
  match m with
  | .left => l
  | .stay => j
  | .right => r

lemma headC (e : Env D) (p : D → Bits) (j : D → ℕ) (r : D → Move)
    (hx : ∀ d, e.x d ≠ []) (hs : ∀ d, Fit (e.k d) (index (p d) (e.x d) (j d)+1)) :
    Calc e (fun d => pos (p d) (j d))
      (fun d => (Box.mk (r d),(p d).length,index (p d) (e.x d) (j d)))
      (fun d => pos (p d) ((r d).apply (j d)))
      (fun d => index (p d) (e.x d) ((r d).apply (j d))) := by
  let i := fun d => pos (p d) (j d)
  let k := fun d => index (p d) (e.x d) (j d)
  let a := fun d => (Box.mk (r d),(p d).length,k d)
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

  have cmd := (t.left.pair (t.right.left.sub num)).box
    (fun u v => (realMove v.1.val (decide (len v.2 = 0)),u)) (by
      intro u a b h
      simp only [h.fst.box,emptyEq h.snd])
  have cmd' : Calc e i a i (fun d => Box.mk
      (realMove (r d) (decide ((p d).length ≤ k d)),(e.x d)[i d]?)) :=
    cmd.congr (by intro d; simp [a,zero_iff,Nat.sub_eq_zero_iff_le])
  have pack := cmd'.pair (num.pair cand)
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


def frame (p x : Bits) (j : ℕ) (s : Mode q) (a : Zip) : DataS q :=
  (p.length,index p x j,Box.mk s,a)

def advance (p x : Bits) (j : ℕ) (c : Cmd q) (a : Zip) :=
  frame p x (c.2.2.1.apply j) c.1 (changeZip a c)

lemma simStep (M : Machine q) (e : Env D) (p : D → Bits) (j : D → ℕ)
    (s : D → Mode q) (a : D → Zip) (param : D → A)
    (read : let f := (Subtype.val : {d // j d < (p d).length} → D)
      Eval (e.pull f) (fun t => (param (f t), j (f t)))
        (fun t => Box.mk (p (f t))[j (f t)]?)) (hx : ∀ d, e.x d ≠ [])
    (hs : ∀ d, Fit (e.k d) (index (p d) (e.x d) (j d)+1))
    (ha : ∀ d, Tiny (e.k d) (a d)) :
    let c := fun d => delta M (s d) (p d)[j d]? ((a d).2.headD false)
    Calc e (fun d => pos (p d) (j d)) (fun d => (param d,frame (p d) (e.x d) (j d) (s d) (a d)))
      (fun d => pos (p d) ((c d).2.2.1.apply (j d)))
      (fun d => (param d,advance (p d) (e.x d) (j d) (c d) (a d))) := by
  intro c
  let i := fun d => pos (p d) (j d)
  let v := fun d => frame (p d) (e.x d) (j d) (s d) (a d)
  let w := fun d => (param d,v d)
  have all : Calc e i w i w := selfC
  have t := all.right
  have active : Calc e i w i (fun d => Box.mk (decide (j d < (p d).length))) := by
    refine ((t.left.sub t.right.left).box (fun _ n => decide (len n ≠ 0))
      (by intro _ _ _ g; simp only [ne_eq,emptyEq g])).congr ?_
    intro d
    simp only [w,v,frame,index,ne_eq,zero_iff]
    congr 1
    apply decide_eq_decide.mpr
    omega
  have seen : Calc e i w i (fun d => Box.mk (p d)[j d]?) := by
    refine (guardC (v := fun d => (p d)[j d]?) none active ?_).congr ?_
    · let f := (Subtype.val : {d // decide (j d < (p d).length) = true} → D)
      have z (t) : j (f t) < (p (f t)).length := of_decide_eq_true t.property
      have ig : (fun t => i (f t)) = fun _ => 0 :=
        funext fun t => Nat.sub_eq_zero_of_le (z t).le
      have ixg (t) : index (p (f t)) (e.x (f t)) (j (f t)) = j (f t) :=
        min_eq_left ((z t).le.trans (Nat.le_add_right ..))
      have g : Calc (e.pull f) (fun t => i (f t)) (fun t => w (f t)) (fun t => i (f t))
          (fun t => (param (f t),j (f t))) :=
        ((all.left.pair t.right.left).pull f).congr (fun d => Prod.ext rfl (ixg d))
      rw [ig] at g
      dsimp only
      change Calc (e.pull f) (fun t => i (f t)) _ (fun t => i (f t)) _
      rw [ig]
      exact g.trans (read.pull (fun t => ⟨f t,z t⟩))
    · intro d
      by_cases h : j d < (p d).length
      · simp [h]
      simp [h]
  have cc : Calc e i w i (fun d => Box.mk (c d)) :=
    (seen.pair t.right.right).box
      (fun _ y => delta M y.2.1.val y.1.val (y.2.2.2.headD false))
      (by intro _ a b g; simp only [g.fst.box,g.snd.fst.box,headEq g.snd.snd.snd])
  apply all.left.pair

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
    (b : Bool) (t m : ℕ) (run : M.run p t M.init = some (b,m)) (hk : m < k)
    (P : ℕ → DataS q → Prop)
    (stop : P 0 (frame p x 0 (.inr b) ([],[])))
    (step : ∀ j s a, Tiny k a →
      (running q).run x[pos p j]? (frame p x j s a) = true →
      let c := delta M s p[j]? (a.2.headD false)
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
      (hr : M.run p n ⟨s,j,contents a,a.1.length⟩ = some (b,l))
      (hl : l < k) : P (pos p j) (frame p x j (.inl s) a) := by
    induction n generalizing s j a l with
    | zero => simp [Machine.run] at hr
    | succ n ih =>
      rw [Machine.run,Machine.step] at hr
      simp only [current] at hr
      cases he : M.δ s p[j]? (a.2.headD false) with
      | inl v =>
        simp only [he,Option.some.injEq,Prod.mk.injEq] at hr
        obtain ⟨rfl,rfl⟩ := hr
        refine step j (.inl s) a ⟨hl,ha⟩ rfl ?_
        simp only [delta,he]
        exact rewind j
      | inr y =>
        rcases y with ⟨s',v,mi,mw⟩
        simp only [he] at hr
        cases hr' : M.run p n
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


lemma View.oracle (h : View Γ y) {L : Bits → Prop} (oracle : InL L) :
    Dec Γ (fun t => L (y t)) := by
  obtain ⟨q,M,d,hm⟩ := oracle
  let J := {p : D × ℕ // p.2 < (y p.1).length}
  let g := fun t : J => t.val.1
  let r := fun t : J => t.val.2
  let Δ : Ctx J (A × ℕ) := ⟨fun t => Γ.x (g t),fun _ => Γ.ne _,
    fun t => (Γ.u (g t),r t),(Γ.sm.pull g).pair
      ((h.length.sm.pull g).le (fun t => t.property.le))⟩
  have link : Link Δ Γ g := ⟨fun _ => rfl,(input Δ).fst⟩
  obtain ⟨a,ha⟩ := h.read link (input Δ).snd
  obtain ⟨c,hc⟩ := ((h.length.add (size Γ)).add (num Γ 1)).sm.fit
  obtain ⟨l,hl⟩ := h.length
  obtain ⟨b,hb⟩ := (h.length.add (num Γ 2)).sm
  refine ⟨a+c+l+d*(b+1),fun n hn => ?_⟩
  let e := Γ.env n
  let z := fun t => decide (L (y t))
  have hr (t) : ∃ s m, M.run (y t) s M.init = some (z t,m) ∧ m < e.k t := by
    obtain ⟨s,v,m,hv,ev,bd⟩ := hm (y t)
    have vz : v = z t := by rw [Bool.eq_iff_iff]; simp [z,ev]
    refine ⟨s,m,by rw [← vz]; exact hv,lt_of_le_of_lt bd ?_⟩
    have lgBound : lg (y t) ≤ (b+1)*lg (Γ.x t) := by
      have H := Nat.clog_le_of_le_pow (fitNat.mp (hb t)).le
      change Nat.clog 2 ((y t).length+2) ≤ _ at H
      have := lgPos (Γ.x t)
      unfold lg at *
      rw [add_mul]; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left d lgBound)
      (by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega : d*(b+1) < n+1) (lgPos _))
  let T := {v : D × ℕ × Mode q × Zip // Tiny (e.k v.1) v.2.2.2}
  let f := fun t : T => t.val.1
  let j := fun t : T => t.val.2.1
  let s := fun t : T => t.val.2.2.1
  let w := fun t : T => t.val.2.2.2
  have body := simStep M (e.pull f) (fun t => y (f t)) j s w (fun t => Γ.u (f t))
    ((ha n (by omega)).pull (fun t : {t : T // j t < (y (f t)).length} => (⟨(f t.val,j t.val),t.property⟩ : J)))
    (fun _ => Γ.ne _) (fun t => fitMono (hc n (by omega) (f t))
      (Nat.succ_le_succ (min_le_right ..))) (fun t => t.property)
  let init := fun t => (Γ.u t,frame (y t) (e.x t) 0 (.inl M.start) ([],[]))
  let test : Test (A × DataS q) :=
    ⟨fun u v => (running q).run u v.2,fun u _ _ h => (running q).ok u _ _ h.snd⟩
  have loop : Eval e init (fun t =>
      (Γ.u t,frame (y t) (e.x t) 0 (.inr (z t) : Mode q) ([],[]))) := by
    apply loopC test f body
    intro t _ P stop more
    obtain ⟨u,m,H,hk⟩ := hr t
    refine traceOracle M _ _ (Γ.ne t) _ _ u m H hk (fun i v => P i (Γ.u t,v)) (stop ?_) ?_
    · simp [test,running,frame,index,zero_iff]
    · exact fun j s a ht g => more ⟨(t,j,s,a),ht⟩ rfl g
  have start : Eval e Γ.u init := by
    simp only [init,frame,index,zero_min]
    exact selfC.pair ((hl n (by omega)).pair (zeroC.pair ((boxC
      (fun _ _ => (Sum.inl M.start : Mode q)) (by intros; rfl)).pair (nilC.pair nilC))))
  exact (start.trans loop).right.right.right.left.box (fun _ w => w.val.getRight?.getD false)
    (by intro _ _ _ h; rw [h.box])


/- Uniform indexing of the recursive instruction list. -/
abbrev Pair := ℕ × ℕ
def prog (d : ℕ) : ℕ → ℕ → List Pair :=
  Nat.rec (motive := fun _ => ℕ → List Pair)
    (fun i => [(i,0)])
    (fun _ r i => ((i,2) :: (List.range d).flatMap fun j =>
      r (2*i) ++ [(i,2*j+3)] ++ r (2*i+1) ++ [(i,2*j+4)]) ++ [(i,1)])

def groupAt (d r i j : ℕ) :=
  prog d r (2*i) ++ [(i,2*j+3)] ++ prog d r (2*i+1) ++ [(i,2*j+4)]
lemma unfoldP (d r i : ℕ) : prog d (r+1) i =
    ((i,2) :: (List.range d).flatMap (groupAt d r i)) ++ [(i,1)] := rfl

def plen (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => d * (2*(plen d r+1)) + 2

lemma flat_len {α : Type} {n : ℕ} {f : ℕ → List α} (a : ∀ j, (f j).length = n) (d : ℕ) :
    ((List.range d).flatMap f).length = d*n := by
  simp [List.length_flatMap,a,List.sum_replicate]

lemma plen_eq (d r i : ℕ) : (prog d r i).length = plen d r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [unfoldP,List.length_append,List.length_cons,plen]
    rw [flat_len (n := 2*(plen d r+1)) (by intro; simp [groupAt,ih]; omega)]
    rfl

lemma flat_at {α : Type} {n : ℕ} {f : ℕ → List α} (a : ∀ j, (f j).length = n)
    {d i : ℕ} (lt : i < d*n) :
    ((List.range d).flatMap f)[i]? = (f (i/n))[i%n]? := by
  have hn : n > 0 := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  induction d with
  | zero => simp at lt
  | succ d ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases h : i < d*n
    · rw [List.getElem?_append_left (by rw [flat_len a]; exact h)]
      exact ih h
    rw [List.getElem?_append_right (by rw [flat_len a]; omega),flat_len a]
    have e : i/n = d := le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr lt))
      ((Nat.le_div_iff_mul_le hn).mpr (by omega))
    rw [Nat.mod_eq_sub_mul_div,e,mul_comm n]

abbrev Cursor := ℕ × ℕ × ℕ
def stepD (d n : ℕ) (s : Cursor) : Cursor :=
  let i := s.1
  let j := s.2.2
  let w := 2*(n+1)
  let q := (j-1)/w
  let a := (j-1)%w
  if s.2.1 = 0 then
    if j = 0 then (i,2,0)
    else if j = d*w+1 then (i,1,0)
    else if a < n then (2*i,0,a)
    else if a = n then (i,2*q+3,0)
    else if a < n+1+n then (2*i+1,0,a-(n+1))
    else (i,2*q+4,0)
  else s

def finish (d : ℕ) : ℕ → Cursor → Pair
  | 0, s => (s.1,s.2.1)
  | r+1, s => finish d r (stepD d (plen d r) s)

lemma doneD (d r i j : ℕ) (h : j ≠ 0) : finish d r (i,j,0) = (i,j) := by
  induction r <;> simp_all [finish,stepD]

lemma group_at (d r i q a : ℕ) (ha : a < 2*(plen d r+1))
    (ih : ∀ i j, j < plen d r → (prog d r i)[j]? = some (finish d r (i,0,j))) :
    (groupAt d r i q)[a]? = some (finish d r
      (if a < plen d r then (2*i,0,a)
       else if a = plen d r then (i,2*q+3,0)
       else if a < plen d r+1+plen d r then (2*i+1,0,a-(plen d r+1))
       else (i,2*q+4,0))) := by
  unfold groupAt
  split
  · rw [List.getElem?_append_left (by simp [plen_eq]; omega),
      List.getElem?_append_left (by simp [plen_eq]; omega),
      List.getElem?_append_left (by rw [plen_eq]; omega)]
    exact ih _ _ (by omega)
  split
  · subst a
    rw [List.getElem?_append_left (by simp [plen_eq]),
      List.getElem?_append_left (by simp [plen_eq]),
      List.getElem?_append_right (by rw [plen_eq]),plen_eq,Nat.sub_self,doneD _ _ _ _ (by omega)]
    rfl
  split
  · rw [List.getElem?_append_left (by simp [plen_eq]; omega),
      List.getElem?_append_right (by simp [plen_eq]; omega)]
    simp only [List.length_append,plen_eq,List.length_cons,List.length_nil]
    exact ih _ _ (by omega)
  rw [List.getElem?_append_right (by simp [plen_eq]; omega),doneD _ _ _ _ (by omega)]
  simp only [List.length_append,plen_eq,List.length_cons,List.length_nil]
  rw [show a - (plen d r + (0+1) + plen d r) = 0 by omega]
  rfl

lemma prog_at (d r i j : ℕ) (lt : j < plen d r) :
    (prog d r i)[j]? = some (finish d r (i,0,j)) := by
  induction r generalizing i j with
  | zero =>
    rw [plen] at lt
    rw [show j = 0 by omega]; rfl
  | succ r ih =>
    have gl (q) : (groupAt d r i q).length = 2*(plen d r+1) := by
      simp [groupAt,plen_eq]; omega
    rw [unfoldP,finish]
    rw [plen] at lt
    dsimp only [stepD,if_true]
    by_cases j0 : j = 0
    · subst j
      simp [doneD]
    rw [if_neg j0]
    by_cases j1 : j = d*(2*(plen d r+1))+1
    · rw [if_pos j1,if_pos rfl,doneD _ _ _ _ (by decide),
        List.getElem?_append_right (by rw [List.length_cons,flat_len gl,j1]),
        List.length_cons,flat_len gl,j1,Nat.sub_self]
      rfl
    rw [if_neg j1,List.getElem?_append_left (by rw [List.length_cons,flat_len gl]; omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
    rw [List.getElem?_cons_succ,flat_at gl (by omega)]
    exact group_at _ _ _ _ _ (Nat.mod_lt _ (by omega)) ih


lemma R.plen {h : D → ℕ} (hh : R Γ h) (hs : Small Γ.x (fun t => 2^h t : D → ℕ))
    (d : ℕ) : R Γ (fun t => Space.plen d (h t)) := by
  apply hh.iter (fun _ j => Space.plen d j) (num Γ 1)
  · obtain ⟨c,hc⟩ := hs
    refine ⟨(4*d+2)*c,fun t j hj => fitNat.mpr ?_⟩
    have b := fitNat.mp (hc t)
    rw [← plen_eq d j 1,mul_assoc]
    calc
      _ ≤ (4*d+2)^j := plan_len d (prog d) (fun _ => rfl) (fun _ _ => rfl) j 1
      _ ≤ (2^(4*d+2))^j := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
      _ = (2^j)^(4*d+2) := by rw [← pow_mul,← pow_mul,mul_comm]
      _ < (2^(c*lg (Γ.x t)))^(4*d+2) := Nat.pow_lt_pow_left
        (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj.le) b) (by omega)
      _ = _ := by rw [← pow_mul,mul_comm]
  intro T Y _ Δ f l i hi _ prev
  exact (((num Δ d).mul ((num Δ 2).mul (prev.add (num Δ 1)))).add (num Δ 2)).congr
    (fun _ => rfl)

lemma R.step {s : D → Cursor} (r : R Γ s) (d : ℕ) (hn : R Γ m) :
    R Γ (fun t => stepD d (m t) (s t)) := by
  have i := r.fst
  have j := r.snd.snd
  have w := (num Γ 2).mul (hn.add (num Γ 1))
  have q := (j.sub (num Γ 1)).div w (fun _ => by omega)
  have a := (j.sub (num Γ 1)).mod w (fun _ => by omega)
  have first := ((num Γ 2).mul i).pair ((num Γ 0).pair a)
  have sec := (((num Γ 2).mul i).add (num Γ 1)).pair
    ((num Γ 0).pair (a.sub (hn.add (num Γ 1))))
  have localOp (z) := i.pair ((((num Γ 2).mul q).add (num Γ z)).pair (num Γ 0))
  have branch := (a.lt hn).ite first ((a.eq hn).ite (localOp 3)
    ((a.lt ((hn.add (num Γ 1)).add hn)).ite sec (localOp 4)))
  have mid := (j.eq (((num Γ d).mul w).add (num Γ 1))).ite
    (i.pair ((num Γ 1).pair (num Γ 0))) branch
  refine ((r.snd.fst.eq (num Γ 0)).ite ((j.eq (num Γ 0)).ite
    (i.pair ((num Γ 2).pair (num Γ 0))) mid) r).congr ?_
  intro t
  unfold stepD
  dsimp only
  split_ifs <;> rfl

def walk (d h j : ℕ) : ℕ → Cursor
  | 0 => (1,0,j)
  | r+1 => stepD d (plen d (h-(r+1))) (walk d h j r)

lemma walk_bounds (d h j r : ℕ) :
    let s := walk d h j r
    s.1 < 2^(r+1) ∧ s.2.1 ≤ 2*j+4 ∧ s.2.2 ≤ j := by
  induction r with
  | zero => simp [walk]
  | succ r ih =>
    rw [walk,pow_succ]
    generalize walk d h j r = s at *
    generalize plen d (h-(r+1)) = n
    have := Nat.div_le_self (s.2.2-1) (2*(n+1))
    have := Nat.mod_le (s.2.2-1) (2*(n+1))
    simp only [stepD] at *
    split_ifs <;> (try dsimp only) <;> omega

lemma walk_finish (d h j : ℕ) :
    ((walk d h j h).1,(walk d h j h).2.1) = finish d h (1,0,j) := by
  have aux (r) (hr : r ≤ h) : finish d (h-r) (walk d h j r) = finish d h (1,0,j) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [walk]
      specialize ih (by omega)
      rw [show h-r = h-(r+1)+1 by omega,finish] at ih
      exact ih
  simpa [finish] using aux h le_rfl

lemma R.loc {h : D → ℕ} (hh : R Γ h) (hs : Small Γ.x (fun t => 2^h t : D → ℕ))
    (d : ℕ) (r : R Γ m) : R Γ (fun t => finish d (h t) (1,0,m t)) := by
  have g : R Γ (fun t => walk d (h t) (m t) (h t)) := by
    apply hh.iter (fun t j => walk d (h t) (m t) j) ((num Γ 1).pair ((num Γ 0).pair r))
    · obtain ⟨c,hc⟩ := hs.pair ((((num Γ 2).mul r).add (num Γ 4)).sm.pair r.sm)
      refine ⟨c,fun t j hj => ?_⟩
      have w := hc t
      simp only [fit_prod] at w
      obtain ⟨a,b,e⟩ := walk_bounds d (h t) (m t) j
      exact fit_prod.mpr ⟨fitMono w.1 (a.le.trans (Nat.pow_le_pow_right (by decide) hj)),
        fit_prod.mpr ⟨fitMono w.2.1 b,fitMono w.2.2 e⟩⟩
    intro T Y _ Δ f l i hi _ prev
    have a := (hh.lift l).sub (hi.add (num Δ 1))
    have sm : Small Δ.x (fun t => 2^(h (f t)-(i t+1)) : T → ℕ) := by
      rw [funext l.same]
      exact (hs.pull f).le (fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    exact prev.step d (a.plen sm d)
  exact (g.fst.pair g.snd.fst).congr (fun _ => walk_finish ..)


/- Packing and unpacking complete arrays of fields. -/
def Packed (k n : ℕ) (w : Bits) :=
  ∀ y, Valid (w ++ y) n k ∧ tailAt (w ++ y) n = y

lemma packedOne {a k : ℕ} (h : a < k) : Packed k 1 (code a) := by
  intro y
  rw [valid_one,val_code]
  exact ⟨⟨ok_code ..,h⟩,rest_code ..⟩

lemma Packed.cat {k m n : ℕ} {u v : Bits} (a : Packed k m u) (b : Packed k n v) :
    Packed k (m+n) (u ++ v) := by
  intro y
  rw [List.append_assoc,valid_add,tail_add,(a _).2]
  exact ⟨⟨(a _).1,(b _).1⟩,(b _).2⟩

lemma packedRange {k n m : ℕ} {f : ℕ → Bits} (a : ∀ j < m, Packed k n (f j)) :
    Packed k (m*n) ((List.range m).flatMap f) := by
  induction m with
  | zero => simp [Packed,Valid,tailAt]
  | succ m ih =>
    rw [Nat.succ_mul,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact (ih (fun j hj => a _ (by omega))).cat (a _ (by omega))

abbrev Table := ℕ → ℕ → ℕ → ℕ
def tab (k : ℕ) (f : Table) (i : ℕ) := (List.range k).flatMap fun a =>
  (List.range k).flatMap fun b => code (f i a b)
def leaves (h : ℕ) (l : ℕ → ℕ) := (List.range (2^h)).flatMap fun i => code (l i)
def tables (h k : ℕ) (f : Table) := (List.range (2^h-1)).flatMap fun i => tab k f (i+1)
def count (h k : ℕ) := 2^h + (2^h-1)*(k*k) + 1
def leafOf (y : Bits) (i : ℕ) := field y i
def tableOf (y : Bits) (k i a b : ℕ) := field y (((i-1)*(k*k)+a*k)+b)
def rootOf (y : Bits) (h k : ℕ) := field y (2^h + (2^h-1)*(k*k))


lemma leafFmt (k h : ℕ) : Format k (2^h)
    (fun i y => (List.range (2^h)).flatMap fun j => code (field y (i+j))) := by
  simpa using (unitFmt k).repeat (2^h)

lemma tableFmt (k : ℕ) : Format k (k*k)
    (fun i y => (List.range k).flatMap fun a =>
      (List.range k).flatMap fun b => code (field y (i+a*k+b))) := by
  simpa using ((unitFmt k).repeat k).repeat k

lemma buildData (h k : ℕ) (y : Bits) (g : Valid y (count h k) k)
    (z : tailAt y (count h k) = []) :
    let l := leafOf y
    let f := tableOf (tailAt y (2^h)) k
    let u := rootOf y h k
    ValidInstance h k l f ∧ y = leaves h l ++ tables h k f ++ code u ∧ u < k := by
  intro l f u
  unfold count at g z
  rw [valid_add,valid_add] at g
  obtain ⟨⟨a,b⟩,c⟩ := g
  have e := (leafFmt k h).build _ a
  have p : y = leaves h l ++ tailAt y (2^h) := by simpa [leaves,l,leafOf] using e
  have q : tailAt y (2^h) = tables h k f ++ tailAt y (2^h+(2^h-1)*(k*k)) := by
    rw [tail_add]
    simpa [tables,f,tableOf,tab] using ((tableFmt k).repeat (2^h-1)).build _ b
  have t : tailAt y (2^h+(2^h-1)*(k*k)) = code u := by
    rw [tail_add] at z
    have w := (unitFmt k).build _ c
    rw [z,List.append_nil] at w
    exact w
  refine ⟨⟨fun i hi => (a _ hi).2,?_⟩,?_,((valid_one ..).mp c).2⟩
  · intro i hi hi' x hx v hv
    apply (b _ ?_).2
    have bound {n j s l : ℕ} (hj : j < n) (hl : l < s) : j*s+l < n*s :=
      lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : j*s+l < (j+1)*s) (Nat.mul_le_mul_right s hj)
    rw [add_assoc]
    exact bound (by omega) (bound hx hv)
  · rw [t] at q
    exact p.trans (by rw [q,List.append_assoc])

lemma packData {h k u : ℕ} {l : ℕ → ℕ} {f : Table} (g : ValidInstance h k l f) (hu : u < k) :
    Packed k (count h k) (leaves h l ++ tables h k f ++ code u) := by
  have a : Packed k (2^h) (leaves h l) := by
    simpa [leaves] using (packedRange (m := 2^h) (f := fun j => code (l j))
      (fun j hj => packedOne (g.1 j hj)))
  have b : Packed k ((2^h-1)*(k*k)) (tables h k f) := by
    apply packedRange
    intro i hi
    apply packedRange
    intro x hx
    simpa using (packedRange (m := k) (f := fun y => code (f (i+1) x y))
      (fun y hy => packedOne (g.2 _ (by omega) (by omega) x hx y hy)))
  exact (a.cat b).cat (packedOne hu)

lemma valid_slice {y : Bits} {i j n k : ℕ} (h : Valid y n k) (le : i+j ≤ n) :
    Valid (tailAt y i) j k :=
  ((valid_add y i j k).mp (fun _ ht => h _ (ht.trans_le le))).2

lemma getLeaf {h k i : ℕ} {y : Bits} (g : Valid y (count h k) k) (hi : i < 2^h) :
    chunk (tailAt y i) 1 = code (leafOf y i) := by
  exact (unitFmt k).part (valid_slice g (by unfold count; omega))

lemma getTable {h k i : ℕ} {y : Bits} (g : Valid y (count h k) k) (lo : 1 ≤ i) (hi : i < 2^h) :
    chunk (tailAt (tailAt y (2^h)) ((i-1)*(k*k))) (k*k) =
      tab k (tableOf (tailAt y (2^h)) k) i := by
  have a : Valid (tailAt (tailAt y (2^h)) ((i-1)*(k*k))) (k*k) k := by
    rw [← tail_add]
    apply valid_slice g
    have e := Nat.mul_le_mul_right (k*k) (show i-1+1 ≤ 2^h-1 by omega)
    rw [add_mul,one_mul] at e
    unfold count; omega
  rw [(tableFmt k).part a,← (tableFmt k).shift]
  rfl


structure Query where
  i : ℕ
  a : ℕ
  t : ℕ
  u : ℕ
  r : ℕ
  h : ℕ
  k : ℕ
  y : Bits

def parse (x : Bits) : Query :=
  ⟨field x 0,field x 1,field x 2,field x 3,field x 4,field x 5,field x 6,tailAt x 7⟩
def wire (q : Query) := code q.i ++ (code q.a ++ (code q.t ++ (code q.u ++
  (code q.r ++ (code q.h ++ (code q.k ++ q.y))))))
def Header (x : Bits) := ∀ j < 7, ok (tailAt x j)

lemma head_spec (x : Bits) (e : ok x) : x = code (val x) ++ rest x := by
  obtain ⟨a,y,rfl⟩ := ok_exists x e
  rw [val_code,rest_code]

lemma header_wire (x : Bits) (e : Header x) : x = wire (parse x) := by
  have g (j) (hj : j < 7) : tailAt x j = code (field x j) ++ tailAt x (j+1) := by
    rw [tail_add]
    exact head_spec _ (e j hj)
  change tailAt x 0 = _
  exact (g 0 (by decide)).trans (by
    rw [g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide),g 5 (by decide),
      g 6 (by decide)]; rfl)

lemma tail_succ (x : Bits) (n : ℕ) : tailAt x (n+1) = tailAt (rest x) n :=
  Function.iterate_succ_apply ..
lemma tail_zero (x : Bits) : tailAt x 0 = x := rfl
lemma wire_parse (q : Query) : Header (wire q) ∧ parse (wire q) = q := by
  constructor
  · intro j hj
    interval_cases j <;> simp only [wire,tail_succ,tail_zero,rest_code,ok_code]
  · simp only [parse,wire,field,tail_succ,tail_zero,rest_code,val_code]

abbrev Gate := ℕ → ℕ → Bits → ℕ → ℕ → Pair
def operation (b : ℕ) (G : Gate) (h k : ℕ) (l : ℕ → ℕ) (f : Table) (z s : Pair) :=
  let i := z.1
  let j := z.2
  if j = 0 then ((G k 0 (code (l (i-2^h))) s.1 0).1,s.2)
  else if j = 1 then (s.1,s.2/b)
  else
    let w := tab k f i
    let t := G k (j-1) w s.1 (if j = 2 then 0 else s.2 % b)
    (t.1, b * (if j = 2 then s.2 else s.2/b) + t.2)

abbrev Program := List (Pair → Pair)
def rel (d b : ℕ) (G : Gate) (x : Bits) (v : ℕ) (p : Program) :=
  ∃ h k l f u, ValidInstance h k l f ∧ x = encode h k l f ++ code u ∧ u < k ∧
    if h = 0 then u = l 0 ∧ v = 0 ∧ p = [] else v = u ∧
      p = (prog d h 1).map (operation b G h k l f)

def testQ (i a t u r v : ℕ) (p : Program) :=
  if i = 0 then u = v ∧ r = p.length
  else ∃ g, p[i-1]? = some g ∧ g (a,t) = (u,r)

def problem (d b : ℕ) (G : Gate) (z : Bits) :=
  ∃ x v p i a t u r, rel d b G x v p ∧
    z = code i ++ code a ++ code t ++ code u ++ code r ++ x ∧ testQ i a t u r v p

def Query.leaf (q : Query) := leafOf q.y
def Query.fn (q : Query) := tableOf (tailAt q.y (2^q.h)) q.k
def Query.root (q : Query) := rootOf q.y q.h q.k
def Query.dataOK (q : Query) :=
  Valid q.y (count q.h q.k) q.k ∧ tailAt q.y (count q.h q.k) = []
def Query.ready (q : Query) (n : ℕ) := 2^q.h ≤ n ∧ (q.h = 0 ∨ q.k ≤ n)
def Query.answer (q : Query) (d b : ℕ) (G : Gate) :=
  if q.h = 0 then q.root = q.leaf 0 ∧ testQ q.i q.a q.t q.u q.r 0 []
  else testQ q.i q.a q.t q.u q.r q.root
    ((prog d q.h 1).map (operation b G q.h q.k q.leaf q.fn))

lemma Query.unpack {q : Query} (e : q.dataOK) :
    ValidInstance q.h q.k q.leaf q.fn ∧
    code q.h ++ code q.k ++ q.y = encode q.h q.k q.leaf q.fn ++ code q.root ∧ q.root < q.k := by
  obtain ⟨a,c,d⟩ := buildData q.h q.k q.y e.1 e.2
  refine ⟨a,?_,d⟩
  change q.y = leaves q.h q.leaf ++ tables q.h q.k q.fn ++ code q.root at c
  change _ = code q.h ++ code q.k ++ leaves q.h q.leaf ++ tables q.h q.k q.fn ++ code q.root
  exact (congrArg (fun y => code q.h ++ code q.k ++ y) c).trans (by simp [List.append_assoc])

lemma sound (d b : ℕ) (G : Gate) (q : Query) (e : q.dataOK) (a : q.answer d b G) :
    problem d b G (wire q) := by
  obtain ⟨V,E,U⟩ := Query.unpack e
  have z : wire q = code q.i ++ code q.a ++ code q.t ++ code q.u ++ code q.r ++
      (code q.h ++ code q.k ++ q.y) := by simp [wire,List.append_assoc]
  unfold Query.answer at a
  split at a
  · rename_i h
    exact ⟨_,0,[],_,_,_,_,_,⟨_,_,_,_,_,V,E,U,by rw [if_pos h]; exact ⟨a.1,rfl,rfl⟩⟩,z,a.2⟩
  · rename_i h
    exact ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,V,E,U,by rw [if_neg h]; exact ⟨rfl,rfl⟩⟩,z,a⟩

lemma complete (d b : ℕ) (G : Gate) (z : Bits) (e : problem d b G z) :
    Header z ∧ (parse z).ready z.length ∧ (parse z).dataOK ∧ (parse z).answer d b G := by
  obtain ⟨x,v,p,i,a,t,u,r,R,rfl,test⟩ := e
  obtain ⟨h,k,l,f,w,V,rfl,U,gate⟩ := R
  let y := leaves h l ++ tables h k f ++ code w
  let q : Query := ⟨i,a,t,u,r,h,k,y⟩
  have wireEq : code i ++ code a ++ code t ++ code u ++ code r ++ (encode h k l f ++ code w) =
      wire q := by simp [wire,q,y,encode,leaves,tables,tab,List.append_assoc]
  have data : q.dataOK := by
    have H := packData V U []
    rw [List.append_nil] at H
    exact H
  have he : code q.h ++ code q.k ++ q.y = encode h k l f ++ code w := by
    simp [q,y,encode,leaves,tables,tab,List.append_assoc]
  obtain ⟨V',E,U'⟩ := Query.unpack data
  have same := E.symm.trans he
  obtain ⟨root,leaf,_⟩ := unique_fields h k q.leaf l q.fn f q.root w same
  rw [wireEq,(wire_parse q).2]
  refine ⟨(wire_parse q).1,?_,data,?_⟩
  · change 2^h ≤ _ ∧ (h = 0 ∨ k ≤ _)
    by_cases hz : h = 0
    · exact ⟨by simp [hz,wire,code]; omega,Or.inl hz⟩
    obtain ⟨s,g⟩ := size_bounds h k l f w hz (Nat.zero_lt_of_lt U)
    rw [← wireEq,List.length_append]
    exact ⟨by omega,Or.inr (by omega)⟩
  unfold Query.answer
  by_cases hz : h = 0
  · rw [if_pos (show q.h = 0 from hz)]
    rw [if_pos hz] at gate
    obtain ⟨lw,rfl,rfl⟩ := gate
    have eq := leaf 0 (by positivity)
    exact ⟨root.trans (lw.trans (code_inj _ _ [] [] (by rw [eq])).1.symm),test⟩
  rw [if_neg (show q.h ≠ 0 from hz)]
  have rel1 : rel d b G (encode h k l f ++ code w) v p := ⟨_,_,_,_,_,V,rfl,U,gate⟩
  have rel2 : rel d b G (encode h k l f ++ code w) q.root
      ((prog d q.h 1).map (operation b G q.h q.k q.leaf q.fn)) :=
    ⟨_,_,_,_,_,V',same.symm,U',by rw [if_neg (show q.h ≠ 0 from hz)]; exact ⟨rfl,rfl⟩⟩
  obtain ⟨ev,ep⟩ := program_unique d (prog d) (fun _ => rfl) (fun _ _ => rfl)
    b G _ _ _ _ _ rel1 rel2
  rw [← ev,← ep]
  exact test


lemma Dec.branch (h : Dec Γ P)
    (yes : ∀ {T : Type} (f : T → D), (∀ t, P (f t)) → Dec (Γ.pull f) (fun t => Q (f t)))
    (no : ∀ {T : Type} (f : T → D), (∀ t, ¬ P (f t)) → Dec (Γ.pull f) (fun t => Q (f t))) :
    Dec Γ Q :=
  ((h.guard Q (by intro T f; exact yes f)).or
    (h.not.guard Q (by intro T f; exact no f))).iff (by intro; tauto)

structure Info (Γ : Ctx D A) (q : D → Query) : Prop where
  ix : Wide Γ (fun t => (q t).i)
  acc : Wide Γ (fun t => (q t).a)
  stack : Wide Γ (fun t => (q t).t)
  out : Wide Γ (fun t => (q t).u)
  result : Wide Γ (fun t => (q t).r)
  height : Wide Γ (fun t => (q t).h)
  width : Wide Γ (fun t => (q t).k)
  data : View Γ (fun t => (q t).y)
  acode : View Γ (fun t => code (q t).a)
  ucode : View Γ (fun t => code (q t).u)

variable {req : D → Query}
lemma Info.lift {f : T → D} (h : Info Γ req) (l : Link Δ Γ f) :
    Info Δ (fun t => req (f t)) :=
  ⟨h.ix.lift l,h.acc.lift l,h.stack.lift l,h.out.lift l,h.result.lift l,h.height.lift l,
   h.width.lift l,h.data.lift l,h.acode.lift l,h.ucode.lift l⟩

lemma View.word (h : View Γ y) (g : ∀ t, Space.ok (y t)) :
    View Γ (fun t => code (Space.val (y t))) := by
  have e (t) : Space.chunk (y t) 1 = code (Space.val (y t)) := by
    obtain ⟨n,w,hw⟩ := ok_exists _ (g t)
    rw [hw,val_code]
    have E := (unitFmt (n+1)).part ((packedOne (Nat.lt_succ_self n) w).1)
    simpa [Space.field,tail_zero,val_code] using E
  rw [← funext e]
  exact h.chunk (num Γ 1)

lemma parseInfo (Γ : Ctx D A) (g : ∀ t, Header (Γ.x t)) : Info Γ (fun t => parse (Γ.x t)) := by
  have h := source Γ
  exact ⟨h.field (num Γ 0),h.field (num Γ 1),h.field (num Γ 2),h.field (num Γ 3),
    h.field (num Γ 4),h.field (num Γ 5),h.field (num Γ 6),h.tail (num Γ 7),
    (h.tail (num Γ 1)).word (fun t => g t 1 (by decide)),
    (h.tail (num Γ 3)).word (fun t => g t 3 (by decide))⟩

lemma Info.ready (h : Info Γ req) : Dec Γ (fun t => (req t).ready (Γ.x t).length) := by
  have s := size Γ
  have v : View Γ (fun t => (Γ.x t).length.bits) := by
    obtain ⟨c,hc⟩ := s
    exact R.view ⟨c,fun n hn => (hc n hn).bits⟩
  have first := h.height.lt v.length.wide
  refine (first.and ((h.height.eq (num Γ 0).wide).or (s.wide.lt h.width).not)).iff ?_
  intro t
  unfold Query.ready
  rw [Nat.size_eq_bits_len,← not_le,Nat.size_le]
  omega

structure Bounds (Γ : Ctx D A) (req : D → Query) : Prop where
  ht : R Γ (fun t => (req t).h)
  pow : R Γ (fun t => 2^(req t).h : D → ℕ)
  wd : R Γ (fun t => (req t).k)

lemma Bounds.lift {f : T → D} (h : Bounds Γ req) (l : Link Δ Γ f) :
    Bounds Δ (fun t => req (f t)) := ⟨h.ht.lift l,h.pow.lift l,h.wd.lift l⟩

lemma bounds (h : Info Γ req) (g : ∀ t, (req t).ready (Γ.x t).length)
    (ne : ∀ t, (req t).h ≠ 0) : Bounds Γ req := by
  have a := h.height.small (size Γ) (fun t =>
    (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (g t).1)
  exact ⟨a,a.pow 2 (by decide) ((size Γ).sm.le (fun t => (g t).1)),
    h.width.small (size Γ) (fun t => (g t).2.resolve_left (ne t))⟩

lemma Bounds.index (h : Bounds Γ req) :
    R Γ (fun t => 2^(req t).h + (2^(req t).h-1)*((req t).k*(req t).k)) :=
  h.pow.add ((h.pow.sub (num Γ 1)).mul (h.wd.mul h.wd))

lemma Info.valid (h : Info Γ req) (g : ∀ t, (req t).ready (Γ.x t).length) :
    Dec Γ (fun t => (req t).dataOK) := by
  have n : R Γ (fun t => count (req t).h (req t).k) := by
    have sm : Small Γ.x (fun t => 2^(req t).h : D → ℕ) :=
      (size Γ).sm.le (fun t => (g t).1)
    have ht := h.height.small (size Γ) (fun t =>
      (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (g t).1)
    have p := ht.pow 2 (by decide) sm
    have wd : R Γ (fun t => min (req t).k (Γ.x t).length) := by
      apply (size Γ).recover (fun _ => min_le_right ..)
      intro T Y _ Δ f l i hi lt
      exact ((h.width.lift l).eq hi.wide).iff (fun t => by have := lt t; omega)
    refine ((p.add ((p.sub (num Γ 1)).mul (wd.mul wd))).add (num Γ 1)).congr ?_
    intro t
    unfold count
    rcases (g t).2 with hz|le
    · simp [hz]
    · rw [min_eq_left le]
  exact (h.data.valid n h.width).and
    (((h.data.tail n).length.eq (num Γ 0)).iff (by simp))

def graph (G : Gate) (z : Bits) :=
  ∃ k j a t u v w, z = code k ++ code j ++ code a ++ code t ++ code u ++ code v ++ w ∧
    G k j w a t = (u,v)

lemma graph_spec (G : Gate) (k j a t u v : ℕ) (w : Bits) :
    graph G (code k ++ code j ++ code a ++ code t ++ code u ++ code v ++ w) ↔
      G k j w a t = (u,v) := by
  refine ⟨?_,fun e => ⟨_,_,_,_,_,_,_,rfl,e⟩⟩
  rintro ⟨k',j',a',t',u',v',w',e,g⟩
  simp only [List.append_assoc] at e
  obtain ⟨rfl,e1⟩ := code_inj _ _ _ _ e
  obtain ⟨rfl,e2⟩ := code_inj _ _ _ _ e1
  obtain ⟨rfl,e3⟩ := code_inj _ _ _ _ e2
  obtain ⟨rfl,e4⟩ := code_inj _ _ _ _ e3
  obtain ⟨rfl,e5⟩ := code_inj _ _ _ _ e4
  obtain ⟨rfl,rfl⟩ := code_inj _ _ _ _ e5
  exact g

variable {G : Gate} {d b : ℕ}
lemma Info.call (h : Info Γ req) (g : Bounds Γ req) (o : InL (graph G))
    {j a v : D → ℕ} (hj : R Γ j) (ha : R Γ a) (hv : R Γ v) (hw : View Γ w) :
    Dec Γ (fun t => G (req t).k (j t) (w t) (req t).a (a t) = ((req t).u,v t)) :=
  (((((((g.wd.code.append hj.code).append h.acode).append ha.code).append h.ucode).append
    hv.code).append hw).oracle o).iff (fun _ => graph_spec ..)


def Limited (G : Gate) (b : ℕ) := ∀ k j w a t, (G k j w a t).2 < b

lemma stack_spec (b : ℕ) (hb : 0 < b) (p : Pair) (a u r : ℕ) (lt : p.2 < b) :
    p = (u,r%b) ∧ r/b = a ↔ (p.1,b*a+p.2) = (u,r) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact Prod.ext rfl (Nat.div_add_mod _ _)
  · simp only [Prod.mk.injEq]
    rintro ⟨rfl,rfl⟩
    simp [Nat.mul_add_div hb,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt]

def evalOp (b : ℕ) (G : Gate) (q : Query) (z : Pair) :=
  operation b G q.h q.k q.leaf q.fn z (q.a,q.t) = (q.u,q.r)

lemma updateCheck (h : Info Γ req) (g : Bounds Γ req) (o : InL (graph G))
    (hb : 0 < b) (lim : Limited G b) {z : D → Pair} (r : R Γ z)
    (hw : View Γ (fun t => tab (req t).k (req t).fn (z t).1))
    (ne : ∀ t, (z t).2 ≠ 0) (np : ∀ t, (z t).2 ≠ 1) :
    Dec Γ (fun t => evalOp b G (req t) (z t)) := by
  have j := r.snd.sub (num Γ 1)
  have out := h.result.mod b hb
  have j2 := r.snd.eq (num Γ 2)
  have inp := j2.ite (num Γ 0) (h.stack.mod b hb)
  have call := h.call g o j inp out hw
  have push := (h.result.div b hb).eq h.stack
  have upd := (h.result.div b hb).eq (h.stack.div b hb)
  refine (call.and ((j2.and push).or (j2.not.and upd))).iff ?_
  intro t
  simp only [evalOp,operation,if_neg (ne t),if_neg (np t)]
  by_cases e : (z t).2 = 2
  · simp only [e,if_true,not_true_eq_false,false_and,or_false,true_and]
    exact stack_spec b hb _ _ _ _ (lim ..)
  · simp only [e,if_false,not_false_eq_true,true_and,false_and,false_or]
    exact stack_spec b hb _ _ _ _ (lim ..)


lemma opCheck (h : Info Γ req) (g : Bounds Γ req) (o : InL (graph G))
    (hb : 0 < b) (lim : Limited G b) (data : ∀ t, (req t).dataOK)
    {z : D → Pair} (r : R Γ z) (mem : ∀ t, z t ∈ prog d (req t).h 1) :
    Dec Γ (fun t => evalOp b G (req t) (z t)) := by
  have ranges (t) := plan_valid d (prog d) (fun _ => rfl) (fun _ _ => rfl)
    (req t).h (req t).h 1 (by simp) (by rw [show 1+1=2 by rfl,mul_comm]) (z t) (mem t)
  apply (r.snd.eq (num Γ 0)).branch
  · intro T f zero
    let Δ := Γ.pull f
    have L := via Γ f
    have H := h.lift L
    have B := g.lift L
    have ix := (r.fst.lift L).sub B.pow
    have w : View Δ (fun t => code ((req (f t)).leaf ((z (f t)).1 - 2^(req (f t)).h))) := by
      have e (t) := getLeaf (data (f t)).1 (i := (z (f t)).1 - 2^(req (f t)).h)
        (by simpa only [if_pos (zero t)] using ranges (f t))
      unfold Query.leaf
      rw [← funext e]
      exact (H.data.tail ix).chunk (num Δ 1)
    have ex := (num Δ b).ex (fun t v =>
        G (req (f t)).k 0 (code ((req (f t)).leaf ((z (f t)).1 - 2^(req (f t)).h)))
          (req (f t)).a 0 = ((req (f t)).u,v)) (by
      intro U Y _ Ξ a l j hj _
      exact (H.lift l).call (B.lift l) o (num Ξ 0) (num Ξ 0) hj (w.lift l))
    refine (ex.and (H.stack.eq H.result)).iff ?_
    intro t
    simp only [evalOp,operation,zero t,if_true,Prod.mk.injEq]
    apply and_congr_left'
    constructor
    · rintro ⟨_,_,eq⟩
      exact congrArg Prod.fst eq
    · intro eq
      exact ⟨_,lim _ _ _ _ _,Prod.ext eq rfl⟩
  intro T f ne
  have L := via Γ f
  have H := h.lift L
  have B := g.lift L
  have Rz := r.lift L
  apply (Rz.snd.eq (num _ 1)).branch
  · intro U a pop
    have h' := H.lift (via _ a)
    refine ((h'.acc.eq h'.out).and ((h'.stack.div b hb).eq h'.result)).iff ?_
    intro t
    simp only [evalOp,operation,if_neg (ne _),if_pos (pop t),Prod.mk.injEq]
  intro U a np
  have l := via (Γ.pull f) a
  have H' := H.lift l
  have B' := B.lift l
  have r' := Rz.lift l
  refine updateCheck H' B' o hb lim r' ?_ (fun t => ne _) np
  have sz := B'.wd.mul B'.wd
  have ix := (r'.fst.sub (num _ 1)).mul sz
  have e (t : U) := getTable (data (f (a t))).1 (i := (z (f (a t))).1)
    (by have := ranges (f (a t)); rw [if_neg (ne (a t))] at this; exact this.1)
    (by have := ranges (f (a t)); rw [if_neg (ne (a t))] at this; exact this.2)
  unfold Query.fn
  rw [← funext e]
  exact ((H'.data.tail B'.pow).tail ix).chunk sz


lemma at_spec (q : Query) (d b : ℕ) (G : Gate) (ne : q.i ≠ 0) (lt : q.i-1 < plen d q.h) :
    evalOp b G q (finish d q.h (1,0,q.i-1)) ↔
      testQ q.i q.a q.t q.u q.r q.root
        ((prog d q.h 1).map (operation b G q.h q.k q.leaf q.fn)) := by
  simp [testQ,ne,List.getElem?_map,prog_at _ _ _ _ lt,evalOp]

lemma zeroCheck (h : Info Γ req) (hz : ∀ t, (req t).h = 0) (d b : ℕ) (G : Gate) :
    Dec Γ (fun t => (req t).answer d b G) := by
  have z := (num Γ 0).wide
  have root : Wide Γ (fun t => (req t).root) := by
    have e (t) : (req t).root = field (req t).y 1 := by simp [Query.root,rootOf,hz t]
    rw [funext e]
    exact h.data.field (num Γ 1)
  refine ((root.eq (h.data.field (num Γ 0))).and
    ((h.ix.eq z).and ((h.out.eq z).and (h.result.eq z)))).iff ?_
  intro t
  by_cases ix : (req t).i = 0 <;> simp [Query.answer,hz t,testQ,ix,Query.leaf,leafOf]


lemma posCheck (d : ℕ) (h : Info Γ req) (g : Bounds Γ req) (o : InL (graph G))
    (hb : 0 < b) (lim : Limited G b) (data : ∀ t, (req t).dataOK)
    (nz : ∀ t, (req t).h ≠ 0) : Dec Γ (fun t => (req t).answer d b G) := by
  have n := g.ht.plen g.pow.sm d
  apply (h.ix.eq (num Γ 0).wide).branch
  · intro T f zero
    have root : Wide Γ (fun t => (req t).root) := h.data.field g.index
    refine (((h.out.eq root).and (h.result.eq n.wide)).up (via Γ f)).iff ?_
    intro t
    simp [Query.answer,nz _,testQ,zero t,plen_eq]
  intro T f ne
  have l := via Γ f
  apply ((n.wide.lt h.ix).not.up l).branch
  · intro U a le
    have s := l.comp (via (Γ.pull f) a)
    have info := h.lift s
    have bd := g.lift s
    have ix := info.ix.small (n.lift s) (fun t => le_of_not_gt (le t))
    have r := bd.ht.loc bd.pow.sm d (ix.sub (num _ 1))
    have lt (t) : (req (f (a t))).i-1 < plen d (req (f (a t))).h := by
      have := ne (a t)
      have := le t
      omega
    have mem (t) := List.mem_of_getElem? (prog_at d _ 1 _ (lt t))
    refine (opCheck info bd o hb lim (fun _ => data _) r mem).iff ?_
    intro t
    rw [Query.answer,if_neg (nz _)]
    exact at_spec _ _ _ _ (ne _) (lt t)
  intro U a gt
  refine (known _ False).iff ?_
  intro t
  have out : ((prog d (req (f (a t))).h 1).map
      (operation b G (req (f (a t))).h (req (f (a t))).k (req (f (a t))).leaf
        (req (f (a t))).fn))[(req (f (a t))).i-1]? = none :=
    List.getElem?_eq_none (by rw [List.length_map,plen_eq]; have := gt t; omega)
  simp only [Query.answer,if_neg (nz _),testQ,if_neg (ne _),out,reduceCtorEq,
    false_and,exists_false]

lemma decision (Γ : Ctx D A) (d : ℕ) (o : InL (graph G)) (hb : 0 < b) (lim : Limited G b) :
    Dec Γ (fun t => problem d b G (Γ.x t)) := by
  have head : Dec Γ (fun t => Header (Γ.x t)) := by
    apply (num Γ 7).all
    intro T Y _ Δ f l i hi _
    exact (((source Γ).lift l).tail hi).ok
  refine (head.guard (fun t => (parse (Γ.x t)).ready (Γ.x t).length ∧
    (parse (Γ.x t)).dataOK ∧ (parse (Γ.x t)).answer d b G) ?_).iff ?_
  · intro T f he
    have h := parseInfo (Γ.pull f) he
    apply h.ready.guard
    intro U a ready
    have l := via (Γ.pull f) a
    have H := h.lift l
    apply (H.valid ready).guard
    intro V g data
    have link := via ((Γ.pull f).pull a) g
    have I := H.lift link
    apply (I.height.eq (num _ 0).wide).branch
    · intro W e zero
      exact zeroCheck (I.lift (via _ e)) zero d b G
    intro W e nz
    have J := I.lift (via _ e)
    exact posCheck d J (bounds J (fun t => ready (g (e t))) nz) o hb lim
      (fun t => data (e t)) nz
  · intro t
    refine ⟨?_,complete d b G (Γ.x t)⟩
    rintro ⟨h,_,e,a⟩
    exact (congrArg (problem d b G) (header_wire _ h)).mpr (sound _ _ _ _ e a)

lemma solve (d b : ℕ) (G : Gate) (hb : 0 < b) (o : InL (graph G)) (lim : Limited G b) :
    InL (problem d b G) := by
  let Γ : Ctx Inputs ℕ := ⟨Subtype.val,fun t => t.property,fun _ => 0,smallConst _ _⟩
  obtain ⟨n,h⟩ := decision Γ d o hb lim
  exact compile (n+1) _ (Γ.env n) (fun _ => rfl) (fun _ => rfl)
    (fun t => truth (problem d b G t.val)) (fun _ => decide_eq_true_iff) (h n le_rfl)

end Space
end
end Track

theorem OMA.solution : OMA.R_tree_evaluation_in_l_R1.H3 := by
  intro d b c G _ hb graph bound
  exact Track.Space.solve d b G hb graph (fun k j w a t => (bound k j w a t).2)

