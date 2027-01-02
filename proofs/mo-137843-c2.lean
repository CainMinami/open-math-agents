import OMAStatements.S_mo_137843_c2

namespace OMA.S_mo_137843_c2

variable {n m : ℕ} {D : Type} {r : D → D → Prop}

/- 处理量词时只须避开其余 n - 1 个变量的像，可重用原来的名字。 -/
theorem rename_exists (h : n ≤ m) (σ : Fin n → Fin m) (a : F n) :
    ∃ b, Rename σ a b := by
  induction a generalizing σ with
  | rel x y => exact ⟨_, .rel x y⟩
  | bot => exact ⟨_, .bot⟩
  | imp a b ha hb =>
    obtain ⟨c, hc⟩ := ha σ
    obtain ⟨d, hd⟩ := hb σ
    exact ⟨_, .imp hc hd⟩
  | all x a ha =>
    obtain ⟨z, hz⟩ : ∃ z, ∀ y, y ≠ x → σ y ≠ z := by
      by_contra! hc
      have := Fintype.card_le_of_surjective (fun y : {y // y ≠ x} => σ y) fun z => by simpa using hc z
      simp at this
      have := x.pos
      omega
    obtain ⟨b, hb⟩ := ha (Function.update σ x z)
    exact ⟨_, .all hz hb⟩

theorem Rename.holds {σ : Fin n → Fin m} {a : F n} {b : F m}
    (h : Rename σ a b) (r : D → D → Prop) (e : Fin m → D) :
    Holds r e b ↔ Holds r (e ∘ σ) a := by
  induction h generalizing e with
  | rel => rfl
  | bot => rfl
  | imp _ _ ih ik => simp only [Holds, ih, ik]
  | @all σ a b x z fresh _ ih =>
    refine forall_congr' fun d => (ih _).trans (iff_of_eq (congrArg (Holds r · a) (funext fun y => ?_)))
    obtain rfl | hy := eq_or_ne y x <;> simp [*]

/- 可靠性。用同一结构中逐行的赋值解释一张表。 -/
def Signed (s : Bool) (p : Prop) : Prop := if s then p else ¬p

def Fits (r : D → D → Prop) (E : ℕ → Fin n → D) (t : List (Row n)) : Prop :=
  ∀ ⦃i b s a⦄, t[i]? = some (b, s, a) →
    Signed s (Holds r (E i) a) ∧
    ∀ ⦃x j y⦄, b.link x = some (j, y) → j < i ∧ E i x = E j y

def CanAdd (r : D → D → Prop) (E : ℕ → Fin n → D)
    (t : List (Row n)) (p : Row n) : Prop :=
  ∃ d : Fin n → D, Signed p.2.1 (Holds r d p.2.2) ∧
    ∀ ⦃x j y⦄, p.1.link x = some (j, y) → j < t.length ∧ d x = E j y

variable {t u : List (Row n)} {E : ℕ → Fin n → D} {i j : ℕ}
  {s : Bool} {a b : F n} {p q : Row n} {Γ : Set (F n)}

theorem idx_lt (h : t[i]? = some p) : i < t.length := (List.getElem?_eq_some_iff.mp h).1

theorem Entry.lt (h : Entry t i s a) : i < t.length := idx_lt h.choose_spec

theorem Fits.read (h : Fits r E t) (ha : Entry t i s a) :
    Signed s (Holds r (E i) a) := (h ha.choose_spec).1

theorem Fits.agree (h : Fits r E t) {v w} (hl : Joined t v w) :
    E v.1 v.2 = E w.1 w.2 := by
  induction hl with
  | refl => rfl
  | edge hi hv => exact ((h hi).2 hv).2
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Fits.extend (h : Fits r E t) (ht : 0 < t.length) (hp : CanAdd r E t p) :
    ∃ E', E' 0 = E 0 ∧ Fits r E' (t ++ [p]) := by
  obtain ⟨d, hd, hl⟩ := hp
  refine ⟨Function.update E t.length d, Function.update_of_ne ht.ne d E, fun i b s a hi => ?_⟩
  have il : i < t.length + 1 := by simpa using idx_lt hi
  obtain hi' | rfl := Nat.lt_succ_iff_lt_or_eq.mp il
  · rw [List.getElem?_append_left hi'] at hi
    rw [Function.update_of_ne hi'.ne]
    refine ⟨(h hi).1, fun x j y hj => ?_⟩
    obtain ⟨hj', eq⟩ := (h hi).2 hj
    rw [Function.update_of_ne (hj'.trans hi').ne]
    exact ⟨hj', eq⟩
  · rw [List.getElem?_concat_length] at hi
    cases hi
    rw [Function.update_self]
    refine ⟨hd, fun x j y hj => ?_⟩
    obtain ⟨hj', eq⟩ := hl hj
    rw [Function.update_of_ne hj'.ne]
    exact ⟨hj', eq⟩

theorem add_copy (hi : i < t.length) (ha : Signed s (Holds r (E i) a)) :
    CanAdd r E t (.copy i, s, a) :=
  ⟨E i, ha, fun x j y he => by cases he; exact ⟨hi, rfl⟩⟩

theorem Expand.sound (h : Fits r E t) (ex : Expand t p q) :
    CanAdd r E t p ∨ CanAdd r E t q := by
  cases ex with
  | @posImp i a b hi =>
    by_cases ha : Holds r (E i) a
    · exact .inr (add_copy hi.lt (h.read hi ha))
    · exact .inl (add_copy hi.lt ha)
  | negLeft hi => exact .inl (add_copy hi.lt (Classical.not_imp.mp (h.read hi)).1)
  | negRight hi => exact .inl (add_copy hi.lt (Classical.not_imp.mp (h.read hi)).2)
  | @posAll i x a j y hi hj =>
    refine .inl ⟨_, h.read hi (E j y), fun z k w he => ?_⟩
    simp only [Back.link, Function.update_apply] at he ⊢
    split_ifs at he ⊢ <;> cases he
    exacts [⟨hj, rfl⟩, ⟨hi.lt, rfl⟩]
  | negAll hi =>
    obtain ⟨d, hd⟩ := not_forall.mp (h.read hi)
    refine .inl ⟨_, hd, fun z k w he => ?_⟩
    simp only [Back.link, Function.update_apply] at he ⊢
    split_ifs at he ⊢
    cases he
    exact ⟨hi.lt, rfl⟩

theorem Closed.sound {l : List (F n)} (hc : Closed t l) (ht : 0 < t.length)
    (h : Fits r E t) (hl : ∀ a ∈ l, Holds r (E 0) a) : False := by
  induction hc generalizing E with
  | falsum hi => exact h.read hi
  | clash hi hj hx hy =>
    have pos : r _ _ := h.read hi
    rw [h.agree hx, h.agree hy] at pos
    exact h.read hj pos
  | premise ht' _ ih =>
    obtain ⟨E', h0, h'⟩ := h.extend ht (add_copy (s := true) ht' (hl _ (.head _)))
    exact ih (by simp) h' fun b hb => h0 ▸ hl b (by simp [hb])
  | split ex _ _ ih ik =>
    obtain hp | hp := ex.sound h <;> obtain ⟨E', h0, h'⟩ := h.extend ht hp
    · exact ih (by simp) h' fun b hb => h0 ▸ hl b (by simp [hb])
    · exact ik (by simp) h' fun b hb => h0 ▸ hl b (by simp [hb])

theorem tab_sound {l : List (F n)} (hc : Closed [(.start, false, a)] l)
    (r : D → D → Prop) (e : Fin n → D) : Holds r e (l.foldr F.imp a) := by
  suffices (∀ b ∈ l, Holds r e b) → Holds r e a by
    clear hc
    induction l with
    | nil => exact this (by simp)
    | cons b l ih => exact fun hb => ih fun hl => this (List.forall_mem_cons.mpr ⟨hb, hl⟩)
  intro hl
  by_contra hn
  refine hc.sound (by simp) (E := fun _ => e) (fun i b s c hi => ?_) hl
  cases i <;> cases hi
  exact ⟨hn, nofun⟩

theorem Derives.sound (h : Derives Γ a) : Entails Γ a := by
  intro D _ r e hΓ
  induction h with
  | hyp ha => exact hΓ _ ha
  | mp _ _ ih ik => exact ih ik
  | spec y hr =>
    intro ha
    rw [hr.holds r e, Function.comp_update]
    exact ha _
  | tab hc => exact tab_sound hc r e

/- 完备性。开放性只排除有限的闭表证明，Γ 本身可以无限。 -/
def Refuted (Γ : Set (F n)) (t : List (Row n)) : Prop :=
  ∃ l, Closed t l ∧ ∀ b ∈ l, b ∈ Γ

def Live (Γ : Set (F n)) (t : List (Row n)) : Prop :=
  0 < t.length ∧ ¬Refuted Γ t

theorem init_live (hn : ¬Derives Γ a) : Live Γ [(.start, false, a)] := by
  refine ⟨by simp, fun ⟨l, hc, hl⟩ => hn ?_⟩
  have h := Derives.tab (Γ := Γ) hc
  clear hc
  induction l with
  | nil => exact h
  | cons b l ih => exact ih (fun c he => hl c (.tail _ he)) (.mp h (.hyp (hl b (.head _))))

theorem Live.assumeAtRoot (h : Live Γ t) (ha : a ∈ Γ) :
    Live Γ (t ++ [(.copy 0, true, a)]) :=
  ⟨by simp, fun ⟨_, hc, hl⟩ => h.2 ⟨_, .premise h.1 hc, List.forall_mem_cons.mpr ⟨ha, hl⟩⟩⟩

theorem Live.branch (h : Live Γ t) (he : Expand t p q) :
    Live Γ (t ++ [p]) ∨ Live Γ (t ++ [q]) := by
  by_cases hp : Refuted Γ (t ++ [p])
  · obtain ⟨l, hc, hl⟩ := hp
    exact .inr ⟨by simp, fun ⟨k, hd, hk⟩ => h.2 ⟨_, .split he hc hd, List.forall_mem_append.mpr ⟨hl, hk⟩⟩⟩
  · exact .inl ⟨by simp, hp⟩

theorem get_mono (h : t <+: u) (hi : t[i]? = some p) : u[i]? = some p := by
  obtain ⟨w, rfl⟩ := h
  exact (List.getElem?_append_left (idx_lt hi)).trans hi

theorem entry_mono (h : t <+: u) (hi : Entry t i s a) : Entry u i s a :=
  ⟨_, get_mono h hi.choose_spec⟩

theorem joined_mono (h : t <+: u) {v w} (hj : Joined t v w) : Joined u v w := by
  induction hj
  exacts [.refl _, .edge (get_mono h ‹_›) ‹_›, .symm ‹_›, .trans ‹_› ‹_›]

theorem expand_mono (h : t <+: u) (he : Expand t p q) : Expand u p q := by
  cases he <;> constructor <;> first | exact entry_mono h ‹_› | exact lt_of_lt_of_le ‹_› h.length_le

/- 将每个可能的请求排入无穷多个阶段。单步只在前件已出现时行动。 -/
abbrev Request (n : ℕ) := F n ⊕ (Row n × Row n)

def Meets (Γ : Set (F n)) (t u : List (Row n)) : Request n → Prop
  | .inl a => a ∈ Γ → (.copy 0, true, a) ∈ u
  | .inr (p, q) => Expand t p q → p ∈ u ∨ q ∈ u

theorem advance (h : Live Γ t) (z : Request n) :
    ∃ u, Live Γ u ∧ t <+: u ∧ Meets Γ t u z := by
  rcases z with a | ⟨p, q⟩
  · by_cases ha : a ∈ Γ
    · exact ⟨_, h.assumeAtRoot ha, ⟨_, rfl⟩, fun _ => by simp⟩
    · exact ⟨t, h, ⟨[], by simp⟩, (absurd · ha)⟩
  · by_cases he : Expand t p q
    · rcases h.branch he with hp | hq
      · exact ⟨_, hp, ⟨_, rfl⟩, fun _ => .inl (by simp)⟩
      · exact ⟨_, hq, ⟨_, rfl⟩, fun _ => .inr (by simp)⟩
    · exact ⟨t, h, ⟨[], by simp⟩, (absurd · he)⟩

structure Chain (Γ : Set (F n)) (a : F n) where
  stage : ℕ → List (Row n)
  first : stage 0 = [(.start, false, a)]
  live : ∀ k, Live Γ (stage k)
  grows : ∀ {k l}, k ≤ l → stage k <+: stage l
  fair : ∀ z : Request n, ∀ k : ℕ, ∃ l ≥ k, Meets Γ (stage l) (stage (l+1)) z

theorem chain_exists (h : ¬Derives Γ a) : Nonempty (Chain Γ a) := by
  have : Nonempty (Request n) := ⟨.inl .bot⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Request n)
  choose next hnext using fun k (t : {t // Live Γ t}) => advance t.2 (f (Nat.unpair k).1)
  let c : ℕ → {t // Live Γ t} :=
    fun k => k.rec ⟨_, init_live h⟩ fun k t => ⟨next k t, (hnext k t).1⟩
  have one := fun k => (hnext k (c k)).2
  refine ⟨⟨fun k => (c k).1, rfl, fun k => (c k).2,
    fun {k l} h => Nat.rel_of_forall_rel_succ_of_le (· <+: ·) (fun k => (one k).1) h, fun z k => ?_⟩⟩
  obtain ⟨i, rfl⟩ := hf z
  exact ⟨Nat.pair i k, Nat.right_le_pair .., by simpa using (one (Nat.pair i k)).2⟩

namespace Chain

variable (c : Chain Γ a) {k l : ℕ} {v w : ℕ × Fin n}

def Occurs (p : Row n) : Prop := ∃ k i : ℕ, (c.stage k)[i]? = some p

theorem assumeRow (hb : b ∈ Γ) : c.Occurs (.copy 0, true, b) :=
  let ⟨_, _, h⟩ := c.fair (.inl b) 0
  ⟨_, List.getElem?_of_mem (h hb)⟩

theorem fire (he : Expand (c.stage k) p q) : c.Occurs p ∨ c.Occurs q :=
  let ⟨_, hkl, hm⟩ := c.fair (.inr (p, q)) k
  (hm (expand_mono (c.grows hkl) he)).imp (⟨_, List.getElem?_of_mem ·⟩) (⟨_, List.getElem?_of_mem ·⟩)

theorem fireOne (he : Expand (c.stage k) p p) : c.Occurs p :=
  (c.fire he).elim id id

/- 等价类只在反模型中使用。每条有限的连接路径都已出现于某一阶段。 -/
def Related (v w : ℕ × Fin n) : Prop := ∃ k, Joined (c.stage k) v w

theorem compose {z : ℕ × Fin n} : c.Related v w → c.Related w z → c.Related v z :=
  fun ⟨k, h⟩ ⟨l, g⟩ => ⟨k + l, .trans (joined_mono (c.grows (by omega)) h)
    (joined_mono (c.grows (by omega)) g)⟩

def block (v : ℕ × Fin n) : Set (ℕ × Fin n) := {w | c.Related v w}

theorem same_block : c.block v = c.block w ↔ c.Related v w :=
  ⟨fun h => (Set.ext_iff.mp h w).2 ⟨0, .refl _⟩,
    fun ⟨k, h⟩ => Set.ext fun _ => ⟨c.compose ⟨k, .symm h⟩, c.compose ⟨k, h⟩⟩⟩

/-- 有变量时取所有已出现的等价类。零变量时空集也能提供非空论域。 -/
def Dom := {d : Set (ℕ × Fin n) // ∀ _ : Fin n, ∃ (l j : ℕ) (y : Fin n),
  j < (c.stage l).length ∧ c.block (j, y) = d}

def env (hi : i < (c.stage k).length) (x : Fin n) : c.Dom :=
  ⟨c.block (i, x), fun _ => ⟨k, i, x, hi, rfl⟩⟩

theorem inhabitedDom : Nonempty c.Dom :=
  (isEmpty_or_nonempty (Fin n)).elim (fun _ => ⟨⟨∅, isEmptyElim⟩⟩) fun ⟨x⟩ => ⟨c.env (c.live 0).1 x⟩

theorem env_eq {hi : i < (c.stage k).length} {hj : j < (c.stage l).length}
    {x y : Fin n} : c.env hi x = c.env hj y ↔ c.Related (i, x) (j, y) :=
  Subtype.ext_iff.trans c.same_block

theorem linked {z : Back n} {x y : Fin n} (hr : (c.stage k)[i]? = some (z, s, b))
    (hj : j < (c.stage l).length) (hl : z.link x = some (j, y)) :
    c.env (idx_lt hr) x = c.env hj y :=
  c.env_eq.mpr ⟨k, .edge hr hl⟩

def Fact (s : Bool) (b : F n) (e : Fin n → c.Dom) : Prop :=
  ∃ (k i : ℕ) (h : Entry (c.stage k) i s b), c.env h.lt = e

theorem copied (hi : i < (c.stage k).length) (hp : c.Occurs (.copy i, s, b)) :
    c.Fact s b (c.env hi) :=
  let ⟨l, j, hj⟩ := hp
  ⟨l, j, ⟨_, hj⟩, funext fun _ => c.linked hj hi rfl⟩

theorem used {x y : Fin n} (hi : i < (c.stage k).length) (hj : j < (c.stage l).length)
    (hp : c.Occurs (.use i x j y, true, b)) :
    c.Fact true b (Function.update (c.env hi) x (c.env hj y)) := by
  obtain ⟨m, u, hu⟩ := hp
  refine ⟨m, u, ⟨_, hu⟩, funext fun z => ?_⟩
  rw [Function.update_apply]
  split_ifs with h <;> exact c.linked hu _ (by simp [Back.link, h])

theorem freed {x : Fin n} (hi : i < (c.stage k).length)
    (hp : c.Occurs (.free i x, false, b)) :
    ∃ d, c.Fact false b (Function.update (c.env hi) x d) := by
  obtain ⟨l, j, hj⟩ := hp
  refine ⟨c.env (idx_lt hj) x, l, j, ⟨_, hj⟩, funext fun z => ?_⟩
  rw [Function.update_apply]
  split_ifs with h
  exacts [by rw [h], c.linked hj hi (by simp [Back.link, h])]

def relation (d e : c.Dom) : Prop :=
  ∃ (x y : Fin n) (f : Fin n → c.Dom), c.Fact true (.rel x y) f ∧ f x = d ∧ f y = e

theorem no_clash {x y : Fin n} (h : Entry (c.stage k) i false (.rel x y)) :
    ¬c.relation (c.env h.lt x) (c.env h.lt y) := by
  rintro ⟨u, v, _, ⟨l, j, g, rfl⟩, hx, hy⟩
  obtain ⟨m, hm⟩ := c.env_eq.mp hx
  obtain ⟨p, hp⟩ := c.env_eq.mp hy
  exact (c.live (k + l + m + p)).2 ⟨[], .clash (entry_mono (c.grows (by omega)) g)
    (entry_mono (c.grows (by omega)) h) (joined_mono (c.grows (by omega)) hm)
    (joined_mono (c.grows (by omega)) hp), by simp⟩

/- 真值引理同时处理两种符号。全称正例遍历每个已有变量位置，
   全称反例只需要去掉 x 的连接，其余变量的赋值保持不变。 -/
theorem truth {e : Fin n → c.Dom} (hf : c.Fact s b e) :
    Signed s (Holds c.relation e b) := by
  induction b generalizing s e <;> obtain ⟨k, i, hi, rfl⟩ := hf <;> cases s
  · exact c.no_clash hi
  · exact ⟨_, _, _, ⟨k, i, hi, rfl⟩, rfl, rfl⟩
  · exact id
  · exact (c.live k).2 ⟨[], .falsum hi, by simp⟩
  · rename_i hb hd
    exact fun h => hd (c.copied hi.lt (c.fireOne (.negRight hi)))
      (h (hb (c.copied hi.lt (c.fireOne (.negLeft hi)))))
  · rename_i hb hd
    rcases c.fire (.posImp hi) with h | h
    exacts [fun p => absurd p (hb (c.copied hi.lt h)), fun _ => hd (c.copied hi.lt h)]
  · rename_i ih
    obtain ⟨d, h⟩ := c.freed hi.lt (c.fireOne (.negAll hi))
    exact fun g => ih h (g d)
  · rename_i x _ ih
    intro d
    obtain ⟨l, j, y, hj, eq⟩ := d.property x
    obtain rfl : c.env hj y = d := Subtype.ext eq
    exact ih (c.used hi.lt hj (c.fireOne (.posAll y (entry_mono (c.grows (le_max_left k l)) hi)
      (lt_of_lt_of_le hj (c.grows (le_max_right k l)).length_le))))

end Chain

theorem complete (h : Entails Γ a) : Derives Γ a := by
  by_contra hn
  obtain ⟨c⟩ := chain_exists hn
  have hi : Entry (c.stage 0) 0 false a := c.first ▸ ⟨.start, rfl⟩
  exact c.truth (s := false) ⟨0, 0, hi, rfl⟩
    (h _ c.inhabitedDom _ _ fun b hb => c.truth (c.copied hi.lt (c.assumeRow hb)))

theorem correct : Derives Γ a ↔ Entails Γ a := ⟨Derives.sound, complete⟩

theorem deduction : Derives (insert a Γ) b ↔ Derives Γ (.imp a b) := by
  simp only [correct, Entails, Holds, Set.forall_mem_insert, and_imp]
  exact forall₄_congr fun _ _ _ _ => imp.swap

end OMA.S_mo_137843_c2

open OMA.S_mo_137843_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_137843_c2.main := by
  refine fun n => ⟨fun Γ a => ⟨correct, fun b => deduction⟩, fun m h σ => ?_⟩
  choose S hS using rename_exists h σ
  refine ⟨S, hS, fun D r e a => (hS a).holds r e, fun Γ a ha => complete fun D hD r e hi => ?_⟩
  exact ((hS a).holds r e).mpr
    (ha.sound D hD _ _ fun b hb => ((hS b).holds r e).mp (hi _ ⟨b, hb, rfl⟩))
