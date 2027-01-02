import OMAStatements.S_mo_436781_c2

/-!
本证明把排中律作为命题前提传入，仅在 getTests 使用可数选择。
对 OMA.solution 的公理检查结果为 [propext, Quot.sound]。
-/

namespace OMA.S_mo_436781_c2

variable {X : Type} {d : ℕ → ℕ → X → X → Prop}

def ball (d : ℕ → ℕ → X → X → Prop) (n : ℕ) (p : X) : Set X := {q | d n 1 p q}

theorem ballOpen (h : DyadicMetric d) (n : ℕ) (p : X) : OpenSet d (ball d n p) := by
  intro q hq
  obtain ⟨m, j, e, hj⟩ := h.rounded n 1 p q hq
  refine ⟨n + m, ?_⟩
  intro r hr
  apply (h.scale n 1 m p r).mpr
  rw [← e]
  exact h.triangle _ _ _ _ _ _ hj hr

theorem twice (h : DyadicMetric d) {n : ℕ} {p q r : X}
    (hp : d (n+1) 1 p q) (hq : d (n+1) 1 q r) : d n 1 p r :=
  (h.scale n 1 1 p r).mpr (h.triangle _ _ _ _ _ _ hp hq)

theorem smaller (h : DyadicMetric d) {n m : ℕ} (le : n ≤ m) {p q : X}
    (hp : d m 1 p q) : d n 1 p q := by
  induction le with
  | refl => exact hp
  | step _ ih => exact ih (twice h hp (h.diag _ _))

def ClosedSet (d : ℕ → ℕ → X → X → Prop) (S : Set X) : Prop :=
  OpenSet d {p | p ∉ S}

theorem openUnion {U V : Set X} (hu : OpenSet d U) (hv : OpenSet d V) :
    OpenSet d {p | p ∈ U ∨ p ∈ V} := by
  intro p hp
  rcases hp with a | b
  · obtain ⟨n, h⟩ := hu p a
    exact ⟨n, fun q hq => Or.inl (h q hq)⟩
  · obtain ⟨n, h⟩ := hv p b
    exact ⟨n, fun q hq => Or.inr (h q hq)⟩

theorem closedCompact (em : ∀ P : Prop, P ∨ ¬ P) (cx : Compact d Set.univ)
    {S : Set X} (hs : ClosedSet d S) : Compact d S := by
  intro I U hu cov
  let V : Option I → Set X
    | none => {p | p ∉ S}
    | some i => U i
  have vo : ∀ i, OpenSet d (V i) := by
    intro i
    cases i with
    | none => exact hs
    | some i => exact hu i
  have vc : ∀ p ∈ (Set.univ : Set X), ∃ i, p ∈ V i := by
    intro p _
    rcases em (p ∈ S) with a | b
    · obtain ⟨i, hi⟩ := cov p a
      exact ⟨some i, hi⟩
    · exact ⟨none, b⟩
  obtain ⟨l, hl⟩ := cx _ V vo vc
  refine ⟨l.filterMap id, ?_⟩
  intro p hp
  obtain ⟨i, hi, hpi⟩ := hl p (Set.mem_univ p)
  cases i with
  | none => exact False.elim (hpi hp)
  | some i => exact ⟨i, List.mem_filterMap.mpr ⟨some i, hi, rfl⟩, hpi⟩

theorem finiteBound (l : List ℕ) : ∃ n, ∀ i ∈ l, i ≤ n := by
  induction l with
  | nil =>
    refine ⟨0, ?_⟩
    intro i hi
    cases hi
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max a n, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e | h
    · exact e ▸ Nat.le_max_left a n
    · exact Nat.le_trans (hn i h) (Nat.le_max_right a n)

def thick (d : ℕ → ℕ → X → X → Prop) (S : Set X) (n : ℕ) : Set X :=
  {p | ∃ a ∈ S, d n 1 a p}

theorem thickOpen (h : DyadicMetric d) (S : Set X) (n : ℕ) : OpenSet d (thick d S n) := by
  rintro p ⟨a, ha, hp⟩
  obtain ⟨m, hm⟩ := ballOpen h n a p hp
  exact ⟨m, fun q hq => ⟨a, ha, hm q hq⟩⟩

/- 在开集内紧集周围找一个统一可用的半径。先用半径减半的球作开覆盖。 -/
theorem uniformRadius (h : DyadicMetric d) {S U : Set X} (cs : Compact d S)
    (hu : OpenSet d U) (sub : S ⊆ U) :
    ∃ n, ∀ p ∈ S, ∀ q, d n 1 p q → q ∈ U := by
  let centers (n : ℕ) : Set X := {a | ∀ q, d n 1 a q → q ∈ U}
  let W (n : ℕ) := thick d (centers n) (n+1)
  have cov : ∀ p ∈ S, ∃ n, p ∈ W n := by
    intro p hp
    obtain ⟨n, hn⟩ := hu p (sub hp)
    exact ⟨n, p, hn, h.diag _ _⟩
  obtain ⟨l, hl⟩ := cs ℕ W (fun n => thickOpen h _ _) cov
  obtain ⟨N, hN⟩ := finiteBound l
  refine ⟨N + 1, ?_⟩
  intro p hp q hq
  obtain ⟨n, hn, a, ha, hap⟩ := hl p hp
  exact ha q (twice h hap (smaller h (Nat.succ_le_succ (hN n hn)) hq))

theorem compactClosed (h : DyadicMetric d) {S : Set X} (cs : Compact d S) :
    ClosedSet d S := by
  intro p hp
  have ho : OpenSet d {q | q ≠ p} := by
    intro q hq
    obtain ⟨n, hn⟩ := h.sep q p hq
    refine ⟨n, ?_⟩
    intro r hr e
    exact hn (e ▸ hr)
  have sub : S ⊆ {q | q ≠ p} := by
    intro q hq e
    exact hp (e ▸ hq)
  obtain ⟨n, hn⟩ := uniformRadius h cs ho sub
  exact ⟨n, fun q hq sq => hn q sq p (h.symm _ _ _ _ hq) rfl⟩

theorem separate (h : DyadicMetric d) {S U : Set X} (cs : Compact d S)
    (hu : OpenSet d U) (sub : S ⊆ U) :
    ∃ A B : Set X, OpenSet d A ∧ OpenSet d B ∧ S ⊆ A ∧
      (∀ p, p ∉ U → p ∈ B) ∧ ∀ p, p ∈ A → p ∈ B → False := by
  obtain ⟨n, hn⟩ := uniformRadius h cs hu sub
  refine ⟨thick d S (n+1), thick d {p | p ∉ U} (n+1), thickOpen h _ _, thickOpen h _ _,
    fun p hp => ⟨p, hp, h.diag _ _⟩, fun p hp => ⟨p, hp, h.diag _ _⟩, ?_⟩
  rintro p ⟨a, ha, hap⟩ ⟨b, hb, hbp⟩
  exact hb (hn a ha b (twice h hap (h.symm _ _ _ _ hbp)))

/- Brouwer 约化。只记录哪些点仍被允许，不在每一步选取子连续统。 -/
variable {x y : X}

def Feasible (d : ℕ → ℕ → X → X → Prop) (x y : X) (S : Set X) : Prop :=
  ∃ L : Set X, L ⊆ S ∧ Joins d x y L

def cut (d : ℕ → ℕ → X → X → Prop) (x y : X) (U S : Set X) : Set X :=
  {p | p ∈ S ∧ (Feasible d x y {q | q ∈ S ∧ q ∉ U} → p ∉ U)}

theorem closedDiff (em : ∀ P : Prop, P ∨ ¬ P) {S U : Set X}
    (hs : ClosedSet d S) (hu : OpenSet d U) : ClosedSet d {p | p ∈ S ∧ p ∉ U} := by
  intro p hp
  rcases em (p ∈ U) with a | b
  · obtain ⟨n, hn⟩ := hu p a
    exact ⟨n, fun q hq h => h.2 (hn q hq)⟩
  · obtain ⟨n, hn⟩ := hs p (fun h => hp ⟨h, b⟩)
    exact ⟨n, fun q hq h => hn q hq h.1⟩

theorem cutGood (em : ∀ P : Prop, P ∨ ¬ P) {S U : Set X} (hu : OpenSet d U)
    (hs : ClosedSet d S) (fs : Feasible d x y S) :
    ClosedSet d (cut d x y U S) ∧ Feasible d x y (cut d x y U S) := by
  rcases em (Feasible d x y {q | q ∈ S ∧ q ∉ U}) with yes | no
  · have e : cut d x y U S = {q | q ∈ S ∧ q ∉ U} := by
      apply Set.ext
      intro q
      exact ⟨fun a => ⟨a.1, a.2 yes⟩, fun a => ⟨a.1, fun _ => a.2⟩⟩
    rw [e]
    exact ⟨closedDiff em hs hu, yes⟩
  · have e : cut d x y U S = S := by
      apply Set.ext
      intro q
      exact ⟨fun a => a.1, fun a => ⟨a, fun h => False.elim (no h)⟩⟩
    rw [e]
    exact ⟨hs, fs⟩

def sweep (d : ℕ → ℕ → X → X → Prop) (x y : X) (l : List (Set X)) (S : Set X) : Set X :=
  l.foldr (cut d x y) S

theorem sweepSub (d : ℕ → ℕ → X → X → Prop) (x y : X) (l : List (Set X)) (S : Set X) :
    sweep d x y l S ⊆ S := by
  induction l with
  | nil => exact fun _ h => h
  | cons U l ih =>
    intro p hp
    exact ih (show p ∈ cut d x y U (sweep d x y l S) from hp).1

theorem sweepGood (em : ∀ P : Prop, P ∨ ¬ P) {S : Set X} (l : List (Set X))
    (ho : ∀ U ∈ l, OpenSet d U) (hs : ClosedSet d S) (fs : Feasible d x y S) :
    ClosedSet d (sweep d x y l S) ∧ Feasible d x y (sweep d x y l S) := by
  induction l with
  | nil => exact ⟨hs, fs⟩
  | cons U l ih =>
    obtain ⟨c, f⟩ := ih (fun V hv => ho V (List.mem_cons.mpr (Or.inr hv)))
    exact cutGood em (ho U (List.mem_cons.mpr (Or.inl rfl))) c f

/- 若一个球仍与剩余集合相交，所有剩余的候选子连续统都必须碰到这个球。 -/
theorem sweepHit (em : ∀ P : Prop, P ∨ ¬ P) {S L U : Set X} {p : X}
    (l : List (Set X)) (hu : U ∈ l) (hp : p ∈ sweep d x y l S) (pu : p ∈ U)
    (sub : L ⊆ sweep d x y l S) (jl : Joins d x y L) : ∃ q ∈ L, q ∈ U := by
  induction l with
  | nil => cases hu
  | cons V l ih =>
    change p ∈ cut d x y V (sweep d x y l S) at hp
    change L ⊆ cut d x y V (sweep d x y l S) at sub
    rcases List.mem_cons.mp hu with e | hl
    · subst V
      rcases em (∃ q ∈ L, q ∈ U) with hit | miss
      · exact hit
      · exact False.elim (hp.2 ⟨L, fun q hq =>
          ⟨(sub hq).1, fun a => miss ⟨q, hq, a⟩⟩, jl⟩ pu)
    · exact ih hl hp.1 (fun _ hq => (sub hq).1)

/- 唯一一次可数选择。对每个尺度，选择覆盖全空间的一个有限球表。 -/
theorem getTests (cc : CountableChoice) (h : DyadicMetric d) (cx : Compact d Set.univ) :
    ∃ tests : ℕ → List (Set X), (∀ n, ∀ U ∈ tests n, OpenSet d U) ∧
      ∀ (W : Set X), OpenSet d W → ∀ p ∈ W, ∃ n, ∃ U ∈ tests n, p ∈ U ∧ U ⊆ W := by
  let covers (n : ℕ) (l : List X) := ∀ p : X, ∃ a ∈ l, d (n+1) 1 a p
  have ex : ∀ n, ∃ l, covers n l := by
    intro n
    obtain ⟨l, hl⟩ := cx X (ball d (n+1)) (ballOpen h _) (fun p _ => ⟨p, h.diag _ _⟩)
    exact ⟨l, fun p => hl p (Set.mem_univ p)⟩
  obtain ⟨nets, hn⟩ := cc (List X) covers ex
  refine ⟨fun n => (nets n).map (ball d (n+1)), ?_, ?_⟩
  · intro n U hu
    obtain ⟨a, _, e⟩ := List.mem_map.mp hu
    subst U
    exact ballOpen h _ _
  · intro W hw p hp
    obtain ⟨n, nw⟩ := hw p hp
    obtain ⟨a, ha, hap⟩ := hn n p
    exact ⟨n, ball d (n+1) a, List.mem_map.mpr ⟨a, ha, rfl⟩, hap,
      fun q hq => nw q (twice h (h.symm _ _ _ _ hap) hq)⟩

def coreSet (F : ℕ → Set X) : Set X := {p | ∀ n, p ∈ F n}

theorem missing (em : ∀ P : Prop, P ∨ ¬ P) {F : ℕ → Set X} {p : X}
    (hp : p ∉ coreSet F) : ∃ n, p ∉ F n := by
  rcases em (∃ n, p ∉ F n) with yes | no
  · exact yes
  · apply False.elim
    apply hp
    intro n
    rcases em (p ∈ F n) with a | b
    · exact a
    · exact False.elim (no ⟨n, b⟩)

theorem coreClosed (em : ∀ P : Prop, P ∨ ¬ P) {F : ℕ → Set X}
    (cl : ∀ n, ClosedSet d (F n)) : ClosedSet d (coreSet F) := by
  intro p hp
  obtain ⟨n, hn⟩ := missing em hp
  obtain ⟨m, hm⟩ := cl n p hn
  exact ⟨m, fun q hq h => hm q hq (h n)⟩

/- 递减闭集列的交落在开集 W 中，则某个有限阶段已经落在 W 中。 -/
theorem eventuallyInside (em : ∀ P : Prop, P ∨ ¬ P) (cx : Compact d Set.univ)
    {F : ℕ → Set X} (cl : ∀ n, ClosedSet d (F n)) (dec : ∀ i j, i ≤ j → F j ⊆ F i)
    {W : Set X} (hw : OpenSet d W) (sub : coreSet F ⊆ W) : ∃ n, F n ⊆ W := by
  let U (n : ℕ) : Set X := {p | p ∉ F n ∨ p ∈ W}
  have ho : ∀ n, OpenSet d (U n) := fun n => openUnion (cl n) hw
  have cov : ∀ p ∈ (Set.univ : Set X), ∃ n, p ∈ U n := by
    intro p _
    rcases em (p ∈ coreSet F) with a | b
    · exact ⟨0, Or.inr (sub a)⟩
    · obtain ⟨n, hn⟩ := missing em b
      exact ⟨n, Or.inl hn⟩
  obtain ⟨l, hl⟩ := cx ℕ U ho cov
  obtain ⟨N, hN⟩ := finiteBound l
  refine ⟨N, ?_⟩
  intro p hp
  obtain ⟨i, hi, hpi⟩ := hl p (Set.mem_univ p)
  rcases hpi with a | b
  · exact False.elim (a (dec i N (hN i hi) hp))
  · exact b

def Persists (d : ℕ → ℕ → X → X → Prop) (x y : X) (F : ℕ → Set X) : Prop :=
  ∀ W : Set X, OpenSet d W → ∀ p ∈ coreSet F, p ∈ W →
    ∃ n, ∀ L : Set X, L ⊆ F n → Joins d x y L → ∃ q ∈ L, q ∈ W

/- 不能假定各阶段的剩余集合连通。若交被分开，先将两部分放入不交的
   环境开集，再取一个足够晚的阶段。该阶段的任一候选子连续统既落在
   两开集的并中，又必须同时碰到两者，矛盾。 -/
theorem coreConnected (em : ∀ P : Prop, P ∨ ¬ P) (h : DyadicMetric d)
    (cx : Compact d Set.univ) {F : ℕ → Set X} (cl : ∀ n, ClosedSet d (F n))
    (dec : ∀ i j, i ≤ j → F j ⊆ F i) (fe : ∀ n, Feasible d x y (F n))
    (hits : Persists d x y F) (hx : x ∈ coreSet F) : Connected d (coreSet F) := by
  refine ⟨⟨x, hx⟩, ?_⟩
  rintro U V hu hv cov ⟨p, pk, pu⟩ ⟨q, qk, qv⟩
  rcases em (∃ r ∈ coreSet F, r ∈ U ∧ r ∈ V) with yes | no
  · exact yes
  have split : ∀ a ∈ coreSet F, a ∈ U → a ∉ V :=
    fun a ak au av => no ⟨a, ak, au, av⟩
  let S : Set X := {a | a ∈ coreSet F ∧ a ∉ V}
  have cs : Compact d S := closedCompact em cx (closedDiff em (coreClosed em cl) hv)
  have su : S ⊆ U := by
    intro a ha
    exact (cov a ha.1).elim id (fun av => False.elim (ha.2 av))
  obtain ⟨A, B, ha, hb, sa, ub, dis⟩ := separate h cs hu su
  have cover : coreSet F ⊆ {a | a ∈ A ∨ a ∈ B} := by
    intro a ak
    rcases em (a ∈ U) with au | na
    · exact Or.inl (sa ⟨ak, split a ak au⟩)
    · exact Or.inr (ub a na)
  obtain ⟨i, hi⟩ := eventuallyInside em cx cl dec (openUnion ha hb) cover
  obtain ⟨j, hj⟩ := hits A ha p pk (sa ⟨pk, split p pk pu⟩)
  obtain ⟨k, hk⟩ := hits B hb q qk (ub q (fun qu => split q qk qu qv))
  let N := max i (max j k)
  obtain ⟨L, sl, jl⟩ := fe N
  have lin : ∀ n, n ≤ N → L ⊆ F n := fun n le _ a => dec n N le (sl a)
  have la := hj L (lin j (Nat.le_trans (Nat.le_max_left j k) (Nat.le_max_right i _))) jl
  have lb := hk L (lin k (Nat.le_trans (Nat.le_max_right j k) (Nat.le_max_right i _))) jl
  obtain ⟨a, _, aa, ab⟩ := jl.2.2.2.2 A B ha hb
    (fun _ al => hi (lin i (Nat.le_max_left i _) al)) la lb
  exact False.elim (dis a aa ab)

theorem coreMinimal (em : ∀ P : Prop, P ∨ ¬ P) (h : DyadicMetric d)
    {F : ℕ → Set X} (hits : Persists d x y F) {L : Set X}
    (sub : L ⊆ coreSet F) (jl : Joins d x y L) : coreSet F ⊆ L := by
  intro p hp
  rcases em (p ∈ L) with a | b
  · exact a
  · obtain ⟨n, hn⟩ := hits {q | q ∉ L} (compactClosed h jl.2.2.1) p hp b
    obtain ⟨q, ql, nq⟩ := hn L (fun _ hq => sub hq n) jl
    exact False.elim (nq ql)

end OMA.S_mo_436781_c2

open OMA.S_mo_436781_c2

theorem OMA.solution : type_of% @OMA.S_mo_436781_c2.main := by
  intro em cc X d h cx con x y
  obtain ⟨tests, ot, basis⟩ := getTests cc h cx
  let F : ℕ → Set X := Nat.rec Set.univ (fun n S => sweep d x y (tests n) S)
  have good : ∀ n, ClosedSet d (F n) ∧ Feasible d x y (F n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun p hp => False.elim (hp (Set.mem_univ p)),
        Set.univ, fun _ a => a, Set.mem_univ x, Set.mem_univ y, cx, con⟩
    | succ n ih => exact sweepGood em (tests n) (ot n) ih.1 ih.2
  have dec : ∀ i j, i ≤ j → F j ⊆ F i := by
    intro i j le
    induction le with
    | refl => exact fun _ a => a
    | @step j _ ih =>
      exact fun _ a => ih (sweepSub d x y (tests j) (F j) a)
  have hits : Persists d x y F := by
    intro W hw p hp pw
    obtain ⟨n, U, hu, pu, uw⟩ := basis W hw p pw
    refine ⟨n+1, ?_⟩
    intro L sl jl
    obtain ⟨q, ql, qu⟩ := sweepHit em (S := F n) (tests n) hu (hp (n+1)) pu sl jl
    exact ⟨q, ql, uw qu⟩
  have xy : ∀ n, x ∈ F n ∧ y ∈ F n := by
    intro n
    obtain ⟨L, sl, jl⟩ := (good n).2
    exact ⟨sl jl.1, sl jl.2.1⟩
  have hx : x ∈ coreSet F := fun n => (xy n).1
  have cl : ∀ n, ClosedSet d (F n) := fun n => (good n).1
  exact ⟨coreSet F, ⟨hx, fun n => (xy n).2, closedCompact em cx (coreClosed em cl),
    coreConnected em h cx cl dec (fun n => (good n).2) hits hx⟩,
    fun _ sl jl => coreMinimal em h hits sl jl⟩
