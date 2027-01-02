import OMAStatements.S_mo_503772_c2

namespace OMA.S_mo_503772_c2

variable {X : Type} [LinearOrder X] {A S T : Set X} {n : ℕ}

private def Below (t : Finset X) (x : X) : Prop := ∀ i ∈ t, i < x

private def MapsInto (F : Finset X → X) (A : Set X) : Prop :=
  ∀ t, Inside t A → F t ∈ A

private def ClosedAt (F : Finset X → X) (x : X) : Prop :=
  ∀ t, Below t x → F t < x

private def ClosureStat (A S : Set X) : Prop :=
  ∀ F : Finset X → X, MapsInto F A → ∃ x ∈ S, x ∈ A ∧ ClosedAt F x

private def ClosureStandard (A : Set X) (n : ℕ) : Prop :=
  A.Nonempty ∧ ∀ c : Finset X → Bool,
    ∃ S ⊆ A, ClosureStat A S ∧ LeastColor c (n + 1) S

private def ClosurePos (A : Set X) (n : ℕ) : Set X → Prop :=
  PairStep^[n] (ClosureStat A)

private def ClosureIdeal (A : Set X) (n : ℕ) : Prop :=
  A.Nonempty ∧ ClosurePos A n A

private theorem step : ClosurePos A (n+1) S ↔ PairStep (ClosurePos A n) S := by
  simp only [ClosurePos, Function.iterate_succ_apply']

private theorem mono (h : ClosurePos A n S) (s : S ⊆ T) : ClosurePos A n T := by
  cases n with
  | zero =>
    change ClosureStat A S at h
    change ClosureStat A T
    intro F hf
    obtain ⟨x, hx, ha, hc⟩ := h F hf
    exact ⟨x, s hx, ha, hc⟩
  | succ m =>
    apply step.mpr
    intro f
    obtain ⟨D, hd, hp, hc⟩ := step.mp h f
    exact ⟨D, hd.trans s, hp, hc⟩

private theorem lower (h : ClosurePos A (n+1) S) : ClosurePos A n S := by
  obtain ⟨D, hd, hp, _⟩ := step.mp h (fun _ _ => false)
  exact mono hp hd

private theorem stat (h : ClosurePos A n S) : ClosureStat A S := by
  induction n with
  | zero => exact h
  | succ m ih => exact ih (lower h)

private theorem part (h : ClosurePos A n S) (p : X → Prop) :
    ClosurePos A n {x ∈ S | p x} ∨ ClosurePos A n {x ∈ S | ¬ p x} := by
  classical
  induction n generalizing S with
  | zero =>
    change ClosureStat A S at h
    change ClosureStat A _ ∨ ClosureStat A _
    by_contra! bad
    unfold ClosureStat at bad
    push Not at bad
    obtain ⟨⟨F, hf, hF⟩, G, hg, hG⟩ := bad
    have hm : MapsInto (fun t => max (F t) (G t)) A := by
      intro t ht
      change max (F t) (G t) ∈ A
      rcases max_choice (F t) (G t) with e | e
      · rw [e]; exact hf t ht
      · rw [e]; exact hg t ht
    obtain ⟨x, hx, ha, hc⟩ := h _ hm
    by_cases hp : p x
    · exact hF x ⟨hx, hp⟩ ha (fun t ht => (max_lt_iff.mp (hc t ht)).1)
    · exact hG x ⟨hx, hp⟩ ha (fun t ht => (max_lt_iff.mp (hc t ht)).2)
  | succ m ih =>
    rw [step, step]
    by_contra! bad
    unfold PairStep at bad
    push Not at bad
    obtain ⟨⟨f, hf⟩, g, hg⟩ := bad
    obtain ⟨D, hd, hp, b, hb⟩ := step.mp h (fun x y => if p x then f x y else g x y)
    rcases ih hp with hh | hh
    · obtain ⟨x, hx, y, hy, lt, hne⟩ := hf _ (fun x hx => ⟨hd hx.1, hx.2⟩) hh b
      apply hne
      simpa only [if_pos hx.2] using hb x hx.1 y hy.1 lt
    · obtain ⟨x, hx, y, hy, lt, hne⟩ := hg _ (fun x hx => ⟨hd hx.1, hx.2⟩) hh b
      apply hne
      simpa only [if_neg hx.2] using hb x hx.1 y hy.1 lt

private theorem restrictClosed (h : ClosurePos A n S) {F : Finset X → X}
    (hf : MapsInto F A) : ClosurePos A n {x ∈ S | ClosedAt F x} := by
  rcases part h (ClosedAt F) with hh | hh
  · exact hh
  obtain ⟨x, hx, _, hc⟩ := stat hh F hf
  exact (hx.2 hc).elim

private theorem above (hs : ClosureStat A S) {a : X} (ha : a ∈ A) :
    ∃ x ∈ S, x ∈ A ∧ a < x := by
  obtain ⟨x, hx, hxA, hc⟩ := hs (fun _ => a) (fun _ _ => ha)
  exact ⟨x, hx, hxA, hc ∅ (by simp [Below])⟩

private theorem homogeneous (h : ClosurePos A (n+1) S) (f : X → X → Bool) :
    ∃ D ⊆ S, ClosurePos A n D ∧ ∃ i, ∀ x ∈ D, ∀ y ∈ D, x < y → f x y = i := by
  obtain ⟨D, hd, hp, g, hg⟩ := step.mp h f
  rcases part hp (fun x => g x = true) with hh | hh
  · exact ⟨_, fun _ hx => hd hx.1, hh, true,
      fun x hx y hy lt => (hg x hx.1 y hy.1 lt).trans hx.2⟩
  · exact ⟨_, fun _ hx => hd hx.1, hh, false, fun x hx y hy lt =>
      (hg x hx.1 y hy.1 lt).trans (Bool.eq_false_iff.mpr hx.2)⟩

/- 有限集先按最大元排序，再以良序打破平局。 -/
private noncomputable def key (t : Finset X) : WithBot X ×ₗ Cardinal.{0} :=
  toLex (t.sup (fun x => (x : WithBot X)), embeddingToCardinal t)

private theorem key_inj : Function.Injective (key (X := X)) := by
  intro t u h
  exact embeddingToCardinal.injective (congrArg (fun z => (ofLex z).2) h)

private theorem key_below {t u : Finset X} {x : X} (h : key t ≤ key u)
    (hu : Below u x) : Below t x := by
  have ht := Prod.Lex.monotone_fst_ofLex h
  have hh : u.sup (fun y => (y : WithBot X)) < (x : WithBot X) :=
    (Finset.sup_lt_iff (WithBot.bot_lt_coe x)).mpr
      (fun i hi => WithBot.coe_lt_coe.mpr (hu i hi))
  intro i hi
  exact WithBot.coe_lt_coe.mp ((Finset.sup_lt_iff (WithBot.bot_lt_coe x)).mp
    (show t.sup (fun y => (y : WithBot X)) < (x : WithBot X) from ht.trans_lt hh) i hi)

private def FirstDiff (f : X → Finset X → Bool) (x y : X) (t : Finset X) : Prop :=
  f x t ≠ f y t ∧ ∀ u, key u < key t → f x u = f y u

private noncomputable def lexColor (f : X → Finset X → Bool) (x y : X) : Bool := by
  classical
  exact decide (∃ t, FirstDiff f x y t ∧ f x t = true)

private theorem atDiff {f : X → Finset X → Bool} {x y : X} {t : Finset X}
    (h : FirstDiff f x y t) : lexColor f x y = f x t := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [lexColor, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hv⟩
    rcases lt_trichotomy (key u) (key t) with lt | eq | gt
    · exact (hu.1 (h.2 u lt)).elim
    · rwa [← key_inj eq]
    · exact (h.1 (hu.2 t gt)).elim
  · exact fun e => ⟨t, h, e⟩

variable [WellFoundedLT X]

private def Jump (D : Set X) (f : X → Finset X → Bool) (x y : X) (t : Finset X) : Prop :=
  x ∈ D ∧ y ∈ D ∧ x < y ∧ FirstDiff f x y t ∧
  ∀ z ∈ D, x < z → ∀ u, key u < key t → f x u = f z u

omit [WellFoundedLT X] in
private theorem no_repeat {D : Set X} {f : X → Finset X → Bool} {i : Bool}
    (hc : ∀ x ∈ D, ∀ y ∈ D, x < y → lexColor f x y = i)
    {x y z w : X} {t : Finset X} (a : Jump D f x y t) (b : Jump D f z w t)
    (lt : y < z) : False := by
  obtain ⟨hx, hy, xy, d, e⟩ := a
  obtain ⟨hz, hw, zw, d', _⟩ := b
  have ex := (atDiff d).symm.trans (hc x hx y hy xy)
  have ez := (atDiff d').symm.trans (hc z hz w hw zw)
  have dy : FirstDiff f y z t := by
    refine ⟨fun h => d.1 (ex.trans (ez.symm.trans h.symm)), fun u hu => ?_⟩
    exact (d.2 u hu).symm.trans (e z hz (xy.trans lt) u hu)
  exact d.1 (ex.trans ((hc y hy z hz lt).symm.trans (atDiff dy)))

private theorem find_jump {D : Set X} {f : X → Finset X → Bool} {x y : X}
    (hx : x ∈ D) (hy : y ∈ D) (xy : x < y) {u : Finset X}
    (hu : Below u x) (hne : f x u ≠ f y u) :
    ∃ t, Below t x ∧ ∃ z, Jump D f x z t := by
  let R : Set (Finset X) := {t | ∃ z ∈ D, x < z ∧ f x t ≠ f z t}
  have hr : u ∈ R := ⟨y, hy, xy, hne⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hmin⟩ := wellFounded_lt.has_min (key '' R) ⟨_, u, hr, rfl⟩
  obtain ⟨z, hz, xz, hd⟩ := ht
  have he : ∀ w ∈ D, x < w → ∀ v, key v < key t → f x v = f w v := by
    intro w hw xw v hv
    exact by_contra fun hn => hmin _ ⟨v, ⟨w, hw, xw, hn⟩, rfl⟩ hv
  exact ⟨t, key_below (le_of_not_gt (hmin _ ⟨u, hr, rfl⟩)) hu,
    z, hx, hz, xz, ⟨hd, he z hz xz⟩, he⟩

/- 对每个 t 选一次跳变的终点。对此选择函数闭合的点不能再次在 t 跳变。 -/
private theorem coherent (ha : A.Nonempty) (hs : S ⊆ A) (hp : ClosurePos A (n+1) S)
    (f : X → Finset X → Bool) :
    ∃ C ⊆ S, ClosurePos A n C ∧ ∃ b : Finset X → Bool,
      ∀ x ∈ C, ∀ t, Below t x → f x t = b t := by
  classical
  obtain ⟨a, ha⟩ := ha
  obtain ⟨D, hd, pd, i, hc⟩ := homogeneous hp (lexColor f)
  have aux (t : Finset X) : ∃ y ∈ A,
      (∃ x z, Jump D f x z t) → ∃ x, Jump D f x y t := by
    by_cases h : ∃ x z, Jump D f x z t
    · obtain ⟨x, z, hj⟩ := h
      exact ⟨z, hs (hd hj.2.1), fun _ => ⟨x, hj⟩⟩
    · exact ⟨a, ha, fun e => (h e).elim⟩
  choose F hF hf using aux
  let C := {x ∈ D | ClosedAt F x}
  have pc : ClosurePos A n C := restrictClosed pd (fun t _ => hF t)
  have agree (x : X) (hx : x ∈ C) (y : X) (hy : y ∈ C) (xy : x < y)
      (t : Finset X) (ht : Below t x) : f x t = f y t := by
    by_contra hn
    obtain ⟨u, hu, z, hj⟩ := find_jump hx.1 hy.1 xy ht hn
    obtain ⟨w, hw⟩ := hf u ⟨x, z, hj⟩
    exact no_repeat hc hw hj (hx.2 u hu)
  refine ⟨C, fun _ hx => hd hx.1, pc,
    fun t => decide (∃ x ∈ C, Below t x ∧ f x t = true), ?_⟩
  intro x hx t ht
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  refine ⟨fun e => ⟨x, hx, ht, e⟩, ?_⟩
  rintro ⟨y, hy, hty, e⟩
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact (agree x hx y hy lt t ht).trans e
  · exact e
  · exact (agree y hy x hx gt t hty).symm.trans e

/- 剥去最大坐标，把元数降低一阶。 -/
private theorem reduceArity (ha : A.Nonempty) (hs : S ⊆ A) (hp : ClosurePos A n S)
    (c : Finset X → Bool) : ∃ D ⊆ S, ClosureStat A D ∧ LeastColor c (n+1) D := by
  induction n generalizing S c with
  | zero =>
    refine ⟨S, Set.Subset.rfl, stat hp, fun x => c {x}, ?_⟩
    intro t ht _ x hx _
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp ht
    rw [Finset.mem_singleton.mp hx]
  | succ m ih =>
    obtain ⟨C, hc, pc, b, hb⟩ := coherent ha hs hp (fun x t => c (insert x t))
    obtain ⟨D, hd, pd, g, hg⟩ := ih (hc.trans hs) pc b
    refine ⟨D, hd.trans hc, pd, g, ?_⟩
    intro t ht hD x hx least
    have ne : t.Nonempty := ⟨x, hx⟩
    let y := t.max' ne
    have hy : y ∈ t := t.max'_mem ne
    have nt : (t.erase y).card = m + 1 := by rw [Finset.card_erase_of_mem hy, ht]; omega
    have bl : Below (t.erase y) y := fun _ hi => t.lt_max'_of_mem_erase_max' ne hi
    have xy : x < y := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (nt ▸ Nat.succ_pos m : 0 < (t.erase y).card)
      exact (least z (Finset.mem_of_mem_erase hz)).trans_lt (bl z hz)
    have e := hb y (hd (hD y hy)) _ bl
    change c (insert y (t.erase y)) = _ at e
    rw [Finset.insert_erase hy] at e
    exact e.trans (hg _ nt (fun i hi => hD i (Finset.mem_of_mem_erase hi))
      x (Finset.mem_erase.mpr ⟨xy.ne, hx⟩) (fun i hi => least i (Finset.mem_of_mem_erase hi)))

private theorem forward (h : ClosureIdeal A n) : ClosureStandard A n :=
  ⟨h.1, reduceArity h.1 Set.Subset.rfl h.2⟩

omit [WellFoundedLT X] in
private theorem small (hn : n ≤ 1) (h : ClosureStandard A n) : ClosureIdeal A n := by
  classical
  refine ⟨h.1, ?_⟩
  interval_cases n
  · obtain ⟨S, hs, hS, _⟩ := h.2 (fun _ => false)
    exact mono (n := 0) hS hs
  · apply step.mpr
    intro f
    let c : Finset X → Bool := fun t =>
      decide (∃ x y, x < y ∧ t = {x,y} ∧ f x y = true)
    obtain ⟨S, hs, hS, g, hg⟩ := h.2 c
    refine ⟨S, hs, hS, g, ?_⟩
    intro x hx y hy lt
    have hi : Inside {x,y} S := by simp [Inside, hx, hy]
    have e := hg {x,y} (by simp [lt.ne]) hi x (by simp) (by simp [lt.le])
    rw [← e]
    apply Bool.eq_iff_iff.mpr
    simp only [c, decide_eq_true_eq]
    refine ⟨fun hxy => ⟨x,y,lt,rfl,hxy⟩, ?_⟩
    rintro ⟨a,b,ab,eq,hf⟩
    have ha : a ∈ ({x,y} : Finset X) := eq.symm ▸ Finset.mem_insert_self _ _
    have hb : b ∈ ({x,y} : Finset X) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact hf | order

/- 用有限集的最大元作上界，编码闭包函数的取值是否不超过该上界。 -/
private noncomputable def boundCode (F : Finset X → X) (u : Finset X) : Bool :=
  if h : u.Nonempty then decide (F (u.erase (u.max' h)) ≤ u.max' h) else false

omit [WellFoundedLT X] in
private theorem bound_spec (F : Finset X → X) {t : Finset X} {v : X} (h : Below t v) :
    boundCode F (insert v t) = true ↔ F t ≤ v := by
  have ne : (insert v t : Finset X).Nonempty := ⟨v, Finset.mem_insert_self _ _⟩
  have eq : (insert v t : Finset X).max' ne = v := by
    apply (Finset.max'_eq_iff _ _ _).mpr
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact le_rfl
    · exact (h w hw).le
  have nv : v ∉ t := fun hv => (h v hv).false
  rw [boundCode, dif_pos ne, eq, Finset.erase_insert nv, decide_eq_true_eq]

omit [WellFoundedLT X] in
private theorem beyond (ha : A.Nonempty) (hp : ClosureStat A S) {t : Finset X}
    (ht : Inside t A) : ∃ z ∈ A, Below t z := by
  rcases t.eq_empty_or_nonempty with rfl | h
  · obtain ⟨a, ha⟩ := ha
    exact ⟨a, ha, by simp [Below]⟩
  obtain ⟨z, _, hz, lt⟩ := above hp (ht _ (t.max'_mem h))
  exact ⟨z, hz, fun i hi => (t.le_max' i hi).trans_lt lt⟩

private theorem reflectStat (ha : A.Nonempty) (lo : IsLowerSet A)
    (hs : S ⊆ A) (hp : ClosurePos A (n+1) S) (hd : ClosureStat A T) :
    ∃ x ∈ S, ClosureStat (Set.Iio x) (T ∩ Set.Iio x) := by
  classical
  obtain ⟨a, ha'⟩ := ha
  let : Nonempty X := ⟨a⟩
  by_contra hn
  have bad (x : X) (hx : x ∈ S) : ∃ F : Finset X → X, MapsInto F (Set.Iio x) ∧
      ∀ y ∈ T, y < x → ¬ ClosedAt F y := by
    have h : ¬ ClosureStat (Set.Iio x) (T ∩ Set.Iio x) := fun e => hn ⟨x, hx, e⟩
    unfold ClosureStat at h
    push Not at h
    obtain ⟨F, hf, he⟩ := h
    exact ⟨F, hf, fun y hy lt => he y ⟨hy, lt⟩ lt⟩
  choose! F hF hbad using bad
  obtain ⟨C, hC, pc, b, hb⟩ := coherent ⟨a, ha'⟩ hs hp (fun x => boundCode (F x))
  have aux (t : Finset X) : ∃ v ∈ A, Inside t A →
      Below t v ∧ b (insert v t) = true := by
    by_cases ht : Inside t A
    · obtain ⟨z, hz, hz'⟩ := beyond ⟨a, ha'⟩ hd ht
      obtain ⟨x, hx, hxA, zx⟩ := above (stat pc) hz
      have tx : Below t x := fun j hj => (hz' j hj).trans zx
      have fx : F x t < x := hF x (hC hx) t tx
      let v := max z (F x t)
      have vx : v < x := max_lt zx fx
      have tv : Below t v := fun j hj => (hz' j hj).trans_le (le_max_left _ _)
      have uv : Below (insert v t) x := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact vx
        · exact tx j hj
      refine ⟨v, lo vx.le hxA, fun _ => ⟨tv, ?_⟩⟩
      rw [← hb x hx _ uv]
      exact (bound_spec _ tv).mpr (le_max_right _ _)
    · exact ⟨a, ha', fun e => (ht e).elim⟩
  choose G hG hg using aux
  obtain ⟨y, hy, hyA, cy⟩ := hd G (fun t _ => hG t)
  obtain ⟨x, hx, _, yx⟩ := above (stat pc) hyA
  apply hbad x (hC hx) y hy yx
  intro t ht
  have gy := cy t ht
  obtain ⟨tg, e⟩ := hg t (fun j hj => lo (ht j hj).le hyA)
  have ux : Below (insert (G t) t) x := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact gy.trans yx
    · exact (ht j hj).trans yx
  exact ((bound_spec _ tg).mp ((hb x hx _ ux).trans e)).trans_lt gy

/- 若闭包点上都有反例，则把反例粘成一个全局着色。
   全局驻齐次集反射回某个一致点，违反该点的反例。 -/
private theorem reflectStandard (lo : IsLowerSet A) (hn : 2 ≤ n)
    (h : ClosureIdeal A n) : ClosureStat A {x | ClosureStandard (Set.Iio x) n} := by
  classical
  obtain ⟨a, ha⟩ := h.1
  intro F hf
  by_contra fail
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let S := {x ∈ A | ClosedAt F x}
  let B := {x ∈ S | ClosedAt (fun _ => a) x}
  have pS : ClosurePos A (m+2) S := restrictClosed h.2 hf
  have pB : ClosurePos A (m+2) B :=
    restrictClosed pS (F := fun _ => a) (fun _ _ => ha)
  have bad (x : X) (hx : x ∈ B) :
      ∃ c : Finset X → Bool, ∀ D ⊆ Set.Iio x, ClosureStat (Set.Iio x) D →
        ¬ LeastColor c (m+2+1) D := by
    by_contra! hn'
    have ax : a < x := hx.2 ∅ (by simp [Below])
    exact fail ⟨x, ⟨⟨a, ax⟩, hn'⟩, hx.1.1, hx.1.2⟩
  choose! f hbad using bad
  obtain ⟨C, hc, pc, b, hb⟩ := coherent h.1 (show B ⊆ A from fun _ hx => hx.1.1) pB f
  obtain ⟨D, _, pd, g, hg⟩ := (forward h).2 b
  obtain ⟨x, hx, px⟩ :=
    reflectStat h.1 lo (show C ⊆ A from fun _ hy => (hc hy).1.1) pc pd
  apply hbad x (hc hx) (D ∩ Set.Iio x) Set.inter_subset_right px
  refine ⟨g, ?_⟩
  intro t ht hD y hy ly
  exact (hb x hx t (fun i hi => (hD i hi).2)).trans
    (hg t ht (fun i hi => (hD i hi).1) y hy ly)

private theorem separation (lo : IsLowerSet A) (hn : 2 ≤ n)
    (h : ClosureIdeal A n) :
    ∃ x ∈ A, ClosureStandard (Set.Iio x) n ∧ ¬ ClosureIdeal (Set.Iio x) n := by
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨y, hy, hyA, _⟩ := above (reflectStandard lo hn h) ha
  obtain ⟨x, ⟨hx, st⟩, least⟩ := wellFounded_lt.has_min
    {z ∈ A | ClosureStandard (Set.Iio z) n} ⟨y, hyA, hy⟩
  refine ⟨x, hx, st, ?_⟩
  intro hi
  obtain ⟨u, hu⟩ := st.1
  obtain ⟨v, hv, vx, _⟩ := above (reflectStandard (isLowerSet_Iio x) hn hi) hu
  exact least v ⟨lo (le_of_lt vx) hx, hv⟩ vx

open Cardinal Order

/- 在有界初段中编码共尾集会违反闭包点条件。 -/
private theorem regularOrder (hs : ClosureStat A A) :
    IsRegularCardinalOrder A := by
  classical
  constructor
  by_contra! h
  obtain ⟨x, hx⟩ := Ordinal.typein_surj (α := A) (· < ·) h
  obtain ⟨B, hb, hB⟩ := Order.exists_cof_eq A
  have le : #B ≤ #(Set.Iio x) := by
    change #B ≤ (Ordinal.typein (α := A) LT.lt x).card
    rw [hx, card_ord, hB]
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
  let code : B → Finset X := fun b => {(e b).val.val}
  have inj : Function.Injective code := by
    intro b c eq
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    simpa [code] using eq
  let G : Finset X → A := Function.extend code (fun b : B => b.val) (fun _ => x)
  have p := restrictClosed (n := 0) (A := A) (S := A) hs
    (F := fun _ => x.val) (fun _ _ => x.property)
  obtain ⟨z, hz, za, cz⟩ := stat p (fun t => (G t).val) (fun t _ => (G t).property)
  have xz : x.val < z := hz.2 ∅ (by simp [Below])
  obtain ⟨y, hy, zy⟩ := hb ⟨z, za⟩
  let b : B := ⟨y, hy⟩
  have lt : (e b).val.val < x.val := (e b).property
  have eq : G (code b) = y := inj.extend_apply _ _ _
  have ee : (G (code b)).val < z := cz _ (by simpa [Below, code] using lt.trans xz)
  rw [eq] at ee
  exact ee.not_ge zy

private theorem smaller (lo : IsLowerSet A) [IsRegularCardinalOrder A]
    {x : X} (hx : x ∈ A) : #(Set.Iio x) < #A := by
  let e : Set.Iio x → Set.Iio (⟨x, hx⟩ : A) :=
    fun y => ⟨⟨y.val, lo (le_of_lt y.property) hx⟩, y.property⟩
  have inj : Function.Injective e := fun y z he =>
    Subtype.ext (congrArg (fun t => t.val.val) he)
  exact (Cardinal.mk_le_of_injective inj).trans_lt (Cardinal.mk_Iio_lt _ ord_cardinalMk)

private theorem uncount (lo : IsLowerSet A) (ha : A.Nonempty) (hs : ClosureStat A A)
    [IsRegularCardinalOrder A] : ℵ₀ < #A := by
  classical
  have aux (t : Finset X) : ∃ z ∈ A, Inside t A → Below t z := by
    by_cases ht : Inside t A
    · obtain ⟨z, hz, e⟩ := beyond ha hs ht
      exact ⟨z, hz, fun _ => e⟩
    obtain ⟨a, ha'⟩ := ha
    exact ⟨a, ha', fun e => (ht e).elim⟩
  choose F hF hf using aux
  obtain ⟨x, hx, _, hc⟩ := hs F (fun t _ => hF t)
  let : Nonempty (Set.Iio x) := ⟨⟨F ∅, hc ∅ (by simp [Below])⟩⟩
  let : NoMaxOrder (Set.Iio x) := by
    constructor
    intro y
    have yx : y.val < x := y.property
    exact ⟨⟨F {y.val}, hc _ (by simpa [Below] using yx)⟩,
      hf {y.val} (by simpa [Inside] using lo yx.le hx) y.val (by simp)⟩
  exact (aleph0_le_mk (Set.Iio x)).trans_lt (smaller lo hx)

/- 若 κ 个不同子集可以编码在一个有界初段上，一致性会令其中两个相等。 -/
private theorem inaccessible (lo : IsLowerSet A) (h : ClosureIdeal A (n+1))
    [IsRegularCardinalOrder A] : IsInaccessible (#A) := by
  classical
  have hs := stat h.2
  refine ⟨uncount lo h.1 hs, ?_, ?_⟩
  · have eq := Order.cof_ord_cof A
    rw [Order.cof_eq_cardinalMk] at eq
    exact eq.ge
  intro k hk
  by_contra! le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (show #k.out ≤ #A by rw [mk_out]; exact hk.le)
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (show #A ≤ #(Set k.out) by rw [mk_set, mk_out]; exact le)
  have hn : ¬ IsCofinal (Set.range e) := by
    intro hc
    have he := (Order.cof_le hc).trans Cardinal.mk_range_le
    rw [Order.cof_eq_cardinalMk, mk_out] at he
    exact hk.not_ge he
  obtain ⟨z, hz⟩ := not_isCofinal_iff.mp hn
  let f (x : X) (t : Finset X) : Bool :=
    if hx : x ∈ A then decide (∃ i ∈ j ⟨x,hx⟩, t = {(e i).val}) else false
  have val (x : A) (i : k.out) : f x.val {(e i).val} = true ↔ i ∈ j x := by
    simp only [f, dif_pos x.property, decide_eq_true_eq]
    refine ⟨?_, fun hi => ⟨i, hi, rfl⟩⟩
    rintro ⟨l, hl, eq⟩
    have eq' : i = l := e.injective (Subtype.ext (by simpa using eq))
    exact eq'.symm ▸ hl
  obtain ⟨C, _, pc, b, hb⟩ := coherent h.1 Set.Subset.rfl h.2 f
  obtain ⟨x, hx, xa, zx⟩ := above (stat pc) z.property
  obtain ⟨y, hy, ya, xy⟩ := above (stat pc) xa
  have eq : j ⟨x,xa⟩ = j ⟨y,ya⟩ := by
    ext i
    have iz : (e i).val < z.val :=
      hz (e i) (Set.mem_range_self i)
    rw [← val, ← val, hb x hx _ (by simpa [Below] using iz.trans zx),
      hb y hy _ (by simpa [Below] using (iz.trans zx).trans xy)]
  exact xy.ne (congrArg Subtype.val (j.injective eq))

/- 将反射结论直接表为 Mathlib 的 club 驻集谓词。 -/
omit [WellFoundedLT X] in
private theorem clubStationary (ha : A.Nonempty) (hs : ClosureStat A S) :
    IsStationary {x : A | x.val ∈ S} := by
  classical
  intro C hc
  have aux (t : Finset X) : ∃ v ∈ C, Inside t A → Below t v.val := by
    by_cases ht : Inside t A
    · obtain ⟨z, hz, hb⟩ := beyond ha hs ht
      obtain ⟨v, hv, hle⟩ := hc.isCofinal ⟨z, hz⟩
      exact ⟨v, hv, fun _ i hi => (hb i hi).trans_le hle⟩
    obtain ⟨a, ha'⟩ := ha
    obtain ⟨v, hv, _⟩ := hc.isCofinal ⟨a, ha'⟩
    exact ⟨v, hv, fun h => (ht h).elim⟩
  choose F hF hf using aux
  obtain ⟨x, hx, xa, cx⟩ := hs (fun t => (F t).val) (fun t _ => (F t).property)
  let y : A := ⟨x, xa⟩
  refine ⟨y, hx, hc.isLUB_mem (t := C ∩ Set.Iio y) Set.inter_subset_left
    ⟨F ∅, hF ∅, cx ∅ (by simp [Below])⟩ ?_⟩
  refine ⟨fun _ hb => le_of_lt hb.2, ?_⟩
  intro b hb
  by_contra! lt
  have bx : b.val < x := lt
  have le : F {b.val} ≤ b :=
    hb ⟨hF _, cx _ (by simpa [Below] using bx)⟩
  exact (hf {b.val} (by simp [Inside]) b.val (by simp)).not_ge le

/- 反方向。正则不可数初段上的每个有限元运算的闭包点组成 club。 -/
omit [WellFoundedLT X] in
private theorem below_lub (lo : IsLowerSet A) {U : Set A} {x : A} (hne : U.Nonempty) (hx : IsLUB U x)
    {t : Finset X} (ht : Below t x.val) : ∃ y ∈ U, Below t y.val := by
  rcases t.eq_empty_or_nonempty with rfl | ne
  · obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, by simp [Below]⟩
  let z := t.max' ne
  have zx : z < x.val := ht _ (t.max'_mem ne)
  by_cases h : ∃ y ∈ U, z < y.val
  · obtain ⟨y, hy, zy⟩ := h
    exact ⟨y, hy, fun i hi => (t.le_max' i hi).trans_lt zy⟩
  push Not at h
  have hz := lo zx.le x.property
  exact (zx.not_ge (hx.2 (show (⟨z,hz⟩ : A) ∈ upperBounds U from
    fun y hy => h y hy))).elim

private theorem bound_family (reg : RegularUncountable A) {ι : Type} (hi : #ι < #A)
    (f : ι → A) : ∃ z : A, ∀ i, f i < z := by
  let inst := reg.1
  have hn : ¬ IsCofinal (Set.range f) := by
    intro hc
    have h := (Order.cof_le hc).trans Cardinal.mk_range_le
    rw [Order.cof_eq_cardinalMk] at h
    exact hi.not_ge h
  obtain ⟨z, hz⟩ := not_isCofinal_iff.mp hn
  exact ⟨z, fun i => hz (f i) (Set.mem_range_self _)⟩

private theorem closedClub (lo : IsLowerSet A) (reg : RegularUncountable A)
    {F : Finset X → X} (hf : MapsInto F A) :
    IsClub {x : A | ClosedAt F x.val} := by
  classical
  let inst := reg.1
  constructor
  · intro U hu ne _ x hx t ht
    obtain ⟨y, hy, hb⟩ := below_lub lo ne hx ht
    exact (hu hy t hb).trans_le (hx.1 hy)
  intro a
  have aux (x : A) : ∃ y : A, ∀ t, Below t x.val → F t < y.val := by
    let I := Set.Iio x.val
    have hi : #(Finset I) < #A := by
      cases finite_or_infinite I with
      | inl h => exact (Cardinal.lt_aleph0_of_finite _).trans reg.2
      | inr h => rw [mk_finset_of_infinite]; exact smaller lo x.property
    let u : Finset I → Finset X := fun s => s.image Subtype.val
    have hu (s : Finset I) : F (u s) ∈ A := by
      apply hf
      intro i h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact lo (le_of_lt j.property) x.property
    obtain ⟨y, hy⟩ := bound_family reg hi (fun s => ⟨F (u s), hu s⟩)
    refine ⟨y, ?_⟩
    intro t ht
    let s : Finset I := t.attach.image (fun i => ⟨i.val, ht i.val i.property⟩)
    have e : u s = t := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
        exact k.property
      · intro hi
        exact Finset.mem_image.mpr ⟨⟨i, ht i hi⟩,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    rw [← e]
    exact hy s
  choose f he using aux
  let g : ℕ → A := Nat.rec a (fun _ x => f x)
  obtain ⟨b, hb⟩ := bound_family reg (by simpa using reg.2 : #ℕ < #A) g
  have hbd : BddAbove (Set.range g) := ⟨b, by
    rintro _ ⟨i, rfl⟩
    exact (hb i).le⟩
  obtain ⟨z, hz, hmin⟩ := wellFounded_lt.has_min (upperBounds (Set.range g)) hbd
  have hl : IsLUB (Set.range g) z := ⟨hz, fun v hv => le_of_not_gt (hmin v hv)⟩
  refine ⟨z, ?_, hl.1 (Set.mem_range_self 0)⟩
  intro t ht
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := below_lub lo (Set.range_nonempty g) hl ht
  exact (he (g i) t hi).trans_le (hl.1 (Set.mem_range_self (i+1)))

private theorem base_eq (lo : IsLowerSet A) (reg : RegularUncountable A) :
    Stationary A = ClosureStat A := by
  funext S
  apply propext
  constructor
  · intro hs F hf
    obtain ⟨x, hx, hc⟩ := hs (closedClub lo reg hf)
    exact ⟨x.val, hx, x.property, hc⟩
  · exact clubStationary (mk_set_ne_zero_iff.mp (aleph0_pos.trans reg.2).ne')

private theorem regular_of_stat (lo : IsLowerSet A) (ha : A.Nonempty) (hs : ClosureStat A A) :
    RegularUncountable A := by
  let reg := regularOrder hs
  exact ⟨reg, uncount lo ha hs⟩

private theorem standard_iff (lo : IsLowerSet A) : Standard A n ↔ ClosureStandard A n := by
  constructor
  · rintro ⟨reg, h⟩
    rw [base_eq lo reg] at h
    exact ⟨mk_set_ne_zero_iff.mp (aleph0_pos.trans reg.2).ne', h⟩
  · rintro ⟨ha, h⟩
    obtain ⟨S, hs, hp, _⟩ := h (fun _ => false)
    have reg := regular_of_stat lo ha (mono (n := 0) hp hs)
    rw [← base_eq lo reg] at h
    exact ⟨reg, h⟩

private theorem ideal_iff (lo : IsLowerSet A) : IdealIneffable A n ↔ ClosureIdeal A n := by
  constructor
  · rintro ⟨reg, h⟩
    rw [base_eq lo reg] at h
    exact ⟨mk_set_ne_zero_iff.mp (aleph0_pos.trans reg.2).ne', h⟩
  · rintro ⟨ha, h⟩
    have reg := regular_of_stat lo ha (stat h)
    refine ⟨reg, ?_⟩
    rw [base_eq lo reg]
    exact h

end OMA.S_mo_503772_c2

open OMA.S_mo_503772_c2

theorem OMA.solution : type_of% @OMA.S_mo_503772_c2.main := by
  intro X _ _ A lo n
  rw [standard_iff lo, ideal_iff lo]
  refine ⟨fun hn => ⟨small hn, forward⟩, forward, ?_⟩
  intro hn hi
  let reg := regularOrder (stat hi.2)
  obtain ⟨x, hx, st, neg⟩ := separation lo hn hi
  refine ⟨?_, ?_, x, hx, smaller lo hx, (standard_iff (isLowerSet_Iio x)).mpr st,
    neg ∘ (ideal_iff (isLowerSet_Iio x)).mp⟩
  · cases n with
    | zero => omega
    | succ m => exact inaccessible lo hi
  · apply (clubStationary hi.1 (reflectStandard lo hn hi)).mono
    exact fun y hy => (standard_iff (isLowerSet_Iio y.val)).mpr hy
