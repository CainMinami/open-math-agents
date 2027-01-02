import OMAStatements.S_opg_universal_highly_arc_transitive_digraphs_c2

/-!
采用 DeVos、Mohar、Šámal 的构造 G₃,₃（arXiv:1110.2945，定理 2.1）。
以三正则树的一条边为根。树边由从根出发的有限词表示，颜色指示经哪一类
端点转到下一条树边，第二个布尔值区分两种选择。相邻字母的颜色必须交替。
-/

open OMA.S_opg_universal_highly_arc_transitive_digraphs_c2

namespace TreeEdges

inductive W where
  | root
  | node (color bit : Bool) (parent : W)

open W

def fresh (c : Bool) : W → Prop
  | root => True
  | node d _ _ => c ≠ d

def valid : W → Prop
  | root => True
  | node c _ w => fresh c w ∧ valid w

def depth : W → ℕ
  | root => 0
  | node _ _ w => depth w + 1

abbrev V := {w : W // valid w}

def base : V := ⟨root, trivial⟩

/-- 在树中共享颜色 c 的端点。每个这样的三元组由父边和两条子边组成。 -/
inductive L (c : Bool) : W → W → Prop where
  | down {w} (b : Bool) (h : fresh c w) : L c w (node c b w)
  | up {w} (b : Bool) (h : fresh c w) : L c (node c b w) w
  | across {w} {a b : Bool} (h : fresh c w) (ne : a ≠ b) :
      L c (node c a w) (node c b w)

variable {c : Bool} {x y z : W}

theorem L.rev (h : L c x y) : L c y x := by
  cases h with
  | down b f => exact .up b f
  | up b f => exact .down b f
  | across f ne => exact .across f ne.symm

theorem L.ok (h : L c x y) (v : valid x) : valid y := by
  cases h with
  | down b f => exact ⟨f, v⟩
  | up b f => exact v.2
  | across f ne => exact ⟨f, v.2⟩

theorem L.grow (h : L c x y) (f : fresh c x) : ∃ b, y = node c b x := by
  cases h with
  | down b _ => exact ⟨b, rfl⟩
  | up | across => exact (f rfl).elim

def D : Digraph V where
  Adj u v := ∃ w, L false u.val w ∧ L true w v.val

/-- 交换根边与相邻边，连同它们在该三元组之外的整棵分支。 -/
def shift (c b : Bool) : W → W
  | root => node c b root
  | node d a root =>
      if d = c then (if a = b then root else node d a root)
      else node d a (node c b root)
  | node d a (node e i w) => node d a (shift c b (node e i w))

theorem shift_child (c b d a : Bool) (w : W) (h : ¬ (w = root ∧ d = c)) :
    shift c b (node d a w) = node d a (shift c b w) := by
  cases w with
  | root => simp [shift, show d ≠ c from fun e => h ⟨rfl, e⟩]
  | node => rfl

theorem shift_fresh (c b d : Bool) (w : W) (f : fresh d w)
    (h : ¬ (w = root ∧ d = c)) : fresh d (shift c b w) := by
  cases w with
  | root => exact fun e => h ⟨rfl, e⟩
  | node e i w =>
    cases w with
    | root => simp only [shift]; split_ifs <;> first | exact f | trivial
    | node => exact f

theorem shift_twice (c b : Bool) (w : W) (v : valid w) :
    shift c b (shift c b w) = w := by
  induction w with
  | root => simp [shift]
  | node d a w ih =>
    by_cases h : w = root ∧ d = c
    · obtain ⟨rfl, rfl⟩ := h
      by_cases e : a = b <;> simp [shift, e]
    have hh : ¬ (shift c b w = root ∧ d = c) := by
      rintro ⟨he, rfl⟩
      have eq := ih v.2
      rw [he, shift] at eq
      have hf := v.1
      rw [← eq] at hf
      exact hf rfl
    rw [shift_child c b d a w h, shift_child c b d a _ hh, ih v.2]

theorem shift_down (c b d a : Bool) (w : W) (f : fresh d w) :
    L d (shift c b w) (shift c b (node d a w)) := by
  by_cases h : w = root ∧ d = c
  · obtain ⟨rfl, rfl⟩ := h
    by_cases e : a = b
    · subst a
      simpa [shift] using (L.up (c := d) (w := root) b trivial)
    · simpa [shift, e] using (L.across (c := d) (w := root) trivial (Ne.symm e))
  rw [shift_child c b d a w h]
  exact .down a (shift_fresh c b d w f h)

theorem shift_link (c b : Bool) {d : Bool} (l : L d x y) :
    L d (shift c b x) (shift c b y) := by
  cases l with
  | down a f => exact shift_down c b _ a _ f
  | up a f => exact (shift_down c b _ a _ f).rev
  | @across w a i f ne =>
    by_cases h : w = root ∧ d = c
    · obtain ⟨rfl, rfl⟩ := h
      by_cases e : a = b
      · subst a
        simpa [shift, ne.symm] using (L.down (c := d) (w := root) i trivial)
      by_cases ei : i = b
      · subst i
        simpa [shift, e] using (L.up (c := d) (w := root) a trivial)
      simpa [shift, e, ei] using (L.across (c := d) (w := root) trivial ne)
    rw [shift_child c b d a w h, shift_child c b d i w h]
    exact .across (shift_fresh c b d w f h) ne

/-- 按父边深度决定是否交换两条子边。 -/
def flipAt (p : ℕ → Bool) : W → W
  | root => root
  | node d a w => node d (if p (depth w) then !a else a) (flipAt p w)

theorem flip_depth (p : ℕ → Bool) (w : W) : depth (flipAt p w) = depth w := by
  induction w <;> simp_all [flipAt, depth]

theorem flip_twice (p : ℕ → Bool) (w : W) : flipAt p (flipAt p w) = w := by
  induction w with
  | root => rfl
  | node d a w ih => simp [flipAt, flip_depth, ih]; split <;> simp

theorem flip_fresh (p : ℕ → Bool) (h : fresh c x) : fresh c (flipAt p x) := by
  cases x <;> exact h

theorem flip_link (p : ℕ → Bool) (l : L c x y) : L c (flipAt p x) (flipAt p y) := by
  cases l with
  | down a f => exact .down _ (flip_fresh p f)
  | up a f => exact .up _ (flip_fresh p f)
  | @across w a b f ne =>
    simp only [flipAt]
    apply L.across (flip_fresh p f)
    split <;> simp [ne]

def Keeps (σ : V ≃ V) : Prop :=
  ∀ (c : Bool) (u v : V), L c u.val v.val → L c (σ u).val (σ v).val

theorem liftPerm (f : W → W) (v : valid (f root))
    (links : ∀ {d u w}, L d u w → L d (f u) (f w))
    (twice : ∀ w, valid w → f (f w) = w) :
    ∃ σ : V ≃ V, Keeps σ ∧ Keeps σ.symm ∧ ∀ u, (σ u).val = f u.val := by
  have ok : ∀ w, valid w → valid (f w) := by
    intro w
    induction w with
    | root => exact fun _ => v
    | node d a w ih =>
      intro h
      exact (links (L.down a h.1)).ok (ih h.2)
  let g : V → V := fun u => ⟨f u.val, ok _ u.property⟩
  have inv : Function.Involutive g := fun u => Subtype.ext (twice _ u.property)
  exact ⟨⟨g, g, inv, inv⟩, fun _ _ _ l => links l, fun _ _ _ l => links l, fun _ => rfl⟩

def Good (σ : V ≃ V) : Prop := Keeps σ ∧ Keeps σ.symm

variable {σ τ : V ≃ V} {u v : V}

theorem Good.comp (g : Good σ) (h : Good τ) : Good (σ.trans τ) :=
  ⟨fun d a b l => h.1 d _ _ (g.1 d a b l),
   fun d a b l => g.2 d _ _ (h.2 d a b l)⟩

theorem Good.inv (g : Good σ) : Good σ.symm := ⟨g.2, g.1⟩

theorem Keeps.adj (g : Keeps σ) (h : D.Adj u v) : D.Adj (σ u) (σ v) := by
  obtain ⟨w, l, m⟩ := h
  let t : V := ⟨w, l.ok u.property⟩
  exact ⟨(σ t).val, g false u t l, g true t v m⟩

theorem Good.auto (g : Good σ) (a b : V) : D.Adj (σ a) (σ b) ↔ D.Adj a b := by
  refine ⟨fun e => ?_, g.1.adj⟩
  simpa using g.2.adj e

theorem toRoot (u : V) : ∃ σ : V ≃ V, Good σ ∧ (σ u).val = root := by
  obtain ⟨w, hw⟩ := u
  induction w with
  | root => exact ⟨Equiv.refl V, ⟨fun _ _ _ l => l, fun _ _ _ l => l⟩, rfl⟩
  | node d a w ih =>
    obtain ⟨σ, g, h⟩ := ih hw.2
    have l := g.1 d ⟨w, hw.2⟩ ⟨node d a w, hw⟩ (.down a hw.1)
    rw [h] at l
    obtain ⟨b, hb⟩ := l.grow trivial
    obtain ⟨τ, k, m, e⟩ := liftPerm (shift d b) ⟨trivial, trivial⟩
      (shift_link d b) (shift_twice d b)
    refine ⟨σ.trans τ, g.comp ⟨k, m⟩, ?_⟩
    rw [Equiv.trans_apply, e, hb]
    simp [shift]

def ray : ℕ → W
  | 0 => root
  | n + 1 => node true false (node false false (ray n))

theorem ray_fresh (n : ℕ) : fresh false (ray n) := by
  cases n <;> simp [ray, fresh]

theorem ray_valid (n : ℕ) : valid (ray n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨by simp [fresh], ray_fresh n, ih⟩

theorem ray_depth (n : ℕ) : depth (ray n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ray, depth, ih]
    omega

theorem unbounded : Infinite V := by
  apply Infinite.of_injective (fun n : ℕ => (⟨ray n, ray_valid n⟩ : V))
  intro i j e
  have h : depth (ray i) = depth (ray j) := congrArg (fun v : V => depth v.val) e
  rw [ray_depth, ray_depth] at h
  omega

theorem forward (h : D.Adj u v) (f : fresh false u.val) :
    ∃ a b, v.val = node true b (node false a u.val) := by
  obtain ⟨w, l, m⟩ := h
  obtain ⟨a, rfl⟩ := l.grow f
  obtain ⟨b, e⟩ := m.grow (by simp [fresh])
  exact ⟨a, b, e⟩

theorem asymmetric (a b : V) (e : D.Adj a b) : ¬ D.Adj b a := by
  obtain ⟨σ, g, h⟩ := toRoot a
  obtain ⟨i, j, k⟩ := forward (g.1.adj e) (by rw [h]; trivial)
  intro back
  obtain ⟨r, s, t⟩ := forward (g.1.adj back) (by rw [k]; simp [fresh])
  rw [h] at t
  contradiction

theorem flip_fixed (p : ℕ → Bool) (w : W) (h : ∀ i, i < depth w → p i = false) :
    flipAt p w = w := by
  induction w with
  | root => rfl
  | node d a w ih =>
    simp only [depth] at h
    have eq := ih (fun i hi => h i (by omega))
    simp [flipAt, eq, h (depth w) (by omega)]

/-- 把最后两个新字母调到标准值，保持此前深度内的每个词不变。 -/
theorem extendRay (n : ℕ) (a b : Bool) :
    ∃ τ : V ≃ V, Good τ ∧
      (∀ v : V, depth v.val ≤ 2 * n → (τ v).val = v.val) ∧
      (∀ v : V, v.val = node true b (node false a (ray n)) → (τ v).val = ray (n + 1)) := by
  let p : ℕ → Bool := fun i => if i < 2 * n then false else if i = 2 * n then a else b
  obtain ⟨τ, k, m, e⟩ := liftPerm (flipAt p) trivial (flip_link p) (fun w _ => flip_twice p w)
  refine ⟨τ, ⟨k, m⟩, ?_, ?_⟩
  · intro v h
    rw [e]
    apply flip_fixed
    intro i hi
    simp [p, show i < 2 * n by omega]
  · intro v h
    have fixn : flipAt p (ray n) = ray n := by
      apply flip_fixed
      intro i hi
      rw [ray_depth] at hi
      simp [p, hi]
    have pa : p (2 * n) = a := by simp [p]
    have pb : p (2 * n + 1) = b := by simp [p]
    rw [e, h, flipAt, flipAt, fixn, depth, ray_depth, pa, pb, ray]
    cases a <;> cases b <;> rfl

theorem normalize (x : ℕ → V) (s : ℕ) (h : ∀ i, i < s → D.Adj (x i) (x (i + 1))) :
    ∃ σ : V ≃ V, Good σ ∧ ∀ i, i ≤ s → (σ (x i)).val = ray i := by
  induction s with
  | zero =>
    obtain ⟨σ, g, k⟩ := toRoot (x 0)
    refine ⟨σ, g, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact k
  | succ n ih =>
    obtain ⟨σ, g, k⟩ := ih (fun i hi => h i (by omega))
    have kn := k n le_rfl
    obtain ⟨a, b, hb⟩ := forward (g.1.adj (h n (by omega))) (by rw [kn]; exact ray_fresh n)
    rw [kn] at hb
    obtain ⟨τ, m, fixp, nextp⟩ := extendRay n a b
    refine ⟨σ.trans τ, g.comp m, ?_⟩
    intro i hi
    rw [Equiv.trans_apply]
    by_cases he : i = n + 1
    · subst i
      exact nextp _ hb
    have ki := k i (by omega)
    rw [fixp _ (by rw [ki, ray_depth]; omega), ki]

theorem highly : IsHighlyArcTransitive D := by
  intro s x y hx hy
  obtain ⟨σ, g, h⟩ := normalize x s hx.1
  obtain ⟨τ, k, m⟩ := normalize y s hy.1
  refine ⟨σ.trans τ.symm, (g.comp k.inv).auto, ?_⟩
  intro i hi
  have eq : σ (x i) = τ (y i) := Subtype.ext ((h i hi).trans (m i hi).symm)
  rw [Equiv.trans_apply, eq, Equiv.symm_apply_apply]

/-- 把中心移到根以后，出邻和入邻各自都由两位布尔值确定。 -/
theorem locallyFinite (a : V) :
    {w | D.Adj a w}.Finite ∧ {w | D.Adj w a}.Finite := by
  obtain ⟨σ, g, h⟩ := toRoot a
  let f : V → W := fun u => (σ u).val
  have hf : Function.Injective f := fun _ _ e => σ.injective (Subtype.ext e)
  let targets (c : Bool) := fun p : Bool × Bool => node (!c) p.2 (node c p.1 root)
  have fin (c : Bool) : (f ⁻¹' Set.range (targets c)).Finite :=
    (Set.finite_range (targets c)).preimage hf.injOn
  constructor
  · apply (fin false).subset
    intro w hw
    obtain ⟨i, j, k⟩ := forward (g.1.adj (show D.Adj a w from hw)) (by rw [h]; trivial)
    rw [h] at k
    exact ⟨(i, j), k.symm⟩
  · apply (fin true).subset
    intro w hw
    obtain ⟨t, l, m⟩ := g.1.adj (show D.Adj w a from hw)
    rw [h] at m
    obtain ⟨i, rfl⟩ := m.rev.grow trivial
    obtain ⟨j, k⟩ := l.rev.grow (by simp [fresh])
    exact ⟨(i, j), k.symm⟩

theorem neighbor (c : Bool) (w : W) (hw : valid w) : ∃ t, L c w t := by
  by_cases h : fresh c w
  · exact ⟨_, .down false h⟩
  cases w with
  | root => exact (h trivial).elim
  | node d a w =>
    have e : c = d := by simpa [fresh] using h
    subst d
    exact ⟨_, .up a hw.1⟩

theorem L.third (l : L c x y) : ∃ t, L c x t ∧ L c y t := by
  cases l with
  | down b h => exact ⟨_, .down (!b) h, .across h (by cases b <;> decide)⟩
  | up b h => exact ⟨_, .across (b := !b) h (by cases b <;> decide), .down (!b) h⟩
  | across h _ => exact ⟨_, .up _ h, .up _ h⟩

def common (a b : V) : Prop := ∃ t, D.Adj a t ∧ D.Adj b t

abbrev Reach := Relation.ReflTransGen common

/-- 共享第一类端点时，经三元组的第三条树边即可找到公共出邻。 -/
theorem firstColor (l : L false u.val v.val) : Reach u v := by
  obtain ⟨t, i, j⟩ := l.third
  obtain ⟨w, k⟩ := neighbor true t (i.ok u.property)
  exact .single ⟨⟨w, k.ok (i.ok u.property)⟩, ⟨t, i, k⟩, ⟨t, j, k⟩⟩

/-- 共享第二类端点时，先分别沿第一种颜色移动，再利用第二类三元组。 -/
theorem bothColors (l : L c u.val v.val) : Reach u v := by
  cases c with
  | false => exact firstColor l
  | true =>
    obtain ⟨t, i, j⟩ := l.third
    obtain ⟨x, hx⟩ := neighbor false u.val u.property
    obtain ⟨y, hy⟩ := neighbor false v.val v.property
    let a : V := ⟨x, hx.ok u.property⟩
    let b : V := ⟨y, hy.ok v.property⟩
    have mid : Reach a b :=
      .single ⟨⟨t, i.ok u.property⟩, ⟨u.val, hx.rev, i⟩, ⟨v.val, hy.rev, j⟩⟩
    exact (firstColor (u := u) (v := a) hx).trans
      (mid.trans (firstColor (u := b) (v := v) hy.rev))

theorem viaRoot (u : V) : Reach u base ∧ Reach base u := by
  obtain ⟨w, hw⟩ := u
  induction w with
  | root => exact ⟨.refl, .refl⟩
  | node d a w ih =>
    obtain ⟨out, back⟩ := ih hw.2
    have l : L d (node d a w) w := .up a hw.1
    exact ⟨(bothColors (u := ⟨_, hw⟩) (v := ⟨w, hw.2⟩) l).trans out,
      back.trans (bothColors (u := ⟨w, hw.2⟩) (v := ⟨_, hw⟩) l.rev)⟩

theorem universal : IsUniversal D := by
  intro a b c d _ _
  exact (viaRoot a).1.trans (viaRoot c).2

theorem hasEdge : ∃ a b, D.Adj a b :=
  ⟨base, ⟨ray 1, ray_valid 1⟩, node false false root, .down false trivial,
    .down false (by simp [fresh])⟩

end TreeEdges

open TreeEdges

theorem OMA.solution : type_of% @OMA.S_opg_universal_highly_arc_transitive_digraphs_c2.main := by
  exact ⟨V, D, unbounded, fun u e => asymmetric u u e e, asymmetric, hasEdge,
    locallyFinite, highly, universal⟩
