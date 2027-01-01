import OMAStatements.S_mo_495264_c2

namespace OMA.S_mo_495264_c2

/-!
正长度版本的反例是 ZFSet 上一个经过置换的成员关系。它没有成员环，
却有无参数可定义的非平凡自同构。若有双解释，自同构在另一方诱导的关系
是可定义的双模拟。ZF 的集合归纳和 Aczel 的强外延性都会使这个关系落在
对角线上。借助复合解释的可定义同构，原自同构也必须是恒等映射。
原帖的零长度情形则直接与空集及配对冲突，两个目标理论都有通常的集合模型。
-/

/-- 两个目标理论共同满足的性质。只需考虑无参数可定义的双模拟。 -/
def Rigid (M : World) : Prop :=
  ∀ p : F, Bisim M (p.rel M) → ∀ x y, p.rel M x y → x = y

theorem rigidZF {M : World} (h : ZF M) : Rigid M := by
  intro p hp x
  let f : F := .all 1 (.imp (.sub p 0 1) (.eq 0 1))
  apply h.2 f (fun _ => x) _ x
  change ∀ a, (∀ u, M.E u a → ∀ w, p.rel M u w → u = w) →
    ∀ b, p.rel M a b → a = b
  intro a ih b hab
  apply h.1.1
  intro t
  constructor
  · intro ht
    obtain ⟨w, hw, htw⟩ := (hp a b hab).1 t ht
    exact (ih t ht w htw).symm ▸ hw
  · intro ht
    obtain ⟨u, hu, hut⟩ := (hp a b hab).2 t ht
    exact ih u hu t hut ▸ hu

theorem rigidAczel {M : World} (h : Aczel M) : Rigid M := by
  intro p hp x y hxy
  exact h.2 (.sub p 0 1) (fun _ => x) hp x y hxy

theorem invariant {M : World} (g : M.U ≃ M.U)
    (hg : ∀ x y, M.E (g x) (g y) ↔ M.E x y)
    (p : F) (v : ℕ → M.U) :
    p.eval M (fun k => g (v k)) ↔ p.eval M v := by
  induction p generalizing v with
  | eq i j => exact g.injective.eq_iff
  | mem i j => exact hg _ _
  | neg p ih => exact not_congr (ih v)
  | conj p q ih jh => exact and_congr (ih v) (jh v)
  | disj p q ih jh => exact or_congr (ih v) (jh v)
  | imp p q ih jh => exact imp_congr (ih v) (jh v)
  | iff' p q ih jh => exact iff_congr (ih v) (jh v)
  | sub p i j ih =>
    simp only [F.eval]
    simpa only [args, apply_ite g] using! ih (args M (v i) (v j))
  | all i p ih =>
    simp only [F.eval]
    rw [← g.forall_congr_right]
    exact forall_congr' fun x => by
      simpa only [apply_ite g] using ih (fun k => if k = i then x else v k)
  | ex i p ih =>
    simp only [F.eval]
    rw [← g.exists_congr_right]
    exact exists_congr fun x => by
      simpa only [apply_ite g] using ih (fun k => if k = i then x else v k)

theorem invRel {M : World} (g : M.U ≃ M.U)
    (hg : ∀ x y, M.E (g x) (g y) ↔ M.E x y)
    (p : F) (x y : M.U) : p.rel M (g x) (g y) ↔ p.rel M x y := by
  simpa only [F.rel, args, apply_ite g] using! invariant g hg p (args M x y)

/-- 已知一次解释和复合解释的代表元映射，可以恢复中间那一步。
相等公式保证这个构造与代表元的选择无关。 -/
theorem factorPresentation {M N K : World} {i j : F → F}
    {P : M.U → N.U → Prop} {A : M.U → K.U → Prop}
    (hP : Presents M N P i) (hA : Presents M K A (i ∘ j)) :
    ∃ Q, Presents N K Q j ∧ (∀ x z, A x z ↔ ∃ y, P x y ∧ Q y z) := by
  let Q (y : N.U) (z : K.U) := ∃ x, P x y ∧ A x z
  have pull (p : F) (x x' : M.U) :
      (∃ y y', P x y ∧ P x' y' ∧ (j p).rel N y y') ↔
      ∃ z z', A x z ∧ A x' z' ∧ p.rel K z z' :=
    (hP.2.2 (j p) x x').symm.trans (hA.2.2 p x x')
  have compose (x : M.U) (z : K.U) : A x z ↔ ∃ y, P x y ∧ Q y z := by
    constructor
    · intro h
      obtain ⟨y, _, hy, _⟩ := (pull (.eq 0 1) x x).mpr ⟨z, z, h, h, rfl⟩
      exact ⟨y, hy, x, hy, h⟩
    · rintro ⟨y, hxy, x', hx', hz⟩
      obtain ⟨w, w', hw, hw', he⟩ := (pull (.eq 0 1) x' x').mpr ⟨z, z, hz, hz, rfl⟩
      rw [← hP.2.1 _ _ _ hx' hw, ← hP.2.1 _ _ _ hx' hw'] at he
      obtain ⟨v, u, hv, hu, he'⟩ := (pull (.eq 0 1) x x').mp ⟨y, y, hxy, hx', he⟩
      have ev : v = z := (show v = u from he').trans (hA.2.1 _ _ _ hu hz)
      exact ev ▸ hv
  refine ⟨Q, ⟨?_, ?_, ?_⟩, compose⟩
  · intro z
    obtain ⟨x, hx⟩ := hA.1 z
    obtain ⟨y, _, hy⟩ := (compose x z).mp hx
    exact ⟨y, hy⟩
  · intro y z z' hz hz'
    obtain ⟨x, hx⟩ := hP.1 y
    exact hA.2.1 x _ _ ((compose _ _).mpr ⟨y, hx, hz⟩) ((compose _ _).mpr ⟨y, hx, hz'⟩)
  · intro p y y'
    obtain ⟨x, hx⟩ := hP.1 y
    obtain ⟨x', hx'⟩ := hP.1 y'
    constructor
    · intro h
      obtain ⟨z, z', hz, hz', he⟩ := (pull p x x').mp ⟨_, _, hx, hx', h⟩
      exact ⟨z, z', ⟨_, hx, hz⟩, ⟨_, hx', hz'⟩, he⟩
    · rintro ⟨z, z', hz, hz', he⟩
      obtain ⟨w, w', hw, hw', h⟩ := (pull p x x').mpr
        ⟨z, z', (compose _ _).mpr ⟨y, hx, hz⟩, (compose _ _).mpr ⟨y', hx', hz'⟩, he⟩
      rw [hP.2.1 _ _ _ hx hw, hP.2.1 _ _ _ hx' hw']
      exact h

/-- 若 N 的可定义双模拟只关联相等的点，则双解释迫使 M 的每个无参数可定义
自同构都平凡。两次分解得到的 P₀ 与 P 不必相同，但它们定义同一解释等价关系。 -/
theorem transfer {M N : World} {i j : F → F} {a b : F} {P₀ : M.U → N.U → Prop}
    (hP₀ : Presents M N P₀ i)
    (hA : Presents M M (a.rel M) (i ∘ j)) (hB : Presents N N (b.rel N) (j ∘ i))
    (rig : Rigid N)
    (g : M.U ≃ M.U) (hg : ∀ x y, M.E (g x) (g y) ↔ M.E x y)
    (p : F) (hp : ∀ x y, p.rel M x y ↔ g x = y) (x : M.U) : g x = x := by
  obtain ⟨Q, hQ, ha⟩ := factorPresentation hP₀ hA
  obtain ⟨P, hP, hb⟩ := factorPresentation hQ hB
  have dom (s : M.U) : (∃ t, P (g s) t) ↔ ∃ t, P s t := by
    have d (u : M.U) : (i (.eq 0 1)).rel M u u ↔ ∃ t, P u t := by
      rw [hP.2.2]
      exact ⟨fun ⟨v, _, hv, _⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, v, hv, hv, rfl⟩⟩
    rw [← d, ← d, invRel g hg]
  have mem (s t : M.U) (u v : N.U) (hs : P s u) (ht : P t v) :
      (i (.mem 0 1)).rel M s t ↔ N.E u v := by
    rw [hP.2.2]
    constructor
    · rintro ⟨u', v', hu, hv, he⟩
      rw [hP.2.1 _ _ _ hs hu, hP.2.1 _ _ _ ht hv]
      exact he
    · exact fun he => ⟨u, v, hs, ht, he⟩
  /- 在 N 中将图像公式 j p 沿复合解释的同构 b 送回原域。
  得到的关系恰好关联代表元 s 和 g s 在 N 中表示的点。 -/
  let d : F := .ex 2 (.ex 3 (.conj (.sub b 2 0)
    (.conj (.sub b 3 1) (.sub (j p) 2 3))))
  have hd (u v : N.U) : d.rel N u v ↔ ∃ s, P s u ∧ P (g s) v := by
    change (∃ w z, b.rel N w u ∧ b.rel N z v ∧ (j p).rel N w z) ↔ _
    constructor
    · rintro ⟨w, z, hw, hz, hp'⟩
      obtain ⟨s, hs, hu⟩ := (hb _ _).mp hw
      obtain ⟨t, ht, hv⟩ := (hb _ _).mp hz
      obtain ⟨s', t', hs', ht', hst⟩ := (hQ.2.2 p w z).mp hp'
      rw [← hQ.2.1 _ _ _ hs hs', ← hQ.2.1 _ _ _ ht ht', hp] at hst
      exact ⟨s, hu, hst.symm ▸ hv⟩
    · rintro ⟨s, hu, hv⟩
      obtain ⟨w, hw⟩ := hQ.1 s
      obtain ⟨z, hz⟩ := hQ.1 (g s)
      exact ⟨w, z, (hb _ _).mpr ⟨_, hw, hu⟩, (hb _ _).mpr ⟨_, hz, hv⟩,
        (hQ.2.2 _ _ _).mpr ⟨_, _, hw, hz, (hp _ _).mpr rfl⟩⟩
  have bis : Bisim N (d.rel N) := by
    intro u v huv
    obtain ⟨t, hu, hv⟩ := (hd _ _).mp huv
    constructor
    · intro w he
      obtain ⟨s, hw⟩ := hP.1 w
      obtain ⟨z, hz⟩ := (dom s).mpr ⟨w, hw⟩
      refine ⟨z, ?_, (hd _ _).mpr ⟨s, hw, hz⟩⟩
      rw [← mem _ _ _ _ hz hv, invRel g hg, mem _ _ _ _ hw hu]
      exact he
    · intro z he
      obtain ⟨s', hz⟩ := hP.1 z
      obtain ⟨s, rfl⟩ := g.surjective s'
      obtain ⟨w, hw⟩ := (dom s).mp ⟨z, hz⟩
      refine ⟨w, ?_, (hd _ _).mpr ⟨s, hw, hz⟩⟩
      rw [← mem _ _ _ _ hz hv, invRel g hg, mem _ _ _ _ hw hu] at he
      exact he
  obtain ⟨u, hu⟩ := hQ.1 x
  obtain ⟨s, hs⟩ := hP₀.1 u
  obtain ⟨v, hv, hx⟩ := (ha _ _).mp ((invRel g hg a s x).mpr ((ha _ _).mpr ⟨u, hs, hu⟩))
  have hs' := (hP₀.2.2 (.eq 0 1) s s).mpr ⟨u, u, hs, hs, rfl⟩
  obtain ⟨w, _, hw, _⟩ := (hP.2.2 (.eq 0 1) s s).mp hs'
  obtain ⟨z, hz⟩ := (dom s).mpr ⟨w, hw⟩
  have ew := rig d bis w z ((hd _ _).mpr ⟨s, hw, hz⟩)
  have key := (hP.2.2 (.eq 0 1) s (g s)).mpr ⟨w, z, hw, hz, ew⟩
  obtain ⟨u', v', hu', hv', e⟩ := (hP₀.2.2 (.eq 0 1) s (g s)).mp key
  have he : u = v := (hP₀.2.1 _ _ _ hs hu').trans
    ((show u' = v' from e).trans (hP₀.2.1 _ _ _ hv' hv))
  exact hQ.2.1 _ _ _ hx (he ▸ hu)

abbrev V := ZFSet.{0}

/-- 对集合的外延作置换。每个小集合仍能作为某个对象的外延，
因此可以直接验证分离与替换模式。 -/
def twist (e : V ≃ V) : World := ⟨V, fun t x => t ∈ e x⟩

def InductiveSet (e : V ≃ V) : Prop :=
  ∃ a : V, e.symm ∅ ∈ e a ∧
    ∀ x ∈ e a, e.symm (insert x (e x)) ∈ e a

theorem baseTwist (e : V ≃ V) (hi : InductiveSet e) : Base (twist e) := by
  let (f : V → V) : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  refine ⟨?_, ⟨e.symm ∅, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact e.injective (SetLike.ext h)
  · change ∀ t : V, t ∉ e (e.symm ∅)
    simp
  · intro x y
    refine ⟨e.symm {x, y}, ?_⟩
    change ∀ t : V, t ∈ e (e.symm {x, y}) ↔ t = x ∨ t = y
    intro t
    rw [Equiv.apply_symm_apply]
    exact ZFSet.mem_pair
  · intro x
    refine ⟨e.symm (ZFSet.sUnion ((e x).image e)), ?_⟩
    change ∀ t : V, t ∈ e (e.symm _) ↔ ∃ z : V, z ∈ e x ∧ t ∈ e z
    intro t
    rw [Equiv.apply_symm_apply, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨u, hu, ht⟩
      obtain ⟨z, hz, rfl⟩ := ZFSet.mem_image.mp hu
      exact ⟨z, hz, ht⟩
    · rintro ⟨z, hz, ht⟩
      exact ⟨e z, ZFSet.mem_image.mpr ⟨z, hz, rfl⟩, ht⟩
  · intro x
    refine ⟨e.symm ((e x).powerset.image e.symm), ?_⟩
    change ∀ t : V, t ∈ e (e.symm _) ↔ ∀ z : V, z ∈ e t → z ∈ e x
    intro t
    rw [Equiv.apply_symm_apply, ZFSet.mem_image]
    simp only [Equiv.symm_apply_eq, ZFSet.mem_powerset, ZFSet.subset_def]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨e t, h, rfl⟩⟩
  · obtain ⟨a, ha, hs⟩ := hi
    refine ⟨a, e.symm ∅, ?_, ha, fun x hx => ⟨_, hs x hx, ?_⟩⟩
    · change ∀ t : V, t ∉ e (e.symm ∅)
      simp
    · change ∀ t : V, t ∈ e (e.symm _) ↔ t ∈ e x ∨ t = x
      intro t
      rw [Equiv.apply_symm_apply]
      exact ZFSet.mem_insert_iff.trans or_comm
  · intro p v x
    let r : V → Prop := fun t => p.inst (twist e) v t t
    refine ⟨e.symm ((e x).sep r), ?_⟩
    change ∀ t : V, t ∈ e (e.symm _) ↔ t ∈ e x ∧ r t
    simp
  · intro p v x h
    let r : V → V → Prop := p.inst (twist e) v
    change ∀ t ∈ e x, ∃! y, r t y at h
    choose f hf using fun t : ↥(e x) => (h t t.property).exists
    refine ⟨e.symm (ZFSet.range f), ?_⟩
    change ∀ y : V, y ∈ e (e.symm _) ↔ ∃ t ∈ e x, r t y
    intro y
    rw [Equiv.apply_symm_apply, ZFSet.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, t.property, hf t⟩
    · rintro ⟨t, ht, hy⟩
      exact ⟨⟨t, ht⟩, (h t ht).unique (hf ⟨t, ht⟩) hy⟩

theorem anyBase (e : V ≃ V) : Base (twist e) := by
  apply baseTwist
  let f : ℕ → V := Nat.rec (motive := fun _ => V) (e.symm ∅)
    (fun _ x => e.symm (insert x (e x)))
  refine ⟨e.symm (ZFSet.range f), ?_⟩
  rw [Equiv.apply_symm_apply]
  refine ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hx
  exact ZFSet.mem_range.mpr ⟨n+1, rfl⟩

theorem usual : ZF (twist (Equiv.refl V)) ∧ Aczel (twist (Equiv.refl V)) := by
  refine ⟨⟨anyBase _, ?_⟩, anyBase _, ?_⟩
  · intro p v h x
    exact ZFSet.inductionOn (p := fun y => p.inst _ v y y) x h
  · intro p v h x
    apply ZFSet.inductionOn (p := fun u => ∀ y, p.inst _ v u y → u = y) x
    intro a ih b hab
    apply SetLike.ext
    intro t
    constructor
    · intro ht
      obtain ⟨w, hw, htw⟩ := (h a b hab).1 t ht
      exact (ih t ht w htw).symm ▸ hw
    · intro ht
      obtain ⟨u, hu, hut⟩ := (h a b hab).2 t ht
      exact ih u hu t hut ▸ hu

theorem printed (M : World) (h : Cyclic 0 M) : False := by
  obtain ⟨e, he⟩ := h.1.2.1
  obtain ⟨a, ha⟩ := h.1.2.2.1 e e
  have d (x : M.U) : Describes M (.mem 0 1) (fun _ => e) x := fun _ => Iff.rfl
  have eq := h.2 0 (.mem 0 1) (fun _ => e) (fun _ _ => rfl) a e (d a) (d e)
  exact he e (eq ▸ (ha e).mpr (Or.inl rfl))

/- 把从空集开始反复取单元素集得到的序列拆成两条链。第一条仍从空集开始，
第二条用整数编号，chain z 的唯一元素是 chain (z+1)。其余集合的外延保持不变。 -/

def tower : ℕ → V
  | 0 => ∅
  | n+1 => {tower n}

theorem tower_inj : Function.Injective tower := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => exact False.elim (ZFSet.notMem_empty (tower n) (h ▸
        (show tower n ∈ tower (n+1) from ZFSet.mem_singleton.mpr rfl) : tower n ∈ tower 0))
  | succ m ih =>
    intro n h
    cases n with
    | zero => exact False.elim (ZFSet.notMem_empty (tower m) (h ▸
        (show tower m ∈ tower (m+1) from ZFSet.mem_singleton.mpr rfl) : tower m ∈ tower 0))
    | succ n => exact congrArg Nat.succ (ih (ZFSet.singleton_inj.mp h))

noncomputable section

def num : (ℕ ⊕ ℤ) ≃ ℕ := Classical.choice inferInstance

def idx : ℕ ⊕ ℤ → ℕ
  | .inl 0 => 0
  | .inl (n+1) => num (.inl n) + 1
  | .inr z => num (.inr (z+1)) + 1

def prev : ℕ ⊕ ℤ → ℕ ⊕ ℤ
  | .inl n => .inl (n+1)
  | .inr z => .inr (z-1)

def renum : (ℕ ⊕ ℤ) ≃ ℕ where
  toFun := idx
  invFun
    | 0 => .inl 0
    | n+1 => prev (num.symm n)
  left_inv := by
    rintro ((_|n)|z)
    · rfl
    · simp [idx, prev]
    · simp [idx, prev]
  right_inv := by
    rintro (_|n)
    · rfl
    · change idx (prev (num.symm n)) = n+1
      have h (i : ℕ ⊕ ℤ) : idx (prev i) = num i + 1 := by
        cases i <;> simp [prev, idx]
      rw [h, Equiv.apply_symm_apply]

def emb : ℕ ↪ V := ⟨tower, tower_inj⟩
def E : Equiv.Perm V := Equiv.Perm.viaEmbedding (num.symm.trans renum) emb
def tag (i : ℕ ⊕ ℤ) := emb (num i)
def chain (z : ℤ) := tag (.inr z)
def edge (x y : V) : Prop := x ∈ E y

theorem tag_ext (i : ℕ ⊕ ℤ) : E (tag i) = tower (idx i) := by
  unfold E tag
  rw [Equiv.Perm.viaEmbedding_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem chain_inj : Function.Injective chain :=
  fun _ _ h => Sum.inr.inj (num.injective (emb.injective h))

theorem chain_ext (z : ℤ) : E (chain z) = {chain (z+1)} := tag_ext (.inr z)

theorem chain_edge {z : ℤ} {x : V} : edge x (chain z) ↔ x = chain (z+1) := by
  rw [edge, chain_ext, ZFSet.mem_singleton]

theorem edge_ind {p : V → Prop} (hc : ∀ z, p (chain z))
    (hs : ∀ x, (∀ y, edge y x → p y) → p x) (x : V) : p x := by
  have ht (i : ℕ ⊕ ℤ) : p (tag i) := by
    cases i with
    | inr z => exact hc z
    | inl n =>
      induction n with
      | zero =>
        apply hs
        intro y hy
        simp [edge, tag_ext, idx, tower] at hy
      | succ n ih =>
        apply hs
        intro y hy
        rw [edge, tag_ext, idx, tower, ZFSet.mem_singleton] at hy
        exact hy.symm ▸ ih
  apply ZFSet.inductionOn (p := p) x
  intro a ih
  by_cases h : a ∈ Set.range emb
  · obtain ⟨n, rfl⟩ := h
    obtain ⟨i, rfl⟩ := num.surjective n
    exact ht i
  · apply hs
    unfold edge E
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
    exact ih

theorem appendEdge {x y z : V} (n : ℕ) (h : Walk (twist E) n x y)
    (hy : edge z y) : Walk (twist E) (n+1) x z := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact ⟨_, hy, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, h'⟩ := h
    exact ⟨_, ht, ih h'⟩

theorem walkChain {x : V} (n : ℕ) (z : ℤ) (h : Walk (twist E) n (chain z) x) :
    chain (z + n) = x := by
  induction n generalizing z with
  | zero => simpa only [Nat.cast_zero, add_zero] using! h
  | succ n ih =>
    obtain ⟨y, hy, h'⟩ := h
    have eq := chain_edge.mp (show edge y (chain z) from hy)
    subst y
    rw [show z + ((n+1 : ℕ) : ℤ) = z + 1 + n by omega]
    exact ih _ h'

theorem acyclic (x : V) : ∀ n, ¬ Walk (twist E) (n+1) x x := by
  induction x using edge_ind with
  | hc z =>
    intro n h
    have := chain_inj (walkChain (n+1) z h)
    omega
  | hs a ih =>
    intro n h
    obtain ⟨y, hy, h'⟩ := h
    exact ih y hy n (appendEdge n h' hy)

theorem model : Cyclic 1 (twist E) := by
  refine ⟨anyBase E, ?_⟩
  intro n p v h a b ha _
  exact (acyclic a n (h a ha)).elim

/-- 这条双向无限链恰好由遗传单元素集组成，因而可以无参数定义。 -/
def special (x : V) : Prop :=
  ∃ s : V, edge x s ∧ ∀ u, edge u s →
    ∃ t, edge t s ∧ ∀ w, edge w u ↔ w = t

theorem special_chain (z : ℤ) : special (chain z) := by
  refine ⟨E.symm (ZFSet.range chain), ?_, ?_⟩
  · rw [edge, Equiv.apply_symm_apply]
    exact ZFSet.mem_range.mpr ⟨z, rfl⟩
  · intro u hu
    rw [edge, Equiv.apply_symm_apply, ZFSet.mem_range] at hu
    obtain ⟨i, rfl⟩ := hu
    refine ⟨chain (i+1), ?_, fun _ => chain_edge⟩
    rw [edge, Equiv.apply_symm_apply]
    exact ZFSet.mem_range.mpr ⟨_, rfl⟩

theorem edge_ext {x y : V} (h : ∀ w, edge w x ↔ edge w y) : x = y :=
  E.injective (SetLike.ext h)

theorem is_chain (x : V) : special x → ∃ z, x = chain z := by
  induction x using edge_ind with
  | hc z => exact fun _ => ⟨z, rfl⟩
  | hs x ih =>
    rintro ⟨s, hx, hs⟩
    obtain ⟨t, ht, hu⟩ := hs x hx
    obtain ⟨z, rfl⟩ := ih t ((hu t).mpr rfl) ⟨s, ht, hs⟩
    refine ⟨z-1, edge_ext fun w => ?_⟩
    rw [hu, chain_edge, sub_add_cancel]

/- 以下在模型内使用 Kuratowski 有序对。见证 s 是模型内关系编码 E.symm s 的外延。
LiftRel A 汇集所有与约束 A 相容的集合双模拟。 -/
def up (x y : V) := E.symm {x, y}
def code (x y : V) := up (up x x) (up x y)

theorem mem_up (t x y : V) : edge t (up x y) ↔ t = x ∨ t = y := by
  rw [edge, up, Equiv.apply_symm_apply, ZFSet.mem_pair]

theorem up_eq {x y u v : V} (h : up x y = up u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hh (t : V) : (t = x ∨ t = y) ↔ t = u ∨ t = v := by
    rw [← mem_up, h, mem_up]
  have hx := (hh x).mp (Or.inl rfl)
  have hy := (hh y).mp (Or.inr rfl)
  have hu := (hh u).mpr (Or.inl rfl)
  have hv := (hh v).mpr (Or.inr rfl)
  grind

theorem code_inj {x y u v : V} (h : code x y = code u v) : x = u ∧ y = v := by
  rcases up_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have a := up_eq h1 <;> have b := up_eq h2 <;> grind

def Good (A : V → V → Prop) (s : V) : Prop :=
  (∀ x y, code x y ∈ s → A x y) ∧
  Bisim (twist E) (fun x y => code x y ∈ s)

def LiftRel (A : V → V → Prop) (x y : V) : Prop :=
  ∃ s : V, code x y ∈ s ∧ Good A s

theorem lifted_bisim (A : V → V → Prop) : Bisim (twist E) (LiftRel A) := by
  rintro x y ⟨s, hxy, h⟩
  obtain ⟨hl, hr⟩ := h.2 x y hxy
  constructor
  · intro u hu
    obtain ⟨w, hw, hh⟩ := hl u hu
    exact ⟨w, hw, s, hh, h⟩
  · intro w hw
    obtain ⟨u, hu, hh⟩ := hr w hw
    exact ⟨u, hu, s, hh, h⟩

theorem lifted_cond {A : V → V → Prop} {x y : V} (h : LiftRel A x y) : A x y := by
  obtain ⟨s, hxy, hs⟩ := h
  exact hs.1 x y hxy

/-- 链上平移的整个图像是小集合，能作为双模拟的编码。 -/
theorem lift_chain (A : V → V → Prop) (k : ℤ)
    (hc : ∀ z, A (chain z) (chain (z+k))) (z : ℤ) :
    LiftRel A (chain z) (chain (z+k)) := by
  let f (i : ℤ) := code (chain i) (chain (i+k))
  refine ⟨ZFSet.range f, ZFSet.mem_range.mpr ⟨z, rfl⟩, ?_, ?_⟩
  · intro x y h
    obtain ⟨i, he⟩ := ZFSet.mem_range.mp h
    obtain ⟨rfl, rfl⟩ := code_inj (show code (chain i) (chain (i+k)) = code x y from he)
    exact hc i
  · intro x y h
    obtain ⟨i, he⟩ := ZFSet.mem_range.mp h
    obtain ⟨rfl, rfl⟩ := code_inj (show code (chain i) (chain (i+k)) = code x y from he)
    have nextPair : code (chain (i+1)) (chain (i+k+1)) ∈ ZFSet.range f := by
      rw [show i+k+1 = i+1+k by omega]
      exact ZFSet.mem_range.mpr ⟨i+1, rfl⟩
    constructor
    · intro u hu
      have hu' := chain_edge.mp (show edge u (chain i) from hu)
      subst u
      exact ⟨_, chain_edge.mpr rfl, nextPair⟩
    · intro w hw
      have hw' := chain_edge.mp (show edge w (chain (i+k)) from hw)
      subst w
      exact ⟨_, chain_edge.mpr rfl, nextPair⟩

/-- 为每个元素取一个局部双模拟，把这些双模拟的并与根节点对合起来。 -/
theorem lift_step (A : V → V → Prop) (x : V) (ha : ∀ y, A x y)
    (ih : ∀ t, edge t x → ∃ y, LiftRel A t y) : ∃ y, LiftRel A x y := by
  choose f hf using fun t : ↥(E x) => ih t t.property
  unfold LiftRel at hf
  choose s hs using hf
  let y := E.symm (ZFSet.range f)
  let r := insert (code x y) (ZFSet.sUnion (ZFSet.range s))
  have hr (t : V) : t ∈ r ↔ t = code x y ∨ ∃ i, t ∈ s i := by
    rw [show r = insert (code x y) (ZFSet.sUnion (ZFSet.range s)) from rfl, ZFSet.mem_insert_iff, ZFSet.mem_sUnion]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨z, hz, ht⟩
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨i, ht⟩
    · rintro ⟨i, ht⟩
      exact ⟨s i, ZFSet.mem_range.mpr ⟨_, rfl⟩, ht⟩
  have hy (u : V) : edge u y ↔ ∃ i, f i = u := by
    rw [edge, show y = E.symm _ from rfl, Equiv.apply_symm_apply, ZFSet.mem_range]
  refine ⟨y, r, (hr _).mpr (.inl rfl), ?_, ?_⟩
  · intro a b h
    rcases (hr _).mp h with hh | ⟨i, hi⟩
    · obtain ⟨rfl, rfl⟩ := code_inj hh
      exact ha _
    · exact (hs i).2.1 a b hi
  · intro a b h
    rcases (hr _).mp h with hh | ⟨i, hi⟩
    · obtain ⟨ea, eb⟩ := code_inj hh
      subst a
      subst b
      constructor
      · intro u hu
        let t : ↥(E x) := ⟨u, hu⟩
        exact ⟨f t, (hy _).mpr ⟨t, rfl⟩, (hr _).mpr (.inr ⟨t, (hs t).1⟩)⟩
      · intro w hw
        obtain ⟨t, rfl⟩ := (hy w).mp hw
        exact ⟨t.val, t.property, (hr _).mpr (.inr ⟨t, (hs t).1⟩)⟩
    · obtain ⟨hl, hr'⟩ := (hs i).2.2 a b hi
      constructor
      · intro u hu
        obtain ⟨w, hw, he⟩ := hl u hu
        exact ⟨w, hw, (hr _).mpr (.inr ⟨i, he⟩)⟩
      · intro w hw
        obtain ⟨u, hu, he⟩ := hr' w hw
        exact ⟨u, hu, (hr _).mpr (.inr ⟨i, he⟩)⟩

theorem lift_total (A : V → V → Prop) (k : ℤ)
    (hc : ∀ z, A (chain z) (chain (z+k)))
    (hn : ∀ x, ¬special x → ∀ y, A x y) (x : V) : ∃ y, LiftRel A x y := by
  induction x using edge_ind with
  | hc z => exact ⟨_, lift_chain A k hc z⟩
  | hs a ih =>
    by_cases h : special a
    · obtain ⟨z, rfl⟩ := is_chain a h
      exact ⟨_, lift_chain A k hc z⟩
    · exact lift_step A a (hn a h) ih

def forward (x y : V) : Prop := special x → edge y x
def backward (x y : V) : Prop := ∀ z, x = chain z → y = chain (z-1)

theorem forward_total (x : V) : ∃ y, LiftRel forward x y :=
  lift_total forward 1 (fun _ _ => chain_edge.mpr rfl)
    (fun _ h _ h' => (h h').elim) x

theorem backward_total (x : V) : ∃ y, LiftRel backward x y := by
  apply lift_total backward (-1) _ _ x
  · intro i z h
    rw [chain_inj h, sub_eq_add_neg]
  · rintro a ha b z rfl
    exact (ha (special_chain z)).elim

theorem forward_eq {z : ℤ} {y : V} (h : LiftRel forward (chain z) y) :
    y = chain (z+1) := chain_edge.mp (lifted_cond h (special_chain z))

theorem backward_eq {z : ℤ} {y : V} (h : LiftRel backward (chain z) y) :
    y = chain (z-1) := lifted_cond h z rfl

/-- 将两个方向的平移按任一次序复合都固定整条链。
在链外归纳可知复合关系只关联相等的点。 -/
theorem cancel_lifts (A B : V → V → Prop)
    (hc : ∀ i y z, LiftRel A (chain i) y → LiftRel B y z → chain i = z)
    (x : V) : ∀ y z, LiftRel A x y → LiftRel B y z → x = z := by
  induction x using edge_ind with
  | hc i => exact hc i
  | hs a ih =>
    intro b c hab hbc
    obtain ⟨h₁, h₂⟩ := lifted_bisim A a b hab
    obtain ⟨h₃, h₄⟩ := lifted_bisim B b c hbc
    apply edge_ext
    intro t
    constructor
    · intro ht
      obtain ⟨w, hw, htw⟩ := h₁ t ht
      obtain ⟨u, hu, hwu⟩ := h₃ w hw
      have e := ih t ht w u htw hwu
      exact e.symm ▸ (show edge u c from hu)
    · intro ht
      obtain ⟨w, hw, hwt⟩ := h₄ t ht
      obtain ⟨u, hu, huw⟩ := h₂ w hw
      have e := ih u hu w t huw hwt
      exact e ▸ (show edge u a from hu)

theorem cancel_fb (x y z : V) (h : LiftRel forward x y) (h' : LiftRel backward y z) :
    x = z := by
  refine cancel_lifts forward backward ?_ x y z h h'
  intro i u v hu hv
  rw [forward_eq hu] at hv
  rw [backward_eq hv, add_sub_cancel_right]

theorem cancel_bf (x y z : V) (h : LiftRel backward x y) (h' : LiftRel forward y z) :
    x = z := by
  refine cancel_lifts backward forward ?_ x y z h h'
  intro i u v hu hv
  rw [backward_eq hu] at hv
  rw [forward_eq hv, sub_add_cancel]

def shift : V ≃ V where
  toFun x := (forward_total x).choose
  invFun y := (backward_total y).choose
  left_inv x := (cancel_fb _ _ _ (forward_total x).choose_spec
    (backward_total _).choose_spec).symm
  right_inv y := (cancel_bf _ _ _ (backward_total y).choose_spec
    (forward_total _).choose_spec).symm

theorem shift_rel (x y : V) : LiftRel forward x y ↔ shift x = y := by
  constructor
  · intro h
    have he : x = shift.symm y := cancel_fb _ _ _ h (backward_total y).choose_spec
    rw [he, Equiv.apply_symm_apply]
  · rintro rfl
    exact (forward_total x).choose_spec

theorem shift_mem (x y : V) : edge (shift x) (shift y) ↔ edge x y := by
  obtain ⟨hl, hr⟩ := lifted_bisim forward y (shift y) ((shift_rel _ _).mpr rfl)
  constructor
  · intro h
    obtain ⟨u, hu, h'⟩ := hr _ h
    have e := shift.injective ((shift_rel _ _).mp h')
    exact e ▸ (show edge u y from hu)
  · intro h
    obtain ⟨u, hu, h'⟩ := hl _ h
    have e := (shift_rel _ _).mp h'
    exact e.symm ▸ (show edge u (shift y) from hu)

/- 平移图像的一阶定义。变量 0 和 1 是两个实参，2 表示局部双模拟。
3 和 4 取遍该关系中的有序对，5 和 6 用于匹配两边的元素，7 至 10 用于解码。 -/

def specialF : F :=
  .ex 1 (.conj (.mem 0 1) (.all 2 (.imp (.mem 2 1)
    (.ex 3 (.conj (.mem 3 1) (.all 4 (.iff' (.mem 4 2) (.eq 4 3))))))))

def pairF (a x y : ℕ) : F :=
  .all 10 (.iff' (.mem 10 a) (.disj (.eq 10 x) (.eq 10 y)))

def lookupF (x y : ℕ) : F :=
  .ex 7 (.ex 8 (.ex 9 (.conj (.mem 7 2) (.conj (pairF 7 8 9)
    (.conj (pairF 8 x x) (pairF 9 x y))))))

def shiftF : F :=
  .ex 2 (.conj (lookupF 0 1)
    (.conj
      (.all 3 (.all 4 (.imp (lookupF 3 4) (.imp (.sub specialF 3 3) (.mem 4 3)))))
      (.all 3 (.all 4 (.imp (lookupF 3 4)
        (.conj
          (.all 5 (.imp (.mem 5 3) (.ex 6 (.conj (.mem 6 4) (lookupF 5 6)))))
          (.all 6 (.imp (.mem 6 4) (.ex 5 (.conj (.mem 5 3) (lookupF 5 6)))))))))))

def IsUp (a x y : V) : Prop := ∀ t, edge t a ↔ t = x ∨ t = y

def lookup (r x y : V) : Prop :=
  ∃ a b c, edge a r ∧ IsUp a b c ∧ IsUp b x x ∧ IsUp c x y

theorem lookup_iff (r x y : V) : lookup r x y ↔ code x y ∈ E r := by
  have unique (a u v : V) (h : IsUp a u v) : a = up u v :=
    edge_ext fun t => (h t).trans (mem_up t u v).symm
  constructor
  · rintro ⟨a, b, c, ha, h₁, h₂, h₃⟩
    rw [unique a b c h₁, unique b x x h₂, unique c x y h₃] at ha
    exact ha
  · intro h
    exact ⟨code x y, up x x, up x y, h, fun _ => mem_up _ _ _,
      fun _ => mem_up _ _ _, fun _ => mem_up _ _ _⟩

set_option maxHeartbeats 800000 in
theorem shift_def (x y : V) : shiftF.rel (twist E) x y ↔ shift x = y := by
  rw [← shift_rel]
  change (∃ r : V, lookup r x y ∧ (∀ a b, lookup r a b → forward a b) ∧
    Bisim (twist E) (lookup r)) ↔ LiftRel forward x y
  have eq (r : V) : lookup r = fun a b => code a b ∈ E r :=
    funext fun a => funext fun b => propext (lookup_iff r a b)
  simp only [eq]
  change (∃ r : V, code x y ∈ E r ∧ Good forward (E r)) ↔ _
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨E r, hr⟩
  · rintro ⟨s, hs⟩
    exact ⟨E.symm s, by rw [Equiv.apply_symm_apply]; exact hs⟩

theorem obstruction (S : World → Prop) (h : ∀ N, S N → Rigid N) :
    ¬ BiInterpretable (Cyclic 1) S := by
  rintro ⟨i, j, a, b, f, _, ha, hb⟩
  obtain ⟨N, hN, P, hm⟩ := f _ model
  have e : shift (chain 0) = chain 0 :=
    transfer hm (ha _ model) (hb _ hN) (h N hN) shift shift_mem shiftF shift_def (chain 0)
  have he := forward_eq ((shift_rel _ _).mpr e)
  have := chain_inj he
  omega

theorem noPrinted (S : World → Prop) (h : S (twist (Equiv.refl V))) :
    ¬ BiInterpretable (Cyclic 0) S := by
  rintro ⟨i, j, a, b, _, f, _, _⟩
  obtain ⟨M, hM, _⟩ := f _ h
  exact printed M hM

end

end OMA.S_mo_495264_c2

open OMA.S_mo_495264_c2

theorem OMA.solution : type_of% @OMA.S_mo_495264_c2.main :=
  ⟨obstruction ZF (fun _ => rigidZF), obstruction Aczel (fun _ => rigidAczel),
    noPrinted ZF usual.1, noPrinted Aczel usual.2⟩
