import OMAStatements.S_mo_354166_c2

open OMA.S_mo_354166_c2

namespace MO354166

noncomputable section

variable {G : Type} [Group G] {g : G} {n m : ℕ} {s : SectionN g}

theorem edges (A : Type) (b : A) : ContractibleEdges b := by
  refine ⟨fun _ t x => ⟨fun i j h => if t j = 0 then x.val i j h else b,
    fun i => by simp [x.diag]⟩, ?_, ?_, ?_⟩
  · intro n x
    exact rfl
  · intro n x i j h
    exact rfl
  · intros
    rfl

def root (g : G) : ClassOf g := ⟨g, 1, by simp⟩

theorem vertices (g : G) : ContractibleVertices g := by
  refine ⟨fun _ t x i => if t i = 0 then x i else root g, ?_, ?_, ?_⟩
  all_goals intros; rfl

theorem base_ext {x y : BaseN n} (h : x.z = y.z) : x = y := by
  cases x
  cases y
  congr

def prim (z : BaseN n) : ES n :=
  ⟨fun i j h => z.z 0 i j (Fin.zero_le i) h, fun i => z.right 0 i (Fin.zero_le i)⟩

theorem prim_delta (z : BaseN n) : delta (prim z) = z := by
  apply base_ext
  funext i j k h l
  have e := z.closed 0 i j k (Fin.zero_le i) h l
  dsimp [delta, prim]
  omega

theorem fibers (n : ℕ) (x y : ES n) : delta x = delta y ↔
    ∃! r : CircleN n, ∀ i j h, y.val i j h + r.r i j h = x.val i j h := by
  constructor
  · intro e
    let r : CircleN n := ⟨fun i j h => x.val i j h - y.val i j h, by
      intro i j k h l
      have d := congrArg (fun z : BaseN n => z.z i j k h l) e
      dsimp [delta] at d
      omega⟩
    refine ⟨r, fun i j h => by dsimp [r]; omega, ?_⟩
    rintro ⟨u, hu⟩ h
    suffices u = r.r by cases this; rfl
    funext i j p
    have v := h i j p
    dsimp [r] at *
    omega
  · rintro ⟨r, hr, _⟩
    apply base_ext
    funext i j k h l
    dsimp [delta]
    rw [← hr, ← hr, ← hr]
    have := r.add i j k h l
    omega

def orbitSetoid (g : G) : Setoid G where
  r x y := ∃ t : ℤ, x = g ^ t * y
  iseqv := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨t, rfl⟩
      exact ⟨-t, by simp [zpow_neg]⟩
    · rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a+b, by rw [zpow_add, mul_assoc]⟩

theorem section_exists (g : G) : Nonempty (SectionN g) := by
  classical
  let π := Quotient.mk (orbitSetoid g)
  let σ : Quotient (orbitSetoid g) → G := fun q => if q = π 1 then 1 else q.out
  have right (q : Quotient (orbitSetoid g)) : π (σ q) = q := by
    unfold σ
    split
    · exact Eq.symm (by assumption)
    · exact Quotient.out_eq _
  refine ⟨⟨σ ∘ π, by simp [σ], ?_, ?_⟩⟩
  · intro t x
    exact congrArg σ (Quotient.sound (s := orbitSetoid g) ⟨t, rfl⟩)
  · intro x
    exact Quotient.exact (right (π x)).symm

/- 中间坐标是带曲率 z 的中心化子边。先把同伦拉回的路径坐标与这些边互换。 -/
structure Twisted (g : G) (n : ℕ) where
  base : BaseN n
  c : Edge G n
  diag : ∀ i, c i i le_rfl = 1
  cent : ∀ i j h, Commute g (c i j h)
  mul : ∀ i j k (h : i ≤ j) (l : j ≤ k),
    c i j h * c j k l = g ^ (base.z i j k h l) * c i k (h.trans l)

theorem tw_ext {x y : Twisted g n} (e : x.base = y.base) (h : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

theorem rep_fix (s : SectionN g) (x : G) : s.rep (s.rep x) = s.rep x := by
  obtain ⟨t, ht⟩ := s.lift x
  exact ((s.same t (s.rep x)).symm.trans (congrArg s.rep ht.symm))

theorem rep_cent (s : SectionN g) {x : G} (h : Commute g x) : Commute g (s.rep x) := by
  obtain ⟨t, ht⟩ := s.lift x
  have e : s.rep x = g ^ (-t) * x := by
    conv => rhs; rhs; rw [ht]
    simp [zpow_neg]
  rw [e]
  exact ((Commute.refl g).zpow_right _).mul_right h

theorem rep_mul (s : SectionN g) {x y : G} (h : Commute g x) :
    s.rep (s.rep x * s.rep y) = s.rep (x * y) := by
  obtain ⟨a, ha⟩ := s.lift x
  obtain ⟨b, hb⟩ := s.lift y
  have e : x * y = g ^ (a + b) * (s.rep x * s.rep y) := by
    calc
      _ = (g ^ a * s.rep x) * (g ^ b * s.rep y) := congrArg₂ (· * ·) ha hb
      _ = _ := by
        rw [mul_assoc, ← mul_assoc (s.rep x), ((rep_cent s h).symm.zpow_right b).eq,
          zpow_add, mul_assoc, mul_assoc]
  exact ((s.same (a+b) _).symm.trans (congrArg s.rep e.symm))

def quotientPart (s : SectionN g) (x : Twisted g n) : QuotN s n where
  q i j h := s.rep (x.c i j h)
  diag i := by rw [x.diag, s.one]
  central i j h := rep_cent s (x.cent i j h)
  chosen i j h := rep_fix s _
  comp i j k h l := by rw [rep_mul s (x.cent i j h), x.mul, s.same]

theorem cyclicPart (s : SectionN g) (x : G) : ∃ t : ℤ, x * (s.rep x)⁻¹ = g ^ t := by
  obtain ⟨t, ht⟩ := s.lift x
  exact ⟨t, by nth_rw 1 [ht]; group⟩

theorem path_iff {a b c x y z : G} {t : ℤ} (hx : Commute g x) (hb : ∃ d : ℤ, b = g ^ d) :
    a * b * (x * y * z⁻¹) = g ^ t * c ↔
    (a * x) * (b * y) = g ^ t * (c * z) := by
  obtain ⟨d, rfl⟩ := hb
  rw [mul_assoc a x, ← mul_assoc x, (hx.symm.zpow_right d).eq]
  constructor
  · intro h
    rw [← mul_assoc (g ^ t), ← h]
    group
  · intro h
    rw [← mul_left_inj z]
    group at h ⊢
    exact h

def pack (s : SectionN g) (x : Twisted g n) : Model s n where
  base := x.base
  bq := quotientPart s x
  a := ⟨fun i j h => x.c i j h * (s.rep (x.c i j h))⁻¹, fun i => by simp [x.diag, s.one]⟩
  cyclic i j h := cyclicPart s _
  path i j k h l := by
    apply (path_iff ((quotientPart s x).central i j h) (cyclicPart s (x.c j k l))).mpr
    simpa [quotientPart] using x.mul i j k h l

def unpack (x : Model s n) : Twisted g n where
  base := x.base
  c i j h := x.a.val i j h * x.bq.q i j h
  diag i := by simp [x.a.diag, x.bq.diag]
  cent i j h := by
    obtain ⟨t, ht⟩ := x.cyclic i j h
    rw [ht]
    exact ((Commute.refl g).zpow_right _).mul_right (x.bq.central i j h)
  mul i j k h l := (path_iff (x.bq.central i j h) (x.cyclic j k l)).mp (x.path i j k h l)

theorem unpack_pack (s : SectionN g) (x : Twisted g n) : unpack (pack s x) = x := by
  refine tw_ext ?_ ?_
  · rfl
  funext i j h
  simp [unpack, pack, quotientPart]

theorem model_ext {x y : Model s n} (e : x.base = y.base)
    (h : x.bq.q = y.bq.q) (k : x.a.val = y.a.val) : x = y := by
  rcases x with ⟨_, ⟨_, _, _, _, _⟩, ⟨_, _⟩, _, _⟩
  rcases y with ⟨_, ⟨_, _, _, _, _⟩, ⟨_, _⟩, _, _⟩
  dsimp at e h k
  cases e
  cases h
  cases k
  rfl

theorem pack_unpack (x : Model s n) : pack s (unpack x) = x := by
  have key (i j : V n) (h : i ≤ j) : s.rep ((unpack x).c i j h) = x.bq.q i j h := by
    obtain ⟨t, ht⟩ := x.cyclic i j h
    dsimp [unpack]
    rw [ht, s.same, x.bq.chosen]
  refine model_ext ?_ ?_ ?_
  · rfl
  · exact funext fun i => funext fun j => funext fun h => key i j h
  · funext i j h
    dsimp [pack]
    rw [key]
    simp [unpack]

/- 同伦拉回的两个结构映射及路径对象。 -/
theorem extension_closed (x : QuotN s n) : Closed2 g (omegaN x) := by
  have cyc (i j k : V n) (h : i ≤ j) (l : j ≤ k) :
      ∃ t : ℤ, omegaN x i j k h l = g ^ t := by
    have e := cyclicPart s (x.q i j h * x.q j k l)
    rw [x.comp i j k h l] at e
    exact e
  refine ⟨cyc, ?_, ?_, ?_⟩
  · intro i j h
    simp [omegaN, x.diag]
  · intro i j h
    simp [omegaN, x.diag]
  · intro i j k t h l p
    have c : Commute (omegaN x j k t l p) (x.q i j h) := by
      obtain ⟨d, hd⟩ := cyc j k t l p
      rw [hd]
      exact (x.central i j h).zpow_left d
    have e : omegaN x i j t h (l.trans p) =
        x.q i j h * (x.q j t (l.trans p) * (x.q i t (h.trans (l.trans p)))⁻¹) :=
      mul_assoc _ _ _
    rw [e, ← mul_assoc (omegaN x j k t l p), c.eq]
    unfold omegaN
    group

theorem reduction_closed (g : G) (z : BaseN n) : Closed2 g (reduceN g z) := by
  refine ⟨fun i j k h l => ⟨z.z i j k h l, rfl⟩, ?_, ?_, ?_⟩
  · intro i j h
    simp [reduceN, z.left]
  · intro i j h
    simp [reduceN, z.right]
  · intro i j k t h l p
    unfold reduceN
    rw [← zpow_add, ← zpow_add, z.closed]

theorem cyclic_comm {a b : G} (ha : ∃ t : ℤ, a = g ^ t) (hb : ∃ t : ℤ, b = g ^ t) :
    Commute a b := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  exact ((Commute.refl g).zpow_left r).zpow_right t

theorem endpoints (g : G) : PathEndpoints g := by
  intro n u v hu hv
  let a : Cochains (1 : G) n :=
    ⟨fun i j h => v 0 i j (Fin.zero_le i) h * (u 0 i j (Fin.zero_le i) h)⁻¹,
      fun i => by simp [hu.right, hv.right]⟩
  refine ⟨a, ?_, ?_⟩
  · intro i j h
    obtain ⟨r, hr⟩ := hv.cyclic 0 i j (Fin.zero_le i) h
    obtain ⟨t, ht⟩ := hu.cyclic 0 i j (Fin.zero_le i) h
    exact ⟨r-t, by dsimp [a]; rw [hr, ht, zpow_sub]⟩
  · intro i j k h l
    have c := cyclic_comm (hu.cyclic 0 i j (Fin.zero_le i) h) (hv.cyclic 0 j k (Fin.zero_le j) l)
    have d := cyclic_comm (hu.cyclic 0 j k (Fin.zero_le j) l) (hu.cyclic 0 i j (Fin.zero_le i) h)
    dsimp [a]
    rw [mul_assoc (v 0 i j _ h), ← mul_assoc _ (v 0 j k _ l), c.inv_left.eq,
      mul_assoc (v 0 j k _ l), ← mul_inv_rev, d.eq, hu.cocycle,
      ← mul_assoc (v 0 i j _ h), hv.cocycle]
    group

/- 在每个顶点选择一个把环的单值化共轭为 g 的箭头。 -/
def hol (x : FreeLoop g n) (i : V n) : ClassOf g :=
  ⟨x.F i i le_rfl 1, x.component i⟩

def frame (v : ClassOf g) : G := Classical.choose v.property

theorem frame_eq (v : ClassOf g) : frame v * v.val * (frame v)⁻¹ = g :=
  Classical.choose_spec v.property

def straight (x : FreeLoop g n) (i j : V n) (h : i ≤ j) (a : ℤ) : G :=
  frame (hol x i) * x.F i j h a * (frame (hol x j))⁻¹

theorem straight_comp (x : FreeLoop g n) (i j k : V n) (h : i ≤ j) (l : j ≤ k)
    (a b : ℤ) :
    straight x i j h a * straight x j k l b = straight x i k (h.trans l) (a+b) := by
  unfold straight
  rw [← x.comp i j k h l]
  group

theorem straight_pow (x : FreeLoop g n) (i : V n) (a : ℤ) :
    straight x i i le_rfl a = g ^ a := by
  have step (b : ℤ) :
      straight x i i le_rfl (b+1) = straight x i i le_rfl b * g := by
    rw [← straight_comp x i i i le_rfl le_rfl]
    exact congrArg _ (frame_eq (hol x i))
  induction a using Int.induction_on with
  | zero => simp [straight, x.unit]
  | succ k ih => rw [step, ih, zpow_add, zpow_one]
  | pred k ih =>
    apply mul_right_cancel (b := g)
    rw [← step, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega, ih]
    conv => rhs; rhs; rw [← zpow_one g]
    rw [← zpow_add, sub_add_cancel]

theorem shift (x : FreeLoop g n) (i j : V n) (h : i ≤ j) (a b : ℤ) :
    straight x i j h (a+b) = g ^ a * straight x i j h b := by
  rw [← straight_pow x i a, straight_comp]

/-- 把 E 上的 1-余链作为旋转参数代入函子。 -/
def invariant (x : Total g n) : Twisted g n where
  base := delta x.2
  c i j h := straight x.1 i j h (x.2.val i j h)
  diag i := by rw [x.2.diag, straight_pow, zpow_zero]
  cent i j h := by
    change g * _ = _ * g
    have e : g = straight x.1 i i le_rfl 1 := (frame_eq (hol x.1 i)).symm
    have d : g = straight x.1 j j le_rfl 1 := (frame_eq (hol x.1 j)).symm
    conv => lhs; lhs; rw [e]
    conv => rhs; rhs; rw [d]
    rw [straight_comp, straight_comp, add_comm (1 : ℤ)]
  mul i j k h l := by
    rw [straight_comp, ← shift]
    dsimp [delta]
    rw [sub_add_cancel]

theorem invariant_eq {x y : Total g n} (e : Rotation x y) :
    invariant x = invariant y ∧ hol x.1 = hol y.1 := by
  obtain ⟨r, h, d⟩ := e
  have he : hol x.1 = hol y.1 := by
    funext i
    apply Subtype.ext
    have l := r.add i i i le_rfl le_rfl
    have l0 : r.r i i le_rfl = 0 := by omega
    change x.1.F i i le_rfl 1 = y.1.F i i le_rfl 1
    rw [h, l0, add_zero]
  refine ⟨tw_ext ?_ ?_, he⟩
  · apply base_ext
    funext i j k p q
    dsimp [invariant, delta]
    rw [← d, ← d, ← d]
    have := r.add i j k p q
    omega
  · funext i j p
    dsimp [invariant, straight]
    rw [he, h, d]

/- 从轨道不变量和任意选取的原像余链恢复旋转前的函子。 -/
def recover (x : Twisted g n) (v : V n → ClassOf g) (e : ES n)
    (i j : V n) (h : i ≤ j) (a : ℤ) :=
  (frame (v i))⁻¹ * (g ^ (a - e.val i j h) * x.c i j h) * frame (v j)

theorem recovery (x : Total g n) (i j : V n) (h : i ≤ j) (a : ℤ) :
    recover (invariant x) (hol x.1) x.2 i j h a = x.1.F i j h a := by
  dsimp [recover, invariant]
  rw [← shift, sub_add_cancel]
  unfold straight
  group

theorem orbit_eq (x y : Total g n) (e : invariant x = invariant y)
    (d : hol x.1 = hol y.1) : Rotation x y := by
  obtain ⟨r, hr, _⟩ := (fibers n x.2 y.2).mp (congrArg Twisted.base e)
  refine ⟨r, ?_, hr⟩
  intro i j h a
  rw [← recovery y, ← recovery x, e, d]
  unfold recover
  rw [← hr, show a + r.r i j h - (y.2.val i j h + r.r i j h) = a - y.2.val i j h by omega]

theorem curved_comp {c d f : G} {u : ℤ} (h : Commute g c) (l : c * d = g ^ u * f)
    (a b : ℤ) : (g ^ a * c) * (g ^ b * d) = g ^ (a + b + u) * f := by
  rw [mul_assoc, ← mul_assoc c, (h.symm.zpow_right b).eq, mul_assoc (g ^ b),
    l, zpow_add, zpow_add, mul_assoc, mul_assoc]

def rebuild (x : Twisted g n) (v : V n → ClassOf g) (e : ES n) (p : delta e = x.base) :
    FreeLoop g n where
  F := recover x v e
  unit i := by simp [recover, e.diag, x.diag]
  comp i j k h l a b := by
    let A := g ^ (a - e.val i j h) * x.c i j h
    let B := g ^ (b - e.val j k l) * x.c j k l
    have hab : A * B = g ^ (a+b-e.val i k (h.trans l)) * x.c i k (h.trans l) := by
      dsimp [A, B]
      rw [curved_comp (x.cent i j h) (x.mul i j k h l), ← p]
      dsimp [delta]
      congr 2
      omega
    unfold recover
    rw [← hab]
    dsimp [A, B]
    group
  component i := by
    refine ⟨frame (v i), ?_⟩
    simp [recover, e.diag, x.diag, mul_assoc]

theorem hol_rebuild (x : Twisted g n) (v : V n → ClassOf g) (e : ES n) (p : delta e = x.base) :
    hol (rebuild x v e p) = v := by
  funext i
  apply Subtype.ext
  change recover x v e i i le_rfl 1 = (v i).val
  simp only [recover, e.diag, sub_zero, zpow_one, x.diag, mul_one]
  have h := frame_eq (v i)
  calc
    _ = (frame (v i))⁻¹ * (frame (v i) * (v i).val * (frame (v i))⁻¹) * frame (v i) := by rw [h]
    _ = _ := by group

theorem inv_rebuild (x : Twisted g n) (v : V n → ClassOf g) (e : ES n) (p : delta e = x.base) :
    invariant (rebuild x v e p, e) = x := by
  refine tw_ext ?_ ?_
  · exact p
  · funext i j h
    change straight (rebuild x v e p) i j h (e.val i j h) = x.c i j h
    unfold straight
    rw [hol_rebuild]
    simp [rebuild, recover, mul_assoc]

/- 商映射上的双射。构造逆像时所选的 0 号顶点不影响轨道，因此正向映射
   的自然性直接给出了单纯同构，无需自然地选择原像余链。 -/
def descend (s : SectionN g) (n : ℕ) : Borel g n → Model s n × (V n → ClassOf g) :=
  Quot.lift (fun x : Total g n => (pack s (invariant x), hol x.1)) (by
    intro x y h
    obtain ⟨e, d⟩ := invariant_eq h
    exact Prod.ext (congrArg (pack s) e) d)

theorem inject (s : SectionN g) (n : ℕ) : Function.Injective (descend s n) := by
  intro u v
  refine Quot.inductionOn u ?_
  intro x
  refine Quot.inductionOn v ?_
  intro y h
  change (pack s (invariant x), hol x.1) = (pack s (invariant y), hol y.1) at h
  have e := congrArg (fun p => unpack p.1) h
  dsimp only at e
  rw [unpack_pack, unpack_pack] at e
  exact Quot.sound (orbit_eq x y e (congrArg Prod.snd h))

theorem surject (s : SectionN g) (n : ℕ) : Function.Surjective (descend s n) := by
  rintro ⟨y, v⟩
  let x := unpack y
  let e := prim x.base
  have p : delta e = x.base := prim_delta _
  refine ⟨Quot.mk Rotation (rebuild x v e p, e), ?_⟩
  change (pack s (invariant (rebuild x v e p, e)), hol (rebuild x v e p)) = (y, v)
  rw [inv_rebuild, hol_rebuild, show pack s x = y from pack_unpack y]

theorem compare_models (s : SectionN g) : Comparison s := by
  refine ⟨fun n => Equiv.ofBijective (descend s n) ⟨inject s n, surject s n⟩, ?_, ?_⟩
  · intro n m f x
    refine Quot.inductionOn x ?_
    intro a
    rfl
  · intro n x
    rfl

end
end MO354166

open MO354166

theorem OMA.solution : type_of% @OMA.S_mo_354166_c2.main := by
  refine ⟨edges, fun n z => ⟨prim z, prim_delta z⟩, fibers, ?_⟩
  intro G inst fin g
  exact ⟨section_exists g, vertices g, endpoints g, fun _ z => reduction_closed g z,
    fun s => ⟨fun _ q => extension_closed q, compare_models s⟩⟩
