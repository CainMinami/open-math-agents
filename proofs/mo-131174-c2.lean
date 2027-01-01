import OMAStatements.S_mo_131174_c2

open OMA.S_mo_131174_c2

namespace ExtensionStructure

variable {A : Type} [AddCommGroup A]

/- 按枚举次序加入元素。在第 n 层要求一切消去前 n 个元素的整数值同态
也消去当前元素。相邻两层的商可由一个整数值同态检测。 -/
private def layer (a : ℕ → A) (n : ℕ) : AddSubgroup A where
  carrier := {x | ∀ f : A →+ ℤ, (∀ i < n, f (a i) = 0) → f x = 0}
  zero_mem' := fun f _ => map_zero f
  add_mem' := fun {x y} hx hy f h => by rw [map_add, hx f h, hy f h, zero_add]
  neg_mem' := fun {x} hx f h => by rw [map_neg, hx f h, neg_zero]

private lemma step (a : ℕ → A) (n : ℕ) :
    ∃ (f : A →+ ℤ) (v : A), (∀ i < n, f (a i) = 0) ∧ v ∈ layer a (n+1) ∧
      (∀ x ∈ layer a (n+1), ∃ k : ℤ, x - k • v ∈ layer a n) ∧
      (f v = 0 → ∀ x ∈ layer a (n+1), x ∈ layer a n) := by
  classical
  by_cases h : ∃ f : A →+ ℤ, (∀ i < n, f (a i) = 0) ∧ f (a n) ≠ 0
  · obtain ⟨f, hf, hn⟩ := h
    let S := ((layer a (n+1)).map f).toIntSubmodule
    obtain ⟨v, hv, he⟩ := Submodule.IsPrincipal.generator_mem S
    have reduce : ∀ x ∈ layer a (n+1), f x = 0 → x ∈ layer a n := by
      intro x hx hfx g hg
      have hz : (f (a n) • g - g (a n) • f) x = 0 := by
        apply hx
        intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
        · simp [mul_comm]
        · simp [hf i hi', hg i hi']
      simpa [hfx, zsmul_eq_mul, hn] using hz
    have gen : ∀ x ∈ layer a (n+1), ∃ k : ℤ, f x = k • f v := by
      intro x hx
      rw [he]
      exact (Submodule.IsPrincipal.mem_iff_eq_smul_generator S).mp ⟨x, hx, rfl⟩
    refine ⟨f, v, hf, hv, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk⟩ := gen x hx
      exact ⟨k, reduce _ ((layer a _).sub_mem hx ((layer a _).zsmul_mem hv k))
        (by rw [map_sub, map_zsmul, hk, sub_self])⟩
    · intro hz x hx
      obtain ⟨k, hk⟩ := gen x hx
      exact reduce x hx (by rw [hk, hz, smul_zero])
  · have same : ∀ x ∈ layer a (n+1), x ∈ layer a n := by
      intro x hx f hf
      apply hx
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
      · exact Classical.byContradiction fun ne => h ⟨f, hf, ne⟩
      · exact hf i hi'
    exact ⟨0, 0, fun _ _ => rfl, (layer a _).zero_mem,
      fun x hx => ⟨0, by simpa using same x hx⟩, fun _ => same⟩

/- 取每个非零层商的一个生成元。有限线性组合中最高层的系数
可由对应同态检测，因此这些生成元与公共核构成内直和。 -/
private lemma splitRad (A : Type) [AddCommGroup A] [Countable A] :
    ∃ I : Type, Countable I ∧
      ∃ e : A ≃+ (I →₀ ℤ) × intRad A, ∀ x, (e x).1 = 0 ↔ x ∈ intRad A := by
  classical
  obtain ⟨a, ha⟩ := exists_surjective_nat A
  choose f v hf hv gen same using step a
  let I := {i : ℕ // f i (v i) ≠ 0}
  let s := Finsupp.linearCombination ℤ (fun i : I => v i.val)
  let u := s.toAddMonoidHom.coprod (intRad A).subtype
  have detect (l : I →₀ ℤ) (hl : s l ∈ intRad A) : l = 0 := by
    by_contra h
    have hs : l.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using h)
    let m := l.support.max' hs
    have hm : m ∈ l.support := Finset.max'_mem _ hs
    have hz : f m (s l) = 0 := hl (f m)
    change f m (Finsupp.linearCombination ℤ (fun i : I => v i.val) l) = 0 at hz
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.sum_eq_single_of_mem m hm] at hz
    · rw [map_zsmul, zsmul_eq_mul] at hz
      exact (mul_ne_zero (Finsupp.mem_support_iff.mp hm) m.property) hz
    · intro i hi him
      have hlt : i < m := lt_of_le_of_ne (Finset.le_max' _ _ hi) him
      have hz' : f m (v i) = 0 :=
        hv i (f m) (fun j hj => hf m j (lt_of_le_of_lt (Nat.le_of_lt_succ hj) hlt))
      rw [map_zsmul, hz', smul_zero]
  have inj : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨l, r⟩ h
    change s l + (r : A) = 0 at h
    have hl := detect l (by rw [eq_neg_of_add_eq_zero_left h]; exact (intRad A).neg_mem r.property)
    subst l
    rw [map_zero, zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  have incl (n : ℕ) : layer a n ≤ u.range := by
    induction n with
    | zero =>
      intro x hx
      have hr : x ∈ intRad A := fun g => hx g (by simp)
      exact ⟨(0, ⟨x, hr⟩), show s 0 + x = x by simp⟩
    | succ n ih =>
      intro x hx
      by_cases h : f n (v n) = 0
      · exact ih (same n h x hx)
      obtain ⟨k, hk⟩ := gen n x hx
      have hvn : k • v n ∈ u.range := by
        refine ⟨(Finsupp.single (⟨n, h⟩ : I) k, 0), ?_⟩
        change s _ + (0 : A) = _
        rw [add_zero]
        exact Finsupp.linearCombination_single ℤ k (⟨n, h⟩ : I)
      simpa using u.range.add_mem (ih hk) hvn
  have surj : Function.Surjective u := by
    intro x
    obtain ⟨n, rfl⟩ := ha x
    exact incl (n+1) (show a n ∈ layer a (n+1) from fun g hg => hg n (by omega))
  let e := AddEquiv.ofBijective u ⟨inj, surj⟩
  refine ⟨I, inferInstance, e.symm, ?_⟩
  intro x
  obtain ⟨⟨l, r⟩, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  change l = 0 ↔ s l + (r : A) ∈ intRad A
  constructor
  · intro h
    rw [h, map_zero, zero_add]
    exact r.property
  · intro h
    apply detect
    simpa using (intRad A).sub_mem h r.property

private lemma rad_map {B : Type} (p : A →+ (B →₀ ℤ)) {x : A} (hx : x ∈ intRad A) :
    p x = 0 := by
  ext i
  exact hx ((Finsupp.lapply (R := ℤ) i).toAddMonoidHom.comp p)

private lemma shape_iff {I : Type} [Countable I] (e : A ≃+ (I →₀ ℤ) × intRad A) :
    HasShape A ↔ Finite (intRad A) := by
  constructor
  · rintro ⟨G, B, _, hG, _, ⟨d⟩⟩
    let p := (AddMonoidHom.snd G (B →₀ ℤ)).comp d.toAddMonoidHom
    have hz (x : intRad A) : (d x.val).2 = 0 := rad_map p x.property
    apply Finite.of_injective (fun x : intRad A => (d x.val).1)
    intro x y h
    exact Subtype.ext (d.injective (Prod.ext h ((hz x).trans (hz y).symm)))
  · intro h
    exact ⟨intRad A, I, inferInstance, h, inferInstance, ⟨e.trans .prodComm⟩⟩

private lemma free_iff {I : Type} (e : A ≃+ (I →₀ ℤ) × intRad A)
    (he : ∀ x, (e x).1 = 0 ↔ x ∈ intRad A) :
    Module.Free ℤ (A ⧸ AddCommGroup.torsion A) ↔ intRad A ≤ AddCommGroup.torsion A := by
  constructor
  · intro h x hx
    let b := Module.Free.chooseBasis ℤ (A ⧸ AddCommGroup.torsion A)
    let q := QuotientAddGroup.mk' (AddCommGroup.torsion A)
    apply (QuotientAddGroup.eq_zero_iff x).mp
    apply b.repr.injective
    rw [map_zero]
    exact rad_map (b.repr.toAddEquiv.toAddMonoidHom.comp q) hx
  · intro h
    let p := (AddMonoidHom.fst (I →₀ ℤ) (intRad A)).comp e.toAddMonoidHom
    have hp : Function.Surjective p := by
      intro l
      exact ⟨e.symm (l, 0), show (e (e.symm (l, 0))).1 = l by simp⟩
    have hk : p.ker = AddCommGroup.torsion A := by
      apply le_antisymm
      · exact fun x hx => h ((he x).mp hx)
      · intro x hx
        obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
          ((AddCommGroup.mem_torsion x).mp hx)
        apply AddMonoidHom.mem_ker.mpr
        apply nsmul_right_injective hn.ne'
        change n • p x = n • (0 : I →₀ ℤ)
        rw [← map_nsmul, hz, map_zero, smul_zero]
    have d := QuotientAddGroup.liftEquiv (AddCommGroup.torsion A) (φ := p) hp hk.symm
    exact Module.Free.of_equiv d.symm.toIntLinearEquiv

/- 若 N 复合 j 等于乘以正整数 n，则 x ↦ n x - j(N x) 落在范数核中。
这个映射在核上等于乘以 n，故核内能被整数值同态检测的元素
在整个群中仍可检测。 -/
variable {P G B : Type} [AddCommGroup P] [AddCommGroup G]
  (N : A →+ P) (j : P →+ A) {n : ℕ} (hn : n ≠ 0) (hj : ∀ x, N (j x) = n • x)

include hn hj in
private lemma rad_restrict (x : N.ker) :
    x ∈ intRad N.ker ↔ x.val ∈ intRad A := by
  constructor
  · intro h f
    exact h (f.comp N.ker.subtype)
  · intro h f
    let d : A →+ N.ker := (n • AddMonoidHom.id A - j.comp N).codRestrict N.ker (by
      intro y
      change N (n • y - j (N y)) = 0
      rw [map_sub, map_nsmul, hj, sub_self])
    have hd : d x.val = n • x := by
      apply Subtype.ext
      change n • x.val - j (N x.val) = n • x.val
      rw [show N x.val = 0 from x.property, map_zero, sub_zero]
    have hz : f (d x.val) = 0 := h (f.comp d)
    rw [hd, map_nsmul] at hz
    exact nsmul_right_injective hn (hz.trans (smul_zero n).symm)

variable (b : P ≃+ G × (B →₀ ℤ))

private lemma rad_norm {x : A} (hx : x ∈ intRad A) :
    (b (N x)).2 = 0 :=
  rad_map ((AddMonoidHom.snd G (B →₀ ℤ)).comp (b.toAddMonoidHom.comp N)) hx

include hn hj b in
private lemma finite_iff [Finite G] :
    Finite (intRad A) ↔ Finite (intRad N.ker) := by
  have hr := rad_restrict N j hn hj
  constructor
  · intro h
    let i : intRad N.ker → intRad A := fun x => ⟨x.val.val, (hr _).mp x.property⟩
    exact Finite.of_injective i (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : intRad A => z.val) eq)))
  · intro h
    let q := (AddMonoidHom.fst G (B →₀ ℤ)).comp
      (b.toAddMonoidHom.comp (N.comp (intRad A).subtype))
    have hz (x : q.ker) : N x.val.val = 0 := by
      apply b.injective
      rw [map_zero]
      exact Prod.ext (show (b (N x.val.val)).1 = 0 from x.property)
        (rad_norm N b x.val.property)
    let i : q.ker → intRad N.ker :=
      fun x => ⟨⟨x.val.val, hz x⟩, (hr _).mpr x.val.property⟩
    apply q.finite_iff_finite_ker_range.mpr
    exact ⟨Finite.of_injective i (fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : intRad N.ker => z.val.val) eq))), inferInstance⟩

include hn hj b in
private lemma rad_formula [Finite G] (x : A) :
    x ∈ intRad A ↔ ∃ y : N.ker, y ∈ intRad N.ker ∧ y.val = Nat.card G • x := by
  have hr := rad_restrict N j hn hj
  constructor
  · intro hx
    have hz : N (Nat.card G • x) = 0 := by
      apply b.injective
      rw [map_nsmul, map_nsmul, map_zero]
      apply Prod.ext
      · exact card_nsmul_eq_zero'
      · change Nat.card G • (b (N x)).2 = 0
        rw [rad_norm N b hx, smul_zero]
    let y : N.ker := ⟨Nat.card G • x, hz⟩
    exact ⟨y, (hr y).mpr ((intRad A).nsmul_mem hx _), rfl⟩
  · rintro ⟨y, hy, he⟩ f
    have hz : f y.val = 0 := (hr y).mp hy f
    rw [he, map_nsmul] at hz
    exact nsmul_right_injective (Nat.card_pos (α := G)).ne' (hz.trans (smul_zero _).symm)

include hn hj b in
private lemma torsion_iff [Finite G] :
    intRad A ≤ AddCommGroup.torsion A ↔ intRad N.ker ≤ AddCommGroup.torsion N.ker := by
  have hr := rad_restrict N j hn hj
  constructor
  · intro h x hx
    obtain ⟨m, hm, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion x.val).mp (h ((hr x).mp hx)))
    exact (AddCommGroup.mem_torsion x).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext hz⟩)
  · intro h x hx
    obtain ⟨y, hy, he⟩ := (rad_formula N j hn hj b x).mp hx
    obtain ⟨k, hk, hk'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion y).mp (h hy))
    apply (AddCommGroup.mem_torsion x).mpr
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨k * Nat.card G, Nat.mul_pos hk Nat.card_pos, ?_⟩
    rw [mul_smul, ← he]
    exact congrArg (fun z : N.ker => z.val) hk'

/- 基域自由因子嵌入扩张域的自由部分。若某个向量投影为零，
则它的范数在自由坐标上为零，而该坐标恰为原向量的 n 倍。 -/
include hn hj b in
private lemma preserve {I : Type} [Countable I] (e : A ≃+ (I →₀ ℤ) × intRad A)
    (he : ∀ x, (e x).1 = 0 ↔ x ∈ intRad A) :
    ∃ C : Type, Countable C ∧
      Nonempty (A ≃+ ((B →₀ ℤ) × (C →₀ ℤ)) × intRad A) := by
  classical
  let r := b.symm.toAddMonoidHom.comp (AddMonoidHom.inr G (B →₀ ℤ))
  let p := (AddMonoidHom.fst (I →₀ ℤ) (intRad A)).comp (e.toAddMonoidHom.comp (j.comp r))
  have inj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz := rad_norm N b ((he (j (r x))).mp hx)
    rw [hj, map_nsmul, show b (r x) = (0, x) from b.apply_symm_apply _] at hz
    exact nsmul_right_injective hn (hz.trans (smul_zero n).symm)
  have hr := p.toIntLinearMap.rank_le_of_injective inj
  rw [rank_finsupp_self', rank_finsupp_self'] at hr
  obtain ⟨i⟩ := (Cardinal.le_def B I).mp hr
  let C := {y : I // y ∉ Set.range i}
  let u : B ⊕ C ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl C)).trans
      (Equiv.sumCompl (fun y => y ∈ Set.range i))
  let t : (I →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ) × (C →₀ ℤ) :=
    (Finsupp.domLCongr u.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℤ)
  exact ⟨C, inferInstance, ⟨e.trans (t.toAddEquiv.prodCongr (.refl _))⟩⟩

private lemma extension_countable (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Finite G] [Countable B]
    (e : Additive Kˣ ≃+ G × (B →₀ ℤ)) : Countable (Additive Lˣ) := by
  classical
  have : Countable Kˣ := (e.injective.comp Additive.ofMul.injective).countable
  have : Countable {x : K // x ≠ 0} := unitsEquivNeZero.surjective.countable
  have : Countable K := (Equiv.optionSubtypeNe (0 : K)).surjective.countable
  have : Countable L := (Module.finBasis K L).repr.injective.countable
  have : Countable Lˣ := (unitsEquivNeZero (G₀ := L)).injective.countable
  exact Additive.ofMul.surjective.countable

end ExtensionStructure

open ExtensionStructure

theorem OMA.solution : type_of% @OMA.S_mo_131174_c2.main := by
  intro K L _ _ _ _ G B _ _ _ b
  let N := unitNorm K L
  let j : Additive Kˣ →+ Additive Lˣ :=
    (Units.map (algebraMap K L).toMonoidHom).toAdditive
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  have hj (x : Additive Kˣ) : N (j x) = Module.finrank K L • x := by
    apply Additive.toMul.injective
    apply Units.ext
    change Algebra.norm K (algebraMap K L (x.toMul : K)) =
      ((x.toMul ^ Module.finrank K L : Kˣ) : K)
    exact Algebra.norm_algebraMap (S := L) (x.toMul : K)
  have := extension_countable K L b
  obtain ⟨I, hI, e, he⟩ := splitRad (Additive Lˣ)
  exact ⟨preserve N j hn hj b e he, rad_formula N j hn hj b,
    (shape_iff e).trans (finite_iff N j hn hj b),
    (free_iff e he).trans (torsion_iff N j hn hj b)⟩
