import OMAStatements.S_mo_144458

-- Reduction mo-144458.R1 of Ultrapowers of Banach spaces without the continuum hypothesis
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open OMA.S_mo_144458
open scoped BoundedContinuousFunction

universe u v

namespace OMA.R_mo_144458_R1

-- A pair of bounded maps need only approximate the identity on the common
-- kernel of countably many functionals, with an error strictly below one.
def H1 : Prop :=
  ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite ∧
    let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
    let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
    ∃ (F : ℕ → X →L[ℝ] ℝ) (i : X →L[ℝ] Y) (p : Y →L[ℝ] X) (c : ℝ),
      0 ≤ c ∧ c < 1 ∧ ∀ x, (∀ n, F n x = 0) → ∀ M : ℝ, 0 ≤ M →
      (∀ z, |x z| ≤ M) → ∀ z, |x z - p (i x) z| ≤ c * M

-- For a projection onto a copy of the fiber space, look for countably
-- many operators of the form A (j q) B. On every infinite coordinate set,
-- some member has a nonzero compression. The input may depend on the set.
def H2 : Prop :=
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
    let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
    let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
    ∀ (j : X →L[ℝ] Y) (q : Y →L[ℝ] X), (∀ x, q (j x) = x) →
    ∃ A B : ℕ → Y →L[ℝ] Y, ∀ f : ℕ → ℕ, Function.Injective f →
      ∃ k : ℕ, ∃ x y : ℕ →ᵇ ℝ, (∀ m ∉ Set.range f, x m = 0) ∧
        nullSequences.mkQ y = A k (j (q (B k (nullSequences.mkQ x)))) ∧
        nullSequences.mkQ (y.compContinuous ⟨f, continuous_of_discreteTopology⟩) ≠ 0

-- All the given compact spaces have binary codes. Refine along one
-- clopen basis set at each stage, splitting redundant tests arbitrarily.

open TopologicalSpace Filter

private theorem cantorClass (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [TotallyDisconnectedSpace K] [Nonempty K] [PerfectSpace K] :
    Nonempty (K ≃ₜ (ℕ → Bool)) := by
  classical
  have hb : IsTopologicalBasis {s : Set K | IsClopen s} :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h => IsClopen.isOpen h)
      fun _ _ hx ho => compact_exists_isClopen_in_isOpen ho hx
  obtain ⟨B, hB, hBc, hBb⟩ := hb.exists_countable
  obtain ⟨x₀⟩ := ‹Nonempty K›
  obtain ⟨b₀,h₀,-⟩ := hBb.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  obtain ⟨b, hb'⟩ := hBc.exists_surjective (show B.Nonempty from ⟨_,h₀⟩)
  let Cell := {s : Set K // IsClopen s ∧ s.Nonempty}
  have split : ∀ (s : Cell) (n : ℕ), ∃ D : Set K, IsClopen D ∧
      (s.val ∩ D).Nonempty ∧ (s.val ∩ Dᶜ).Nonempty ∧
      (∀ x ∈ s.val, ∀ y ∈ s.val, x ∈ (b n).val → y ∉ (b n).val → x ∈ D ∧ y ∉ D) := by
    intro s n
    by_cases h : (s.val ∩ (b n).val).Nonempty ∧ (s.val ∩ (b n).valᶜ).Nonempty
    · exact ⟨_, hB (b n).property, h.1, h.2, fun _ _ _ _ hx hy => ⟨hx, hy⟩⟩
    obtain ⟨x,hx⟩ := s.property.2
    have hm : {x}ᶜ ∩ s.val ∈ nhdsWithin x {x}ᶜ :=
      inter_mem_nhdsWithin _ (s.property.1.isOpen.mem_nhds hx)
    obtain ⟨y,hne,hy⟩ := nonempty_of_mem hm
    have hxy : x ≠ y := Ne.symm hne
    obtain ⟨D,hd,dx,dy⟩ := exists_isClopen_of_totally_separated hxy
    exact ⟨D,hd,⟨x,hx,dx⟩,⟨y,hy,dy⟩,fun a ha c hc ha' hc' =>
      (h ⟨⟨a,ha,ha'⟩,⟨c,hc,hc'⟩⟩).elim⟩
  choose D hd h1 h0 hsep using split
  let next : Cell → ℕ → Bool → Cell := fun s n i =>
    if i then ⟨_, s.property.1.inter (hd s n), h1 s n⟩
    else ⟨_, s.property.1.inter (hd s n).compl, h0 s n⟩
  let bit := fun (s : Cell) n x => decide (x ∈ D s n)
  have mem (s : Cell) (n : ℕ) (i : Bool) (x : K) :
      x ∈ (next s n i).val ↔ x ∈ s.val ∧ bit s n x = i := by
    cases i <;> simp [next, bit]
  let root : Cell := ⟨_, isClopen_univ, Set.univ_nonempty⟩
  let r : ℕ → K → Cell := Nat.rec (fun _ => root)
    (fun n t x => next (t x) n (bit (t x) n x))
  have hr (n : ℕ) (x : K) : x ∈ (r n x).val := by
    induction n with
    | zero => exact Set.mem_univ _
    | succ n ih => exact (mem _ _ _ _).2 ⟨ih, rfl⟩
  let code := fun x n => bit (r n x) n x
  have hr' (n : ℕ) (x y : K) (hy : y ∈ (r n x).val) : r n y = r n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hy', he⟩ := (mem (r n x) n (code x n) y).1 hy
      change next (r n y) n (bit (r n y) n y) = next (r n x) n (code x n)
      rw [ih hy', he]
  have hc : Continuous code := by
    refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => ?_
    apply (continuousAt_const (y := code x n)).congr
    filter_upwards [(r (n+1) x).property.1.isOpen.mem_nhds (hr (n+1) x)] with y hy
    obtain ⟨hy', he⟩ := (mem (r n x) n (code x n) y).1 hy
    change code x n = bit (r n y) n y
    rw [hr' n x y hy', he]
  have hi : Function.Injective code := by
    intro x y eq
    have e (n : ℕ) : r n x = r n y := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change next (r n x) n (code x n) = next (r n y) n (code y n)
        rw [ih, eq]
    by_contra hne
    obtain ⟨s,hs,hx,hsy⟩ := hBb.exists_subset_of_mem_open
      (show x ∈ ({y} : Set K)ᶜ from hne) isClosed_singleton.isOpen_compl
    obtain ⟨n, hn⟩ := hb' ⟨s,hs⟩
    have hn' : (b n).val = s := congrArg Subtype.val hn
    have hxy := hsep (r n x) n x (hr n x) y (by rw [e]; exact hr _ _)
      (by rwa [hn']) (by rw [hn']; exact fun hy => hsy hy rfl)
    have ee : bit (r n x) n x = bit (r n y) n y := congrFun eq n
    rw [← e n] at ee
    simp [bit, hxy.1, hxy.2] at ee
  have hs : Function.Surjective code := by
    intro a
    let t : ℕ → Cell := Nat.rec root (fun n s => next s n (a n))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (t n).val) (fun n y hy => ((mem (t n) n (a n) y).1 hy).1)
      (fun n => (t n).property.2) (t 0).property.1.isClosed.isCompact
      (fun n => (t n).property.1.isClosed)
    have e (n : ℕ) : bit (t n) n x = a n :=
      ((mem _ _ _ _).1 (Set.mem_iInter.mp hx (n+1))).2
    have er (n : ℕ) : r n x = t n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change next (r n x) n (bit (r n x) n x) = next (t n) n (a n)
        rw [ih, e]
    refine ⟨x, funext fun n => ?_⟩
    change bit (r n x) n x = a n
    rw [er, e]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective code ⟨hi,hs⟩) hc⟩

-- Transport to the fiber, then split it by the first Cantor digit.

private theorem liftHomeo {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L]
    (e : K ≃ₜ L) (U : Ultrafilter ℕ) :
    Nonempty (Ultracoproduct K U ≃ₜ Ultracoproduct L U) := by
  let p := (Homeomorph.refl ℕ).prodCongr e
  let f := stoneCechExtend (continuous_stoneCechUnit.comp p.continuous)
  let g := stoneCechExtend (continuous_stoneCechUnit.comp p.symm.continuous)
  have cf : Continuous f := continuous_stoneCechExtend _
  have cg : Continuous g := continuous_stoneCechExtend _
  have gf : g ∘ f = id := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cg.comp cf) continuous_id
    rintro _ ⟨x, rfl⟩
    simp [g, f, stoneCechExtend_stoneCechUnit]
  have fg : f ∘ g = id := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cf.comp cg) continuous_id
    rintro _ ⟨x, rfl⟩
    simp [f, g, stoneCechExtend_stoneCechUnit]
  have hf : indexExtension L ∘ f = indexExtension K := by
    apply Continuous.ext_on denseRange_stoneCechUnit
        ((continuous_stoneCechExtend _).comp cf) (continuous_stoneCechExtend _)
    rintro _ ⟨x, rfl⟩
    simp only [f, Function.comp_apply, stoneCechExtend_stoneCechUnit]
    rfl
  have hg : indexExtension K ∘ g = indexExtension L := by
    rw [← hf, Function.comp_assoc, fg, Function.comp_id]
  exact ⟨{
    toFun := fun z => ⟨f z.1, (congrFun hf z.1).trans z.2⟩
    invFun := fun z => ⟨g z.1, (congrFun hg z.1).trans z.2⟩
    left_inv := fun z => Subtype.ext (congrFun gf z.1)
    right_inv := fun z => Subtype.ext (congrFun fg z.1)
    continuous_toFun := (cf.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (cg.comp continuous_subtype_val).subtype_mk _
  }⟩

private theorem pullC {K : Type u} {L : Type v} [TopologicalSpace K] [TopologicalSpace L]
    (e : K ≃ₜ L) : Nonempty (C(L, ℝ) ≃L[ℝ] C(K, ℝ)) := by
  exact ⟨{
    toFun := fun f => f.comp ⟨e, e.continuous⟩
    invFun := fun f => f.comp ⟨e.symm, e.symm.continuous⟩
    left_inv := by intro f; ext; simp
    right_inv := by intro f; ext; simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := ContinuousMap.continuous_precomp _
    continuous_invFun := ContinuousMap.continuous_precomp _
  }⟩

private theorem cantorSum : Nonempty (((ℕ → Bool) ⊕ (ℕ → Bool)) ≃ₜ (ℕ → Bool)) := by
  let p : Bool → (ℕ → Bool) → ℕ → Bool := fun b x n =>
    match n with
    | 0 => b
    | k+1 => x k
  have cp (b : Bool) : Continuous (p b) := by
    apply continuous_pi
    intro n
    cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_apply n
  let e : ((ℕ → Bool) ⊕ (ℕ → Bool)) ≃ (ℕ → Bool) := {
    toFun := Sum.elim (p false) (p true)
    invFun := fun x => if x 0 then Sum.inr (fun n => x (n+1)) else Sum.inl (fun n => x (n+1))
    left_inv := by rintro (x|x) <;> rfl
    right_inv := by
      intro x
      funext n
      cases h : x 0 <;> cases n <;> simp [h,p] }
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ((cp false).sumElim (cp true))⟩

private theorem sumFiber (K : Type u) [TopologicalSpace K] (U : Ultrafilter ℕ) :
    Nonempty ((Ultracoproduct K U ⊕ Ultracoproduct K U) ≃ₜ Ultracoproduct (K ⊕ K) U) := by
  let S := StoneCech (ℕ × K)
  let T := StoneCech (ℕ × (K ⊕ K))
  let L : ℕ × K → ℕ × (K ⊕ K) := fun x => (x.1, Sum.inl x.2)
  let R : ℕ × K → ℕ × (K ⊕ K) := fun x => (x.1, Sum.inr x.2)
  have l : Continuous L := continuous_fst.prodMk (continuous_inl.comp continuous_snd)
  have r : Continuous R := continuous_fst.prodMk (continuous_inr.comp continuous_snd)
  let a : S → T := stoneCechExtend (continuous_stoneCechUnit.comp l)
  let b : S → T := stoneCechExtend (continuous_stoneCechUnit.comp r)
  have ca : Continuous a := continuous_stoneCechExtend _
  have cb : Continuous b := continuous_stoneCechExtend _
  let g : S ⊕ S → T := Sum.elim a b
  have cg : Continuous g := ca.sumElim cb
  let t : ℕ × (K ⊕ K) → S ⊕ S := Sum.elim
      (Sum.inl ∘ stoneCechUnit) (Sum.inr ∘ stoneCechUnit) ∘ Homeomorph.prodSumDistrib
  have ct : Continuous t := ((continuous_inl.comp continuous_stoneCechUnit).sumElim
    (continuous_inr.comp continuous_stoneCechUnit)).comp (Homeomorph.prodSumDistrib.continuous)
  let f := stoneCechExtend ct
  have cf : Continuous f := continuous_stoneCechExtend _
  have fa : f ∘ a = Sum.inl := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cf.comp ca) continuous_inl
    rintro _ ⟨x,rfl⟩
    simp only [Function.comp_apply, a, f, stoneCechExtend_stoneCechUnit]
    rfl
  have fb : f ∘ b = Sum.inr := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cf.comp cb) continuous_inr
    rintro _ ⟨x,rfl⟩
    simp only [Function.comp_apply, b, f, stoneCechExtend_stoneCechUnit]
    rfl
  have gf : g ∘ f = id := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cg.comp cf) continuous_id
    rintro _ ⟨⟨n,x|x⟩,rfl⟩
    · simp only [Function.comp_apply, f, stoneCechExtend_stoneCechUnit]
      exact stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp l) (n,x)
    · simp only [Function.comp_apply, f, stoneCechExtend_stoneCechUnit]
      exact stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp r) (n,x)
  have ha : indexExtension (K ⊕ K) ∘ a = indexExtension K := by
    apply Continuous.ext_on denseRange_stoneCechUnit
        ((continuous_stoneCechExtend _).comp ca) (continuous_stoneCechExtend _)
    rintro _ ⟨x,rfl⟩
    simp only [Function.comp_apply, a, stoneCechExtend_stoneCechUnit]
    rfl
  have hb : indexExtension (K ⊕ K) ∘ b = indexExtension K := by
    apply Continuous.ext_on denseRange_stoneCechUnit
        ((continuous_stoneCechExtend _).comp cb) (continuous_stoneCechExtend _)
    rintro _ ⟨x,rfl⟩
    simp only [Function.comp_apply, b, stoneCechExtend_stoneCechUnit]
    rfl
  let A := Ultracoproduct K U
  let B := Ultracoproduct (K ⊕ K) U
  let i : A → B := fun x => ⟨a x.1, (congrFun ha x.1).trans x.2⟩
  let j : A → B := fun x => ⟨b x.1, (congrFun hb x.1).trans x.2⟩
  have ci : Continuous i := (ca.comp continuous_subtype_val).subtype_mk _
  have cj : Continuous j := (cb.comp continuous_subtype_val).subtype_mk _
  have hin : Function.Injective (Sum.elim i j) := by
    rintro (x|x) (y|y) h
    all_goals
      have h' := congrArg (fun z : B => f z.1) h
      simp only [Sum.elim_inl, Sum.elim_inr, i, j, show ∀ z, f (a z) = Sum.inl z from congrFun fa,
        show ∀ z, f (b z) = Sum.inr z from congrFun fb, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h'
    all_goals exact congrArg _ (Subtype.ext h')
  have hsu : Function.Surjective (Sum.elim i j) := by
    intro z
    have hz : g (f z.1) = z.1 := congrFun gf z.1
    cases e : f z.1 with
    | inl x =>
      rw [e] at hz
      change a x = z.1 at hz
      have hx : indexExtension K x = ultrafilterPoint U := by
        rw [← ha, Function.comp_apply, hz]; exact z.2
      exact ⟨Sum.inl ⟨x,hx⟩, Subtype.ext hz⟩
    | inr x =>
      rw [e] at hz
      change b x = z.1 at hz
      have hx : indexExtension K x = ultrafilterPoint U := by
        rw [← hb, Function.comp_apply, hz]; exact z.2
      exact ⟨Sum.inr ⟨x,hx⟩, Subtype.ext hz⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp
    (isClosed_eq (show Continuous (indexExtension K) from continuous_stoneCechExtend _)
      (continuous_const (y := ultrafilterPoint U))).isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hin,hsu⟩) (ci.sumElim cj)⟩

private theorem sumSquare (A : Type u) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    Nonempty (C(A ⊕ A, ℝ) ≃L[ℝ] (C(A, ℝ) × C(A, ℝ))) := by
  let i : C(A, A ⊕ A) := ⟨Sum.inl, continuous_inl⟩
  let j : C(A, A ⊕ A) := ⟨Sum.inr, continuous_inr⟩
  let g (p : C(A, ℝ) × C(A, ℝ)) : C(A ⊕ A, ℝ) :=
    ⟨Sum.elim p.1 p.2, p.1.continuous.sumElim p.2.continuous⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let e : ((C(A, ℝ) × C(A, ℝ)) × (A ⊕ A)) ≃ₜ _ := Homeomorph.prodSumDistrib
    apply e.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr
      ⟨(continuous_fst.fst).eval continuous_snd, (continuous_fst.snd).eval continuous_snd⟩
  exact ⟨{
    toFun := fun f => (f.comp i, f.comp j)
    invFun := g
    left_inv := by intro f; ext x; cases x <;> rfl
    right_inv := by intro p; rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := (ContinuousMap.continuous_precomp i).prodMk
      (ContinuousMap.continuous_precomp j)
    continuous_invFun := hg
  }⟩

private theorem fiberSquare (U : Ultrafilter ℕ) :
    let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
    Nonempty (X ≃L[ℝ] X × X) := by
  have : CompactSpace (Ultracoproduct (ℕ → Bool) U) := isCompact_iff_compactSpace.mp
    (isClosed_eq (show Continuous (indexExtension (ℕ → Bool)) from continuous_stoneCechExtend _)
      (continuous_const (y := ultrafilterPoint U))).isCompact
  obtain ⟨e⟩ := cantorSum
  obtain ⟨f⟩ := liftHomeo e U
  obtain ⟨g⟩ := sumFiber (ℕ → Bool) U
  obtain ⟨a⟩ := pullC (g.trans f)
  obtain ⟨b⟩ := sumSquare (Ultracoproduct (ℕ → Bool) U)
  exact ⟨a.trans b⟩

-- Interleave two bounded sequences. Pullback and extension by zero along
-- an injection both preserve convergence to zero off finite sets.

open Filter

private theorem null_iff (x : ℕ →ᵇ ℝ) :
    x ∈ nullSequences ↔ Tendsto x cofinite (nhds 0) := by
  constructor
  · rintro ⟨z,rfl⟩
    have hz := zero_at_infty z
    rw [cocompact_eq_cofinite] at hz
    exact hz
  · intro h
    rw [← cocompact_eq_cofinite] at h
    exact ⟨⟨x.toContinuousMap,h⟩, rfl⟩

private theorem descend (T : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ))
    (hT : ∀ x ∈ nullSequences, T x ∈ nullSequences) :
    ∃ F : ((ℕ →ᵇ ℝ) ⧸ nullSequences) →L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences),
      ∀ x, F (nullSequences.mkQ x) = nullSequences.mkQ (T x) := by
  have h : nullSequences ≤ (nullSequences.mkQL.comp T).toLinearMap.ker :=
    fun x hx => (Submodule.Quotient.mk_eq_zero nullSequences).mpr (hT x hx)
  exact ⟨nullSequences.liftQL _ h, fun _ => rfl⟩

private theorem quotientPair (f : ℕ → ℕ) (hf : Function.Injective f) :
    let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
    ∃ R P : Y →L[ℝ] Y,
      (∀ x : ℕ →ᵇ ℝ, R (nullSequences.mkQ x) =
        nullSequences.mkQ (x.compContinuous ⟨f, continuous_of_discreteTopology⟩)) ∧
      ∀ x : ℕ →ᵇ ℝ, ∃ y : ℕ →ᵇ ℝ, P (nullSequences.mkQ x) = nullSequences.mkQ y ∧
        (∀ n, y (f n) = x n) ∧ (∀ m, m ∉ Set.range f → y m = 0) := by
  let r : (ℕ →ᵇ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ) := {
    toFun := fun x => x.compContinuous ⟨f, continuous_of_discreteTopology⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let rc := r.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
      fun n => x.norm_coe_le_norm (f n))
  obtain ⟨R,hR⟩ := descend rc fun x hx =>
    (null_iff _).mpr (((null_iff x).mp hx).comp hf.tendsto_cofinite)
  let t := fun (x : ℕ →ᵇ ℝ) => Function.extend f x (0 : ℕ → ℝ)
  have tf (x : ℕ →ᵇ ℝ) (n : ℕ) : t x (f n) = x n := hf.extend_apply _ _ _
  have tz (x : ℕ →ᵇ ℝ) (n : ℕ) (hn : n ∉ Set.range f) : t x n = 0 :=
    Function.extend_apply' _ _ _ hn
  have tb (x : ℕ →ᵇ ℝ) (n : ℕ) : ‖t x n‖ ≤ ‖x‖ := by
    by_cases hn : n ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hn
      rw [tf]; exact x.norm_coe_le_norm k
    · rw [tz x n hn, norm_zero]; exact norm_nonneg _
  let p : (ℕ →ᵇ ℝ) →ₗ[ℝ] (ℕ →ᵇ ℝ) := {
    toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup (t x)
      continuous_of_discreteTopology ‖x‖ (tb x)
    map_add' := by
      intro x y
      ext n
      change t (x + y) n = t x n + t y n
      by_cases hn : n ∈ Set.range f
      · obtain ⟨k,rfl⟩ := hn
        rw [tf, tf, tf]; rfl
      · rw [tz _ _ hn, tz _ _ hn, tz _ _ hn, add_zero]
    map_smul' := by
      intro c x
      ext n
      change t (c • x) n = c • t x n
      by_cases hn : n ∈ Set.range f
      · obtain ⟨k,rfl⟩ := hn
        rw [tf,tf]; rfl
      · rw [tz _ _ hn, tz _ _ hn, smul_zero] }
  let pc := p.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr (tb x))
  have hpc (x : ℕ →ᵇ ℝ) (hx : x ∈ nullSequences) : pc x ∈ nullSequences := by
    rw [null_iff] at *
    intro V hV
    have hfin := mem_cofinite.mp (show x ⁻¹' V ∈ cofinite from hx hV)
    refine mem_cofinite.mpr ((hfin.image f).subset ?_)
    intro n hn
    change t x n ∉ V at hn
    by_cases hf' : n ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hf'
      rw [tf] at hn
      exact ⟨k,hn,rfl⟩
    · exact (hn ((tz x n hf').symm ▸ mem_of_mem_nhds hV)).elim
  obtain ⟨P,hP⟩ := descend pc hpc
  exact ⟨R,P,hR,fun x => ⟨pc x,hP x,tf x,tz x⟩⟩

private theorem quotientSquare :
    let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
    Nonempty (Y ≃L[ℝ] Y × Y) := by
  let e := Denumerable.eqv (ℕ ⊕ ℕ)
  let i : ℕ → ℕ := e ∘ Sum.inl
  let j : ℕ → ℕ := e ∘ Sum.inr
  have hi (n) : i n ∉ Set.range j := by
    rintro ⟨m,h⟩
    exact Sum.inr_ne_inl (e.injective h)
  have hj (n) : j n ∉ Set.range i := by
    rintro ⟨m,h⟩
    exact Sum.inl_ne_inr (e.injective h)
  obtain ⟨R,P,hR,hP⟩ := quotientPair i (e.injective.comp Sum.inl_injective)
  obtain ⟨S,Q,hS,hQ⟩ := quotientPair j (e.injective.comp Sum.inr_injective)
  let F := R.prod S
  let G := P.coprod Q
  have gf : Function.LeftInverse G F := by
    intro x
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective nullSequences x
    change P (R (nullSequences.mkQ a)) + Q (S (nullSequences.mkQ a)) = nullSequences.mkQ a
    rw [hR, hS]
    obtain ⟨p,hp,hpi,hpj⟩ := hP (a.compContinuous ⟨i, continuous_of_discreteTopology⟩)
    obtain ⟨q,hq,hqj,hqi⟩ := hQ (a.compContinuous ⟨j, continuous_of_discreteTopology⟩)
    rw [hp,hq,← map_add]
    apply congrArg nullSequences.mkQ
    ext n
    obtain ⟨k|k,rfl⟩ := e.surjective n
    · change p (i k) + q (i k) = a (i k)
      rw [hpi, hqi _ (hi k), add_zero]; rfl
    · change p (j k) + q (j k) = a (j k)
      rw [hqj, hpj _ (hj k), zero_add]; rfl
  have fg : Function.LeftInverse F G := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective nullSequences x
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective nullSequences y
    obtain ⟨p,hp,hpi,hpj⟩ := hP a
    obtain ⟨q,hq,hqj,hqi⟩ := hQ b
    change (R (P (nullSequences.mkQ a) + Q (nullSequences.mkQ b)),
      S (P (nullSequences.mkQ a) + Q (nullSequences.mkQ b))) =
        (nullSequences.mkQ a, nullSequences.mkQ b)
    rw [hp, hq, ← map_add, hR, hS]
    apply Prod.ext
    · apply congrArg nullSequences.mkQ
      ext k
      change p (i k) + q (i k) = a k
      rw [hpi, hqi _ (hi k), add_zero]
    · apply congrArg nullSequences.mkQ
      ext k
      change p (j k) + q (j k) = b k
      rw [hqj, hpj _ (hj k), zero_add]
  exact ⟨{
    toFun := F
    invFun := G
    left_inv := gf
    right_inv := fg
    map_add' := map_add F
    map_smul' := map_smul F
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous
  }⟩

-- Prefix a branch of the binary tree up to the varying index. Distinct
-- branches give disjoint clopen regions over a free ultrafilter. Each
-- region supports a contractively complemented copy of the whole space.

open Topology Filter

private theorem branches (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    let X := Ultracoproduct (ℕ → Bool) U
    ∃ (d : C(X,X)) (j : (ℕ → Bool) → C(X,X)) (V : (ℕ → Bool) → Set X),
      (∀ a, IsClopen (V a)) ∧ (∀ a x, d (j a x) = x) ∧ (∀ a x, j a x ∈ V a) ∧
      ∀ a b x, x ∈ V a → x ∈ V b → a = b := by
  classical
  let K := ℕ → Bool
  let S := ℕ × K
  let X := Ultracoproduct K U
  let d : S → S := fun p => (p.1,fun k => p.2 (p.1+k))
  let j (a : K) : S → S := fun p => (p.1,fun k => if k < p.1 then a k else p.2 (k-p.1))
  let test (a : K) : S → Bool := fun p => decide (∀ k : Fin p.1, p.2 k = a k)
  have cd : Continuous d := continuous_prod_of_discrete_left.mpr fun n =>
    continuous_const.prodMk (continuous_pi fun k => continuous_apply (n+k))
  have cj (a : K) : Continuous (j a) := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    refine continuous_const.prodMk (continuous_pi fun k => ?_)
    by_cases h : k < n
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact continuous_apply _
  have ct (a : K) : Continuous (test a) := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    apply (continuous_bool_rng true).mpr
    have e : (fun x => test a (n,x)) ⁻¹' {true} =
        ⋂ k : Fin n, (fun x : K => x k) ⁻¹' {a k} := by
      ext x
      simp [test]
    rw [e]
    exact isClopen_iInter_of_finite fun k => (isClopen_discrete _).preimage (continuous_apply _)
  let D := stoneCechExtend (continuous_stoneCechUnit.comp cd)
  let J (a : K) := stoneCechExtend (continuous_stoneCechUnit.comp (cj a))
  let t (a : K) := stoneCechExtend (ct a)
  have cD : Continuous D := continuous_stoneCechExtend _
  have cJ (a : K) : Continuous (J a) := continuous_stoneCechExtend _
  have cI : Continuous (indexExtension K) := continuous_stoneCechExtend _
  have cT (a : K) : Continuous (t a) := continuous_stoneCechExtend _
  have hd : indexExtension K ∘ D = indexExtension K := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cI.comp cD) cI
    rintro _ ⟨x,rfl⟩
    simp only [Function.comp_apply,indexExtension,D,stoneCechExtend_stoneCechUnit]
    rfl
  have hj (a : K) : indexExtension K ∘ J a = indexExtension K := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cI.comp (cJ a)) cI
    rintro _ ⟨x,rfl⟩
    simp only [Function.comp_apply,indexExtension,J,stoneCechExtend_stoneCechUnit]
    rfl
  have dj (a : K) : D ∘ J a = id := by
    apply Continuous.ext_on denseRange_stoneCechUnit (cD.comp (cJ a)) continuous_id
    rintro _ ⟨⟨n,x⟩,rfl⟩
    simp [D,J,stoneCechExtend_stoneCechUnit,j,d]
  have tj (a : K) : t a ∘ J a = fun _ => true := by
    apply Continuous.ext_on denseRange_stoneCechUnit ((cT a).comp (cJ a)) continuous_const
    rintro _ ⟨⟨n,x⟩,rfl⟩
    simp [t,J,stoneCechExtend_stoneCechUnit,j,test]
  let D' : C(X,X) := ⟨fun x => ⟨D x.val,(congrFun hd _).trans x.property⟩,
    (cD.comp continuous_subtype_val).subtype_mk _⟩
  let J' (a : K) : C(X,X) := ⟨fun x => ⟨J a x.val,(congrFun (hj a) _).trans x.property⟩,
    ((cJ a).comp continuous_subtype_val).subtype_mk _⟩
  let V (a : K) : Set X := (t a ∘ Subtype.val) ⁻¹' {true}
  refine ⟨D',J',V,fun a => (continuous_bool_rng true).mp
    ((cT a).comp continuous_subtype_val),fun a x => Subtype.ext (congrFun (dj a) x.val),
    fun a x => congrFun (tj a) x.val,?_⟩
  intro a b x ha hb
  funext k
  let w : ℕ → Bool := fun n => decide (k < n)
  let W := stoneCechExtend (show Continuous w from continuous_of_discreteTopology)
  have cw : Continuous W := continuous_stoneCechExtend _
  have hu : Tendsto stoneCechUnit (U : Filter ℕ) (𝓝 (ultrafilterPoint U)) :=
    (U.map stoneCechUnit).le_nhds_lim
  have ht : W (ultrafilterPoint U) = true := by
    apply tendsto_nhds_unique ((cw.tendsto _).comp hu)
    refine (tendsto_const_nhds (x := true)).congr' ?_
    have hlt : ∀ᶠ n in (U : Filter ℕ), k < n := (eventually_gt_atTop k).filter_mono
      (hU.trans_eq Nat.cofinite_eq_atTop)
    filter_upwards [hlt] with n hn
    simp [W, w, stoneCechExtend_stoneCechUnit, hn]
  let O := (t a ⁻¹' {true}) ∩ (t b ⁻¹' {true}) ∩ ((W ∘ indexExtension K) ⁻¹' {true})
  have ho : IsOpen O := ((isOpen_discrete _ |>.preimage (cT a)).inter
    (isOpen_discrete _ |>.preimage (cT b))).inter (isOpen_discrete _ |>.preimage (cw.comp cI))
  obtain ⟨⟨n,y⟩,hna,hnb⟩ := denseRange_stoneCechUnit.exists_mem_open ho
    ⟨x.val,⟨ha,hb⟩,show W (indexExtension K x.val) = true by rw [x.property, ht]⟩
  simp [W,indexExtension,w,stoneCechExtend_stoneCechUnit] at hnb
  simp [t,test,stoneCechExtend_stoneCechUnit] at hna
  exact (hna.1 ⟨k,hnb⟩).symm.trans (hna.2 ⟨k,hnb⟩)

private theorem silence {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (F : ℕ → C(Z, ℝ) →L[ℝ] ℝ)
    (V : (ℕ → Bool) → Set Z) (hV : ∀ a b z, z ∈ V a → z ∈ V b → a = b) :
    ∃ a, ∀ g : C(Z, ℝ), (∀ z ∉ V a, g z = 0) → ∀ n, F n g = 0 := by
  classical
  let bad (n k : ℕ) := {a : ℕ → Bool | ∃ g : C(Z, ℝ),
    (∀ z ∉ V a, g z = 0) ∧ F n g = 1 ∧ ‖g‖ ≤ k}
  have fin (n k : ℕ) : (bad n k).Finite := by
    by_contra hinf
    change (bad n k).Infinite at hinf
    obtain ⟨m,hm⟩ := exists_nat_gt (‖F n‖ * k)
    obtain ⟨s,hs,hsm⟩ := hinf.exists_subset_card_eq m
    have ex (a : ℕ → Bool) : ∃ g : C(Z, ℝ), a ∈ s →
        (∀ z ∉ V a, g z = 0) ∧ F n g = 1 ∧ ‖g‖ ≤ k := by
      by_cases h : a ∈ s
      · obtain ⟨g,hg⟩ := hs h
        exact ⟨g,fun _ => hg⟩
      · exact ⟨0,fun he => (h he).elim⟩
    choose g hg using ex
    have hb : ‖∑ a ∈ s, g a‖ ≤ (k : ℝ) := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      rw [ContinuousMap.sum_apply]
      by_cases h : ∃ a ∈ s, z ∈ V a
      · obtain ⟨a,ha,hz⟩ := h
        rw [Finset.sum_eq_single_of_mem a ha (fun b hb hne =>
          (hg b hb).1 _ (fun he => hne (hV b a z he hz)))]
        exact ((g a).norm_coe_le_norm z).trans (hg a ha).2.2
      · push Not at h
        rw [Finset.sum_eq_zero (fun a ha => (hg a ha).1 z (h a ha)),norm_zero]
        positivity
    have he : F n (∑ a ∈ s, g a) = (m : ℝ) := by
      rw [map_sum,Finset.sum_congr rfl (fun a ha => (hg a ha).2.1)]
      simp [hsm]
    have le := ((F n).le_opNorm (∑ a ∈ s, g a)).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    rw [he, Real.norm_of_nonneg (by positivity)] at le
    exact hm.not_ge le
  by_contra! h
  have hc : (Set.univ : Set (ℕ → Bool)).Countable := by
    refine (Set.countable_iUnion (fun n => Set.countable_iUnion
      (fun k => (fin n k).countable))).mono ?_
    intro a _
    obtain ⟨g,hg,n,hn⟩ := h a
    obtain ⟨k,hk⟩ := exists_nat_gt ‖(F n g)⁻¹ • g‖
    refine Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,_,?_,?_,hk.le⟩⟩
    · intro z hz
      simp [hg z hz]
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  obtain ⟨u,hu⟩ := hc.exists_surjective Set.univ_nonempty
  obtain ⟨n,hn⟩ := hu ⟨fun n => !(u n).val n,Set.mem_univ _⟩
  have he := congrArg (fun a => a.val n) hn
  simp at he

private theorem kernelCopy (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (F : ℕ → C(Ultracoproduct (ℕ → Bool) U, ℝ) →L[ℝ] ℝ) :
    let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
    ∃ I P : X →L[ℝ] X, (∀ x, P (I x) = x) ∧ (∀ x n, F n (I x) = 0) ∧
      (∀ (x : X) (M : ℝ), 0 ≤ M → (∀ z, |x z| ≤ M) → ∀ z, |I x z| ≤ M) ∧
      ∀ (x : X) (M : ℝ), (∀ z, |x z| ≤ M) → ∀ z, |P x z| ≤ M := by
  classical
  let Z := Ultracoproduct (ℕ → Bool) U
  have : CompactSpace Z := isCompact_iff_compactSpace.mp
    (isClosed_eq (show Continuous (indexExtension (ℕ → Bool)) from continuous_stoneCechExtend _)
      (continuous_const (y := ultrafilterPoint U))).isCompact
  obtain ⟨d,j,V,hV,hj,hv,hd⟩ := branches U hU
  obtain ⟨a,ha⟩ := silence F V hd
  let L : C(Z, ℝ) →ₗ[ℝ] C(Z, ℝ) := {
    toFun := fun f => ⟨(V a).indicator (f ∘ d),
      Continuous.indicator (by simp [(hV a).frontier_eq]) (f.continuous.comp d.continuous)⟩
    map_add' := by
      intro x y
      ext z
      by_cases h : z ∈ V a <;> simp [Set.indicator,h]
    map_smul' := by
      intro c x
      ext z
      by_cases h : z ∈ V a <;> simp [Set.indicator,h] }
  have e (x : C(Z, ℝ)) (z : Z) : L x z = if z ∈ V a then x (d z) else 0 := by
    change (V a).indicator (x ∘ d) z = _
    simp [Set.indicator]
  have hb (x : C(Z, ℝ)) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => ?_
    rw [e]
    split
    · exact x.norm_coe_le_norm _
    · simp
  refine ⟨L.mkContinuous 1 hb,ContinuousMap.compCLM ℝ ℝ (j a),?_,?_,?_,?_⟩
  · intro x
    ext z
    change L x (j a z) = x z
    rw [e,if_pos (hv a z),hj]
  · exact fun x => ha (L x) (fun z hz => by rw [e,if_neg hz])
  · intro x M hM hx z
    change |L x z| ≤ M
    rw [e]
    split
    · exact hx _
    · simpa
  · exact fun _ _ hx z => hx (j a z)

-- A geometric series corrects the error on a copy invisible to F.

private theorem fixError {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    {Y : Type} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (i : C(Z, ℝ) →L[ℝ] Y) (p : Y →L[ℝ] C(Z, ℝ)) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (h : ∀ (x : C(Z, ℝ)) (M : ℝ), 0 ≤ M → (∀ z, |x z| ≤ M) →
      ∀ z, |x z - p (i x) z| ≤ c * M) :
    ∃ q : Y →L[ℝ] C(Z, ℝ), ∀ x, q (i x) = x := by
  let A : C(Z, ℝ) →L[ℝ] C(Z, ℝ) := p.comp i
  have hb : ‖1 - A‖ ≤ c := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    apply (ContinuousMap.norm_le _ (mul_nonneg hc (norm_nonneg x))).2
    exact h x ‖x‖ (norm_nonneg x) (fun z => x.norm_coe_le_norm z)
  have ha : IsUnit A := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - A) (hb.trans_lt hc')
  obtain ⟨B,hB⟩ := ha.exists_left_inv
  exact ⟨B.comp p,fun x => DFunLike.congr_fun hB x⟩

private theorem recover (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (h : let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
         let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
         ∃ (F : ℕ → X →L[ℝ] ℝ) (i : X →L[ℝ] Y) (p : Y →L[ℝ] X) (c : ℝ),
           0 ≤ c ∧ c < 1 ∧ ∀ x, (∀ n, F n x = 0) → ∀ M : ℝ, 0 ≤ M →
           (∀ z, |x z| ≤ M) → ∀ z, |x z - p (i x) z| ≤ c * M) :
    let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
    let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
    ∃ i : X →L[ℝ] Y, ∃ p : Y →L[ℝ] X, ∀ x, p (i x) = x := by
  have : CompactSpace (Ultracoproduct (ℕ → Bool) U) := isCompact_iff_compactSpace.mp
    (isClosed_eq (show Continuous (indexExtension (ℕ → Bool)) from continuous_stoneCechExtend _)
      (continuous_const (y := ultrafilterPoint U))).isCompact
  obtain ⟨F,i,p,c,hc,hc',he⟩ := h
  obtain ⟨I,P,hP,hI,hb,hd⟩ := kernelCopy U hU F
  refine ⟨i.comp I, fixError (i.comp I) (P.comp p) c hc hc' ?_⟩
  intro x M hM hx
  have hh := hd (I x - p (i (I x))) (c*M) (he _ (hI x) M hM (hb x M hM hx))
  rw [map_sub,hP] at hh
  exact hh

open Filter Topology

-- Local scalar compression, in the spirit of Drewnowski and Roberts,
-- On the primariness of the Banach space l-infinity/c0.
private theorem constBound {f g : ℕ →ᵇ ℝ} {A : Set ℕ} {r : ℝ} (ha : A.Infinite)
    (hf : ∀ n ∈ A, f n = r) (he : nullSequences.mkQ f = nullSequences.mkQ g) :
    r ≤ ‖g‖ := by
  have hn : f - g ∈ nullSequences :=
    (Submodule.Quotient.mk_eq_zero _).mp (show nullSequences.mkQ (f-g) = 0 by
      rw [map_sub, he, sub_self])
  have ht := (null_iff _).mp hn
  rw [Nat.cofinite_eq_atTop] at ht
  by_contra! h
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (sub_pos.mpr h)))
  obtain ⟨n,hn,hkn⟩ := ha.exists_gt k
  have h' : f n - g n < r - ‖g‖ := hk n hkn.le
  rw [hf n hn] at h'
  linarith [(le_abs_self (g n)).trans (g.norm_coe_le_norm n)]

private theorem smallOff (T : ((ℕ →ᵇ ℝ) ⧸ nullSequences) →L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences))
    {A : Set ℕ} (ha : A.Infinite) {ε : ℝ} (he : 0 < ε) :
    ∃ B ⊆ A, B.Infinite ∧
      ∀ (x y : ℕ →ᵇ ℝ) (C : Set ℕ) (r : ℝ), C.Infinite → C ⊆ B →
        (∀ n ∉ B, x n = 0) → (∀ n ∈ C, x n = 0) → ‖x‖ ≤ 1 →
        nullSequences.mkQ y = T (nullSequences.mkQ x) → (∀ n ∈ C, y n = r) → r ≤ ε := by
  by_contra! bad
  have aux (k : ℕ) : ∃ (x y : ℕ →ᵇ ℝ) (B : Set ℕ) (s : ℝ), B.Infinite ∧ B ⊆ A ∧
      (∀ n ∈ B, x n = 0) ∧ ‖x‖ ≤ 1 ∧ nullSequences.mkQ y = T (nullSequences.mkQ x) ∧
      (∀ n ∈ B, y n = s) ∧ k * ε ≤ s := by
    induction k with
    | zero => exact ⟨0,0,A,0,ha,Set.Subset.rfl,by simp,by simp,by simp,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨x,y,B,s,hB,hBA,hx,hx1,hy,hys,hs⟩ := ih
      obtain ⟨v,w,C,r,hC,hCB,hv,hv0,hv1,hw,hwr,hr⟩ := bad B hBA hB
      refine ⟨x+v,y+w,C,s+r,hC,hCB.trans hBA,?_,?_,?_,?_,?_⟩
      · intro n hn
        simp [hx n (hCB hn),hv0 n hn]
      · apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
        intro n
        by_cases hn : n ∈ B
        · simpa [hx n hn] using (v.norm_coe_le_norm n).trans hv1
        · simpa [hv n hn] using (x.norm_coe_le_norm n).trans hx1
      · rw [map_add,hy,hw,map_add,map_add]
      · intro n hn
        simp [hys n (hCB hn),hwr n hn]
      · push_cast; linarith
  obtain ⟨M,hM,hT⟩ := ContinuousLinearMap.bound (E := (ℕ →ᵇ ℝ) ⧸ nullSequences)
    (F := (ℕ →ᵇ ℝ) ⧸ nullSequences) (σ₁₂ := RingHom.id ℝ) T
  obtain ⟨k,hk⟩ := exists_nat_gt ((M+1)/ε)
  obtain ⟨x,y,B,s,hB,_,_,hx,hy,hys,hs⟩ := aux k
  obtain ⟨g,hg,hg'⟩ := Submodule.Quotient.norm_mk_lt (T (nullSequences.mkQ x)) zero_lt_one
  have hsg := constBound hB hys (hy.trans hg.symm)
  have hn : ‖nullSequences.mkQ x‖ ≤ 1 := (Submodule.Quotient.norm_mk_le _ x).trans hx
  have ht := (hT (nullSequences.mkQ x)).trans
    (mul_le_mul_of_nonneg_left hn hM.le)
  linarith [(div_lt_iff₀ he).mp hk]

private theorem flatten (x : ℕ →ᵇ ℝ) {A : Set ℕ} (hA : A.Infinite) :
    ∃ (B : Set ℕ) (r : ℝ) (z : ℕ →ᵇ ℝ), B.Infinite ∧ B ⊆ A ∧
      nullSequences.mkQ z = nullSequences.mkQ x ∧ (∀ n ∈ B, z n = r) ∧
      (∀ n ∉ B, z n = x n) ∧
      (∀ ε : ℝ, (∀ n ∈ A, ε ≤ ‖x n‖) → ε ≤ ‖r‖) := by
  classical
  let f := fun n => (hA.natEmbedding A n).val
  have hf : Function.Injective f := Subtype.val_injective.comp (hA.natEmbedding A).injective
  have ha (n) : f n ∈ A := (hA.natEmbedding A n).property
  have hb (n) : (x ∘ f) n ∈ Metric.closedBall (0 : ℝ) ‖x‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact x.norm_coe_le_norm _
  obtain ⟨r,_,u,hu,ht⟩ := (isCompact_closedBall (0 : ℝ) ‖x‖).tendsto_subseq hb
  let B := Set.range (f ∘ u)
  let z := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => if n ∈ B then r else x n) continuous_of_discreteTopology (max ‖r‖ ‖x‖)
    (fun n => by split
                 · exact le_max_left _ _
                 · exact (x.norm_coe_le_norm _).trans (le_max_right _ _))
  have hz (n) : z n = if n ∈ B then r else x n := rfl
  refine ⟨B,r,z,Set.infinite_range_of_injective (hf.comp hu.injective),
    ?_,?_,fun n hn => by rw [hz, if_pos hn],fun n hn => by rw [hz, if_neg hn],?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ha _
  · apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (null_iff _).mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht ε hε)
    apply mem_cofinite.mpr
    refine ((Set.finite_Iio k).image (f ∘ u)).subset ?_
    intro n hn
    change ¬ dist ((z-x) n) 0 < ε at hn
    rw [dist_zero_right,BoundedContinuousFunction.sub_apply,hz] at hn
    by_cases h : n ∈ B
    · rw [if_pos h] at hn
      obtain ⟨m,rfl⟩ := h
      refine ⟨m,show m < k from lt_of_not_ge fun hm => hn ?_,rfl⟩
      rw [← dist_eq_norm, dist_comm]
      exact hk m hm
    · simp [h,hε] at hn
  · exact fun ε he => ge_of_tendsto' ht.norm fun n => he _ (ha _)

private theorem cutFinite (x : ℕ →ᵇ ℝ) {A B : Set ℕ} (hf : (A \ B).Finite)
    (hx : ∀ n ∉ A, x n = 0) :
    ∃ z : ℕ →ᵇ ℝ, nullSequences.mkQ z = nullSequences.mkQ x ∧
      ‖z‖ ≤ ‖x‖ ∧ (∀ n ∉ B, z n = 0) ∧ ∀ n ∈ B, z n = x n := by
  classical
  have h (n : ℕ) : ‖if n ∈ B then x n else 0‖ ≤ ‖x‖ := by
    split
    · exact x.norm_coe_le_norm n
    · simp
  let z := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => if n ∈ B then x n else 0) continuous_of_discreteTopology ‖x‖ h
  have hz (n) : z n = if n ∈ B then x n else 0 := rfl
  refine ⟨z,?_,(BoundedContinuousFunction.norm_le (norm_nonneg x)).2 h,
    fun n hn => by rw [hz, if_neg hn],fun n hn => by rw [hz, if_pos hn]⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (null_iff _).mpr
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  apply mem_cofinite.mpr
  refine hf.subset fun n hn => ?_
  change ¬ (0 : ℝ) = (z-x) n at hn
  rw [BoundedContinuousFunction.sub_apply,hz] at hn
  exact ⟨by by_contra h'; simp [hx n h'] at hn, fun h' => by simp [h'] at hn⟩

private theorem diagonalSets (s : ℕ → Set ℕ) (hs : ∀ n, (s n).Infinite)
    (hm : ∀ n, s (n+1) ⊆ s n) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n, (A \ s n).Finite := by
  have ha : Antitone s := antitone_nat_of_succ_le hm
  choose f hf hg using fun n => (hs n).exists_gt n
  refine ⟨Set.range f,?_,?_⟩
  · intro h
    obtain ⟨m,hm'⟩ := h.bddAbove
    exact (hg m).not_ge (hm' (Set.mem_range_self _))
  · intro n
    refine ((Set.finite_Iio n).image f).subset ?_
    rintro _ ⟨⟨m,rfl⟩,hn⟩
    exact ⟨m,show m < n from lt_of_not_ge fun h => hn (ha h (hf m)),rfl⟩

private theorem offZero (T : ((ℕ →ᵇ ℝ) ⧸ nullSequences) →L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences))
    (W : Set ℕ) (hW : W.Infinite) :
    ∃ A : Set ℕ, A ⊆ W ∧ A.Infinite ∧
      ∀ (x y : ℕ →ᵇ ℝ) (C : Set ℕ) (r : ℝ), C.Infinite → C ⊆ A →
        (∀ n ∉ A, x n = 0) → (∀ n ∈ C, x n = 0) →
        nullSequences.mkQ y = T (nullSequences.mkQ x) → (∀ n ∈ C, y n = r) → r = 0 := by
  let I := {A : Set ℕ // A.Infinite}
  have step (n : ℕ) (A : I) : ∃ B : I, B.val ⊆ A.val ∧
      ∀ (x y : ℕ →ᵇ ℝ) (C : Set ℕ) (r : ℝ), C.Infinite → C ⊆ B.val →
        (∀ j ∉ B.val, x j = 0) → (∀ j ∈ C, x j = 0) → ‖x‖ ≤ 1 →
        nullSequences.mkQ y = T (nullSequences.mkQ x) → (∀ j ∈ C, y j = r) →
        r ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨B,h,hB,h'⟩ := smallOff T A.property
      (show (0:ℝ) < 1 / ((n : ℝ)+1) by positivity)
    exact ⟨⟨B,hB⟩,h,h'⟩
  choose f hf hf' using step
  let s : ℕ → I := Nat.rec ⟨W,hW⟩ f
  obtain ⟨A,hA,hd⟩ := diagonalSets (fun n => (s n).val)
    (fun n => (s n).property) (fun n => hf n (s n))
  have aux (x y : ℕ →ᵇ ℝ) (C : Set ℕ) (r : ℝ) (hC : C.Infinite) (hCA : C ⊆ A)
      (hx : ∀ j ∉ A, x j = 0) (hc : ∀ j ∈ C, x j = 0)
      (hy : nullSequences.mkQ y = T (nullSequences.mkQ x))
      (hr : ∀ j ∈ C, y j = r) : r ≤ 0 := by
    let a := (‖x‖+1)⁻¹
    have hpos : 0 < a := by unfold a; positivity
    have hn : ‖a • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < ‖x‖+1)).2 (by linarith)
    by_contra! h
    obtain ⟨n,hlt⟩ := exists_nat_one_div_lt (mul_pos hpos h)
    let B := (s (n+1)).val
    have hfin : (A \ B).Finite := hd (n+1)
    obtain ⟨z,hz,hzn,hzB,hz'⟩ := cutFinite (a • x) hfin
      (fun j hj => by simp [hx j hj])
    have hs : C \ (A \ B) ⊆ B :=
      fun j hj => by_contra fun h' => hj.2 ⟨hCA hj.1,h'⟩
    apply hlt.not_ge
    refine hf' n (s n) z (a • y) _ _ (hC.sdiff hfin) hs hzB ?_ (hzn.trans hn) ?_ ?_
    · intro j hj
      rw [hz' j (hs hj)]
      simp [hc j hj.1]
    · rw [hz,map_smul,map_smul,map_smul,hy]
    · intro j hj
      simp [hr j hj.1]
  refine ⟨A \ (A \ W), fun n hn => by_contra fun he => hn.2 ⟨hn.1, he⟩, hA.sdiff (hd 0),?_⟩
  intro x y C r hC hCA' hx' hc hy hr
  have hCA : C ⊆ A := fun j hj => (hCA' hj).1
  have hx (j) (hj : j ∉ A) := hx' j (fun he => hj he.1)
  apply le_antisymm (aux x y C r hC hCA hx hc hy hr)
  apply neg_nonpos.mp
  exact aux (-x) (-y) C (-r) hC hCA (fun n hn => by simp [hx n hn])
    (fun n hn => by simp [hc n hn]) (by rw [map_neg, map_neg, map_neg, hy])
    (fun n hn => by simp [hr n hn])

private theorem scalarPatch (T : ((ℕ →ᵇ ℝ) ⧸ nullSequences) →L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences))
    (W : Set ℕ) (hW : W.Infinite) :
    ∃ (B : Set ℕ) (r : ℝ), B ⊆ W ∧ B.Infinite ∧
      ∀ (f : ℕ → ℕ), Function.Injective f → (Set.range f \ B).Finite →
      ∀ (x y : ℕ →ᵇ ℝ), (∀ n ∉ B, x n = 0) →
        nullSequences.mkQ y = T (nullSequences.mkQ x) →
        nullSequences.mkQ (y.compContinuous ⟨f, continuous_of_discreteTopology⟩) =
        r • nullSequences.mkQ (x.compContinuous ⟨f, continuous_of_discreteTopology⟩) := by
  classical
  obtain ⟨A,hAW,hA,h⟩ := offZero T W hW
  let a := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => if n ∈ A then (1:ℝ) else 0) continuous_of_discreteTopology 1
    (fun n => by split <;> simp)
  have ha (n) : a n = if n ∈ A then 1 else 0 := rfl
  obtain ⟨t,ht⟩ := Submodule.Quotient.mk_surjective nullSequences (T (nullSequences.mkQ a))
  obtain ⟨B,r,b,hB,hBA,hb,hbr,-⟩ := flatten t hA
  have hb' : nullSequences.mkQ b = T (nullSequences.mkQ a) := hb.trans ht
  refine ⟨B,r,hBA.trans hAW,hB,?_⟩
  intro f hf hfb x y hx hy
  apply sub_eq_zero.mp
  rw [← map_smul,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [null_iff, Nat.cofinite_eq_atTop]
  change Tendsto (fun n => y (f n) - r * x (f n)) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  have hfr := frequently_atTop.mp (not_eventually.mp he)
  have hin : {n | n ∈ B ∧ ε ≤ dist (y n - r * x n) 0}.Infinite := by
    intro hfin
    obtain ⟨k,hk⟩ := ((hfin.union hfb).preimage hf.injOn).bddAbove
    obtain ⟨n,hn,hh⟩ := hfr (k+1)
    have hnk : n ≤ k := by
      apply hk
      by_cases hn' : f n ∈ B
      · exact Or.inl ⟨hn',le_of_not_gt hh⟩
      · exact Or.inr ⟨Set.mem_range_self _, hn'⟩
    omega
  obtain ⟨C,c,w,hC,hCB,hw,hwc,hwo,-⟩ := flatten x hin
  obtain ⟨D,d,v,hD,hDC,hv,hvd,hvo,-⟩ := flatten y hC
  have hCA : C ⊆ A := fun n hn => hBA (hCB hn).1
  have eq : d - c * r = 0 := by
    apply h (w - c • a) (v - c • b) D _ hD (hDC.trans hCA)
    · intro n hn
      simp [hwo n (fun e => hn (hCA e)),hx n (fun e => hn (hBA e)),ha,hn]
    · intro n hn
      simp [hwc n (hDC hn),ha,hCA (hDC hn)]
    · rw [map_sub,map_smul,map_sub,map_smul,map_sub,map_smul,hv,hw,hy,hb']
    · intro n hn
      simp [hvd n hn, hbr n (hCB (hDC hn)).1]
  have hsmall : ∀ᶠ n in atTop, dist (y n - r * x n - (v n - r * w n)) 0 < ε := by
    have hq : y - r • x - (v - r • w) ∈ nullSequences := by
      apply (Submodule.Quotient.mk_eq_zero _).1
      change nullSequences.mkQ _ = 0
      rw [map_sub,map_sub,map_sub,map_smul,map_smul,hv,hw,sub_self]
    have hl := (null_iff _).mp hq
    rw [Nat.cofinite_eq_atTop] at hl
    exact Metric.tendsto_nhds.mp hl ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp hsmall
  obtain ⟨n,hn,hkn⟩ := hD.exists_gt k
  specialize hk n hkn.le
  rw [hvd n hn,hwc n (hDC hn),mul_comm r c,eq,sub_zero] at hk
  exact (hCB (hDC hn)).2.not_gt hk

-- Take a diagonal subset to obtain simultaneous scalar compressions.

private theorem countablePatch
    (T : ℕ → ((ℕ →ᵇ ℝ) ⧸ nullSequences) →L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences)) :
    ∃ (f : ℕ → ℕ), Function.Injective f ∧ ∀ n, ∃ r : ℝ,
      ∀ (x y : ℕ →ᵇ ℝ), (∀ k ∉ Set.range f, x k = 0) →
        nullSequences.mkQ y = T n (nullSequences.mkQ x) →
        nullSequences.mkQ (y.compContinuous ⟨f, continuous_of_discreteTopology⟩) =
        r • nullSequences.mkQ (x.compContinuous ⟨f, continuous_of_discreteTopology⟩) := by
  let I := {A : Set ℕ // A.Infinite}
  have step (n : ℕ) (W : I) : ∃ (B : I) (r : ℝ), B.val ⊆ W.val ∧
      ∀ (f : ℕ → ℕ), Function.Injective f → (Set.range f \ B.val).Finite →
      ∀ (x y : ℕ →ᵇ ℝ), (∀ k ∉ B.val, x k = 0) →
        nullSequences.mkQ y = T n (nullSequences.mkQ x) →
        nullSequences.mkQ (y.compContinuous ⟨f, continuous_of_discreteTopology⟩) =
        r • nullSequences.mkQ (x.compContinuous ⟨f, continuous_of_discreteTopology⟩) := by
    obtain ⟨B,r,hBW,hB,h⟩ := scalarPatch (T n) W.val W.property
    exact ⟨⟨B,hB⟩,r,hBW,h⟩
  choose g r hg hr using step
  let s : ℕ → I := Nat.rec ⟨_,Set.infinite_univ⟩ g
  obtain ⟨A,hA,hd⟩ := diagonalSets (fun n => (s n).val)
    (fun n => (s n).property) (fun n => hg n (s n))
  let f := fun n => (hA.natEmbedding A n).val
  have hf : Function.Injective f := Subtype.val_injective.comp (hA.natEmbedding A).injective
  have hs : Set.range f ⊆ A := by
    rintro _ ⟨n,rfl⟩
    exact (hA.natEmbedding A n).property
  obtain ⟨R,_,hR,-⟩ := quotientPair f hf
  refine ⟨f,hf,fun n => ⟨r n (s n),?_⟩⟩
  intro x y hx hy
  have hfin : (Set.range f \ (s (n+1)).val).Finite :=
    (hd (n+1)).subset (fun _ he => ⟨hs he.1,he.2⟩)
  obtain ⟨z,hz,_,hzB,_⟩ := cutFinite x hfin hx
  rw [← hR x, ← hz, hR]
  exact hr n (s n) f hf hfin z y hzB (hz.symm ▸ hy)

private theorem patchSplit {X : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (i : ℕ → ((ℕ →ᵇ ℝ) ⧸ nullSequences) →L[ℝ] X) (p : ℕ → X →L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences))
    (h : ∀ f : ℕ → ℕ, Function.Injective f → ∃ n : ℕ, ∃ x y : ℕ →ᵇ ℝ,
      (∀ n ∉ Set.range f, x n = 0) ∧ nullSequences.mkQ y = p n (i n (nullSequences.mkQ x)) ∧
      nullSequences.mkQ (y.compContinuous ⟨f, continuous_of_discreteTopology⟩) ≠ 0) :
    let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
    ∃ j : Y →L[ℝ] X, ∃ q : X →L[ℝ] Y, ∀ y, q (j y) = y := by
  obtain ⟨f,hf,hf'⟩ := countablePatch (fun n => (p n).comp (i n))
  obtain ⟨n,x₀,y₀,hx₀,hy₀,h'⟩ := h f hf
  obtain ⟨r,hr⟩ := hf' n
  have hn : r ≠ 0 := by
    intro h0
    apply h'
    rw [hr x₀ y₀ hx₀ hy₀, h0, zero_smul]
  obtain ⟨R,P,hR,hP⟩ := quotientPair f hf
  refine ⟨(i n).comp P, r⁻¹ • (R.comp (p n)), ?_⟩
  intro z
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective nullSequences z
  obtain ⟨w,hw,hwf,hw0⟩ := hP x
  change r⁻¹ • R (p n (i n (P (nullSequences.mkQ x)))) = nullSequences.mkQ x
  rw [hw]
  obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective nullSequences (p n (i n (nullSequences.mkQ w)))
  have hqy : nullSequences.mkQ y = p n (i n (nullSequences.mkQ w)) := hy
  have hw' : w.compContinuous ⟨f, continuous_of_discreteTopology⟩ = x :=
    BoundedContinuousFunction.ext hwf
  rw [← hqy, hR, hr w y hw0 hqy,
      hw', inv_smul_smul₀ hn]

-- Each space absorbs the other by splitting off a complemented copy
-- and using the square equivalence of that copy.

private theorem absorb {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ X]
    [ContinuousSMul ℝ Y] (i : X →L[ℝ] Y) (p : Y →L[ℝ] X)
    (hp : ∀ x, p (i x) = x) (a : X ≃L[ℝ] X × X) :
    Nonempty (Y ≃L[ℝ] X × Y) := by
  let s : Y ≃L[ℝ] X × p.ker := {
    toFun := fun y => (p y, ⟨y - i (p y), by simp [hp]⟩)
    invFun := fun z => i z.1 + z.2.val
    left_inv := by intro y; dsimp; abel
    right_inv := by
      rintro ⟨x,q,hq⟩
      change p q = 0 at hq
      apply Prod.ext
      · simp [hq, hp]
      · apply Subtype.ext; simp [hq, hp]
    map_add' := by
      intro x y
      apply Prod.ext
      · exact map_add p x y
      · apply Subtype.ext; simp; abel
    map_smul' := by
      intro c y
      apply Prod.ext
      · exact map_smul p c y
      · apply Subtype.ext; simp [smul_sub]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨s.trans ((a.prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr s.symm)))⟩

private theorem joinEquiv {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ X]
    [ContinuousSMul ℝ Y] (a : X ≃L[ℝ] X × X) (b : Y ≃L[ℝ] Y × Y)
    (i : X →L[ℝ] Y) (p : Y →L[ℝ] X) (j : Y →L[ℝ] X) (q : X →L[ℝ] Y)
    (hp : ∀ x, p (i x) = x) (hq : ∀ y, q (j y) = y) : Nonempty (X ≃L[ℝ] Y) := by
  obtain ⟨f⟩ := absorb i p hp a
  obtain ⟨g⟩ := absorb j q hq b
  exact ⟨g.trans ((ContinuousLinearEquiv.prodComm ℝ Y X).trans f.symm)⟩

private theorem viaCantor (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (hi : let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
          let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
          ∃ i : X →L[ℝ] Y, ∃ p : Y →L[ℝ] X, ∀ x, p (i x) = x)
    (hj : let X := C(Ultracoproduct (ℕ → Bool) U, ℝ)
          let Y := (ℕ →ᵇ ℝ) ⧸ nullSequences
          ∃ j : Y →L[ℝ] X, ∃ q : X →L[ℝ] Y, ∀ y, q (j y) = y)
    (K : Type u) [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
    [CompactSpace K] [TotallyDisconnectedSpace K] [Infinite K] [PerfectSpace K] :
    ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite ∧
      (Nonempty (Ultracoproduct K V ≃ₜ NatRemainder) ∨
        Nonempty (C(Ultracoproduct K V, ℝ) ≃L[ℝ] ((ℕ →ᵇ ℝ) ⧸ nullSequences))) := by
  obtain ⟨i,p,hp⟩ := hi
  obtain ⟨j,q,hq⟩ := hj
  obtain ⟨a⟩ := fiberSquare U
  obtain ⟨b⟩ := quotientSquare
  obtain ⟨e⟩ := joinEquiv a b i p j q hp hq
  obtain ⟨f⟩ := cantorClass K
  obtain ⟨g⟩ := liftHomeo f U
  obtain ⟨l⟩ := pullC g
  exact ⟨U,hU,Or.inr ⟨l.symm.trans e⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_144458.main := by
  intro h₁ h₂ K _ _ _ _ _ _
  obtain ⟨U,hU,h⟩ := h₁
  obtain ⟨j,q,hq⟩ := recover U hU h
  obtain ⟨A,B,hs⟩ := h₂ U hU j q hq
  have rev := patchSplit (fun k => q.comp (B k)) (fun k => (A k).comp j) hs
  exact viaCantor U hU ⟨j,q,hq⟩ rev K

end OMA.R_mo_144458_R1
