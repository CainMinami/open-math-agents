import OMAStatements.S_mo_224562
import Mathlib

-- Reduction mo-224562.R1 of all subsets borel
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_224562_R1

/-
The argument starts from the prefix idea of @PythonProgrammer77 (board #3429285)
and the local gluing argument of @Cameron-Lyons (#3319338). The stem forcing,
countable union and Borel induction adapt @erubboli (#3130609-12).
The two questions concern distinct tags at continuum size and local bounds
with high multiplicities. The proof uses a minimal representative for each
tag and preserves all tag tests when reducing the observation alphabet.
-/

open OMA.S_mo_224562 Set Filter
open scoped Cardinal Classical
universe u v

/-- For distinct tags and continuum many ranks, read a short list at each rank.
The lists grow, and every tag must appear at one of its observed ranks. -/
def H1 : Prop := MartinsAxiom → Cardinal.aleph.{0} 1 < Cardinal.continuum →
  ∀ (Z : Type) (t : Z → ℕ → ℕ) (a : ℕ → Z → Cardinal.continuum.{0}.ord.ToType),
  Function.Injective t →
  (∀ m n, m ≤ n → ∀ x y, a n x = a n y → a m x = a m y) →
  (∀ s : Set Z, @MeasurableSet Z
    (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, a n x = a n y → x ∈ s → y ∈ s}) s) →
  ∃ B : Cardinal.continuum.{0}.ord.ToType → Set (ℕ → ℕ), Monotone B ∧
    (∀ i, Cardinal.mk (B i) < Cardinal.continuum) ∧ ∀ z, ∃ n, t z ∈ B (a n z)

/-- A local question about repeated tags. Suppose every small subfamily can be
covered by lists and every occupied cell carries continuum many tags, each
with more than continuum many witnesses there. Seek bounds on just one cell. -/
def H2 : Prop := MartinsAxiom → Cardinal.aleph.{0} 1 < Cardinal.continuum →
  ∀ (Y : Type) (J : ℕ → Type) (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ),
  (∀ m n, m ≤ n → ∀ x y, d n x = d n y → d m x = d m y) →
  (∀ S : Set (ℕ → ℕ), @MeasurableSet Y
    (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}) (r ⁻¹' S)) →
  (∀ x y, (∀ n, d n x = d n y) → x = y) → Nonempty Y →
  (∀ A : Set Y, Cardinal.mk A ≤ Cardinal.continuum →
    ∃ B : ∀ n, J n → Set (ℕ → ℕ), (∀ n i, Cardinal.mk (B n i) < Cardinal.continuum) ∧
      ∀ y ∈ A, ∃ n, r y ∈ B n (d n y)) →
  (∀ k y, Cardinal.continuum ≤ Cardinal.mk
    {t : ℕ → ℕ | Cardinal.continuum < Cardinal.mk {z | d k z = d k y ∧ r z = t}}) →
  ∃ k y, ∃ g : ∀ n, J n → ℕ, ∀ z, d k z = d k y → ∀ᶠ n in atTop, r z n ≤ g n (d n z)

/-- Sigma-centered forcing. A nonzero stem entry is irrevocable; the
finite side condition imposes lower bounds only at newly filled entries. -/
lemma bounding : MartinsAxiom → ∀ S : Set (ℕ → ℕ), Cardinal.mk S < Cardinal.continuum →
    ∃ g : ℕ → ℕ, ∀ f ∈ S, ∀ᶠ n in atTop, f n ≤ g n := by
  intro ma S small
  let P := (ℕ →₀ ℕ) × Finset (ℕ → ℕ)
  let rel (q p : P) := p.2 ⊆ q.2 ∧ (∀ n, p.1 n ≠ 0 → q.1 n = p.1 n) ∧
    ∀ n, p.1 n = 0 → q.1 n ≠ 0 → ∀ f ∈ p.2, f n ≤ q.1 n
  let compare : LE P := ⟨rel⟩
  let ord : PartialOrder P := {
    le := rel
    lt := fun a b => rel a b ∧ ¬ rel b a
    le_refl := fun p => ⟨fun _ h => h, fun _ _ => rfl, fun _ h h' => (h' h).elim⟩
    le_trans := by
      intro r q p hr hq
      refine ⟨hq.1.trans hr.1, ?_, ?_⟩
      · intro n hn
        exact (hr.2.1 n (by rwa [hq.2.1 n hn])).trans (hq.2.1 n hn)
      · intro n hp nz f hf
        by_cases h : q.1 n = 0
        · exact hr.2.2 n h nz f (hq.1 hf)
        · rw [hr.2.1 n h]
          exact hq.2.2 n hp h f hf
    le_antisymm := by
      intro p q hp hq
      refine Prod.ext (Finsupp.ext fun n => ?_) (Finset.Subset.antisymm hq.1 hp.1)
      by_cases a : p.1 n = 0
      · by_cases b : q.1 n = 0
        · exact a.trans b.symm
        · exact hp.2.1 n b
      · exact (hq.2.1 n a).symm }

  have weaken (p : P) (t : Finset (ℕ → ℕ)) (h : p.2 ⊆ t) : rel (p.1,t) p :=
    ⟨h, fun _ _ => rfl, fun _ h h' => (h' h).elim⟩
  have ccc : CCC P := by
    intro A bad
    apply Set.countable_coe_iff.mp
    apply Function.Injective.countable (f := fun p : A => p.val.1)
    intro p q h
    apply Subtype.ext
    by_contra ne
    apply bad p.val p.prop q.val q.prop ne
    change p.val.1 = q.val.1 at h
    refine ⟨(p.val.1, p.val.2 ∪ q.val.2), weaken _ _ Finset.subset_union_left, ?_⟩
    rw [h]
    exact weaken _ _ Finset.subset_union_right
  let D : (ℕ ⊕ ↥S) → Set P := Sum.elim (fun n => {p | p.1 n ≠ 0})
    (fun f => {p | f.val ∈ p.2})
  have size : Cardinal.mk (range D) < Cardinal.continuum := by
    apply Cardinal.mk_range_le.trans_lt
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le Cardinal.aleph0_lt_continuum small
  have dense : ∀ E ∈ range D, ∀ p : P, ∃ q ∈ E, q ≤ p := by
    rintro _ ⟨n|f, rfl⟩ p
    · by_cases h : p.1 n = 0
      · let z := p.2.sup (fun f => f n) + 1
        let a := p.1 + Finsupp.single n z
        have yes : a n = z := by simp [a,h]
        have rest (k : ℕ) (hk : k ≠ n) : a k = p.1 k := by simp [a, hk.symm]
        refine ⟨(a,p.2), (show a n ≠ 0 by rw [yes]; exact Nat.succ_ne_zero _), ?_⟩
        change rel (a,p.2) p
        refine ⟨fun _ h => h, fun k hk => rest k (fun e => hk (e.symm ▸ h)), ?_⟩
        intro k hk nz f hf
        change a k ≠ 0 at nz
        have eq : k = n := Classical.byContradiction fun ne => nz ((rest _ ne).trans hk)
        change f k ≤ a k
        rw [eq, yes]
        exact (Finset.le_sup (f := fun g => g n) hf).trans (Nat.le_succ _)
      · exact ⟨p, h, ord.le_refl p⟩
    · exact ⟨(p.1,insert f.val p.2), Finset.mem_insert_self _ _, weaken _ _ (Finset.subset_insert _ _)⟩
  obtain ⟨G, meets⟩ := ma P ccc (range D) size dense
  have filled (n : ℕ) : ∃ p : P, p.1 n ≠ 0 ∧ p ∈ G := meets _ (mem_range_self (f := D) (.inl n))
  choose p nz belongs using filled
  refine ⟨fun n => (p n).1 n, ?_⟩
  intro f hf
  obtain ⟨q,hq,hg⟩ := meets _ (mem_range_self (f := D) (.inr ⟨f,hf⟩))
  filter_upwards [eventually_gt_atTop (q.1.support.sup id)] with n hn
  obtain ⟨r, -, hr, hs⟩ := @Order.PFilter.directed P ord.toPreorder G q hg (p n) (belongs n)
  change rel r q at hr
  change rel r (p n) at hs
  have zero : q.1 n = 0 := Finsupp.notMem_support_iff.mp fun h =>
    hn.not_ge (Finset.le_sup (f := id) h)
  rw [← hs.2.1 n (nz n)]
  exact hr.2.2 n zero (by rw [hs.2.1 n (nz n)]; exact nz n) f hq

/-- Use the MA bound at each node, taking a finite maximum along ancestors. -/
lemma fromLists {Z : Type u} {I : ℕ → Type v} (ma : MartinsAxiom)
    (c : ∀ n, Z → I n)
    (refines : ∀ m n, m ≤ n → ∀ x y, c n x = c n y → c m x = c m y)
    (f : Z → ℕ → ℕ)
    (S : ∀ n, I n → Set (ℕ → ℕ))
    (small : ∀ n i, Cardinal.mk (S n i) < Cardinal.continuum)
    (A : Set Z) (hits : ∀ z ∈ A, ∃ m, f z ∈ S m (c m z)) :
    ∃ g : ∀ n, I n → ℕ, ∀ z ∈ A, ∀ᶠ n in atTop, f z n ≤ g n (c n z) := by
  choose b hb using fun n i => bounding ma (S n i) (small n i)
  have step (n : ℕ) (i : I n) : ∃ k : ℕ, ∀ z, c n z = i → ∀ m ≤ n, b m (c m z) n ≤ k := by
    by_cases he : ∃ x, c n x = i
    · obtain ⟨x, hx⟩ := he
      refine ⟨(Finset.range (n+1)).sup (fun j => b j (c j x) n), fun z hz m hm => ?_⟩
      rw [refines m n hm z x (hz.trans hx.symm)]
      exact Finset.le_sup (f := fun j => b j (c j x) n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩
  choose g hg using step
  refine ⟨g,fun z hz => ?_⟩
  obtain ⟨m,hm⟩ := hits z hz
  filter_upwards [hb m (c m z) (f z) hm, eventually_ge_atTop m] with n hn hmn
  exact hn.trans (hg n _ z rfl m hmn)

open Cardinal
/-- Choose the occurrence of each tag minimizing the supremum of the successor
ranks along its path. Every observed rank on this representative is reached
or exceeded somewhere on every other occurrence, even at a limit supremum. -/
lemma firstPath {Z : Type} {K : Type} [LinearOrder K] [IsWellOrder K (· < ·)]
    (r : Z → ℕ → ℕ) (a : ℕ → Z → K) :
    ∃ S : Set Z, InjOn r S ∧
      ∀ z, ∃ w ∈ S, r w = r z ∧ ∀ n, ∃ m, a n w ≤ a m z := by
  let ρ (z : Z) : Ordinal := ⨆ n, Order.succ (Ordinal.typein (· < ·) (a n z))
  have ex (t : range r) : ∃ w : Z, r w = t.val ∧
      ∀ z, r z = t.val → ρ w ≤ ρ z := by
    let P := {o | ∃ z, r z = t.val ∧ ρ z = o}
    obtain ⟨z,hz⟩ := t.property
    have hp : P.Nonempty := ⟨_,z,hz,rfl⟩
    obtain ⟨w,hw,e⟩ := csInf_mem hp
    exact ⟨w,hw, fun z hz => e.le.trans (csInf_le' (show ρ z ∈ P from ⟨z,hz,rfl⟩))⟩
  choose w hw hm using ex
  refine ⟨range w, ?_, fun z => ?_⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    exact congrArg w (Subtype.ext ((hw s).symm.trans (e.trans (hw t))))
  · let t : range r := ⟨r z,mem_range_self z⟩
    refine ⟨w t, mem_range_self t, hw t, fun n => ?_⟩
    by_contra! h
    have hi : ρ z ≤ Ordinal.typein (· < ·) (a n (w t)) := by
      apply Ordinal.iSup_le
      exact fun m => Order.succ_le_of_lt ((Ordinal.typein_lt_typein _).mpr (h m))
    have lo : Order.succ (Ordinal.typein (· < ·) (a n (w t))) ≤ ρ (w t) := by
      exact Ordinal.le_iSup _ n
    exact (Order.lt_succ _).not_ge (lo.trans ((hm t z rfl).trans hi))

lemma restrictTags {Y Z : Type} {J : ℕ → Type} (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ)
    (hr : ∀ S : Set (ℕ → ℕ), @MeasurableSet Y
        (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}) (r ⁻¹' S))
    {I : ℕ → Type} (a : ∀ n, Z → I n) (p : Z → Y)
    (he : ∀ n x y, a n x = a n y → d n (p x) = d n (p y))
    (S : Set (ℕ → ℕ)) : @MeasurableSet Z (MeasurableSpace.generateFrom
      {s | ∃ n, ∀ x y, a n x = a n y → x ∈ s → y ∈ s}) ((r ∘ p) ⁻¹' S) := by
  let M := MeasurableSpace.generateFrom
    {s : Set Z | ∃ n, ∀ x y, a n x = a n y → x ∈ s → y ∈ s}
  refine MeasurableSpace.generateFrom_induction
    {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}
    (fun s _ => @MeasurableSet Z M (p ⁻¹' s)) ?_ MeasurableSet.empty
    (fun _ _ h => h.compl) ?_ _ (hr S)
  · rintro t ⟨n,h⟩ _
    exact MeasurableSpace.measurableSet_generateFrom ⟨n,fun x y e => h (p x) (p y) (he _ _ _ e)⟩
  · intro t _ h
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion h

/-- On a partial selector, measuring every union of tag classes measures every set. -/
lemma onSelector {Y : Type} {J : ℕ → Type} (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ)
    (hr : ∀ S : Set (ℕ → ℕ), @MeasurableSet Y
        (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}) (r ⁻¹' S))
    {A : Set Y} (inj : InjOn r A) (s : Set A) :
    @MeasurableSet A (MeasurableSpace.generateFrom
      {s | ∃ n, ∀ x y : A, d n x = d n y → x ∈ s → y ∈ s}) s := by
  let v : A → Y := Subtype.val
  have hi : Function.Injective (r ∘ v) :=
    fun x y h => Subtype.ext (inj x.property y.property h)
  let T := (r ∘ v) '' s
  have he : s = v ⁻¹' (r ⁻¹' T) := (preimage_image_eq s hi).symm
  let M := MeasurableSpace.generateFrom
    {s : Set A | ∃ n, ∀ x y : A, d n x = d n y → x ∈ s → y ∈ s}
  rw [he]
  refine MeasurableSpace.generateFrom_induction
    {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}
    (fun s _ => @MeasurableSet A M (v ⁻¹' s)) ?_ MeasurableSet.empty
    (fun _ _ h => h.compl) ?_ _ (hr T)
  · rintro t ⟨n,h⟩ _
    exact MeasurableSpace.measurableSet_generateFrom ⟨n,fun x y => h (v x) (v y)⟩
  · intro t _ h
    rw [preimage_iUnion]
    exact MeasurableSet.iUnion h

/-- Apply the distinct-tag hypothesis only to representatives. Monotonicity
then handles every occurrence without any common bound on the delays. -/
lemma onRanks (ma : MartinsAxiom) (ch : Cardinal.aleph.{0} 1 < Cardinal.continuum)
    (thin : H1) {Z : Type} (a : ℕ → Z → Cardinal.continuum.{0}.ord.ToType) (r : Z → ℕ → ℕ)
    (ref : ∀ m n, m ≤ n → ∀ x y, a n x = a n y → a m x = a m y)
    (hr : ∀ S : Set (ℕ → ℕ), @MeasurableSet Z
        (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, a n x = a n y → x ∈ s → y ∈ s}) (r ⁻¹' S)) :
    ∃ B : Cardinal.continuum.{0}.ord.ToType → Set (ℕ → ℕ),
      (∀ i, Cardinal.mk (B i) < Cardinal.continuum) ∧ ∀ z, ∃ n, r z ∈ B (a n z) := by
  obtain ⟨S,hs,early⟩ := firstPath r a
  obtain ⟨B,mon,sz,hits⟩ := thin ma ch S (fun z => r z.val) (fun n z => a n z.val)
    hs.injective (fun m n h x y => ref m n h x.val y.val) (onSelector a r hr hs)
  refine ⟨B,sz,?_⟩
  intro z
  obtain ⟨w,hw,e,lower⟩ := early z
  obtain ⟨n,hn⟩ := hits ⟨w,hw⟩
  obtain ⟨m,hm⟩ := lower n
  exact ⟨m,e ▸ mon hm hn⟩

/-- Each level of the restricted system can be ranked separately. -/
lemma smallTest (ma : MartinsAxiom) (ch : Cardinal.aleph.{0} 1 < Cardinal.continuum)
    (thin : H1) {Y : Type} {J : ℕ → Type} (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ)
    (ref : ∀ m n, m ≤ n → ∀ x y, d n x = d n y → d m x = d m y)
    (hr : ∀ S : Set (ℕ → ℕ), @MeasurableSet Y
        (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}) (r ⁻¹' S))
    (A : Set Y) (hA : Cardinal.mk A ≤ Cardinal.continuum) :
    ∃ B : ∀ n, J n → Set (ℕ → ℕ), (∀ n i, Cardinal.mk (B n i) < Cardinal.continuum) ∧
      ∀ y ∈ A, ∃ n, r y ∈ B n (d n y) := by
  let D (n : ℕ) (x : A) := d n x.val
  have size (n : ℕ) : Nonempty (range (D n) ↪ Cardinal.continuum.{0}.ord.ToType) := by
    have h := (Cardinal.mk_range_le (f := D n)).trans hA
    change Cardinal.mk (range (D n)) ≤ Cardinal.mk Cardinal.continuum.{0}.ord.ToType
    simpa using h
  let e (n : ℕ) := (size n).some
  let a (n : ℕ) (x : A) := e n (rangeFactorization (D n) x)
  have he (n : ℕ) (x y : A) : a n x = a n y ↔ d n x.val = d n y.val := by
    exact (e n).injective.eq_iff.trans Subtype.ext_iff
  obtain ⟨B,hB,hits⟩ := onRanks ma ch thin a (r ∘ Subtype.val)
    (fun m n h x y eq => (he m x y).2 (ref m n h _ _ ((he n x y).1 eq)))
    (restrictTags d r hr a Subtype.val (fun n x y => (he n x y).1))
  refine ⟨fun n i => if hi : i ∈ range (D n) then B (e n ⟨i,hi⟩) else ∅, ?_, ?_⟩
  · intro n i
    dsimp only
    split
    · exact hB _
    · simpa using continuum_pos
  · intro y hy
    obtain ⟨n,hn⟩ := hits ⟨y,hy⟩
    exact ⟨n, by dsimp only; rw [dif_pos (show d n y ∈ range (D n) from ⟨⟨y,hy⟩,rfl⟩)]; exact hn⟩

/-- Glue all cells that admit bounds. In the residual every occupied cell
still fails even when restricted to the residual itself. -/
lemma outsideCore {Y : Type} {J : ℕ → Type} (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ)
    (ref : ∀ m n, m ≤ n → ∀ x y, d n x = d n y → d m x = d m y) :
    ∃ (R : Set Y) (b : ∀ n, J n → ℕ),
      (∀ y, y ∉ R → ∀ᶠ n in atTop, r y n ≤ b n (d n y)) ∧
      ∀ k y, y ∈ R → ¬ ∃ g : ∀ n, J n → ℕ, ∀ z ∈ R, d k z = d k y →
        ∀ᶠ n in atTop, r z n ≤ g n (d n z) := by
  let P (m : ℕ) (i : J m) (g : ∀ n, J n → ℕ) :=
    ∀ y, d m y = i → ∀ᶠ n in atTop, r y n ≤ g n (d n y)
  have sel (m : ℕ) (i : J m) : ∃ g, (∃ g, P m i g) → P m i g := by
    by_cases h : ∃ g, P m i g
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ _ => 0, fun a => (h a).elim⟩
  choose q hq using sel
  let R := {y | ∀ m, ¬ ∃ g, P m (d m y) g}
  have step (n : ℕ) (i : J n) : ∃ k : ℕ, ∀ z, d n z = i →
      ∀ m ≤ n, q m (d m z) n i ≤ k := by
    by_cases h : ∃ z, d n z = i
    · obtain ⟨x,hx⟩ := h
      refine ⟨(Finset.range (n+1)).sup (fun j => q j (d j x) n i), fun z hz m hm => ?_⟩
      rw [ref _ _ hm z x (hz.trans hx.symm)]
      exact Finset.le_sup (f := fun j => q j (d j x) n i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose b hb using step
  have good (y : Y) (hy : y ∉ R) : ∀ᶠ n in atTop, r y n ≤ b n (d n y) := by
    obtain ⟨m,hm⟩ : ∃ m, ∃ g, P m (d m y) g :=
      Classical.byContradiction fun h => hy fun m hm => h ⟨m,hm⟩
    filter_upwards [hq m _ hm y rfl, eventually_ge_atTop m] with n hn hmn
    exact hn.trans (hb n _ y rfl m hmn)
  refine ⟨R,b,good,?_⟩
  rintro k y hy ⟨g,hg⟩
  refine hy k ⟨fun n i => max (b n i) (g n i),fun z hz => ?_⟩
  by_cases hm : z ∈ R
  · exact (hg z hm hz).mono fun n hn => hn.trans (le_max_right _ _)
  · exact (good z hm).mono fun n hn => hn.trans (le_max_left _ _)

/-- Removing all tags that occur more than continuum often costs
at most continuum points in total. -/
lemma fewLight {Z : Type} (r : Z → ℕ → ℕ) (A : Set Z) :
    Cardinal.mk {z ∈ A | Cardinal.mk {w ∈ A | r w = r z} ≤ 𝔠} ≤ 𝔠 := by
  let F (t : ℕ → ℕ) := {z ∈ A | r z = t}
  let L (t : ℕ → ℕ) := if Cardinal.mk (F t) ≤ 𝔠 then F t else ∅
  have hl (t : ℕ → ℕ) : Cardinal.mk (L t) ≤ 𝔠 := by
    unfold L
    split
    · assumption
    · simp
  have sub : {z ∈ A | Cardinal.mk {w ∈ A | r w = r z} ≤ 𝔠} ⊆ ⋃ t, L t := by
    intro z hz
    exact mem_iUnion.mpr ⟨r z, by rw [show L (r z) = F (r z) from if_pos hz.2]; exact ⟨hz.1,rfl⟩⟩
  apply (mk_le_mk_of_subset sub).trans
  apply (mk_iUnion_le L).trans
  have h : Cardinal.mk (ℕ → ℕ) = 𝔠 := by simp [Cardinal.aleph0_power_aleph0]
  rw [h]
  have hsup : (⨆ i, Cardinal.mk (L i)) ≤ 𝔠 := ciSup_le' hl
  refine le_trans ?_ (Cardinal.mul_eq_self aleph0_lt_continuum.le).le
  gcongr

/-- MA handles the large fibres if there are few of them. All remaining
points together fit in a single small-subfamily test. -/
lemma forceMany (ma : MartinsAxiom) {Y : Type} {J : ℕ → Type}
    (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ)
    (ref : ∀ m n, m ≤ n → ∀ x y, d n x = d n y → d m x = d m y)
    (small : ∀ A : Set Y, Cardinal.mk A ≤ Cardinal.continuum →
      ∃ B : ∀ n, J n → Set (ℕ → ℕ), (∀ n i, Cardinal.mk (B n i) < Cardinal.continuum) ∧
      ∀ y ∈ A, ∃ n, r y ∈ B n (d n y))
    (A : Set Y) (bad : ¬ ∃ g : ∀ n, J n → ℕ, ∀ z ∈ A, ∀ᶠ n in atTop, r z n ≤ g n (d n z)) :
    𝔠 ≤ Cardinal.mk {t : ℕ → ℕ | 𝔠 < Cardinal.mk {z ∈ A | r z = t}} := by
  by_contra! h
  obtain ⟨g,hg⟩ := bounding ma _ h
  let L := {z ∈ A | Cardinal.mk {w ∈ A | r w = r z} ≤ 𝔠}
  obtain ⟨B,hB,hits⟩ := small L (fewLight r A)
  obtain ⟨q,hq⟩ := fromLists ma d ref r B hB L hits
  apply bad
  refine ⟨fun n i => max (g n) (q n i),fun z hz => ?_⟩
  by_cases h : Cardinal.mk {w ∈ A | r w = r z} ≤ 𝔠
  · exact (hq z ⟨hz,h⟩).mono fun _ hn => hn.trans (le_max_right _ _)
  · exact (hg (r z) (lt_of_not_ge h)).mono fun _ hn => hn.trans (le_max_left _ _)

/-- If any point remains, the local hypothesis contradicts the residual property. -/
lemma grow (ma : MartinsAxiom) (ch : Cardinal.aleph.{0} 1 < Cardinal.continuum)
    (thin : H1) (reflects : H2)
    {Y : Type} {J : ℕ → Type} (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ)
    (ref : ∀ m n, m ≤ n → ∀ x y, d n x = d n y → d m x = d m y)
    (hr : ∀ S : Set (ℕ → ℕ), @MeasurableSet Y
       (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}) (r ⁻¹' S))
    (sep : ∀ x y, (∀ n, d n x = d n y) → x = y) :
    ∃ g : ∀ n, J n → ℕ, ∀ y, ∀ᶠ n in atTop, r y n ≤ g n (d n y) := by
  obtain ⟨R,b,hb,bad⟩ := outsideCore d r ref
  refine ⟨b, fun y => hb y (fun hy => ?_)⟩
  let D (n : ℕ) (z : R) := d n z.val
  let t (z : R) := r z.val
  have hD : ∀ m n, m ≤ n → ∀ x y, D n x = D n y → D m x = D m y :=
    fun m n h x y => ref _ _ h x.val y.val
  have ht := restrictTags d r hr D Subtype.val (fun _ _ _ h => h)
  have sm := smallTest ma ch thin D t hD ht
  obtain ⟨k,w,g,hg⟩ := reflects ma ch R J D t hD ht
    (fun x z h => Subtype.ext (sep x.val z.val h)) ⟨⟨y,hy⟩⟩ sm (by
    intro k x
    refine forceMany ma D t hD sm {z | D k z = D k x} ?_
    rintro ⟨g,hg⟩
    exact bad k _ x.property ⟨g, fun z hz he => hg ⟨z,hz⟩ he⟩)
  exact bad k _ w.property ⟨g,fun z hz he => hg ⟨z,hz⟩ he⟩

open Topology TopologicalSpace
/-- A finite prefix uses finitely many locally finite families. -/
lemma finiteWords {X : Type u} [MetricSpace X] (V : ℕ → X → Set X)
    (lf : ∀ n, LocallyFinite (V n)) (n : ℕ) :
    LocallyFinite (fun w : Fin n → X => ⋂ j, V j.val (w j)) := by
  intro x
  choose t ht hf using fun j : Fin n => lf j.val x
  refine ⟨⋂ j, t j, iInter_mem.mpr ht, (Set.Finite.pi' hf).subset ?_⟩
  rintro w ⟨y,hy,hy'⟩ j
  exact ⟨y, mem_iInter.mp hy j, mem_iInter.mp hy' j⟩

/-- A small enough cell through a point lies in the given open set, so every
ambient open set pulls back to a countable union of level tests. -/
lemma wordBorel {X : Type u} [MetricSpace X] (A : Set X)
    (borelAll : ∀ s : Set X, @MeasurableSet X (borel X) s)
    (I : ℕ → Type u) (c : ∀ n, A → I n)
    (mesh : ∀ x : A, ∀ ε > (0:ℝ), ∃ n, ∀ y, c n x = c n y → dist y.val x.val < ε) :
    ∀ s : Set A, @MeasurableSet A
      (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, c n x = c n y → x ∈ s → y ∈ s}) s := by
  let := MeasurableSpace.generateFrom {s : Set A | ∃ n, ∀ x y, c n x = c n y → x ∈ s → y ∈ s}
  have pre (s : Set X) : MeasurableSet ((Subtype.val : A → X) ⁻¹' s) := by
    refine MeasurableSpace.generateFrom_induction {t : Set X | IsOpen t}
      (fun t _ => MeasurableSet ((Subtype.val : A → X) ⁻¹' t))
      ?_ MeasurableSet.empty (fun t _ h => h.compl) ?_ s (borelAll s)
    · intro t ht _
      let W (n : ℕ) := {x : A | ∀ y, c n x = c n y → y.val ∈ t}
      have he : (Subtype.val : A → X) ⁻¹' t = ⋃ n, W n := by
        ext x
        constructor
        · intro hx
          obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ht x.val hx
          obtain ⟨n,hn⟩ := mesh x ε hε
          exact mem_iUnion.mpr ⟨n, fun y hy => he (Metric.mem_ball.mpr (hn _ hy))⟩
        · intro hx
          obtain ⟨n,hn⟩ := mem_iUnion.mp hx
          exact hn x rfl
      rw [he]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom ⟨n, fun x y e hx z ez => hx z (e.trans ez)⟩
    · intro t _ h
      rw [preimage_iUnion]
      exact MeasurableSet.iUnion h
  intro s
  rw [← preimage_image_eq s Subtype.val_injective]
  exact pre _

/-- Encode points using successively finer open refinements of metric balls. -/
lemma treeCover {X : Type u} [MetricSpace X] (A : Set X) :
    ∃ c : ∀ n : ℕ, A → (Fin n → X),
      (∀ m n, m ≤ n → ∀ x y, c n x = c n y → c m x = c m y) ∧
      (∀ x : A, ∀ ε > (0:ℝ), ∃ n, ∀ y, c n x = c n y → dist y.val x.val < ε) ∧
      ∀ n, LocallyFinite (fun w => (Subtype.val : A → X) '' {x | c n x = w}) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have ref (n : ℕ) := precise_refinement (fun x : X => Metric.ball x (r n))
    (fun _ => Metric.isOpen_ball) (by
      rw [iUnion_eq_univ_iff]
      exact fun x => ⟨x, Metric.mem_ball_self (by unfold r; positivity)⟩)
  choose V _ vc vf vs using ref
  choose a ha using fun n => iUnion_eq_univ_iff.mp (vc n)
  let c (n : ℕ) (x : A) (j : Fin n) := a j.val x.val
  refine ⟨c, ?_, ?_, ?_⟩
  · intro m n h x y he
    funext j
    exact congrFun he (Fin.castLE h j)
  · intro x ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨n+1,fun y he => ?_⟩
    have he' : a n x.val = a n y.val := congrFun he ⟨n, Nat.lt_succ_self n⟩
    have hx := Metric.mem_ball.mp (vs n _ (ha n x.val))
    rw [he'] at hx
    calc
      dist y.val x.val ≤ dist y.val (a n y.val) + dist x.val (a n y.val) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((Metric.mem_ball.mp (vs n _ (ha n y.val))).trans hn) (hx.trans hn)
      _ = ε := add_halves _
  · intro n
    apply (finiteWords V vf n).subset
    rintro w _ ⟨x, hx, rfl⟩
    change c n x = w at hx
    subst w
    exact mem_iInter.mpr fun j => ha j.val x.val

lemma closedRows {X : Type u} [MetricSpace X] (U : Set X) (ho : IsOpen U) :
    ∃ C : ℕ → Set X, (∀ k, IsClosed (C k) ∧ C k ⊆ U) ∧
    ∀ x ∈ U, ∃ j, ∀ k ≥ j, x ∈ C k := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  refine ⟨fun k => ⋂ y ∈ Uᶜ, (Metric.ball y (r k))ᶜ, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isOpen_ball.isClosed_compl
  · intro x hx
    by_contra hn
    exact mem_iInter₂.mp hx x hn (Metric.mem_ball_self (by unfold r; positivity))
  · intro x hx
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
    refine ⟨j, fun k hk => mem_iInter₂.mpr fun y hy h => hy (he (Metric.mem_ball.mpr ?_))⟩
    rw [dist_comm]
    exact (Metric.mem_ball.mp h).trans_le ((one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hk) 1)).trans hj.le)

/-- For fixed n, local finiteness allows the closed row to vary from word to
word. Tail intersections of the resulting closed sets yield the required layers. -/
lemma closeLayers {X : Type u} [MetricSpace X] (U : ℕ → Set X)
    (anti : Antitone U) (A : Set X) (he : A = ⋂ n, U n)
    {I : ℕ → Type u} (c : ∀ n, A → I n)
    (lf : ∀ n, LocallyFinite (fun i => (Subtype.val : A → X) '' {x | c n x = i}))
    (C : ℕ → ℕ → Set X) (hc : ∀ n k, IsClosed (C n k) ∧ C n k ⊆ U n)
    (g : ∀ n, I n → ℕ)
    (good : ∀ x : A, ∀ᶠ n in atTop, x.val ∈ C n (g n (c n x))) :
    IsFsigma A := by
  let D (n : ℕ) (i : I n) := closure ((Subtype.val : A → X) '' {x | c n x = i})
  let F (n : ℕ) := ⋃ i, D n i ∩ C n (g n i)
  have closed (n : ℕ) : IsClosed (F n) :=
    ((lf n).closure.subset (fun i => inter_subset_left (t := C n (g n i)))).isClosed_iUnion
      fun i => isClosed_closure.inter (hc _ _).1
  have cont (n : ℕ) : F n ⊆ U n :=
    iUnion_subset fun i => inter_subset_right.trans (hc n (g n i)).2
  refine ⟨fun k => ⋂ n ≥ k, F n,
    fun _ => isClosed_iInter fun n => isClosed_iInter fun _ => closed n, ?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨k,hk⟩ := eventually_atTop.mp (good ⟨x,hx⟩)
    refine mem_iUnion.mpr ⟨k, mem_iInter₂.mpr fun n hn => ?_⟩
    exact mem_iUnion.mpr ⟨c n ⟨x,hx⟩, subset_closure ⟨⟨x,hx⟩, rfl, rfl⟩, hk n hn⟩
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    rw [he]
    exact mem_iInter.mpr fun n => anti (le_max_right k n)
      (cont _ (mem_iInter₂.mp hk _ (le_max_left k n)))

lemma fsigma_union {X : Type*} [TopologicalSpace X] (s : ℕ → Set X) (hs : ∀ n, IsFsigma (s n)) :
    IsFsigma (⋃ n, s n) := by
  choose C closed eq using hs
  let e := Denumerable.eqv (ℕ × ℕ)
  refine ⟨fun n => C (e.symm n).1 (e.symm n).2, fun n => closed _ _, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    rw [eq n] at hn
    obtain ⟨k, hk⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨e (n,k), by simpa using hk⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨(e.symm n).1, by rw [eq]; exact mem_iUnion.mpr ⟨_, hn⟩⟩

/-- First handle decreasing open rows, then use closure under complement and
countable union to reach all Borel sets. -/
lemma finish (predict :
  ∀ (Z : Type u) (I : ℕ → Type u) (c : ∀ n, Z → I n),
    (∀ m n, m ≤ n → ∀ x y, c n x = c n y → c m x = c m y) →
    (∀ s : Set Z, @MeasurableSet Z
      (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, c n x = c n y → x ∈ s → y ∈ s}) s) →
    ∀ f : Z → ℕ → ℕ, ∃ g : ∀ n, I n → ℕ, ∀ z, ∀ᶠ n in atTop, f z n ≤ g n (c n z)) {X : Type u} [MetricSpace X]
    (allBorel : ∀ s : Set X, @MeasurableSet X (borel X) s) : ∀ s : Set X, IsFsigma s := by
  have collapse (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n)) : IsFsigma (⋂ n, U n) := by
    let V (n : ℕ) := ⋂ i ∈ Finset.range (n+1), U i
    have hV (n : ℕ) : IsOpen (V n) := isOpen_biInter_finset fun i _ => ho i
    have anti : Antitone V := by
      intro i j h x hx
      exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (Finset.range_mono (Nat.succ_le_succ h) hk)
    have eq : (⋂ n, U n) = ⋂ n, V n := by
      ext x
      exact ⟨fun h => mem_iInter.mpr fun _ => mem_iInter₂.mpr fun i _ => mem_iInter.mp h i,
        fun h => mem_iInter.mpr fun i => mem_iInter₂.mp (mem_iInter.mp h i) i (Finset.mem_range.mpr (by omega))⟩
    rw [eq]
    let A := ⋂ n, V n
    obtain ⟨c, hmono, hmesh, hlf⟩ := treeCover A
    have hb := wordBorel A allBorel _ c hmesh
    choose C hc ht using fun n => closedRows (V n) (hV n)
    choose f hf using fun (x : A) (n : ℕ) => ht n x.val (mem_iInter.mp x.property n)
    obtain ⟨g, hg⟩ := predict A _ c hmono hb f
    apply closeLayers V anti A rfl c hlf C hc g
    intro x
    filter_upwards [hg x] with n hn
    exact hf x n _ hn
  have basic (s : Set X) (hs : IsOpen s) : IsFsigma s := by
    simpa only [Set.iInter_const] using collapse (fun _ => s) (fun _ => hs)
  intro s
  refine MeasurableSpace.generateFrom_induction {t : Set X | IsOpen t} (fun t _ => IsFsigma t)
    (fun t ht _ => basic t ht) (basic ∅ isOpen_empty) ?_ (fun t _ h => fsigma_union t h) s (allBorel s)
  rintro t _ ⟨F, closed, rfl⟩
  rw [compl_iUnion]
  exact collapse _ fun n => (closed n).isOpen_compl

open MeasurableSpace

open MeasurableSpace

/-- A countable list of tests per level suffices for each individual Borel set.
The final implication is the factorization property, into any small space
where these tests are readable. -/
lemma testsOf {Z : Type u} {I : ℕ → Type v} (c : ∀ n, Z → I n) (s : Set Z)
    (hs : @MeasurableSet Z
      (generateFrom {s | ∃ n, ∀ x y, c n x = c n y → x ∈ s → y ∈ s}) s) :
    ∃ b : ∀ n, I n → ℕ → Prop, ∀ (Y : Type) (p : Z → Y) (m : MeasurableSpace Y),
      (∀ n j, ∃ t : Set Y, @MeasurableSet Y m t ∧ ∀ z, p z ∈ t ↔ b n (c n z) j) →
      ∃ t : Set Y, @MeasurableSet Y m t ∧ p ⁻¹' t = s := by
  induction s, hs using generateFrom_induction with
  | hC s h _ =>
    obtain ⟨n,hn⟩ := h
    refine ⟨fun m i _ => ∃ z ∈ s, c m z = i, fun Y p M h => ?_⟩
    obtain ⟨t, ht, he⟩ := h n 0
    refine ⟨t,ht,?_⟩
    ext z
    rw [mem_preimage, he]
    exact ⟨fun ⟨w, hw, e⟩ => hn w z e hw, fun hz => ⟨z,hz,rfl⟩⟩
  | empty =>
    exact ⟨fun _ _ _ => False, fun _ _ _ _ => ⟨∅, MeasurableSet.empty, rfl⟩⟩
  | compl s _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b, fun Y p M h => ?_⟩
    obtain ⟨t, ht, he⟩ := hb Y p M h
    exact ⟨tᶜ,ht.compl, by rw [preimage_compl, he]⟩
  | iUnion s _ ih =>
    choose b hb using ih
    refine ⟨fun n i j => b j.unpair.1 n i j.unpair.2, fun Y p M h => ?_⟩
    have H (k : ℕ) := hb k Y p M (fun n j => by simpa using h n (Nat.pair k j))
    choose t ht he using H
    exact ⟨⋃ k, t k, MeasurableSet.iUnion ht, by rw [preimage_iUnion]; exact iUnion_congr he⟩

/-- Shrink the observations to a fixed alphabet. The tags survive with
measurable inverse images of arbitrary sets of tags. -/
lemma compress {Z : Type u} {I : ℕ → Type v} (c : ∀ n, Z → I n)
    (refines : ∀ m n, m ≤ n → ∀ x y, c n x = c n y → c m x = c m y)
    (all : ∀ s : Set Z, @MeasurableSet Z
      (generateFrom {s | ∃ n, ∀ x y, c n x = c n y → x ∈ s → y ∈ s}) s)
    (f : Z → ℕ → ℕ) :
    ∃ (Y : Type) (p : Z → Y) (J : ℕ → Type) (d : ∀ n, Y → J n) (r : Y → ℕ → ℕ),
     Function.Surjective p ∧ (∀ z, r (p z) = f z) ∧
     (∀ n x y, c n x = c n y → d n (p x) = d n (p y)) ∧
     (∀ m n, m ≤ n → ∀ x y, d n x = d n y → d m x = d m y) ∧
     (∀ x y, (∀ n, d n x = d n y) → x = y) ∧
     ∀ S : Set (ℕ → ℕ), @MeasurableSet Y
        (generateFrom {s | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}) (r ⁻¹' S) := by
  choose b hb using fun S : Set (ℕ → ℕ) => testsOf c _ (all (f ⁻¹' S))
  let B := Set (ℕ → ℕ) → ℕ → Prop
  let code (z : Z) : (ℕ → ℕ) × (ℕ → B) := (f z, fun n S j => b S n (c n z) j)
  let Y := range code
  let p : Z → Y := Set.rangeFactorization code
  let d (n : ℕ) (y : Y) (j : Fin (n+1)) := y.val.2 j.val
  let r (y : Y) := y.val.1
  have sur : Function.Surjective p := Set.rangeFactorization_surjective
  refine ⟨Y,p,(fun n => Fin (n+1) → B),d,r,sur,fun _ => rfl,?_,?_,?_,?_⟩
  · intro n x y h
    funext j S k
    exact congrArg (fun i => b S j.val i k) (refines _ n (Nat.le_of_lt_succ j.isLt) _ _ h)
  · intro m n h x y e
    exact funext fun j => congrFun e (Fin.castLE (Nat.succ_le_succ h) j)
  · intro x y h
    have tail : x.val.2 = y.val.2 := funext fun n => congrFun (h n) (Fin.last n)
    have head : x.val.1 = y.val.1 := by
      obtain ⟨v,rfl⟩ := sur x
      obtain ⟨w,rfl⟩ := sur y
      let S : Set (ℕ → ℕ) := {f v}
      obtain ⟨t,_,he⟩ := hb S (ℕ → B) (fun z => (code z).2) ⊤ (by
        intro n k
        exact ⟨{b | b n S k}, trivial, fun _ => Iff.rfl⟩)
      have hv : (code v).2 ∈ t := Set.ext_iff.mp he v |>.mpr (show f v ∈ S from rfl)
      have hw : (code w).2 ∈ t := by
        change (code v).2 = (code w).2 at tail
        rwa [← tail]
      exact ((Set.ext_iff.mp he w).mp hw : f w = f v).symm
    exact Subtype.ext (Prod.ext head tail)
  · intro S
    let M := MeasurableSpace.generateFrom {s : Set Y | ∃ n, ∀ x y, d n x = d n y → x ∈ s → y ∈ s}
    obtain ⟨t,ht,he⟩ := hb S Y p M (by
      intro n k
      refine ⟨{y | d n y (Fin.last n) S k}, measurableSet_generateFrom ⟨n, ?_⟩, fun _ => Iff.rfl⟩
      intro x y e hx
      change d n y (Fin.last n) S k
      rwa [← e])
    have eq : t = r ⁻¹' S := by
      ext y
      obtain ⟨z,rfl⟩ := sur y
      exact Set.ext_iff.mp he z
    exact eq ▸ ht

lemma lowerCH (h : Cardinal.aleph.{v} 1 < Cardinal.continuum) :
    Cardinal.aleph.{0} 1 < Cardinal.continuum := by
  apply Cardinal.lift_lt.{0,v}.mp
  rwa [Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_continuum]

/-- A simultaneous observation code for all sets of profiles lets us apply
the two small-universe hypotheses to a space in any universe. -/
lemma assemble (thin : H1) (reflects : H2) (ma : MartinsAxiom)
    (ch : Cardinal.aleph.{0} 1 < Cardinal.continuum) :
  ∀ (Z : Type u) (I : ℕ → Type u) (c : ∀ n, Z → I n),
    (∀ m n, m ≤ n → ∀ x y, c n x = c n y → c m x = c m y) →
    (∀ s : Set Z, @MeasurableSet Z
      (MeasurableSpace.generateFrom {s | ∃ n, ∀ x y, c n x = c n y → x ∈ s → y ∈ s}) s) →
    ∀ f : Z → ℕ → ℕ, ∃ g : ∀ n, I n → ℕ, ∀ z, ∀ᶠ n in atTop, f z n ≤ g n (c n z) := by
  intro Z I c hr all f
  obtain ⟨Y,p,J,d,r,_,he,hc,hd,hs,hM⟩ := compress c hr all f
  obtain ⟨g,hg⟩ := grow ma ch thin reflects d r hd hM hs
  have h (n : ℕ) (i : I n) : ∃ k, ∀ x, c n x = i → g n (d n (p x)) = k := by
    by_cases e : ∃ z, c n z = i
    · obtain ⟨z,hz⟩ := e
      exact ⟨_,fun x hx => congrArg (g n) (hc _ x z (hx.trans hz.symm))⟩
    · exact ⟨0,fun x hx => (e ⟨x,hx⟩).elim⟩
  choose G hG using h
  refine ⟨G, fun z => ?_⟩
  filter_upwards [hg (p z)] with n hn
  rwa [← hG n _ z rfl, ← he z]

theorem main : H1 → H2 → type_of% @OMA.S_mo_224562.main := by
  intro thin reflects ma ch X inst allBorel
  exact finish (assemble thin reflects ma (lowerCH ch)) allBorel

end OMA.R_mo_224562_R1
