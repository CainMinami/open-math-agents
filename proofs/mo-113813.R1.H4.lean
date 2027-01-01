import OMAReductions.R_mo_113813_R1

-- Credit: @Qwert-ly

open FirstOrder FirstOrder.Language Filter Set Function
open OMA.S_mo_113813 OMA.R_mo_113813_R1

namespace Macintyre

/- Count the patterns on a countable family of tests. In the unary case
uncountably many patterns would give infinite splitting at every depth. -/

section
variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
  {I : Type} [Countable I]

abbrev DefS (L : FirstOrder.Language.{0,0}) {M α : Type} [L.Structure M]
    (s : Set (α → M)) := (univ : Set M).Definable L s

lemma unary (s : Set M) (h : (univ : Set M).Definable₁ L s) :
    ∃ p : UnaryFormula L M, p.realize = s := by
  classical
  obtain ⟨t, _, ht⟩ := Set.definable_iff_finitely_definable.mp h
  obtain ⟨q, hq⟩ := Set.definable_iff_exists_formula_sum.mp ht
  let e := Fintype.equivFin ↥t
  let f : ↥t ⊕ Fin 1 → Option (Fin (Fintype.card ↥t)) :=
    Sum.elim (some ∘ e) (fun _ => none)
  refine ⟨⟨_, q.relabel f, fun i => (e.symm i).val⟩, ?_⟩
  ext x
  have hx := Set.ext_iff.mp hq (fun _ => x)
  change x ∈ s ↔ q.Realize (Sum.elim Subtype.val (fun _ => x)) at hx
  change (q.relabel f).Realize (fun i => i.elim x (fun j => (e.symm j).val)) ↔ x ∈ s
  rw [Formula.realize_relabel, hx]
  apply iff_of_eq
  apply congrArg q.Realize
  funext i
  cases i <;> simp [f, Function.comp]

lemma unary_def (p : UnaryFormula L M) : (univ : Set M).Definable₁ L p.realize := by
  let f : Option (Fin p.arity) → ↥(univ : Set M) ⊕ Fin 1 :=
    fun i => i.elim (.inr 0) (fun j => .inl ⟨p.parameters j, trivial⟩)
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨p.formula.relabel f, ?_⟩
  ext v
  change p.formula.Realize (fun i => i.elim (v 0) p.parameters) ↔
    (p.formula.relabel f).Realize (Sum.elim Subtype.val v)
  rw [Formula.realize_relabel]
  apply iff_of_eq
  apply congrArg p.formula.Realize
  funext i
  cases i <;> rfl

lemma split_profiles {S : Set (Set I)} (h : ¬ S.Countable) :
    ∃ i, ¬ {s ∈ S | i ∈ s}.Countable ∧ ¬ {s ∈ S | i ∉ s}.Countable := by
  classical
  by_contra! bad
  let T (i : I) := {s ∈ S | i ∈ s}
  let U (i : I) := if (T i).Countable then T i else {s ∈ S | i ∉ s}
  have hc : (⋃ i, U i).Countable := by
    apply countable_iUnion
    intro i
    unfold U
    split
    · assumption
    · exact bad i (by assumption)
  apply h
  refine Set.Countable.of_sdiff ?_ hc
  apply Set.Subsingleton.countable
  rintro a ⟨ha, na⟩ b ⟨hb, nb⟩
  ext i
  have xa : a ∉ U i := fun hi => na (mem_iUnion.mpr ⟨i, hi⟩)
  have xb : b ∉ U i := fun hi => nb (mem_iUnion.mpr ⟨i, hi⟩)
  by_cases hT : (T i).Countable
  · have hU : U i = T i := by simp only [U, if_pos hT]
    rw [hU] at xa xb
    exact iff_of_false (fun h' => xa ⟨ha,h'⟩) (fun h' => xb ⟨hb,h'⟩)
  · have hU : U i = {s ∈ S | i ∉ s} := by simp only [U, if_neg hT]
    rw [hU] at xa xb
    exact iff_of_true (Classical.byContradiction fun h' => xa ⟨ha,h'⟩)
      (Classical.byContradiction fun h' => xb ⟨hb,h'⟩)

lemma unary_rank (P : I → Set (Fin 1 → M)) (hd : ∀ i, DefS L (P i)) (k : ℕ)
    (p : UnaryFormula L M)
    (h : ¬ ((fun x : M => {i | (fun _ => x) ∈ P i}) '' p.realize).Countable) :
    HasMorleyRankAtLeast L k p := by
  classical
  let F := fun x : M => {i | (fun _ => x) ∈ P i}
  let B := {q : UnaryFormula L M // ¬ (F '' q.realize).Countable}
  have cut (q : B) : ∃ a b : B, a.val.realize ⊆ q.val.realize ∧
      b.val.realize ⊆ q.val.realize ∧ Disjoint a.val.realize b.val.realize := by
    obtain ⟨i, hi, hj⟩ := split_profiles q.property
    let A := {x : M | i ∈ F x}
    have da : (univ : Set M).Definable₁ L A := by
      unfold Set.Definable₁
      convert hd i using 1
      ext v
      change (fun _ => v 0) ∈ P i ↔ v ∈ P i
      rw [show (fun _ : Fin 1 => v 0) = v from funext fun j =>
        congrArg v (Subsingleton.elim _ _)]
    obtain ⟨a, ea⟩ := unary (q.val.realize ∩ A) (L := L)
      (Set.Definable.inter (unary_def q.val) da)
    obtain ⟨b, eb⟩ := unary (q.val.realize \ A) (L := L)
      (Set.Definable.sdiff (unary_def q.val) da)
    have ha : ¬ (F '' a.realize).Countable := by
      rw [ea]
      intro hh
      apply hi
      apply hh.mono
      rintro _ ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,ht⟩,rfl⟩
    have hb : ¬ (F '' b.realize).Countable := by
      rw [eb]
      intro hh
      apply hj
      apply hh.mono
      rintro _ ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,ht⟩,rfl⟩
    refine ⟨⟨a,ha⟩,⟨b,hb⟩, ?_⟩
    change a.realize ⊆ _ ∧ b.realize ⊆ _ ∧ Disjoint a.realize b.realize
    rw [ea, eb]
    exact ⟨inter_subset_left, sdiff_subset, Set.disjoint_left.mpr fun _ x y => y.2 x.2⟩
  choose left right hl hr dis using cut
  suffices ∀ q : B, HasMorleyRankAtLeast L k q.val from this ⟨p,h⟩
  induction k with
  | zero =>
    intro q
    rw [HasMorleyRankAtLeast]
    by_contra he
    exact q.property (by rw [not_nonempty_iff_eq_empty.mp he, image_empty]; exact countable_empty)
  | succ k ih =>
    intro q
    let r : ℕ → B := Nat.rec q (fun _ z => right z)
    have anti : Antitone (fun i => (r i).val.realize) :=
      antitone_nat_of_succ_le fun i => hr (r i)
    let s := fun i => (left (r i)).val
    have dij {i j : ℕ} (hij : i < j) : Disjoint (s i).realize (s j).realize :=
      (dis (r i)).mono_right ((hl (r j)).trans (anti (show i+1 ≤ j from hij)))
    rw [HasMorleyRankAtLeast]
    refine ⟨M, inferInstance, ElementaryEmbedding.refl L M, s,
      fun i => ⟨(hl (r i)).trans (anti (Nat.zero_le i)), ih _⟩, ?_⟩
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim dij fun h' => (dij h').symm

def Counts (L : FirstOrder.Language.{0,0}) (d : ℕ) :=
  ∀ {M : Type} [L.Structure M] (p : UnaryFormula L M) (k : ℕ),
    ¬ HasMorleyRankAtLeast L k p →
    ∀ {I : Type} [Countable I] (P : I → Set (Fin d → M)), (∀ i, DefS L (P i)) →
      ((fun x => {i | x ∈ P i}) '' {x | ∀ j, x j ∈ p.realize}).Countable

lemma counts_one : Counts L 1 := by
  intro M st p k hk I ci P hd
  have hc : ((fun x : M => {i | (fun _ => x) ∈ P i}) '' p.realize).Countable :=
    Classical.byContradiction fun h => hk (unary_rank P hd k p h)
  apply hc.mono
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x 0, hx 0, ?_⟩
  change {i | (fun _ : Fin 1 => x 0) ∈ P i} = {i | x ∈ P i}
  rw [show (fun _ : Fin 1 => x 0) = x from
    funext fun j => congrArg x (Subsingleton.elim _ _)]

/-- Tests may use parameters varying along an ultrafilter. -/
lemma count_limits {d : ℕ} (hc : Counts L d) [Nonempty M]
    (p : UnaryFormula L M) (k : ℕ) (hk : ¬ HasMorleyRankAtLeast L k p)
    {J β : Type} (U : Ultrafilter J) (P : I → Set ((Fin d ⊕ β) → M))
    (hd : ∀ i, DefS L (P i)) (b : I → J → β → M) :
    {s : Set I | ∃ x : J → Fin d → M, (∀ j l, x j l ∈ p.realize) ∧
      ∀ i, i ∈ s ↔ ∀ᶠ j in U, Sum.elim (x j) (b i j) ∈ P i}.Countable := by
  classical
  let A := fun _ : J => M
  let N := Quotient (Filter.productSetoid U.toFilter A)
  let : L.Structure N := @quotientStructure L _ _ (Ultraproduct.setoidPrestructure A U)
  let c : (J → M) → N := Quotient.mk _
  let e : M ↪ₑ[L] N :=
    { toFun := fun a => c (fun _ => a)
      map_formula' := by
        intro n φ v
        exact (Ultraproduct.realize_formula_cast (u := U) (M := A) φ
          (fun i _ => v i)).trans (eventually_const (f := U.toFilter) (p := φ.Realize v)) }
  by_cases h0 : k = 0
  · subst k
    rw [HasMorleyRankAtLeast] at hk
    apply Set.Subsingleton.countable
    rintro s ⟨x,hx,hs⟩ t ⟨y,hy,ht⟩
    have he : x = y := by
      funext j i
      exact (hk ⟨_, hx j i⟩).elim
    subst y
    exact Set.ext fun i => (hs i).trans (ht i).symm
  have hn : ¬ HasMorleyRankAtLeast L k (p.map e) := by
    cases k with
    | zero => contradiction
    | succ n =>
      rw [HasMorleyRankAtLeast] at hk ⊢
      rintro ⟨T, st, f, q, hq, hdis⟩
      exact hk ⟨T, st, f.comp e, q, hq, hdis⟩
  choose q eq using fun i => Set.definable_iff_exists_formula_sum.mp (hd i)
  let g (i : I) : ↥(univ : Set M) ⊕ (Fin d ⊕ β) → ↥(univ : Set N) ⊕ Fin d :=
    Sum.elim (fun a => .inl ⟨e a, trivial⟩)
      (Sum.elim Sum.inr (fun l => .inl ⟨c (fun j => b i j l), trivial⟩))
  let Q (i : I) := {v : Fin d → N | ((q i).relabel (g i)).Realize (Sum.elim Subtype.val v)}
  have dq : ∀ i, DefS L (Q i) := fun i =>
    Set.definable_iff_exists_formula_sum.mpr ⟨(q i).relabel (g i),rfl⟩
  apply (hc (p.map e) k hn Q dq).mono
  rintro s ⟨x, hx, hs⟩
  let z : Fin d → N := fun l => c (fun j => x j l)
  refine ⟨z, ?_, ?_⟩
  · intro l
    let v : Option (Fin p.arity) → J → M :=
      fun a j => a.elim (x j l) p.parameters
    have hv := (Ultraproduct.realize_formula_cast (u := U) (M := A) p.formula v).mpr
      (Eventually.of_forall fun j => hx j l)
    change p.formula.Realize (fun a => a.elim (z l) (e ∘ p.parameters))
    convert hv using 1
    funext a
    cases a <;> rfl
  · ext i
    rw [hs, eq i]
    change ((q i).relabel (g i)).Realize (Sum.elim Subtype.val z) ↔
      ∀ᶠ j in U, (q i).Realize (Sum.elim Subtype.val (Sum.elim (x j) (b i j)))
    rw [Formula.realize_relabel]
    let v := fun (a : ↥(univ : Set M) ⊕ (Fin d ⊕ β)) (j : J) =>
      Sum.elim Subtype.val (Sum.elim (x j) (b i j)) a
    refine Iff.trans ?_ (Ultraproduct.realize_formula_cast (u := U) (M := A) (q i) v)
    apply iff_of_eq
    apply congrArg (q i).Realize
    funext a
    rcases a with a | (a | a) <;> rfl

lemma eventually_mem_fin {α : Type} (a : α) :
    ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset α))).toFilter, a ∈ s := by
  classical
  exact (eventually_ge_atTop ({a} : Finset α) |>.mono fun s h =>
    h (Finset.mem_singleton_self a)).filter_mono (Ultrafilter.of_le _)

lemma def_all {α B : Type} [Finite B] {P : B → (α → M) → Prop}
    (h : ∀ i, DefS L {v | P i v}) : DefS L {v | ∀ i, P i v} := by
  rw [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite h

/-- Record, on the tail, which finite Boolean patterns can be witnessed
by a head. Once that record is fixed, choose a single representative
tail. All compatible head patterns occur over it in one ultrapower. -/
lemma counts (d : ℕ) : Counts L d := by
  classical
  induction d with
  | zero =>
    intro M st p k hk I ci P hd
    apply Set.Subsingleton.countable
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    rw [show x = y from funext fun j => Fin.elim0 j]
  | succ n ih =>
    intro M st p k hk I ci P hd
    cases isEmpty_or_nonempty M with
    | inl em =>
      apply Set.Subsingleton.countable
      rintro a ⟨x,_,_⟩
      exact isEmptyElim (x 0)
    | inr nm =>
      let join := fun (x : M) (v : Fin n → M) => (Fin.cons x v : Fin (n+1) → M)
      let R (t : Finset I × Finset I) (v : Fin n → M) (w : Fin 1 → M) :=
        w 0 ∈ p.realize ∧ (∀ i : ↥t.1, join (w 0) v ∈ P i.val) ∧
          (∀ i : ↥t.2, join (w 0) v ∉ P i.val)
      let T t := {v | ∃ w, R t v w}
      have dt : ∀ t, DefS L (T t) := by
        intro t
        apply project_vars (R t)
        let f : Fin (n+1) → Fin n ⊕ Fin 1 := Fin.cons (.inr 0) Sum.inl
        have hj (v : Fin n ⊕ Fin 1 → M) :
            join (v (.inr 0)) (v ∘ Sum.inl) = v ∘ f := by
          funext i
          cases i using Fin.cases <;> simp [join, f]
        simp only [R, Function.comp_apply, hj]
        have hp : DefS L {v : Fin n ⊕ Fin 1 → M | v (.inr 0) ∈ p.realize} :=
          Set.Definable.preimage_comp Sum.inr (unary_def p)
        have h1 : DefS L {v : Fin n ⊕ Fin 1 → M | ∀ i : ↥t.1, v ∘ f ∈ P i.val} :=
          def_all fun i => (hd i.val).preimage_comp f
        have h2 : DefS L {v : Fin n ⊕ Fin 1 → M | ∀ i : ↥t.2, v ∘ f ∉ P i.val} :=
          def_all fun i => (hd i.val).compl.preimage_comp f
        exact hp.inter (h1.inter h2)
      let F := fun v => {t | v ∈ T t}
      let V := {v : Fin n → M | ∀ i, v i ∈ p.realize}
      have ct : (F '' V).Countable := ih p k hk T dt
      let W (u : Set (Finset I × Finset I)) :=
        {s : Set I | ∀ a b : Finset I, (∀ i ∈ a, i ∈ s) → (∀ i ∈ b, i ∉ s) → (a,b) ∈ u}
      have cw : ∀ u ∈ F '' V, (W u).Countable := by
        rintro _ ⟨v,_,rfl⟩
        let f : Fin (n+1) → Fin 1 ⊕ Fin n := Fin.cons (.inl 0) Sum.inr
        let U := Ultrafilter.of (atTop : Filter (Finset I))
        let P' := fun i => {z : Fin 1 ⊕ Fin n → M | z ∘ f ∈ P i}
        apply (count_limits counts_one p k hk U P' (fun i => (hd i).preimage_comp f)
          (fun _ _ => v)).mono
        intro s hs
        have he (a : Finset I) : ∃ w : Fin 1 → M, w 0 ∈ p.realize ∧
            ∀ i ∈ a, i ∈ s ↔ join (w 0) v ∈ P i := by
          obtain ⟨w,hw,h1,h2⟩ := hs (a.filter (· ∈ s)) (a.filter (· ∉ s))
            (fun i hi => (Finset.mem_filter.mp hi).2) (fun i hi => (Finset.mem_filter.mp hi).2)
          exact ⟨w,hw,fun i hi => ⟨fun h => h1 ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩,
            fun h => Classical.byContradiction fun e => h2 ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩ h⟩⟩
        choose w hw heq using he
        refine ⟨w, fun a i => by rw [Subsingleton.elim i 0]; exact hw a, fun i => ?_⟩
        rw [← eventually_const (f := U.toFilter) (p := i ∈ s)]
        apply eventually_congr
        filter_upwards [eventually_mem_fin i] with a ha
        have eq : Sum.elim (w a) v ∘ f = join (w a 0) v := by
          funext j
          cases j using Fin.cases <;> simp [f,join]
        change i ∈ s ↔ Sum.elim (w a) v ∘ f ∈ P i
        rw [eq]
        exact heq a i ha
      have cc : (⋃ u ∈ F '' V, W u).Countable := ct.biUnion cw
      apply cc.mono
      rintro _ ⟨x,hx,rfl⟩
      refine Set.mem_biUnion (t := W) (x := F (Fin.tail x))
        ⟨Fin.tail x, fun i => hx i.succ, rfl⟩ ?_
      intro a b ha hb
      have e : join (x 0) (Fin.tail x) = x := Fin.cons_self_tail _
      refine ⟨fun _ => x 0, hx 0, ?_, ?_⟩
      · intro i
        rw [e]
        exact ha i.val i.property
      · intro i
        rw [e]
        exact hb i.val i.property

end

/- A convenient calculus of definable sets on the interpreted field. -/

structure Chart (K : Type) [Field K] (L : FirstOrder.Language.{0,0})
    (M : Type) [L.Structure M] where
  i : K ↪ M
  p : UnaryFormula L M
  k : ℕ
  sub : range i ⊆ p.realize
  bound : ¬ HasMorleyRankAtLeast L k p
  add : DefS L {v : Fin 3 → M | ∃ x y, v = ![i x,i y,i (x+y)]}
  mul : DefS L {v : Fin 3 → M | ∃ x y, v = ![i x,i y,i (x*y)]}

namespace Chart
variable {K : Type} [Field K] {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
    (C : Chart K L M) {α β : Type}

def D (s : Set (α → K)) : Prop :=
  ∃ t, DefS L t ∧ ∀ x : α → K, x ∈ s ↔ C.i ∘ x ∈ t

lemma domain : (univ : Set M).Definable₁ L (range C.i) := by
  let P := fun w : Fin 3 → M => ∃ x y, C.i x = w 0 ∧ C.i y = w 1 ∧ C.i (x+y) = w 2
  have h := (graph_def C.i C.i C.i (· + ·) C.add).preimage_comp
    (![Sum.inl 0, Sum.inr 0, Sum.inr 1] : Fin 3 → Fin 1 ⊕ Fin 2)
  let R := fun (v : Fin 1 → M) (w : Fin 2 → M) => P ![v 0,w 0,w 1]
  unfold Set.Definable₁
  convert project_vars R (L := L) h using 1
  ext v
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨![C.i 0,C.i (x+0)],x,0,hx,rfl,rfl⟩
  · rintro ⟨w,x,y,hx,_⟩
    exact ⟨x,hx⟩

lemma top : C.D (univ : Set (α → K)) := ⟨univ, Set.definable_univ, fun _ => Iff.rfl⟩

variable {C}
lemma D.pull {s : Set (α → K)} (h : C.D s) (f : α → β) :
    C.D {v : β → K | v ∘ f ∈ s} := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨_, ht.preimage_comp f, fun x => e (x ∘ f)⟩

lemma D.and {s t : Set (α → K)} (hs : C.D s) (ht : C.D t) : C.D (s ∩ t) := by
  obtain ⟨_,h,e⟩ := hs
  obtain ⟨_,g,f⟩ := ht
  exact ⟨_,h.inter g,fun x => and_congr (e x) (f x)⟩

lemma D.neg {s : Set (α → K)} (hs : C.D s) : C.D sᶜ := by
  obtain ⟨_,h,e⟩ := hs
  exact ⟨_,h.compl,fun x => not_congr (e x)⟩

lemma D.all [Finite β] {P : β → (α → K) → Prop} (h : ∀ i, C.D {x | P i x}) :
    C.D {x | ∀ i, P i x} := by
  choose t ht e using h
  refine ⟨_, Set.definable_iInter_of_finite ht, fun x => ?_⟩
  rw [Set.mem_iInter]
  exact forall_congr' fun i => e i x

lemma D.ex [Finite β] (P : (α → K) → (β → K) → Prop)
    (h : C.D {v : α ⊕ β → K | P (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    C.D {x | ∃ y, P x y} := by
  obtain ⟨t,ht,e⟩ := h
  let R := fun (v : α → M) (w : β → M) =>
    (∀ i, w i ∈ range C.i) ∧ Sum.elim v w ∈ t
  have hr : DefS L {v | ∃ w, R v w} := by
    apply project_vars R
    have eq (v : α ⊕ β → M) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext i
      cases i <;> rfl
    simp only [R,eq]
    have hd : DefS L {v : α ⊕ β → M | ∀ i, v (Sum.inr i) ∈ range C.i} :=
      def_all fun i => atom_one (R := fun x => x ∈ range C.i) C.domain (Sum.inr i)
    exact hd.inter ht
  refine ⟨_,hr,fun x => ?_⟩
  constructor
  · rintro ⟨y,h⟩
    refine ⟨C.i ∘ y,fun i => ⟨y i,rfl⟩,?_⟩
    rw [← Sum.comp_elim]
    exact (e (Sum.elim x y)).mp h
  · rintro ⟨w,hw,h⟩
    choose y hy using hw
    refine ⟨y,(e (Sum.elim x y)).mpr ?_⟩
    rw [Sum.comp_elim, show C.i ∘ y = w from funext hy]
    exact h

variable (C)
def FunD (f : (α → K) → K) : Prop :=
  ∀ {γ : Type} (j : α → γ) (k : γ), C.D {v : γ → K | f (v ∘ j) = v k}

lemma coord (i : α) : C.FunD (fun v => v i) := by
  intro γ j k
  refine ⟨_, Set.DefinableFun.ofPred_eq
    (Set.DefinableFun.proj L (i := j i)) (Set.DefinableFun.proj L (i := k)), ?_⟩
  exact fun _ => C.i.injective.eq_iff.symm

lemma const (a : K) : C.FunD (fun _ : α → K => a) := by
  intro γ j k
  exact ⟨_,atom_param L k (C.i a),fun _ => eq_comm.trans C.i.injective.eq_iff.symm⟩

variable {C}
lemma FunD.op {f g : (α → K) → K} (hf : C.FunD f) (hg : C.FunD g)
    (op : K → K → K)
    (hd : DefS L {v : Fin 3 → M | ∃ x y, v = ![C.i x,C.i y,C.i (op x y)]}) :
    C.FunD (fun x => op (f x) (g x)) := by
  intro γ j k
  let R := fun (v : γ → K) (w : Fin 2 → K) =>
    f (v ∘ j) = w 0 ∧ g (v ∘ j) = w 1 ∧ op (w 0) (w 1) = v k
  have h : C.D {v | ∃ w, R v w} := by
    apply D.ex R
    have h1 := hf (γ := γ ⊕ Fin 2) (Sum.inl ∘ j) (.inr 0)
    have h2 := hg (γ := γ ⊕ Fin 2) (Sum.inl ∘ j) (.inr 1)
    suffices h3 : C.D {v : γ ⊕ Fin 2 → K | op (v (.inr 0)) (v (.inr 1)) = v (.inl k)}
      from h1.and (h2.and h3)
    refine ⟨_,(graph_def C.i C.i C.i op hd).preimage_comp
      (![.inr 0,.inr 1,.inl k] : Fin 3 → γ ⊕ Fin 2), ?_⟩
    intro x
    constructor
    · intro he
      exact ⟨_,_,rfl,rfl,congrArg C.i he⟩
    · rintro ⟨a,b,ha,hb,he⟩
      exact (congrArg₂ op (C.i.injective ha).symm (C.i.injective hb).symm).trans
        (C.i.injective he)
  convert h using 1
  ext v
  constructor
  · intro he
    exact ⟨![f (v ∘ j),g (v ∘ j)],rfl,rfl,he⟩
  · rintro ⟨w,hw,hw',he⟩
    exact (congrArg₂ op hw hw').trans he

lemma FunD.add {f g : (α → K) → K} (hf : C.FunD f) (hg : C.FunD g) :
    C.FunD (fun v => f v + g v) := hf.op hg _ C.add
lemma FunD.mul {f g : (α → K) → K} (hf : C.FunD f) (hg : C.FunD g) :
    C.FunD (fun v => f v * g v) := hf.op hg _ C.mul

lemma FunD.eq {f g : (α → K) → K} (hf : C.FunD f) (hg : C.FunD g) :
    C.D {v | f v = g v} := by
  let R := fun (v : α → K) (w : Fin 1 → K) => f v = w 0 ∧ g v = w 0
  have h := D.ex (C := C) R ((hf (γ := α ⊕ Fin 1) Sum.inl (.inr 0)).and
    (hg (γ := α ⊕ Fin 1) Sum.inl (.inr 0)))
  convert h using 1
  ext v
  exact ⟨fun he => ⟨fun _ => g v,he,rfl⟩, fun ⟨_,h1,h2⟩ => h1.trans h2.symm⟩

lemma D.pre [Finite β] {s : Set (β → K)} (hs : C.D s)
    {F : (α → K) → β → K} (h : ∀ i, C.FunD (fun v => F v i)) :
    C.D {x | F x ∈ s} := by
  let R := fun (x : α → K) (y : β → K) => (∀ i, F x i = y i) ∧ y ∈ s
  have e : C.D {x | ∃ y, R x y} := by
    apply D.ex R
    exact (D.all fun i => h i (γ := α ⊕ β) Sum.inl (.inr i)).and (hs.pull Sum.inr)
  convert e using 1
  ext x
  exact ⟨fun hx => ⟨_,fun _ => rfl,hx⟩,fun ⟨y,he,hy⟩ => by
    change F x ∈ s
    rw [funext he]
    exact hy⟩

lemma D.shift [Finite α] {s : Set (α → K)} (hs : C.D s) (x : α → K) :
    C.D {y | x + y ∈ s} :=
  hs.pre (F := fun y => x+y) fun i =>
    FunD.add (C := C) (f := fun _ => x i) (g := fun v => v i)
      (C.const (x i)) (C.coord i)

lemma D.scale [Finite α] {s : Set (α → K)} (hs : C.D s) (a : K) :
    C.D {y | a • y ∈ s} :=
  hs.pre (F := fun y => a • y) fun i =>
    FunD.mul (C := C) (f := fun _ => a) (g := fun v => v i)
      (C.const a) (C.coord i)

lemma D.project [Finite α] {s : Set (α → K)} (hs : C.D s)
    {R : (α → K) → (α → K) → Prop}
    (hr : C.D {v : α ⊕ α → K | R (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    C.D {y | ∃ x ∈ s, R x y} :=
  D.ex (fun y x => x ∈ s ∧ R x y) ((hs.pull Sum.inr).and (hr.pull Sum.swap))

variable (C) {d : ℕ}

lemma limits {I J : Type} [Countable I] (U : Ultrafilter J)
    (P : I → Set ((Fin d ⊕ Fin d) → K)) (hd : ∀ i, C.D (P i))
    (b : I → J → Fin d → K) :
    {s : Set I | ∃ x : J → Fin d → K,
      ∀ i, i ∈ s ↔ ∀ᶠ j in U, Sum.elim (x j) (b i j) ∈ P i}.Countable := by
  let : Nonempty M := ⟨C.i 0⟩
  choose t ht e using hd
  apply (count_limits (counts d) C.p C.k C.bound U t ht
    (fun i j => C.i ∘ b i j)).mono
  rintro s ⟨x,hx⟩
  refine ⟨fun j => C.i ∘ x j,fun j l => C.sub ⟨_,rfl⟩,fun i => (hx i).trans ?_⟩
  apply eventually_congr
  apply Eventually.of_forall
  intro j
  rw [e,Sum.comp_elim]

lemma no_order {s : Set (Fin d → K)} (hs : C.D s)
    (h : ∀ t : Finset ℝ, ∃ x y : ℝ → Fin d → K,
      ∀ a ∈ t, ∀ b ∈ t, a ≠ b → (y b + x a ∈ s ↔ b < a)) : False := by
  classical
  choose x y he using h
  let U := Ultrafilter.of (atTop : Filter (Finset ℝ))
  let R := {v : Fin d ⊕ Fin d → K | (v ∘ Sum.inr) + (v ∘ Sum.inl) ∈ s}
  have dr : C.D R := hs.pre (F := fun v : Fin d ⊕ Fin d → K => (v ∘ Sum.inr) + (v ∘ Sum.inl))
    fun i => FunD.add (C := C) (f := fun v => v (Sum.inr i))
      (g := fun v => v (Sum.inl i))
      (C.coord (Sum.inr i)) (C.coord (Sum.inl i))
  let F := fun a : ℝ => {q : ℚ | ∀ᶠ t in U, y t q + x t a ∈ s}
  have ct : (range F).Countable := by
    apply (C.limits U (fun _ : ℚ => R) (fun _ => dr) (fun q t => y t q)).mono
    rintro _ ⟨a,rfl⟩
    exact ⟨fun t => x t a,fun _ => Iff.rfl⟩
  have ne {a b : ℝ} (hab : a < b) : F a ≠ F b := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
    have hb : q ∈ F b := by
      change ∀ᶠ t in U, y t q + x t b ∈ s
      filter_upwards [eventually_mem_fin b,eventually_mem_fin (q : ℝ)] with t ht ht'
      exact (he t b ht q ht' hq'.ne').mpr hq'
    intro e
    rw [← e] at hb
    change ∀ᶠ t in U, y t q + x t a ∈ s at hb
    obtain ⟨t,ht,ha,hqt⟩ := (hb.and ((eventually_mem_fin a).and
      (eventually_mem_fin (q : ℝ)))).exists
    exact hq.not_gt ((he t a ha q hqt hq.ne).mp ht)
  have inj : Injective F := fun a b eq => by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact (ne h' eq).elim
    · exact h'
    · exact (ne h' eq.symm).elim
  have hc : (univ : Set ℝ).Countable := by
    rw [← Set.preimage_range (f := F)]
    exact ct.preimage inj
  exact Set.not_countable_univ hc

end Chart

/- Small sets form a proper ideal stable under inverse images of
correspondences with uniformly bounded fibers. Only forward images
of definable sets have to be definable. -/

section
variable {X : Type} (D : Set X → Prop)

def Thin (R : X → X → Prop) : Prop :=
  (∀ s, D s → D {y | ∃ x ∈ s, R x y}) ∧
  ∃ (B : Type) (_ : Finite B) (c : X → X → B),
    ∀ x z y, R x y → R z y → c x y = c z y → x = z

def back (R : X → X → Prop) (s : Set X) := {x | ∃ y ∈ s, R x y}

structure SmallSets (J : Set (Set X)) : Prop where
  empty : ∅ ∈ J
  down : ∀ {s t}, s ⊆ t → t ∈ J → s ∈ J
  join : ∀ {s t}, s ∈ J → t ∈ J → s ∪ t ∈ J
  pull : ∀ {R}, Thin D R → ∀ {s}, s ∈ J → back R s ∈ J
  proper : univ ∉ J

lemma maximal_small [Nonempty X] :
    ∃ J, Maximal (fun J => SmallSets D J) J := by
  have base : SmallSets D {∅} := by
    constructor
    · rfl
    · rintro s t h (rfl : t = ∅)
      exact Set.eq_empty_of_subset_empty h
    · rintro s t (rfl : s = ∅) (rfl : t = ∅)
      exact union_empty _
    · rintro R _ s (rfl : s = ∅)
      change back R ∅ = ∅
      simp [back]
    · intro he
      have : (univ : Set X) = ∅ := he
      exact Set.univ_nonempty.ne_empty this
  suffices ∃ J, {∅} ⊆ J ∧ Maximal (· ∈ {J | SmallSets D J}) J by
    obtain ⟨J,_,h⟩ := this
    exact ⟨J,h⟩
  refine zorn_subset_nonempty {J | SmallSets D J} ?_ {∅} base
  intro c hc chain ne
  have ok : ∀ j ∈ c, SmallSets D j := fun _ h => hc h
  refine ⟨⋃₀ c, ?_, fun j hj => subset_sUnion_of_mem hj⟩
  constructor
  · obtain ⟨j,hj⟩ := ne
    exact ⟨j,hj,(ok j hj).empty⟩
  · rintro s t h ⟨j,hj,ht⟩
    exact ⟨j,hj,(ok j hj).down h ht⟩
  · rintro s t ⟨i,hi,hs⟩ ⟨j,hj,ht⟩
    rcases chain.total hi hj with e | e
    · exact ⟨j,hj,(ok j hj).join (e hs) ht⟩
    · exact ⟨i,hi,(ok i hi).join hs (e ht)⟩
  · rintro R h s ⟨i,hi,hs⟩
    exact ⟨i,hi,(ok i hi).pull h hs⟩
  · rintro ⟨i,hi,h⟩
    exact (ok i hi).proper h

variable {D} {J : Set (Set X)}

lemma SmallSets.finite_union (H : SmallSets D J) {ι : Type} [Finite ι] (s : ι → Set X)
    (h : ∀ i, s i ∈ J) : (⋃ i, s i) ∈ J := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ t : Finset ι, (⋃ i ∈ t, s i) ∈ J by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using H.empty
  | @insert i t hi ih => simpa using H.join (h i) ih

lemma Thin.comp [Nonempty X] {R S : X → X → Prop} (h : Thin D R) (g : Thin D S) :
    Thin D (fun x y => ∃ z, R x z ∧ S z y) := by
  classical
  constructor
  · intro s hs
    convert g.1 _ (h.1 _ hs) using 1
    ext y
    constructor
    · rintro ⟨x,hx,z,hz,hy⟩
      exact ⟨z,⟨x,hx,hz⟩,hy⟩
    · rintro ⟨z,⟨x,hx,hz⟩,hy⟩
      exact ⟨x,hx,z,hz,hy⟩
  · obtain ⟨B,fb,b,hb⟩ := h.2
    obtain ⟨A,fa,a,ha⟩ := g.2
    let w := fun x y => Classical.epsilon fun z => R x z ∧ S z y
    refine ⟨A × B,inferInstance,fun x y => (a (w x y) y,b x (w x y)),?_⟩
    intro x t y hx ht he
    have hx' : R x (w x y) ∧ S (w x y) y := Classical.epsilon_spec hx
    have ht' : R t (w t y) ∧ S (w t y) y := Classical.epsilon_spec ht
    have ew := ha _ _ _ hx'.2 ht'.2 (congrArg Prod.fst he)
    have eb : b x (w x y) = b t (w t y) := congrArg Prod.snd he
    rw [ew] at eb hx'
    exact hb _ _ _ hx'.1 ht'.1 eb

lemma Thin.union (du : ∀ s t, D s → D t → D (s ∪ t))
    {R S : X → X → Prop} (h : Thin D R) (g : Thin D S) :
    Thin D (fun x y => R x y ∨ S x y) := by
  classical
  constructor
  · intro s hs
    convert du _ _ (h.1 _ hs) (g.1 _ hs) using 1
    ext y
    constructor
    · rintro ⟨x,hx,e | e⟩
      · exact Or.inl ⟨x,hx,e⟩
      · exact Or.inr ⟨x,hx,e⟩
    · rintro (⟨x,hx,e⟩ | ⟨x,hx,e⟩)
      · exact ⟨x,hx,Or.inl e⟩
      · exact ⟨x,hx,Or.inr e⟩
  · obtain ⟨B,fb,b,hb⟩ := h.2
    obtain ⟨A,fa,a,ha⟩ := g.2
    refine ⟨B ⊕ A,inferInstance,fun x y =>
      if R x y then .inl (b x y) else .inr (a x y),?_⟩
    intro x t y hx ht he
    by_cases h1 : R x y
    · by_cases h2 : R t y
      · exact hb _ _ _ h1 h2 (by simpa [h1,h2] using he)
      · simp [h1,h2] at he
    · by_cases h2 : R t y
      · simp [h1,h2] at he
      · exact ha _ _ _ (hx.resolve_left h1) (ht.resolve_left h2) (by simpa [h1,h2] using he)

lemma cover [Nonempty X] (du : ∀ s t, D s → D t → D (s ∪ t))
    (h : Maximal (fun J => SmallSets D J) J) {A : Set X} (ha : A ∉ J) :
    ∃ R, Thin D R ∧ (back R A)ᶜ ∈ J := by
  classical
  have H := h.prop
  have idr : Thin D Eq := by
    refine ⟨fun s hs => by simpa using hs, Unit,inferInstance,fun _ _ => (),?_⟩
    exact fun _ _ _ e f _ => e.trans f.symm
  let T := {s : Set X | ∃ R, Thin D R ∧ s \ back R A ∈ J}
  have le : J ⊆ T := fun s hs => ⟨Eq,idr,H.down sdiff_subset hs⟩
  by_contra hn
  have ht : SmallSets D T := by
    constructor
    · exact le H.empty
    · rintro s t sub ⟨R,hr,hR⟩
      exact ⟨R,hr,H.down (s := s \ back R A) (t := t \ back R A)
        (fun _ hx => ⟨sub hx.1,hx.2⟩) hR⟩
    · rintro s t ⟨R,hr,hR⟩ ⟨S,hs,hS⟩
      refine ⟨_,hr.union du hs,H.down ?_ (H.join hR hS)⟩
      rintro x ⟨hx,hx'⟩
      rcases hx with hx | hx
      · exact Or.inl ⟨hx,fun ⟨y,hy,e⟩ => hx' ⟨y,hy,Or.inl e⟩⟩
      · exact Or.inr ⟨hx,fun ⟨y,hy,e⟩ => hx' ⟨y,hy,Or.inr e⟩⟩
    · rintro R hr s ⟨S,hs,hS⟩
      refine ⟨_,hr.comp hs,H.down ?_ (H.pull hr hS)⟩
      rintro x ⟨⟨y,hy,e⟩,hx⟩
      exact ⟨y,⟨hy,fun ⟨z,hz,f⟩ => hx ⟨z,hz,y,e,f⟩⟩,e⟩
    · rintro ⟨R,hr,hR⟩
      exact hn ⟨R,hr,H.down (s := (back R A)ᶜ) (t := univ \ back R A)
        (fun _ hx => ⟨trivial,hx⟩) hR⟩
  exact ha (h.2 ht le (show A ∈ T from
    ⟨Eq,idr,H.down (fun x hx => (hx.2 ⟨x,hx.1,rfl⟩).elim) H.empty⟩))

def Atom (D : Set X → Prop) (J : Set (Set X)) (s : Set X) :=
  D s ∧ s ∉ J ∧ ∀ t, D t → s ∩ t ∈ J ∨ s \ t ∈ J

end

namespace Chart

variable {K : Type} [Field K] {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
  {C : Chart K L M} {d : ℕ} {J : Set (Set (Fin d → K))}

lemma D.diff {s t : Set (Fin d → K)} (hs : C.D s) (ht : C.D t) : C.D (s \ t) := hs.and ht.neg

lemma D.union {s t : Set (Fin d → K)} (hs : C.D s) (ht : C.D t) : C.D (s ∪ t) := by
  simpa only [Set.compl_inter,compl_compl] using (hs.neg.and ht.neg).neg

/-- A positive definable set contains an atom modulo the ideal.
Otherwise follow the branches of a binary tree in an ultrapower. -/
lemma has_atom (H : SmallSets C.D J) {s : Set (Fin d → K)} (ds : C.D s) (ns : s ∉ J) :
    ∃ a, Atom C.D J a ∧ a ⊆ s := by
  classical
  by_contra bad
  let B := {a : Set (Fin d → K) // C.D a ∧ a ∉ J ∧ a ⊆ s}
  have split (a : B) : ∃ b c : B, b.val ⊆ a.val ∧ c.val ⊆ a.val ∧ Disjoint b.val c.val := by
    have hn : ¬ ∀ t, C.D t → a.val ∩ t ∈ J ∨ a.val \ t ∈ J :=
      fun h => bad ⟨_,⟨a.property.1,a.property.2.1,h⟩,a.property.2.2⟩
    push Not at hn
    obtain ⟨t,dt,ht,ht'⟩ := hn
    exact ⟨⟨_,a.property.1.and dt,ht,inter_subset_left.trans a.property.2.2⟩,
      ⟨_,a.property.1.diff dt,ht',sdiff_subset.trans a.property.2.2⟩,
      inter_subset_left,sdiff_subset,Set.disjoint_left.mpr fun _ x y => y.2 x.2⟩
  choose l r hl hr dis using split
  let node (u : Set ℕ) : ℕ → B :=
    Nat.rec ⟨s,ds,ns,Subset.rfl⟩ (fun n a => if n ∈ u then l a else r a)
  have step (u : Set ℕ) (n : ℕ) :
      node u (n+1) = if n ∈ u then l (node u n) else r (node u n) := rfl
  have anti (u : Set ℕ) : Antitone fun n => (node u n).val := by
    apply antitone_nat_of_succ_le
    intro n
    rw [step]
    split
    · exact hl _
    · exact hr _
  have small (n : ℕ) : (range fun u => node u n).Countable := by
    induction n with
    | zero => exact Set.Subsingleton.countable (by rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩; rfl)
    | succ n ih =>
      apply ((ih.image l).union (ih.image r)).mono
      rintro _ ⟨u,rfl⟩
      change node u (n + 1) ∈ _
      rw [step]
      split
      · exact Or.inl ⟨_,⟨u,rfl⟩,rfl⟩
      · exact Or.inr ⟨_,⟨u,rfl⟩,rfl⟩
  let T := ⋃ n, range fun u => node u n
  have ct : T.Countable := countable_iUnion small
  let : Countable ↥T := ct
  have ex (a : B) : a.val.Nonempty := by
    by_contra hn
    exact a.property.2.1 (by rw [not_nonempty_iff_eq_empty.mp hn]; exact H.empty)
  choose x hx using ex
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F := fun u : Set ℕ => {a : ↥T | ∀ᶠ n in U, x (node u n) ∈ a.val.val}
  have cf : (range F).Countable := by
    let P := fun a : ↥T => {v : Fin d ⊕ Fin d → K | v ∘ Sum.inl ∈ a.val.val}
    apply (C.limits U P (fun a => a.val.property.1.pull Sum.inl)
      (fun _ _ => 0)).mono
    rintro _ ⟨u,rfl⟩
    exact ⟨fun n => x (node u n),fun _ => Iff.rfl⟩
  have inside (u : Set ℕ) (n : ℕ) : ∀ᶠ k in U, x (node u k) ∈ (node u n).val :=
    ((eventually_ge_atTop n).mono fun k h => anti u h (hx (node u k))).filter_mono
      (Ultrafilter.of_le _)
  have inj : Injective F := by
    intro u v he
    have meet (n : ℕ) : ((node u n).val ∩ (node v n).val).Nonempty := by
      let a : ↥T := ⟨node u n,mem_iUnion.mpr ⟨n,u,rfl⟩⟩
      have ha : a ∈ F v := he ▸ (show a ∈ F u from inside u n)
      change ∀ᶠ k in U, x (node v k) ∈ (node u n).val at ha
      obtain ⟨k,h1,h2⟩ := (ha.and (inside v n)).exists
      exact ⟨_,h1,h2⟩
    have eq (n : ℕ) : node u n = node v n ∧ (n ∈ u ↔ n ∈ v) := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have e : node u n = node v n := by
          cases n with
          | zero => rfl
          | succ m =>
            obtain ⟨e,f⟩ := ih m (Nat.lt_succ_self _)
            rw [step,step,e,f]
        refine ⟨e,?_⟩
        obtain ⟨z,h1,h2⟩ := meet (n+1)
        rw [step,e] at h1
        rw [step] at h2
        by_cases hu : n ∈ u <;> by_cases hv : n ∈ v <;> simp [hu,hv] at h1 h2 ⊢
        · exact Set.disjoint_left.mp (dis _) h1 h2
        · exact Set.disjoint_left.mp (dis _) h2 h1
    exact Set.ext fun n => (eq n).2
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_injOn.mp cf
  exact cantor_injective (f ∘ F) fun u v h => inj (hf (mem_range_self u) (mem_range_self v) h)

def traceOf (C : Chart K L M) (J : Set (Set (Fin d → K))) (s : Set (Fin d → K)) :=
  {t : Set (Fin d → K) | C.D t ∧ s ∩ t ∉ J}

lemma same_trace (H : SmallSets C.D J) {s t : Set (Fin d → K)}
    (hs : Atom C.D J s) (ht : Atom C.D J t) (h : s ∩ t ∉ J) :
    traceOf C J s = traceOf C J t := by
  have st := (hs.2.2 t ht.1).resolve_left h
  have ts := (ht.2.2 s hs.1).resolve_left (by rwa [inter_comm])
  ext a
  refine and_congr_right fun _ => not_congr ⟨fun e => H.down ?_ (H.join ts e),
    fun e => H.down ?_ (H.join st e)⟩
  · intro x hx
    by_cases h' : x ∈ s
    · exact Or.inr ⟨h',hx.2⟩
    · exact Or.inl ⟨hx.1,h'⟩
  · intro x hx
    by_cases h' : x ∈ t
    · exact Or.inr ⟨h',hx.2⟩
    · exact Or.inl ⟨hx.1,h'⟩

/-- Maximality gives a bounded correspondence into an atom off a small set.
Images of positive definable sets must fill that atom modulo small sets.
A finite family can therefore be tested in one fiber. -/
lemma finite_traces (h : Maximal (fun J => SmallSets C.D J) J) :
    (traceOf C J '' {s | Atom C.D J s}).Finite := by
  classical
  have H := h.prop
  obtain ⟨a,ha,_⟩ := has_atom H C.top H.proper
  obtain ⟨R,⟨dr,B,fb,c,hc⟩,hr⟩ := cover (D := C.D (α := Fin d)) (fun _ _ => D.union) h ha.2.1
  let := Fintype.ofFinite B
  let n := Fintype.card B + 1
  by_contra inf
  let T := traceOf C J '' {s | Atom C.D J s}
  let : Infinite ↥T := Set.Infinite.to_subtype inf
  let f := fun i : Fin n => Infinite.natEmbedding ↥T i.val
  choose s hs es using fun i => (f i).property
  have pair {i j} (ne : i ≠ j) : s i ∩ s j ∈ J := by
    by_contra hn
    have eq := same_trace H (hs i) (hs j) hn
    rw [es,es] at eq
    exact ne (Fin.ext ((Infinite.natEmbedding ↥T).injective (Subtype.ext eq)))
  let p (i : Fin n) := s i \ ⋃ j : {j // j ≠ i}, s j.val
  have dp (i) : C.D (p i) := by
    have e : p i = s i ∩ {x | ∀ j : {j // j ≠ i}, x ∉ s j.val} := by
      ext x
      simp [p]
    rw [e]
    exact (hs i).1.and (D.all fun j => (hs j.val).1.neg)
  have np (i) : p i ∉ J := by
    intro hn
    apply (hs i).2.1
    refine H.down ?_ (H.join hn (H.finite_union
      (fun j : {j // j ≠ i} => s i ∩ s j.val) (fun j => pair j.property.symm)))
    intro x hx
    by_cases e : x ∈ ⋃ j : {j // j ≠ i}, s j.val
    · obtain ⟨j,hj⟩ := mem_iUnion.mp e
      exact Or.inr (mem_iUnion.mpr ⟨j,hx,hj⟩)
    · exact Or.inl ⟨hx,e⟩
  let q i := {y | ∃ x ∈ p i, R x y}
  have good (i) : a \ q i ∈ J := by
    apply (ha.2.2 _ (dr _ (dp i))).resolve_left
    intro hn
    apply np i
    refine H.down ?_ (H.join hr (H.pull (R := R) ⟨dr,B,fb,c,hc⟩ hn))
    intro x hx
    by_cases e : x ∈ back R a
    · obtain ⟨y,hy,hxy⟩ := e
      exact Or.inr ⟨y,⟨hy,x,hx,hxy⟩,hxy⟩
    · exact Or.inl e
  have ex : ∃ y, ∀ i, y ∈ q i := by
    by_contra! bad
    apply ha.2.1
    refine H.down ?_ (H.finite_union _ good)
    intro y hy
    obtain ⟨i,hi⟩ := bad y
    exact mem_iUnion.mpr ⟨i,hy,hi⟩
  obtain ⟨y,hy⟩ := ex
  choose x hx rx using hy
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (x i) y)
    (by simp [n])
  have e := hc _ _ _ (rx i) (rx j) eq
  exact (hx i).2 (mem_iUnion.mpr ⟨⟨j,ne.symm⟩,e.symm ▸ (hx j).1⟩)

lemma pull_inj (H : SmallSets C.D J) (f : (Fin d → K) → Fin d → K)
    (hf : Injective f) (df : ∀ s, C.D s → C.D (f '' s))
    {s : Set (Fin d → K)} (hs : s ∈ J) : f ⁻¹' s ∈ J := by
  have th : Thin C.D (fun x y => f x = y) :=
    ⟨df,Unit,inferInstance,fun _ _ => (),fun _ _ _ e e' _ => hf (e.trans e'.symm)⟩
  refine H.down (s := f ⁻¹' s) (t := back (fun x y => f x = y) s) ?_ (H.pull th hs)
  intro x hx
  exact ⟨f x, hx, rfl⟩

lemma shift_small (H : SmallSets C.D J) (a : Fin d → K)
    {s : Set (Fin d → K)} (hs : s ∈ J) : {x | a + x ∈ s} ∈ J := by
  refine pull_inj H (fun x => a+x) (fun _ _ => add_left_cancel) ?_ hs
  intro t ht
  convert ht.shift (-a) using 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · exact fun hy => ⟨-a+y,hy,add_neg_cancel_left _ _⟩

lemma move_atom (H : SmallSets C.D J) (a : Fin d → K)
    {s : Set (Fin d → K)} (hs : Atom C.D J s) : Atom C.D J {x | a+x ∈ s} := by
  refine ⟨hs.1.shift a,fun h => hs.2.1 ?_,fun t ht => ?_⟩
  · simpa using shift_small H (-a) h
  · rcases hs.2.2 _ (ht.shift (-a)) with h | h
    · left
      convert shift_small H a h using 1
      ext x
      simp
    · right
      convert shift_small H a h using 1
      ext x
      simp

lemma trace_move (H : SmallSets C.D J) (a : Fin d → K)
    {s t : Set (Fin d → K)} (hs : Atom C.D J s) (ht : Atom C.D J t)
    (e : traceOf C J s = traceOf C J t) :
    traceOf C J {x | a+x ∈ s} = traceOf C J {x | a+x ∈ t} := by
  have hn : s ∩ t ∉ J := by
    have he : t ∈ traceOf C J t := ⟨ht.1,by simpa using ht.2.1⟩
    rw [← e] at he
    exact he.2
  apply same_trace H (move_atom H a hs) (move_atom H a ht)
  intro hu
  apply hn
  convert shift_small H (-a) hu using 1
  ext x
  simp

/-- Two scalar multiples of a translation induce the same action on the
finite set of traces. Their difference fixes every trace. Rescaling
the test set removes the nonzero scalar. -/
lemma shift_diff [Infinite K] (h : Maximal (fun J => SmallSets C.D J) J)
    (v : Fin d → K) {s : Set (Fin d → K)} (hs : C.D s) :
    s \ {x | v+x ∈ s} ∈ J := by
  classical
  have H := h.prop
  let T := traceOf C J '' {s | Atom C.D J s}
  let : Finite ↥T := finite_traces h
  choose r hr er using fun t : ↥T => t.property
  let F : K → ↥T → ↥T := fun a t =>
    ⟨_,⟨_,move_atom H (a • v) (hr t),rfl⟩⟩
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite F
  have common (u) (hu : Atom C.D J u) :
      traceOf C J {x | a • v + x ∈ u} = traceOf C J {x | b • v + x ∈ u} := by
    let t : ↥T := ⟨_,u,hu,rfl⟩
    have e : traceOf C J (r t) = traceOf C J u := er t
    exact (trace_move H _ (hr t) hu e).symm.trans
      ((congrArg Subtype.val (congrFun eq t)).trans (trace_move H _ (hr t) hu e))
  let c := a-b
  have cn : c ≠ 0 := sub_ne_zero.mpr ne
  have period {t : Set (Fin d → K)} (dt : C.D t) :
      t \ {x | c • v + x ∈ t} ∈ J := by
    by_contra hn
    obtain ⟨u,hu,sub⟩ := has_atom H (dt.diff (dt.shift _)) hn
    have e := common _ (move_atom H (-(b • v)) hu)
    have e1 : {x | -(b • v) + (a • v + x) ∈ u} = {x | c • v + x ∈ u} := by
      ext x
      simp only [mem_ofPred_eq]
      have harg : -(b • v) + (a • v + x) = c • v + x := by
        simp only [c, sub_smul]
        abel
      rw [harg]
    have e2 : {x | -(b • v) + (b • v + x) ∈ u} = u := by ext; simp
    simp only [mem_ofPred_eq] at e
    rw [e1,e2] at e
    have m : u ∈ traceOf C J u := ⟨hu.1,by simpa using hu.2.1⟩
    rw [← e] at m
    exact m.2 (H.down (fun x hx => ((sub hx.2).2 (sub hx.1).1).elim) H.empty)
  have sc := period (hs.scale c⁻¹)
  have df (t : Set (Fin d → K)) (dt : C.D t) :
      C.D ((fun x => c • x) '' t) := by
    convert dt.scale c⁻¹ using 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [cn] using hx
    · exact fun hy => ⟨_,hy,smul_inv_smul₀ cn _⟩
  have hp := pull_inj H (fun x => c • x)
    (fun x y he => by simpa [cn] using congrArg (fun z : Fin d → K => c⁻¹ • z) he) df sc
  convert hp using 1
  ext x
  simp [smul_add,cn]

lemma thick [Infinite K] (h : Maximal (fun J => SmallSets C.D J) J)
    {s : Set (Fin d → K)} (hs : C.D s) (ns : s ∉ J)
    {ι : Type} [Finite ι] (y : ι → Fin d → K) :
    ∃ x, ∀ i, y i + x ∈ s := by
  classical
  by_contra! bad
  apply ns
  refine h.prop.down ?_ (h.prop.finite_union _ (fun i => shift_diff h (y i) hs))
  intro x hx
  obtain ⟨i,hi⟩ := bad x
  exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Two complementary positive sets would realize every finite order pattern. -/
lemma dichotomy [Infinite K] (h : Maximal (fun J => SmallSets C.D J) J)
    {s : Set (Fin d → K)} (hs : C.D s) (ns : s ∉ J) : sᶜ ∈ J := by
  classical
  by_contra nt
  apply C.no_order hs
  intro t
  induction t using Finset.induction_on_max with
  | empty => exact ⟨0,0,by simp⟩
  | insert a t ha ih =>
    obtain ⟨x,y,e⟩ := ih
    obtain ⟨u,hu⟩ := thick h hs ns (fun i : ↥t => y i)
    obtain ⟨v,hv⟩ := thick h hs.neg nt (fun i : ↥t => x i)
    refine ⟨update x a u,update y a v,?_⟩
    intro i hi j hj ne
    rcases Finset.mem_insert.mp hi with ei | hi <;>
      rcases Finset.mem_insert.mp hj with ej | hj
    · exact (ne (ei.trans ej.symm)).elim
    · subst i
      rw [update_self,update_of_ne ne.symm]
      exact iff_of_true (hu ⟨j,hj⟩) (ha _ hj)
    · subst j
      rw [update_self,update_of_ne ne,add_comm]
      exact iff_of_false (hv ⟨i,hi⟩) (ha _ hi).not_gt
    · rw [update_of_ne (ha _ hi).ne,update_of_ne (ha _ hj).ne]
      exact e _ hi _ hj ne

/-- Every total bounded correspondence sends a large set onto a large set. -/
lemma large_image [Infinite K] (h : Maximal (fun J => SmallSets C.D J) J)
    {R : (Fin d → K) → (Fin d → K) → Prop} (r : Thin C.D R) (total : ∀ x, ∃ y, R x y)
    {s} (ds : C.D s) (ns : s ∉ J) : {y | ∃ x ∈ s, R x y}ᶜ ∈ J := by
  apply dichotomy h (r.1 _ ds)
  intro hn
  apply ns
  refine h.prop.down ?_ (h.prop.pull r hn)
  intro x hx
  obtain ⟨y,hy⟩ := total x
  exact ⟨y,⟨x,hx,hy⟩,hy⟩

end Chart

/- Algebraic part. Compare the coefficients of a product of linear
factors with the coefficients of an annihilating polynomial in an
arbitrary finite extension. This also works for inseparable extensions. -/

open Polynomial
noncomputable section
variable {K : Type} [Field K] {d : ℕ} {E : Type} [Field E] [Algebra K E]

def poly (v : Fin d → K) : K[X] := X ^ d + ∑ i, C (v i) * X ^ i.val

lemma poly_monic (v : Fin d → K) : (poly v).Monic := monic_X_pow_add (degree_sum_fin_lt v)

lemma poly_degree (v : Fin d → K) : (poly v).natDegree = d := by
  unfold poly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt v

lemma encode {p : K[X]} (hp : p.Monic) (hd : p.natDegree = d) :
    ∃ v : Fin d → K, poly v = p := by
  refine ⟨fun i => p.coeff i.val,?_⟩
  have e := hp.as_sum
  rw [hd, ← Fin.sum_univ_eq_sum_range] at e
  exact e.symm

/-- A common finite set of labels for the roots, even as the coefficients vary. -/
lemma label (K E : Type) [Field K] [Field E] [Algebra K E] (d : ℕ) :
    ∃ f : (Fin d → K) → E → Fin (d+1), ∀ v x y, aeval x (poly v) = 0 →
      aeval y (poly v) = 0 → f v x = f v y → x = y := by
  classical
  have h (v : Fin d → K) : Nonempty (↥((poly v).rootSet E) ↪ Fin (d+1)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ((poly v).ncard_rootSet_le E).trans (by rw [poly_degree]; omega)
  let e v := Classical.choice (h v)
  refine ⟨fun v x => if hx : x ∈ (poly v).rootSet E then e v ⟨x,hx⟩ else 0,?_⟩
  intro v x y hx hy eq
  dsimp only at eq
  rw [dif_pos ((poly_monic v).mem_rootSet.mpr hx),
    dif_pos ((poly_monic v).mem_rootSet.mpr hy)] at eq
  exact congrArg Subtype.val ((e v).injective eq)

namespace Chart
variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M]
    {A : Chart K L M} {α ι : Type}

lemma FunD.sum [Fintype ι] {f : ι → (α → K) → K} (h : ∀ i, A.FunD (f i)) :
    A.FunD (fun v => ∑ i, f i v) := by
  classical
  have hs : ∀ s : Finset ι, A.FunD (fun v => Finset.sum s (fun i => f i v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [show (fun v : α → K => Finset.sum (∅ : Finset ι) (fun i => f i v)) =
          (fun _ => (0 : K)) by funext v; simp only [Finset.sum_empty] ]
        exact A.const (α := α) (0 : K)
    | @insert i t hi ih =>
        rw [show (fun v : α → K => Finset.sum (insert i t) (fun i => f i v)) =
          (fun v => f i v + Finset.sum t (fun i => f i v)) by
            funext v; simp only [Finset.sum_insert hi] ]
        exact FunD.add (C := A) (f := fun v => f i v)
          (g := fun v => Finset.sum t (fun i => f i v)) (h i) ih
  change A.FunD (fun v => Finset.sum Finset.univ (fun i => f i v))
  exact hs Finset.univ

lemma FunD.prod [Fintype ι] {f : ι → (α → K) → K} (h : ∀ i, A.FunD (f i)) :
    A.FunD (fun v => ∏ i, f i v) := by
  classical
  have hp : ∀ s : Finset ι, A.FunD (fun v => Finset.prod s (fun i => f i v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        rw [show (fun v : α → K => Finset.prod (∅ : Finset ι) (fun i => f i v)) =
          (fun _ => (1 : K)) by funext v; simp only [Finset.prod_empty] ]
        exact A.const (α := α) (1 : K)
    | @insert i t hi ih =>
        rw [show (fun v : α → K => Finset.prod (insert i t) (fun i => f i v)) =
          (fun v => f i v * Finset.prod t (fun i => f i v)) by
            funext v; simp only [Finset.prod_insert hi] ]
        exact FunD.mul (C := A) (f := fun v => f i v)
          (g := fun v => Finset.prod t (fun i => f i v)) (h i) ih
  change A.FunD (fun v => Finset.prod Finset.univ (fun i => f i v))
  exact hp Finset.univ

lemma FunD.pow {f : (α → K) → K} (h : A.FunD f) (n : ℕ) :
    A.FunD (fun v => f v ^ n) := by
  induction n with
  | zero =>
      rw [show (fun v : α → K => f v ^ (0 : ℕ)) = (fun _ => (1 : K)) by
        funext v; simp only [pow_zero] ]
      exact A.const (α := α) (1 : K)
  | succ n ih =>
      rw [show (fun v : α → K => f v ^ (n + 1)) =
        (fun v => f v ^ n * f v) by funext v; rw [pow_succ] ]
      exact FunD.mul (C := A) (f := fun v => f v ^ n) (g := f) ih h

lemma FunD.sub {f g : (α → K) → K} (hf : A.FunD f) (hg : A.FunD g) :
    A.FunD (fun v => f v - g v) := by
  rw [show (fun v : α → K => f v - g v) =
    (fun v => f v + (-1 : K) * g v) by
      funext v; rw [sub_eq_add_neg, neg_one_mul] ]
  exact FunD.add (C := A) (f := f) (g := fun v => (-1 : K) * g v) hf
    (FunD.mul (C := A) (f := fun _ => (-1 : K)) (g := g)
      (A.const (α := α) (-1)) hg)

def productPoly (x : Fin d → K) := ∏ i, (X - Polynomial.C (x i))

lemma product_total (x : Fin d → K) : ∃ v, productPoly x = poly (d := d) v := by
  have h : (productPoly x).natDegree = d := by
    simp [productPoly, natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C (x i))]
  obtain ⟨v,hv⟩ := encode (monic_prod_X_sub_C x Finset.univ) h
  exact ⟨v,hv.symm⟩

lemma product_root (x : Fin d → K) (i : Fin d) : aeval (x i) (productPoly x) = 0 := by
  unfold productPoly
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

variable (A)
lemma product_definable [Infinite K] (d : ℕ) : A.D {v : Fin d ⊕ Fin d → K |
    productPoly (v ∘ Sum.inl) = poly (v ∘ Sum.inr)} := by
  let R := fun (v : Fin d ⊕ Fin d → K) (w : Fin 1 → K) =>
    (productPoly (v ∘ Sum.inl)).eval (w 0) ≠ (poly (v ∘ Sum.inr)).eval (w 0)
  have hd : A.D {v | ∃ w, R v w} := by
    apply D.ex R
    let j : Fin 1 → (Fin d ⊕ Fin d) ⊕ Fin 1 := Sum.inr
    let l : Fin d → (Fin d ⊕ Fin d) ⊕ Fin 1 := fun i => .inl (.inl i)
    let r : Fin d → (Fin d ⊕ Fin d) ⊕ Fin 1 := fun i => .inl (.inr i)
    have hL : A.FunD (fun v => ∏ i : Fin d, (v (j 0) - v (l i))) :=
      FunD.prod (A := A) (f := fun i v => v (j 0) - v (l i)) fun i =>
        FunD.sub (A := A) (f := fun v => v (j 0)) (g := fun v => v (l i))
          (A.coord (j 0)) (A.coord (l i))
    have hR : A.FunD (fun v =>
        v (j 0) ^ d + ∑ i : Fin d, v (r i) * v (j 0) ^ i.val) :=
      FunD.add (C := A) (f := fun v => v (j 0) ^ d)
        (g := fun v => ∑ i : Fin d, v (r i) * v (j 0) ^ i.val)
        (FunD.pow (A := A) (f := fun v => v (j 0)) (A.coord (j 0)) d)
        (FunD.sum (A := A) (f := fun i v => v (r i) * v (j 0) ^ i.val) fun i =>
          FunD.mul (C := A) (f := fun v => v (r i))
            (g := fun v => v (j 0) ^ i.val)
            (A.coord (r i))
            (FunD.pow (A := A) (f := fun v => v (j 0)) (A.coord (j 0)) i.val))
    have h := FunD.eq (C := A)
      (f := fun v => ∏ i : Fin d, (v (j 0) - v (l i)))
      (g := fun v => v (j 0) ^ d + ∑ i : Fin d, v (r i) * v (j 0) ^ i.val)
      hL hR
    simpa only [R,productPoly,poly,eval_prod,eval_sub,eval_X,eval_C,eval_add,eval_pow,
      eval_finsetSum,eval_mul,Function.comp_apply,j,l,r,ne_eq,Set.compl_ofPred] using h.neg
  convert hd.neg using 1
  ext v
  constructor
  · intro hv
    change productPoly (v ∘ Sum.inl) = poly (v ∘ Sum.inr) at hv
    rintro ⟨w,hw⟩
    exact hw (congrArg (fun p : K[X] => p.eval (w 0)) hv)
  · intro hv
    apply Polynomial.funext
    intro a
    exact Classical.byContradiction fun hn => hv ⟨fun _ => a,hn⟩

lemma product_thin [Infinite K] (d : ℕ) :
    Thin A.D (fun x v : Fin d → K => productPoly x = poly v) := by
  refine ⟨fun s hs => hs.project (R := fun x v => productPoly x = poly v)
    (A.product_definable d),?_⟩
  obtain ⟨f,hf⟩ := label K K d
  refine ⟨Fin d → Fin (d+1),inferInstance,fun x v i => f v (x i),?_⟩
  intro x y v hx hy e
  funext i
  exact hf v (x i) (y i) (by rw [← hx]; exact product_root x i)
    (by rw [← hy]; exact product_root y i) (congrFun e i)

variable {A} {b : Module.Basis (Fin d) K E}

def VecD (A : Chart K L M) (b : Module.Basis (Fin d) K E)
    (f : (α → K) → E) := ∀ i, A.FunD (fun v => b.equivFun (f v) i)

lemma VecD.const (A : Chart K L M) (b : Module.Basis (Fin d) K E) (x : E) :
    A.VecD b (fun _ : α → K => x) := fun _ => A.const _

lemma VecD.add {f g : (α → K) → E} (hf : A.VecD b f) (hg : A.VecD b g) :
    A.VecD b (fun v => f v + g v) := by
  intro i
  rw [show (fun v : α → K => b.equivFun (f v + g v) i) =
    (fun v => b.equivFun (f v) i + b.equivFun (g v) i) by
      funext v; simp only [map_add, Pi.add_apply] ]
  exact FunD.add (C := A) (f := fun v => b.equivFun (f v) i)
    (g := fun v => b.equivFun (g v) i) (hf i) (hg i)

lemma VecD.smul {f : (α → K) → K} {g : (α → K) → E}
    (hf : A.FunD f) (hg : A.VecD b g) : A.VecD b (fun v => f v • g v) := by
  intro i
  rw [show (fun v : α → K => b.equivFun (f v • g v) i) =
    (fun v => f v * b.equivFun (g v) i) by
      funext v; simp only [map_smul, Pi.smul_apply, smul_eq_mul] ]
  exact FunD.mul (C := A) (f := f) (g := fun v => b.equivFun (g v) i) hf (hg i)

lemma VecD.sum [Fintype ι] {f : ι → (α → K) → E} (h : ∀ i, A.VecD b (f i)) :
    A.VecD b (fun v => ∑ i, f i v) := by
  intro j
  rw [show (fun v : α → K => b.equivFun (∑ i, f i v) j) =
    (fun v => ∑ i, b.equivFun (f i v) j) by
      funext v; simp only [map_sum, Finset.sum_apply] ]
  exact FunD.sum (A := A) (f := fun i v => b.equivFun (f i v) j) fun i => h i j

lemma VecD.mul {f g : (α → K) → E} (hf : A.VecD b f) (hg : A.VecD b g) :
    A.VecD b (fun v => f v * g v) := by
  have h : (fun v => f v * g v) = (fun v =>
      ∑ i, b.equivFun (f v) i • ∑ j, b.equivFun (g v) j • (b i * b j)) := by
    funext v
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_equivFun, ← smul_mul_assoc,
      ← Finset.sum_mul, b.sum_equivFun]
  rw [h]
  exact VecD.sum fun i => VecD.smul (hf i) (VecD.sum fun j =>
    VecD.smul (hg j) (VecD.const A b _))

lemma VecD.pow {f : (α → K) → E} (hf : A.VecD b f) (n : ℕ) :
    A.VecD b (fun v => f v ^ n) := by
  induction n with
  | zero => simpa using (VecD.const (α := α) A b 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma VecD.zero {f : (α → K) → E} (hf : A.VecD b f) : A.D {v | f v = 0} := by
  convert D.all (C := A) (fun i => FunD.eq (C := A)
    (f := fun v => b.equivFun (f v) i) (g := fun _ => (0 : K))
    (hf i) (A.const (α := α) (0 : K))) using 1
  ext v
  change f v = 0 ↔ ∀ i, b.equivFun (f v) i = 0
  constructor
  · intro he i
    simp [he]
  · intro he
    apply b.equivFun.injective
    rw [map_zero]
    exact funext he

variable (A) (b)
lemma extension_definable :
    A.D {v : Fin d ⊕ Fin d → K | aeval (b.equivFun.symm (v ∘ Sum.inl))
      (poly (v ∘ Sum.inr)) = 0} := by
  let F := fun v : Fin d ⊕ Fin d → K => b.equivFun.symm (v ∘ Sum.inl)
  have hf : A.VecD b F := by
    intro i
    simp only [F,LinearEquiv.apply_symm_apply,Function.comp_apply]
    exact A.coord (α := Fin d ⊕ Fin d) (i := Sum.inl i)
  have hpow : A.VecD b (fun v => F v ^ d) := VecD.pow (f := F) hf d
  have hsum : A.VecD b (fun v =>
      ∑ i : Fin d, v (Sum.inr i) • F v ^ i.val) :=
    VecD.sum (A := A) (f := fun i v => v (Sum.inr i) • F v ^ i.val) fun i =>
      VecD.smul (A := A) (f := fun v => v (Sum.inr i))
        (g := fun v => F v ^ i.val)
        (A.coord (Sum.inr i)) (VecD.pow (f := F) hf i.val)
  have hadd : A.VecD b (fun v =>
      F v ^ d + ∑ i : Fin d, v (Sum.inr i) • F v ^ i.val) :=
    VecD.add (f := fun v => F v ^ d)
      (g := fun v => ∑ i : Fin d, v (Sum.inr i) • F v ^ i.val) hpow hsum
  have h := VecD.zero (f := fun v =>
    F v ^ d + ∑ i : Fin d, v (Sum.inr i) • F v ^ i.val) hadd
  simpa only [poly,map_add,map_pow,aeval_X,map_sum,map_mul,aeval_C,
    Algebra.smul_def,F,Function.comp_apply] using h

lemma extension_thin :
    Thin A.D (fun x v : Fin d → K => aeval (b.equivFun.symm x) (poly v) = 0) := by
  refine ⟨fun s hs => hs.project (R := fun x v => aeval (b.equivFun.symm x) (poly v) = 0)
    (A.extension_definable b),?_⟩
  obtain ⟨f,hf⟩ := label K E d
  exact ⟨Fin (d+1),inferInstance,fun x v => f v (b.equivFun.symm x),
    fun _ _ v hx hy e => b.equivFun.symm.injective (hf v _ _ hx hy e)⟩

include A in
/-- A generic coefficient tuple splits. Outside a small set, the
characteristic polynomial of multiplication by an extension element
therefore splits too. Two such elements can have any prescribed difference. -/
lemma trivial_extension [Infinite K] (E : Type) [Field E] [Algebra K E]
    [FiniteDimensional K E] : Surjective (algebraMap K E) := by
  classical
  let n := Module.finrank K E
  let B := Module.finBasis K E
  obtain ⟨J,h⟩ := maximal_small (A.D (α := Fin n))
  let S := {v : Fin n → K | ∃ x ∈ (univ : Set (Fin n → K)), productPoly x = poly v}
  have big : Sᶜ ∈ J := large_image h (A.product_thin n) product_total A.top h.prop.proper
  let R := fun x v : Fin n → K => aeval (B.equivFun.symm x) (poly v) = 0
  have small : back R Sᶜ ∈ J := h.prop.pull (A.extension_thin B) big
  have good (x : Fin n → K) (hx : x ∉ back R Sᶜ) :
      ∃ a, algebraMap K E a = B.equivFun.symm x := by
    let z := B.equivFun.symm x
    let f := Algebra.lmul K E z
    obtain ⟨v,hv⟩ := encode f.charpoly_monic f.charpoly_natDegree
    have he : aeval z (poly v) = 0 := by rw [hv]; exact Algebra.aeval_self_charpoly_lmul z
    have mem : v ∈ S := Classical.byContradiction fun hn => hx ⟨v,hn,he⟩
    obtain ⟨y,_,hy⟩ := mem
    rw [← hy,productPoly,map_prod] at he
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp he
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hi
    exact ⟨y i,hi.symm⟩
  intro z
  have ex : ∃ x, x ∉ back R Sᶜ ∧ B.equivFun z + x ∉ back R Sᶜ := by
    by_contra! hn
    apply h.prop.proper
    refine h.prop.down ?_ (h.prop.join small (shift_small h.prop (B.equivFun z) small))
    intro x _
    exact or_iff_not_imp_left.mpr (hn x)
  obtain ⟨x,hx,hy⟩ := ex
  obtain ⟨a,ha⟩ := good _ hx
  obtain ⟨b',hb⟩ := good _ hy
  exact ⟨b'-a,by rw [map_sub,hb,ha,map_add,LinearEquiv.symm_apply_apply,add_sub_cancel_right]⟩

end Chart
end
end Macintyre

theorem OMA.solution : OMA.R_mo_113813_R1.H4 := by
  classical
  intro K field inf L M st i p n sub hk add mul
  let A : Macintyre.Chart K L M := ⟨i,p,n,sub,hk,add,mul⟩
  apply IsAlgClosed.of_exists_root K
  intro f hf ir
  let : Fact (Irreducible f) := ⟨ir⟩
  let : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  obtain ⟨a,ha⟩ := A.trivial_extension (AdjoinRoot f) (AdjoinRoot.root f)
  refine ⟨a,Polynomial.isRoot_of_aeval_algebraMap_eq_zero
    (S := AdjoinRoot f) ?_⟩
  rw [ha,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
