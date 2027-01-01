import OMAStatements.S_mo_422159_c2

namespace OMA.S_mo_422159_c2
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open Atom
variable {L : FirstOrder.Language.{0,0}} {T : L.Theory} {φ : L.Sentence}

def Respects (T : L.Theory) (φ : L.Sentence) (v : Atom L → Prop) : Prop :=
  ∀ {p q}, Initial T φ p q → (∀ a ∈ p, v a) → ∃ a ∈ q, v a

/- 在任意反模型里解释所有记号。全称公式为假时取一个使其失败的元素。 -/
section Soundness
variable (M : Type) [Nonempty M] [L.Structure M]

noncomputable def value : Ground L → M
  | .seed => Classical.arbitrary M
  | .app f x => funMap f (fun i => value (x i))
  | .wit p x => Classical.epsilon (fun z : M =>
      ¬ p.Realize default (Fin.snoc (fun i => value (x i)) z))

def meaning : Atom L → Prop
  | .eq s t => value M s = value M t
  | .rel r x => RelMap r (value M ∘ x)
  | .atF p x => p.Realize default (value M ∘ x)

theorem mapGround {k} (x : Fin k → Ground L) (t : L.Term (Empty ⊕ Fin k)) :
    value M (ground x t) = t.realize (Sum.elim default (value M ∘ x)) := by
  induction t with
  | var i => cases i with
    | inl i => exact i.elim
    | inr i => rfl
  | func f ts ih => simp only [ground, value, Term.realize, ih]

theorem meaningTag (p : L.Sentence) : meaning M (tag p) ↔ M ⊨ p := by
  simp only [tag, meaning, Sentence.Realize, Formula.Realize]
  rw [Unique.eq_default (value M ∘ Fin.elim0 : Fin 0 → M)]

theorem meaning_respects (hT : M ⊨ T) (hf : ¬ M ⊨ φ) :
    Respects T φ (meaning M) := by
  intro p q rule
  cases rule with
  | ident => simp
  | given h => simpa [meaningTag] using (T.model_iff.mp hT _ h)
  | deny => simp [meaningTag, hf]
  | refl => simp [meaning]
  | sym => simp [meaning, eq_comm]
  | trans => simp [meaning]; exact fun h₁ h₂ => h₁.trans h₂
  | fn f x y =>
    simp [List.mem_ofFn, meaning, value]
    intro h
    exact congrArg (funMap f) (funext h)
  | pred r x y =>
    simp [List.mem_ofFn, meaning]
    intro hr h
    rwa [show value M ∘ y = value M ∘ x from (funext h).symm]
  | bot => simp [meaning, BoundedFormula.Realize]
  | eqL | eqR => simp [meaning, BoundedFormula.Realize, mapGround]
  | relL | relR => simp [meaning, BoundedFormula.Realize, Function.comp_def, mapGround]
  | mp | vac | cons =>
    simp [meaning, BoundedFormula.Realize]
    <;> tauto
  | inst x p s =>
    simp [meaning, BoundedFormula.Realize, Fin.comp_snoc]
    exact fun h => h (value M s)
  | witness x p =>
    simp [meaning, BoundedFormula.Realize, Fin.comp_snoc]
    intro h
    by_contra h'
    exact Classical.epsilon_spec (not_forall.mp h') h

theorem sound (hT : M ⊨ T) (h : Provable T φ) : M ⊨ φ := by
  by_contra hf
  have hv : Respects T φ (meaning M) := meaning_respects M hT hf
  have aux : ∀ {Γ Δ}, Closed T φ Γ Δ → (∀ a ∈ Γ, meaning M a) →
      (∀ a ∈ Δ, ¬ meaning M a) → False := by
    intro Γ Δ d
    induction d with
    | leaf r left right =>
      intro pos neg
      obtain ⟨a, ha, va⟩ := hv r (fun b hb => pos b (left b hb))
      exact neg a (right a ha) va
    | split a _ _ hy hn =>
      intro pos neg
      by_cases ha : meaning M a
      · exact hy (Set.forall_mem_insert.mpr ⟨ha, pos⟩) neg
      · exact hn pos (Set.forall_mem_insert.mpr ⟨ha, neg⟩)
  exact aux h (by simp) (by simp)
end Soundness

/- 无反驳时，有限次尝试总能留下一个未闭合的分支。 -/
theorem walk_open (h : ¬ Provable T φ) (l : List (Atom L)) :
    ¬ Closed T φ (walk T φ l).1 (walk T φ l).2 := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [walk]
    split
    · exact fun hn => ih (.split a (by assumption) hn)
    · assumption

theorem walk_total (T : L.Theory) (φ : L.Sentence) (a : Atom L)
    (l : List (Atom L)) (ha : a ∈ l) :
    a ∈ (walk T φ l).1 ∨ a ∈ (walk T φ l).2 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [walk]
    split <;> simp only [Set.mem_insert_iff] <;> rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr (Or.inl rfl)
    · exact (ih ha).imp_right Or.inr
    · exact Or.inl (Or.inl rfl)
    · exact (ih ha).imp_left Or.inr

theorem diagram_respects (h : ¬ Provable T φ) : Respects T φ (diagram T φ) := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset (Atom L)))
  have neg (a : Atom L) (ha : ¬ diagram T φ a) :
      ∀ᶠ s : Finset (Atom L) in U, a ∈ (walk T φ s.toList).2 := by
    have hm : ∀ᶠ s : Finset (Atom L) in U, {a} ≤ s :=
      (eventually_ge_atTop {a}).filter_mono (Ultrafilter.of_le _)
    have hn : ∀ᶠ s : Finset (Atom L) in U, a ∉ (walk T φ s.toList).1 :=
      Ultrafilter.eventually_not.mpr ha
    filter_upwards [hm, hn] with s hs hns
    exact (walk_total T φ a s.toList (Finset.mem_toList.mpr (hs (Finset.mem_singleton_self a)))).resolve_left hns
  intro p q r hp
  by_contra hq
  have hpos : ∀ᶠ s : Finset (Atom L) in U, ∀ a ∈ p, a ∈ (walk T φ s.toList).1 :=
    (eventually_all_finite p.finite_toSet).mpr hp
  have hneg : ∀ᶠ s : Finset (Atom L) in U, ∀ a ∈ q, a ∈ (walk T φ s.toList).2 :=
    (eventually_all_finite q.finite_toSet).mpr
      (fun a ha => neg a (fun va => hq ⟨a, ha, va⟩))
  obtain ⟨s, hs, hs'⟩ := (hpos.and hneg).exists
  exact walk_open h s.toList (.leaf r hs hs')

/- 由相继式逐条恢复等号同余及真值条件。 -/
namespace Respects
variable {v : Atom L → Prop} (h : Respects T φ v)
include h

theorem unit {p : List (Atom L)} {a : Atom L} (r : Initial T φ p [a]) :
    (∀ b ∈ p, v b) → v a := by
  simpa using h r

def congruence : Setoid (Ground L) where
  r t u := v (.eq t u)
  iseqv := by
    constructor
    · intro t
      exact h.unit (.refl t) (by simp)
    · intro t u
      simpa using h.unit (.sym t u)
    · intro t u w
      simpa using h.unit (.trans t u w)

theorem rel_congr {k} (r : L.Relations k) (x y : Fin k → Ground L)
    (he : ∀ i, v (.eq (x i) (y i))) : v (.rel r x) → v (.rel r y) := by
  simpa [List.mem_ofFn, he] using h.unit (.pred r x y)

abbrev pre : L.Prestructure h.congruence where
  toStructure := { funMap := fun f x => .app f x, RelMap := fun r x => v (.rel r x) }
  fun_equiv := by
    intro k f x y he
    apply h.unit (.fn f x y)
    simp only [List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact he i
  rel_equiv := by
    intro k r x y he
    exact propext ⟨h.rel_congr r x y he,
      h.rel_congr r y x (fun i => h.congruence.symm (he i))⟩

theorem impl {k} (x : Fin k → Ground L) (p q : L.BoundedFormula Empty k) :
    v (.atF (.imp p q) x) ↔ (v (.atF p x) → v (.atF q x)) := by
  have mp : v (.atF (.imp p q) x) → v (.atF p x) → v (.atF q x) := by
    simpa using h.unit (.mp x p q)
  have right : v (.atF q x) → v (.atF (.imp p q) x) := by
    simpa using h.unit (.cons x p q)
  have either : v (.atF p x) ∨ v (.atF (.imp p q) x) := by
    simpa using h (.vac x p q)
  exact ⟨mp, fun f => either.elim (fun hp => right (f hp)) id⟩

theorem univ {k} (x : Fin k → Ground L) (p : L.BoundedFormula Empty (k + 1)) :
    v (.atF (.all p) x) ↔ ∀ t : Ground L, v (.atF p (Fin.snoc x t)) := by
  constructor
  · intro hp t
    exact h.unit (.inst x p t) (by simpa using hp)
  · intro hp
    exact h.unit (.witness x p) (by simpa using hp (.wit p x))

theorem realizeTerm {k} (x : Fin k → Ground L) (t : L.Term (Empty ⊕ Fin k)) :
    letI := h.pre
    t.realize (Sum.elim default (fun i => (⟦x i⟧ : Quotient h.congruence))) =
      ⟦ground x t⟧ := by
  let _ := h.pre
  induction t with
  | var i => cases i with
    | inl i => exact i.elim
    | inr i => rfl
  | func f ts ih =>
    simp only [Term.realize, ground, ih]
    exact funMap_quotient_mk' h.congruence f (fun i => ground x (ts i))

/- 真值引理的全称量词情形用到每个商元素都有代表项。 -/
theorem truth {k} (p : L.BoundedFormula Empty k) (x : Fin k → Ground L) :
    letI := h.pre
    p.Realize default (fun i => (⟦x i⟧ : Quotient h.congruence)) ↔ v (.atF p x) := by
  let _ := h.pre
  induction p with
  | falsum =>
    have hf : ¬ v (.atF .falsum x) := by simpa using h (.bot x)
    simp [BoundedFormula.Realize, hf]
  | equal s t =>
    simp only [BoundedFormula.Realize, h.realizeTerm, Quotient.eq]
    change v (.eq (ground x s) (ground x t)) ↔ _
    constructor
    · simpa using h.unit (.eqR x s t)
    · simpa using h.unit (.eqL x s t)
  | rel r ts =>
    simp only [BoundedFormula.Realize, h.realizeTerm]
    rw [relMap_quotient_mk' h.congruence r (fun i => ground x (ts i))]
    change v (.rel r (fun i => ground x (ts i))) ↔ _
    constructor
    · simpa using h.unit (.relR x r ts)
    · simpa using h.unit (.relL x r ts)
  | imp p q ihp ihq =>
    simp only [BoundedFormula.Realize, ihp, ihq, h.impl]
  | all p ih =>
    rw [h.univ]
    change (∀ a : Quotient h.congruence, p.Realize default
      (Fin.snoc (fun i => (⟦x i⟧ : Quotient h.congruence)) a)) ↔ _
    rw [Quotient.forall]
    apply forall_congr'
    intro t
    have e : (fun i => (⟦(Fin.snoc x t : _ → Ground L) i⟧ : Quotient h.congruence)) =
        Fin.snoc (fun i => (⟦x i⟧ : Quotient h.congruence)) ⟦t⟧ :=
      Fin.comp_snoc (Quotient.mk h.congruence) _ _
    rw [← e]
    exact ih _

theorem sentence (ψ : L.Sentence) :
    letI := h.pre
    Quotient h.congruence ⊨ ψ ↔ v (tag ψ) := by
  let _ := h.pre
  simpa only [Sentence.Realize, Formula.Realize, tag,
    Unique.eq_default (fun i => (⟦Fin.elim0 i⟧ : Quotient h.congruence))] using
    h.truth ψ Fin.elim0

theorem model :
    letI := h.pre
    (Quotient h.congruence ⊨ T) ∧ ¬ Quotient h.congruence ⊨ φ := by
  let _ := h.pre
  constructor
  · exact ⟨fun ψ hψ => (h.sentence ψ).mpr (h.unit (.given hψ) (by simp))⟩
  · rw [h.sentence]
    simpa using h .deny
end Respects

/- 在第 n 个坐标上，选择可实现且长度不超过 n 的最长初段。
每个固定要求最终都在这个初段里。 -/
theorem diagonal {M : Type} [Nonempty M] (D : Ultrafilter ℕ) (hd : D.toFilter ≤ atTop)
    (r : ℕ → ℕ → M → Prop) (h : ∀ k : ℕ, ∀ᶠ n in D, ∃ y, ∀ i < k, r n i y) :
    ∃ f : ℕ → M, ∀ i, ∀ᶠ n in D, r n i (f n) := by
  classical
  let ok (n k : ℕ) := ∃ y, ∀ i < k, r n i y
  let bound (n : ℕ) := Nat.findGreatest (ok n) n
  have e (n : ℕ) : ∃ y, ∀ i < bound n, r n i y :=
    Nat.findGreatest_spec (P := ok n) (Nat.zero_le n)
      ⟨Classical.arbitrary M, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  choose f hf using e
  refine ⟨f, fun i => ?_⟩
  filter_upwards [h (i+1), (eventually_ge_atTop (i+1)).filter_mono hd] with n hn hle
  exact hf n i (Nat.le_findGreatest (P := ok n) hle hn)

section Ultrapower
variable (M : Type) [Nonempty M] [L.Structure M] (D : Ultrafilter ℕ)

theorem saturated (hd : D.toFilter ≤ atTop) : CountablySaturated L (Power D M) := by
  intro p b hp
  have rep (z : Power D M) : ∃ g : ℕ → M, (g : Power D M) = z :=
    Quotient.exists_rep z
  choose B hB using fun j => rep (b j)
  let r (n i : ℕ) (y : M) := (p i).Realize (fun j => j.elim y (fun k => B k n))
  have transfer (i : ℕ) (g : ℕ → M) :
      (p i).Realize (fun j => j.elim (g : Power D M) b) ↔ ∀ᶠ n in D, r n i (g n) := by
    let a : Option ℕ → ℕ → M := fun j => j.elim g B
    have e : (fun j : Option ℕ => j.elim (g : Power D M) b) =
        (fun j => (a j : Power D M)) := by
      funext j
      cases j with
      | none => rfl
      | some k => exact (hB k).symm
    rw [e, Ultraproduct.realize_formula_cast]
    apply eventually_congr
    exact Eventually.of_forall fun n => by
      have he : (fun j => a j n) = (fun j : Option ℕ => j.elim (g n) (fun k => B k n)) := by
        funext j
        cases j <;> rfl
      rw [he]
  have init (k : ℕ) : ∀ᶠ n in D, ∃ y, ∀ i < k, r n i y := by
    obtain ⟨z, hz⟩ := hp k
    obtain ⟨g, rfl⟩ := rep z
    have he : ∀ᶠ n in D, ∀ i ∈ Set.Iio k, r n i (g n) :=
      (eventually_all_finite (Set.finite_Iio k)).mpr
        (fun i hi => (transfer i g).mp (hz i hi))
    exact he.mono (fun n hn => ⟨g n, hn⟩)
  obtain ⟨f, hf⟩ := diagonal D hd r init
  exact ⟨(f : Power D M), fun i => (transfer i f).mpr (hf i)⟩

theorem power_sentence (ψ : L.Sentence) : Power D M ⊨ ψ ↔ M ⊨ ψ := by
  rw [Ultraproduct.sentence_realize]
  exact eventually_const

theorem power_countermodel (hd : D.toFilter ≤ atTop) (hT : M ⊨ T) (hf : ¬ M ⊨ φ) :
    (Power D M ⊨ T) ∧ ¬ (Power D M ⊨ φ) ∧ CountablySaturated L (Power D M) :=
  ⟨⟨fun ψ hψ => (power_sentence M D ψ).mpr (hT.realize_of_mem ψ hψ)⟩,
    fun h => hf ((power_sentence M D φ).mp h), saturated M D hd⟩

end Ultrapower

/- 在预期模型的超幂内构造反模型。先证明无量词公式的有限要求
可从全称理论的模型转移到原结构。 -/
section Universal
variable {I M A : Type} [L.Structure I] [L.Structure M]

theorem closeAll {k} {p : L.BoundedFormula Empty k} (hp : p.IsUniversal) :
    p.alls.IsUniversal := by
  induction k with
  | zero => exact hp
  | succ k ih => exact ih hp.all

theorem restrictQF [DecidableEq A] {B : Type} {k} {p : L.BoundedFormula A k}
    (hp : p.IsQF) (f : p.freeVarFinset → B) : (p.restrictFreeVar f).IsQF := by
  induction hp with
  | falsum => exact .falsum
  | of_isAtomic ha =>
    cases ha with
    | equal => exact .of_isAtomic (.equal _ _)
    | rel => exact .of_isAtomic (.rel _ _)
  | imp _ _ h₁ h₂ =>
    rw [BoundedFormula.restrictFreeVar]
    exact .imp (h₁ _) (h₂ _)

theorem transferFin (hu : M ⊨ universalPart L I) {k} {p : L.Formula (Fin k)}
    (hp : p.IsQF) {x : Fin k → M} (hx : p.Realize x) : ∃ y : Fin k → I, p.Realize y := by
  let q : L.BoundedFormula Empty k := BoundedFormula.relabel Sum.inr p.not
  have hq : q.alls.IsUniversal := closeAll (hp.not.relabel Sum.inr).isUniversal
  by_contra hn
  have hi : I ⊨ q.alls := by
    apply BoundedFormula.realize_alls.mpr
    intro y
    exact Formula.realize_relabel_sumInr p.not |>.mpr (fun hy => hn ⟨y, hy⟩)
  have hm : M ⊨ q.alls := hu.realize_of_mem _ ⟨hq, hi⟩
  exact (Formula.realize_relabel_sumInr p.not).mp
    (BoundedFormula.realize_alls.mp hm x) hx

theorem transferQF [Nonempty I] (hu : M ⊨ universalPart L I) {p : L.Formula A}
    (hp : p.IsQF) {x : A → M} (hx : p.Realize x) : ∃ y : A → I, p.Realize y := by
  classical
  let e := Fintype.equivFin p.freeVarFinset
  let q : L.Formula (Fin (Fintype.card p.freeVarFinset)) := p.restrictFreeVar e
  have hq : q.Realize (fun i => x (e.symm i)) :=
    (BoundedFormula.realize_restrictFreeVar (φ := p) (f := e)
      (v := fun i => x (e.symm i)) x (by simp)).mpr hx
  obtain ⟨y, hy⟩ := transferFin hu (restrictQF hp e) hq
  let z (a : A) := if h : a ∈ p.freeVarFinset then y (e ⟨a, h⟩) else Classical.arbitrary I
  refine ⟨z, (BoundedFormula.realize_restrictFreeVar (φ := p) (f := e) (v := y) z ?_).mp hy⟩
  intro a
  simp [z, a.property]

def diagramFilter (L : FirstOrder.Language.{0,0}) (I : Type) {M A : Type}
    [L.Structure I] [L.Structure M] (x : A → M) : Filter (A → I) where
  sets := {s | ∃ p : L.Formula A, p.IsQF ∧ p.Realize x ∧ ∀ y : A → I, p.Realize y → y ∈ s}
  univ_sets := ⟨⊤, .top, by simp, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨p, hp, hx, hs⟩ hst
    exact ⟨p, hp, hx, fun y hy => hst (hs y hy)⟩
  inter_sets := by
    rintro s t ⟨p, hp, hx, hs⟩ ⟨q, hq, hx', ht⟩
    exact ⟨p ⊓ q, hp.inf hq, Formula.realize_inf.mpr ⟨hx, hx'⟩,
      fun y hy => ⟨hs y (Formula.realize_inf.mp hy).1, ht y (Formula.realize_inf.mp hy).2⟩⟩

theorem properDiagram [Nonempty I] (hu : M ⊨ universalPart L I) (x : A → M) :
    (diagramFilter L I x).NeBot := by
  constructor
  intro hb
  have he : ∅ ∈ diagramFilter L I x := by rw [hb]; exact mem_bot
  obtain ⟨p, hq, hx, hs⟩ := he
  obtain ⟨y, hy⟩ := transferQF hu hq hx
  exact hs y hy

/- 任何延拓该滤子的超滤都使坐标投影与原来的命名元素有相同的无量词图。 -/
theorem coordTransfer [Nonempty I] (x : Ground L → M) (U : Ultrafilter (Ground L → I))
    (hu : U.toFilter ≤ diagramFilter L I x) (p : L.Formula (Ground L)) (hp : p.IsQF) :
    p.Realize (coord U) ↔ p.Realize x := by
  have e : p.Realize (coord U) ↔ ∀ᶠ y : Ground L → I in U, p.Realize y :=
    Ultraproduct.realize_formula_cast (M := fun _ => I) (u := U) p
      (fun t (y : Ground L → I) => y t)
  rw [e]
  constructor
  · intro hr
    by_contra hn
    have neg : ∀ᶠ y : Ground L → I in U, ¬ p.Realize y :=
      hu (show {y : Ground L → I | ¬ p.Realize y} ∈ diagramFilter L I x from
        ⟨p.not, hp.not, hn, fun _ h => h⟩)
    exact Ultrafilter.eventually_not.mp neg hr
  · intro hx
    exact hu (show {y : Ground L → I | p.Realize y} ∈ diagramFilter L I x from
      ⟨p, hp, hx, fun _ h => h⟩)

theorem coordinateEmbedding [Nonempty I] (x : Ground L → M) (hx : Function.Surjective x)
    (U : Ultrafilter (Ground L → I)) (hu : U.toFilter ≤ diagramFilter L I x) :
    ∃ e : M ↪[L] Ambient U, (e.toHom.range : Set (Ambient U)) = Set.range (coord U) := by
  choose t ht using hx
  let f := coord U ∘ t
  have same (a b : Ground L) : coord U a = coord U b ↔ x a = x b := by
    simpa using coordTransfer x U hu (Term.equal (.var a) (.var b)) (.of_isAtomic (.equal _ _))
  have inj : Function.Injective f := by
    intro a b hab
    simpa only [ht] using (same (t a) (t b)).mp hab
  have hf {k} (g : L.Functions k) (y : Fin k → M) :
      f (funMap g y) = funMap g (f ∘ y) := by
    have h := coordTransfer x U hu (Term.equal (.var (t (funMap g y)))
      (.func g (fun i => .var (t (y i))))) (.of_isAtomic (.equal _ _))
    simp only [Formula.realize_equal, Term.realize_var, Term.realize_func, ht] at h
    exact h.mpr trivial
  have hr {k} (r : L.Relations k) (y : Fin k → M) : RelMap r (f ∘ y) ↔ RelMap r y := by
    have h := coordTransfer x U hu (r.formula (fun i => .var (t (y i))))
      (.of_isAtomic (.rel _ _))
    simp only [Formula.realize_rel, Term.realize_var, ht] at h
    exact h
  let e : M ↪[L] Ambient U := ⟨⟨f, inj⟩, hf, hr⟩
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨t a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨x a, (same (t (x a)) a).mpr (ht _)⟩

theorem inside_iff [Nonempty I] :
    ¬ Provable (T ∪ universalPart L I) φ ↔ InsidePower T φ I := by
  constructor
  · intro hn
    have h : Respects (T ∪ universalPart L I) φ (diagram (T ∪ universalPart L I) φ) :=
      diagram_respects hn
    let _ := h.pre
    obtain ⟨hT, hu⟩ := Theory.model_union_iff.mp h.model.1
    let x := Quotient.mk h.congruence
    let _ := properDiagram hu x
    let U := Ultrafilter.of (diagramFilter L I x)
    obtain ⟨e, he⟩ := coordinateEmbedding x Quotient.exists_rep U (Ultrafilter.of_le _)
    have sent (ψ : L.Sentence) : Quotient h.congruence ⊨ ψ ↔ e.toHom.range ⊨ ψ :=
      StrongHomClass.realize_sentence e.equivRange ψ
    exact ⟨U, e.toHom.range, he, ⟨e.equivRange (x .seed)⟩,
      ⟨fun ψ hψ => (sent ψ).mp (hT.realize_of_mem ψ hψ)⟩,
      fun hf => h.model.2 ((sent φ).mpr hf)⟩
  · rintro ⟨U, S, _, hne, hT, hf⟩ d
    have hall : Ambient U ⊨ universalPart L I := by
      constructor
      intro ψ hψ
      rw [Ultraproduct.sentence_realize]
      exact Eventually.of_forall (fun _ => hψ.2)
    have uni : (universalPart L I).IsUniversal := ⟨fun _ hψ => hψ.1⟩
    have hs : S ⊨ universalPart L I := Theory.IsUniversal.models_of_embedding S.subtype
    exact hf (sound S (hT.union hs) d)

end Universal

end OMA.S_mo_422159_c2

open OMA.S_mo_422159_c2 FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_422159_c2.main := by
  intro L T φ
  constructor
  · intro I _ _ hT hp
    exact ⟨fun d => sound I hT d hp, inside_iff⟩
  constructor
  · intro hn
    have h : Respects T φ (diagram T φ) := diagram_respects hn
    let _ := h.pre
    let _ : Nonempty (Quotient h.congruence) := ⟨⟦Ground.seed⟧⟩
    refine ⟨h.congruence, inferInstance, fun _ _ => Iff.rfl, ?_, ?_,
      h.model.1, h.model.2, ?_⟩
    · exact fun f x => funMap_quotient_mk' h.congruence f x
    · exact fun r x => relMap_quotient_mk' h.congruence r x
    · exact fun D hd => power_countermodel _ D hd h.model.1 h.model.2
  · rintro ⟨s, inst, _, _, _, hT, hf, _⟩ d
    let _ : Nonempty (Quotient s) := ⟨⟦Ground.seed⟧⟩
    exact hf (sound _ hT d)

