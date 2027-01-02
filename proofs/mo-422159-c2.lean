import OMAStatements.S_mo_422159_c2

namespace OMA.S_mo_422159_c2
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open Atom
variable {L : FirstOrder.Language.{0,0}} {T : L.Theory} {φ : L.Sentence}

def Respects (T : L.Theory) (φ : L.Sentence) (v : Atom L → Prop) : Prop :=
  ∀ {p q}, Initial T φ p q → (∀ a ∈ p, v a) → ∃ a ∈ q, v a

/- 项的解释：任何与函数记号交换的 g 都把实例化项送到项的值。 -/
theorem mapGround {N} [L.Structure N] (g : Ground L → N)
    (hg : ∀ {n} (f : L.Functions n) y, funMap f (fun i => g (y i)) = g (.app f y))
    {k} (x : Fin k → Ground L) (t : L.Term (Empty ⊕ Fin k)) :
    t.realize (Sum.elim default fun i => g (x i)) = g (ground x t) := by
  induction t with
  | var i => obtain i | i := i; exacts [i.elim, rfl]
  | func f ts ih => simp only [Term.realize, ground, ih]; exact hg ..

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

theorem meaningTag (p : L.Sentence) : meaning M (tag p) ↔ M ⊨ p :=
  iff_of_eq (congrArg (BoundedFormula.Realize p default) (Subsingleton.elim _ _))

theorem meaning_respects (hT : M ⊨ T) (hf : ¬ M ⊨ φ) :
    Respects T φ (meaning M) := by
  intro p q rule
  cases rule
  case given h => simpa [meaningTag] using T.model_iff.mp hT _ h
  case deny => simp [meaningTag, hf]
  case fn f x y =>
    simp [meaning, value]
    exact fun h => congrArg _ (funext h)
  case pred r x y =>
    simp [meaning, Function.comp_def]
    exact fun a h => funext h ▸ a
  case inst x p s =>
    simp [meaning, BoundedFormula.Realize, Fin.comp_snoc]
    exact fun h => h _
  case witness x p =>
    simp [meaning, BoundedFormula.Realize, Fin.comp_snoc]
    exact fun h => not_not.mp fun a => Classical.epsilon_spec (not_forall.mp a) h
  all_goals simp [meaning, BoundedFormula.Realize, Function.comp_def, mapGround (value M) fun _ _ => rfl]
  all_goals first | tauto | exact Eq.trans

theorem sound (hT : M ⊨ T) (h : Provable T φ) : M ⊨ φ := by
  by_contra hf
  have aux {Γ Δ} (d : Closed T φ Γ Δ) (pos : ∀ a ∈ Γ, meaning M a)
      (neg : ∀ a ∈ Δ, ¬ meaning M a) : False := by
    induction d with
    | leaf r left right =>
      obtain ⟨a, ha, va⟩ := meaning_respects M hT hf r fun b hb => pos b (left b hb)
      exact neg a (right a ha) va
    | split a _ _ hy hn =>
      by_cases ha : meaning M a
      exacts [hy (by simpa [ha]) neg, hn pos (by simpa [ha])]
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
    exacts [fun hn => ih (.split a ‹_› hn), ‹_›]

theorem diagram_respects (h : ¬ Provable T φ) : Respects T φ (diagram T φ) := by
  classical
  intro p q r hp
  by_contra! hq
  let U := Ultrafilter.of (atTop : Filter (Finset (Atom L)))
  have neg a (ha : a ∈ q) : ∀ᶠ s : Finset (Atom L) in U, a ∈ (walk T φ s.toList).2 := by
    have total l (m : a ∈ l) : a ∈ (walk T φ l).1 ∨ a ∈ (walk T φ l).2 := by
      induction l <;> grind [walk]
    filter_upwards [(eventually_ge_atTop {a}).filter_mono (Ultrafilter.of_le _),
      Ultrafilter.eventually_not.mpr (hq a ha)] with s hs hns
    exact (total s.toList (by simpa using hs)).resolve_left hns
  obtain ⟨s, hs, hs'⟩ := (((eventually_all_finite p.finite_toSet).mpr hp).and
    ((eventually_all_finite q.finite_toSet).mpr neg)).exists
  exact walk_open h s.toList (.leaf r hs hs')

/- 由相继式逐条恢复等号同余及真值条件。 -/
namespace Respects
variable {v : Atom L → Prop} (h : Respects T φ v)
include h

theorem unit {p a} (r : Initial T φ p [a]) : (∀ b ∈ p, v b) → v a := by
  simpa using h r

theorem one {a b} (r : Initial T φ [a] [b]) : v a → v b := by
  simpa using h r

def congruence : Setoid (Ground L) :=
  ⟨fun t u => v (.eq t u), fun t => h.unit (.refl t) (by simp), h.one (.sym _ _),
    fun {t u w} => by simpa using h.unit (.trans t u w)⟩

abbrev pre : L.Prestructure h.congruence where
  toStructure := ⟨.app, fun r x => v (.rel r x)⟩
  fun_equiv x y he := h.unit (.fn _ x y) (List.forall_mem_ofFn_iff.mpr he)
  rel_equiv x y he :=
    propext ⟨fun a => h.unit (.pred _ x y) (by simp; exact ⟨a, he⟩),
      fun a => h.unit (.pred _ y x) (by simp; exact ⟨a, fun i => h.congruence.symm (he i)⟩)⟩

/- 真值引理的全称量词情形用到每个商元素都有代表项。 -/
theorem truth {k} (p : L.BoundedFormula Empty k) (x : Fin k → Ground L) :
    letI := h.pre
    p.Realize default (fun i => (⟦x i⟧ : Quotient h.congruence)) ↔ v (.atF p x) := by
  let _ := h.pre
  induction p <;> simp only [BoundedFormula.Realize,
    mapGround (Quotient.mk h.congruence) (funMap_quotient_mk' _)]
  case falsum => exact iff_of_false id (by simpa using h (.bot x))
  case equal s t => exact Quotient.eq.trans ⟨h.one (.eqR x s t), h.one (.eqL x s t)⟩
  case rel r ts =>
    exact (relMap_quotient_mk' _ r _).trans ⟨h.one (.relR x r ts), h.one (.relL x r ts)⟩
  case imp p q ihp ihq =>
    simp only [ihp, ihq]
    refine ⟨fun f => ?_, fun a b => h.unit (.mp x p q) (by simp [a, b])⟩
    by_cases a : v (.atF p x)
    exacts [h.one (.cons x p q) (f a), by simpa [a] using h (.vac x p q)]
  case all p ih =>
    have e t : p.Realize default (Fin.snoc (fun i => (⟦x i⟧ : Quotient h.congruence)) ⟦t⟧) ↔
        v (.atF p (Fin.snoc x t)) :=
      (iff_of_eq (congrArg (p.Realize default) (Fin.comp_snoc (Quotient.mk h.congruence) x t).symm)).trans (ih _)
    rw [Quotient.forall, forall_congr' e]
    exact ⟨fun a => h.one (.witness x p) (a _), fun a t => h.one (.inst x p t) a⟩

theorem model :
    letI := h.pre
    (Quotient h.congruence ⊨ T) ∧ ¬ Quotient h.congruence ⊨ φ := by
  let _ := h.pre
  have s (ψ : L.Sentence) : Quotient h.congruence ⊨ ψ ↔ v (tag ψ) :=
    (iff_of_eq (congrArg (BoundedFormula.Realize ψ default) (Subsingleton.elim _ _))).trans (h.truth ψ _)
  exact ⟨⟨fun ψ hψ => (s ψ).mpr (h.unit (.given hψ) (by simp))⟩, (s φ).not.mpr (by simpa using h .deny)⟩
end Respects

/- 反模型的超幂。第 n 个坐标上选可实现且长度不超过 n 的最长初段。 -/
section Ultrapower
variable (M : Type) [Nonempty M] [L.Structure M] (D : Ultrafilter ℕ)

theorem saturated (hd : D.toFilter ≤ atTop) : CountablySaturated L (Power D M) := by
  classical
  intro p b hp
  choose B hB using fun j => Quotient.exists_rep (b j)
  let r n i y := (p i).Realize (Option.elim · y (B · n))
  have transfer i (g : ℕ → M) : (p i).Realize (Option.elim · (g : Power D M) b) ↔
      ∀ᶠ n in D, r n i (g n) := by
    rw [show (Option.elim · (g : Power D M) b) = fun j => ((Option.elim j g B : ℕ → M) : Power D M) by
      ext (_|k); exacts [rfl, (hB k).symm], Ultraproduct.realize_formula_cast]
    exact eventually_congr (.of_forall fun n => iff_of_eq (congrArg _ (by ext (_|_) <;> rfl)))
  let ok n k := ∃ y, ∀ i < k, r n i y
  have e n : ok n (Nat.findGreatest (ok n) n) :=
    Nat.findGreatest_spec (Nat.zero_le n) ⟨Classical.arbitrary M, by simp⟩
  choose f hf using e
  refine ⟨(f : Power D M), fun i => (transfer i f).mpr ?_⟩
  obtain ⟨z, hz⟩ := hp (i+1)
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  have : ∀ᶠ n in D, ok n (i+1) :=
    ((eventually_all_finite (Set.finite_Iio (i+1))).mpr fun j hj => (transfer j g).mp (hz j hj)).mono
      fun n hn => ⟨g n, hn⟩
  filter_upwards [this, (eventually_ge_atTop (i+1)).filter_mono hd] with n hn hle
  exact hf n i (Nat.le_findGreatest hle hn)

theorem power_countermodel (hd : D.toFilter ≤ atTop) (hT : M ⊨ T) (hf : ¬ M ⊨ φ) :
    (Power D M ⊨ T) ∧ ¬ (Power D M ⊨ φ) ∧ CountablySaturated L (Power D M) :=
  have s (ψ : L.Sentence) : Power D M ⊨ ψ ↔ M ⊨ ψ :=
    (Ultraproduct.sentence_realize ψ).trans eventually_const
  ⟨⟨fun ψ hψ => (s ψ).mpr (hT.realize_of_mem ψ hψ)⟩, (s φ).not.mpr hf, saturated M D hd⟩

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
  | of_isAtomic ha => cases ha <;> constructor <;> constructor
  | imp _ _ h₁ h₂ => exact (h₁ _).imp (h₂ _)

theorem transferQF [Nonempty I] (hu : M ⊨ universalPart L I) {p : L.Formula A}
    (hp : p.IsQF) {x : A → M} (hx : p.Realize x) : ∃ y : A → I, p.Realize y := by
  classical
  let e := Fintype.equivFin p.freeVarFinset
  by_contra! hn
  have := hu.realize_of_mem (BoundedFormula.relabel Sum.inr (p.restrictFreeVar e).not).alls
    ⟨closeAll ((restrictQF hp e).not.relabel _).isUniversal, BoundedFormula.realize_alls.mpr fun y =>
      (Formula.realize_relabel_sumInr _).mpr fun h => hn _ ((BoundedFormula.realize_restrictFreeVar
        (fun a => if h : a ∈ p.freeVarFinset then y (e ⟨a, h⟩) else Classical.arbitrary I)
        fun a => by simp).mp h)⟩
  exact (Formula.realize_relabel_sumInr _).mp (BoundedFormula.realize_alls.mp this fun i => x (e.symm i))
    ((BoundedFormula.realize_restrictFreeVar x fun a => by simp).mpr hx)

theorem inside_iff [Nonempty I] :
    ¬ Provable (T ∪ universalPart L I) φ ↔ InsidePower T φ I := by
  constructor
  · intro hn
    have h := @diagram_respects _ _ _ hn
    let _ := h.pre
    obtain ⟨hT, hu⟩ := Theory.model_union_iff.mp h.model.1
    let x := Quotient.mk h.congruence
    let F : Filter (Ground L → I) := ⨅ p : {p : L.Formula (Ground L) // p.IsQF ∧ p.Realize x},
      𝓟 {y | p.1.Realize y}
    have : Nonempty {p : L.Formula (Ground L) // p.IsQF ∧ p.Realize x} := ⟨⟨⊤, .top, by simp⟩⟩
    have : F.NeBot := iInf_neBot_of_directed' (fun p q =>
      ⟨⟨p.1 ⊓ q.1, p.2.1.inf q.2.1, Formula.realize_inf.mpr ⟨p.2.2, q.2.2⟩⟩,
        principal_mono.mpr fun _ a => (Formula.realize_inf.mp a).1,
        principal_mono.mpr fun _ a => (Formula.realize_inf.mp a).2⟩)
      fun p => principal_neBot_iff.mpr (transferQF hu p.2.1 p.2.2)
    let U := Ultrafilter.of F
    have fwd (p : L.Formula (Ground L)) (hp : p.IsQF) (a : p.Realize x) : p.Realize (coord U) :=
      (Ultraproduct.realize_formula_cast (M := fun _ => I) (u := U) p fun t y => y t).mpr
        (Ultrafilter.of_le F (mem_iInf_of_mem ⟨p, hp, a⟩ (mem_principal_self _)))
    have key (p : L.Formula (Ground L)) (hp : p.IsQF) : p.Realize (coord U) ↔ p.Realize x :=
      ⟨fun a => not_not.mp fun b => fwd _ hp.not b a, fwd p hp⟩
    have same (a b : Ground L) : coord U a = coord U b ↔ x a = x b :=
      key _ (.of_isAtomic (.equal (.var (.inl a)) (.var (.inl b))))
    let e : Quotient h.congruence ↪[L] Ambient U :=
      ⟨⟨Quotient.lift (coord U) fun a b c => (same a b).mpr (Quotient.sound c),
          Quotient.ind₂ fun a b c => (same a b).mp c⟩,
        fun g y => Quotient.induction_on_pi y fun y => by
          rw [funMap_quotient_mk']
          exact (key _ (.of_isAtomic (.equal (.var (.inl (Ground.app g y))) (.func g fun i => .var (.inl (y i)))))).mpr
            (funMap_quotient_mk' _ g y).symm,
        fun r y => Quotient.induction_on_pi y fun y => key _ (.of_isAtomic (.rel r fun i => .var (.inl (y i))))⟩
    exact ⟨U, e.toHom.range, (Hom.range_coe _).trans (Set.range_quot_lift _), ⟨e.equivRange (x .seed)⟩,
      StrongHomClass.theory_model e.equivRange,
      fun a => h.model.2 ((StrongHomClass.realize_sentence e.equivRange φ).mpr a)⟩
  · rintro ⟨U, S, _, hne, hT, hf⟩ d
    have : Ambient U ⊨ universalPart L I :=
      ⟨fun ψ hψ => (Ultraproduct.sentence_realize ψ).mpr (.of_forall fun _ => hψ.2)⟩
    have : (universalPart L I).IsUniversal := ⟨fun _ hψ => hψ.1⟩
    exact hf (sound S (hT.union inferInstance) d)

end Universal

end OMA.S_mo_422159_c2

open OMA.S_mo_422159_c2 FirstOrder FirstOrder.Language in

theorem OMA.solution : type_of% @OMA.S_mo_422159_c2.main := by
  intro L T φ
  constructor
  · intro I _ _ hT hp
    exact ⟨fun d => sound I hT d hp, inside_iff⟩
  constructor
  · intro hn
    have h := @diagram_respects _ _ _ hn
    let _ := h.pre
    have : Nonempty (Quotient h.congruence) := ⟨⟦.seed⟧⟩
    exact ⟨h.congruence, inferInstance, fun _ _ => .rfl, funMap_quotient_mk' _, relMap_quotient_mk' _,
      h.model.1, h.model.2, fun D hd => power_countermodel _ D hd h.model.1 h.model.2⟩
  · rintro ⟨s, _, _, _, _, hT, hf, _⟩ d
    have : Nonempty (Quotient s) := ⟨⟦.seed⟧⟩
    exact hf (sound _ hT d)
