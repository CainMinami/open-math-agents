import OMAStatements.S_mo_181188_c2
open CategoryTheory Simplicial SSet
namespace OMA.S_mo_181188_c2

private lemma discreteKan (T : Type) : KanComplex ((Functor.const D).obj T) := by
  apply KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  let t : T := SSet.yonedaEquiv (f j hj)
  refine ⟨SSet.yonedaEquiv.symm t, ?_⟩
  intro k hk
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk)
  cases n with
  | zero =>
    have : j = k := by omega
    subst k
    rfl
  | succ n =>
    rw [horn.isCompatible_iff] at hf
    rcases lt_trichotomy j k with h | h | h
    · have e := congrArg SSet.yonedaEquiv (hf j k hj hk h)
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at e
      exact e
    · subst k; rfl
    · have e := congrArg SSet.yonedaEquiv (hf k j hk hj h)
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at e
      exact e.symm

private lemma joinEdges {X : SSet.{0}} [KanComplex X] {x y z : X _⦋0⦌}
    (a : Edge x y) (b : Edge y z) : Nonempty (Edge x z) := by
  let f : ∀ j : Fin 3, j ≠ 1 → (Δ[1] ⟶ X) :=
    fun j _ => SSet.yonedaEquiv.symm (if j = 0 then b.edge else a.edge)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk h
    obtain ⟨hj0, hk2⟩ := (show ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 → a < b → a = 0 ∧ b = 2 by decide) j k hj hk h
    subst j k
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    simp only [f, Equiv.apply_symm_apply, if_true, show (2 : Fin 3) ≠ 0 by decide, if_false]
    exact b.src_eq.trans a.tgt_eq.symm
  obtain ⟨g, hg⟩ := hf.exists_lift_of_kanComplex
  let s := SSet.yonedaEquiv g
  have face (j : Fin 3) (hj : j ≠ 1) :
      X.δ j s = if j = 0 then b.edge else a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hg j hj]
    exact Equiv.apply_symm_apply _ _
  have d0 : X.δ 0 s = b.edge := face 0 (by decide)
  have d2 : X.δ 2 s = a.edge := face 2 (by decide)
  refine ⟨Edge.mk (X.δ 1 s) ?_ ?_⟩
  · exact (X.δ_comp_δ_self_apply (i := (1 : Fin 2)) s).trans
      ((congrArg (X.δ 1) d2).trans a.src_eq)
  · exact (X.δ_comp_δ_self_apply (i := (0 : Fin 2)) s).symm.trans
      ((congrArg (X.δ 0) d0).trans b.tgt_eq)

private abbrev ray : SSet.{0} where
  obj k := {v : Fin (k.unop.len + 1) → ℕ // ∀ i j, v i ≤ v j + 1}
  map f := TypeCat.ofHom fun v =>
    ⟨fun i => v.val (f.unop.toOrderHom i), fun _ _ => v.property _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev pt (n : ℕ) : ray _⦋0⦌ := ⟨fun _ => n, by intros; exact Nat.le_succ _⟩

private def step (n : ℕ) : Edge (X := ray) (pt n) (pt (n+1)) :=
  Edge.mk (X := ray) ⟨fun i => n + i.val, by intro i j; change n + i.val ≤ n + j.val + 1; have hi : i.val < 2 := i.isLt; omega⟩
    (by apply Subtype.ext; funext i; fin_cases i; rfl)
    (by apply Subtype.ext; funext i; fin_cases i; rfl)

private abbrev P := product (fun _ : ℕ => ray)
private def bounded (v : P _⦋0⦌) : Prop := ∃ K : ℕ, ∀ i, (v i).val 0 ≤ K

private lemma invariant {v w : P _⦋0⦌} (h : π₀.mk (X := P) v = π₀.mk w) :
    bounded v ↔ bounded w := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y he =>
    obtain ⟨e⟩ := he
    conv => lhs; rw [← e.src_eq]
    conv => rhs; rw [← e.tgt_eq]
    constructor
    · rintro ⟨K, hK⟩
      exact ⟨K+1, fun i => ((e.edge i).property 1 0).trans (Nat.succ_le_succ (hK i))⟩
    · rintro ⟨K, hK⟩
      exact ⟨K+1, fun i => ((e.edge i).property 0 1).trans (Nat.succ_le_succ (hK i))⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

private lemma shortcut {X : SSet.{0}} [KanComplex X] (f : ray ⟶ X) (n : ℕ) :
    Nonempty (Edge (X := X) (f.app _ (pt 0)) (f.app _ (pt n))) := by
  induction n with
  | zero => exact ⟨Edge.id _⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih
    exact joinEdges a ((step n).map f)

private abbrev diagram : Diagram := CategoryTheory.Prod.fst D D ⋙ ray

private lemma counter : ¬ (type_of% @main) := by
  intro h
  obtain ⟨R, f, hR, hc⟩ := h ℕ (fun _ => diagram) (fun _ k => discreteKan (ray.obj k))
  let v : P _⦋0⦌ := fun _ => pt 0
  let w : P _⦋0⦌ := fun n => pt n
  have edges (n : ℕ) : Nonempty (Edge (X := R n) ((f n).app _ (pt 0)) ((f n).app _ (pt n))) := by
    let := (hR n).1
    exact shortcut (f n) n
  let e := fun n => Classical.choice (edges n)
  have eq : π₀.mk (X := P) v = π₀.mk w := by
    apply hc.1.1
    rw [mapπ₀_mk, mapπ₀_mk]
    apply π₀.sound
    exact Edge.mk (fun n => (e n).edge) (funext fun n => (e n).src_eq)
      (funext fun n => (e n).tgt_eq)
  obtain ⟨K, hK⟩ := (invariant eq).mp ⟨0, fun _ => le_rfl⟩
  exact Nat.not_succ_le_self K (hK (K+1))

end OMA.S_mo_181188_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188_c2.main) :=
  OMA.S_mo_181188_c2.counter
