import OMAStatements.S_mo_464424_c2

namespace OMA.S_mo_464424_c2

private def model : Diagram where
  obj _ := ℕ
  push {i j} _ x := if i = j then x else 0
  ident _ _ := if_pos rfl
  comp := by
    intro i j k h g x
    split_ifs <;> first | rfl | omega

private theorem collapse {j k : ℕ} (p : j < k) (x : model.obj j) :
    model.push p.le x = (0 : ℕ) :=
  if_neg p.ne

private def shift : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 2

private def stepMap : Injection model 0 where
  act _ _ := shift
  natural := by
    intro j k h g x
    change model.push g (shift x) = shift (model.push g x)
    rcases g.eq_or_lt with e | p
    · subst k
      exact (model.ident j (shift x)).trans (congrArg shift (model.ident j x)).symm
    · exact (collapse p (shift x)).trans (congrArg shift (collapse p x)).symm
  inj := by
    intro j h
    change Function.Injective shift
    intro x y e
    cases x <;> cases y <;> simp [shift] at e ⊢
    exact e

private theorem ded : DedekindInfinite model := by
  refine ⟨stepMap, fun i hs => ?_⟩
  have sur : Function.Surjective shift := hs i le_rfl
  obtain ⟨x, hx⟩ := sur 1
  cases x <;> simp [shift] at hx

private theorem infiniteWhole : InfPart (whole model 0) := by
  rintro j h n ⟨e, nat⟩
  have p := Nat.lt_succ_self j
  have u := nat j le_rfl _ p.le (0 : ℕ) trivial
  have v := nat j le_rfl _ p.le (1 : ℕ) trivial
  have same : model.push p.le (0 : ℕ) = model.push p.le (1 : ℕ) :=
    (collapse p _).trans (collapse p _).symm
  have eq : e j le_rfl ⟨(0 : ℕ), trivial⟩ = e j le_rfl ⟨(1 : ℕ), trivial⟩ :=
    u.symm.trans ((congrArg (e _ p.le) (Subtype.ext same)).trans v)
  exact Nat.zero_ne_one (congrArg Subtype.val ((e j le_rfl).injective eq))

private theorem somewhere {i : ℕ} (S : Part model i) (hs : InfPart S) :
    ∃ j, ∃ h : i ≤ j, ∃ x, S.mem j h x := by
  by_contra hn
  have empty : ∀ j (h : i ≤ j) x, S.mem j h x → False :=
    fun j h x hx => hn ⟨j, h, x, hx⟩
  apply hs i le_rfl 0
  refine ⟨fun j h => ⟨fun x => (empty j h x.val x.property).elim,
    Fin.elim0, fun x => (empty j h x.val x.property).elim, fun x => Fin.elim0 x⟩, ?_⟩
  intro k g l p x hx
  exact (empty k g x hx).elim

private theorem amor : Amorphous model := by
  refine ⟨infiniteWhole, ?_⟩
  rintro i ⟨S, T, _, disj, hs, ht⟩
  obtain ⟨j, h, x, hx⟩ := somewhere S hs
  obtain ⟨k, g, y, hy⟩ := somewhere T ht
  let l := j + k + 1
  have p : j < l := by omega
  have q : k < l := by omega
  have u := S.stable h p.le x hx
  have v := T.stable g q.le y hy
  rw [collapse p] at u
  rw [collapse q] at v
  exact disj l (h.trans p.le) _ u v

private theorem eqOfDec {j : ℕ} {x a : model.obj j} (h : DecEqAt model x a) :
    x = a := by
  rcases h with e | hn
  · exact e
  · have p := Nat.lt_succ_self j
    exact (hn _ p.le ((collapse p x).trans (collapse p a).symm)).elim

private theorem noMap (a : model.obj 0) : NoPhi model a := by
  rintro i ⟨f, hf⟩
  have e : (0 : ℕ) = 1 := f.inj i le_rfl
    ((eqOfDec (hf i le_rfl (0 : ℕ))).trans (eqOfDec (hf i le_rfl (1 : ℕ))).symm)
  exact Nat.zero_ne_one e

end OMA.S_mo_464424_c2

open OMA.S_mo_464424_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_464424_c2.main := by
  exact ⟨model, ded, amor, (0 : ℕ), noMap _⟩
