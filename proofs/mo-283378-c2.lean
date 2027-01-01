import OMAStatements.S_mo_283378_c2
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter

namespace FiniteOrbit
variable {L : FirstOrder.Language.{0,0}} {M A : Type} [Finite M] [L.Structure M]

private theorem isolate [Finite A] (x : A → M) :
    ∃ q : L.Formula A, q.Realize x ∧ ∀ y : A → M, q.Realize y →
      ∀ p : L.Formula A, p.Realize x ↔ p.Realize y := by
  classical
  let B := {y : A → M // ¬ ∀ p : L.Formula A, p.Realize x ↔ p.Realize y}
  have sep (y : B) : ∃ p : L.Formula A, p.Realize x ∧ ¬ p.Realize y.val := by
    obtain ⟨p, hp⟩ := not_forall.mp y.property
    by_cases hx : p.Realize x
    · exact ⟨p, hx, fun hy => hp (iff_of_true hx hy)⟩
    · exact ⟨p.not, Formula.realize_not.mpr hx,
        fun hy => hp (iff_of_false hx (Formula.realize_not.mp hy))⟩
  choose p hp using sep
  refine ⟨Formula.iInf p, Formula.realize_iInf.mpr (fun y => (hp y).1), ?_⟩
  intro y hy
  by_contra h
  exact (hp ⟨y,h⟩).2 (Formula.realize_iInf.mp hy ⟨y,h⟩)

private theorem orbit (x y : A → M) [Finite A]
    (h : ∀ p : L.Formula A, p.Realize x ↔ p.Realize y) :
    ∃ e : M ≃[L] M, e ∘ x = y := by
  obtain ⟨q, hq, htype⟩ := isolate (L := L) (Sum.elim x (id : M → M))
  obtain ⟨g, hg⟩ := Formula.realize_iExs.mp
    ((h (q.iExs M)).mp (Formula.realize_iExs.mpr ⟨id, hq⟩))
  have ht := htype _ hg
  have eqv (a b : A ⊕ M) := ht ((Term.var a).equal (Term.var b))
  simp only [Formula.realize_equal, Term.realize] at eqv
  have inj : Function.Injective g := fun a b hab => (eqv (.inr a) (.inr b)).mpr hab
  refine ⟨{ toEquiv := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
            map_fun' := ?_
            map_rel' := ?_ }, ?_⟩
  · intro k f v
    have hf := ht ((Term.var (.inr (funMap f v))).equal
      (Term.func f (fun i => Term.var (.inr (v i)))))
    simp only [Formula.realize_equal, Term.realize, Sum.elim_inr, id_eq] at hf
    exact hf.mp trivial
  · intro k r v
    have hr := ht (r.formula fun i => Term.var (.inr (v i)))
    simp only [Formula.realize_rel, Term.realize, Sum.elim_inr, id_eq] at hr
    exact hr.symm
  · funext j
    exact (eqv (.inr (x j)) (.inl j)).mp rfl

end FiniteOrbit

open FiniteOrbit

theorem OMA.solution : type_of% @OMA.S_mo_283378_c2.main := by
  classical
  intro L T
  constructor
  · intro uniform n I U M fin ne str modl x y h
    obtain ⟨s,f,hf⟩ := uniform n
    have agree (j : Fin s) : ∀ᶠ i in U, (f j).Realize (x i) ↔ (f j).Realize (y i) := by
      have hj := h (f j)
      rw [Ultraproduct.realize_formula_cast, Ultraproduct.realize_formula_cast] at hj
      exact (Ultrafilter.eventually_imp.mpr hj.mp).and
        (Ultrafilter.eventually_imp.mpr hj.mpr) |>.mono fun _ hi => ⟨hi.1, hi.2⟩
    filter_upwards [eventually_all.mpr agree] with i hi
    apply orbit
    intro p
    obtain ⟨j,hj⟩ := hf (M i) p
    exact (hj _).symm.trans ((hi j).trans (hj _))
  intro internal n
  let F := L.Formula (Fin n)
  -- A failure of finite separation produces a counterexample indexed by
  -- finite fragments of the type, along an ultrafilter extending atTop.
  have separate : ∃ S : Finset F,
      ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M] [T.Model M]
        (x y : Fin n → M), (∀ p ∈ S, p.Realize x ↔ p.Realize y) →
          ∃ e : M ≃[L] M, e ∘ x = y := by
    by_contra bad
    push Not at bad
    choose M fin ne str modl x y agree fail using bad
    let U : Ultrafilter (Finset F) := Ultrafilter.of atTop
    have he := internal n (Finset F) U M x y
    apply (he ?_).exists.elim
    · intro i hi
      exact fail i hi.choose hi.choose_spec
    intro p
    rw [Ultraproduct.realize_formula_cast, Ultraproduct.realize_formula_cast]
    have mem : ∀ᶠ S : Finset F in (U : Filter (Finset F)), p ∈ S :=
      ((eventually_ge_atTop ({p} : Finset F)).mono
        (fun _ hs => hs (Finset.mem_singleton_self p))).filter_mono (Ultrafilter.of_le _)
    exact eventually_congr (mem.mono fun S hs => agree S p hs)
  obtain ⟨S,hs⟩ := separate
  -- Each truth pattern determines at most one orbit in each finite model.
  let cell (b : Set S) : F := Formula.iInf fun j : S =>
    if j ∈ b then j.val else j.val.not
  have cell_spec (M : Type) [L.Structure M] (x : Fin n → M) (b : Set S) :
      (cell b).Realize x ↔ {j : S | j.val.Realize x} = b := by
    unfold cell
    rw [Formula.realize_iInf, Set.ext_iff]
    apply forall_congr'
    intro j
    by_cases hj : j ∈ b <;> simp [hj]
  let D := Set (Set S)
  let enum := Fintype.equivFin D
  let union (d : D) : F := Formula.iSup (fun b : ↥d => cell b.val)
  refine ⟨_, fun i => union (enum.symm i), ?_⟩
  intro M fin ne str modl p
  let code (x : Fin n → M) : Set S := {j | j.val.Realize x}
  let d : D := {b | ∃ x, p.Realize x ∧ code x = b}
  refine ⟨enum d, fun x => ?_⟩
  change Formula.Realize (union (enum.symm (enum d))) x ↔ p.Realize x
  rw [enum.symm_apply_apply]
  unfold union
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨⟨b,y,hy,hb⟩,hx⟩
    have eq : code x = code y := ((cell_spec M x b).mp hx).trans hb.symm
    obtain ⟨e,he⟩ := hs M x y (fun q hq => Set.ext_iff.mp eq ⟨q,hq⟩)
    rw [← he] at hy
    exact (StrongHomClass.realize_formula e p).mp hy
  · intro hx
    exact ⟨⟨code x,x,hx,rfl⟩, (cell_spec M x _).mpr rfl⟩
