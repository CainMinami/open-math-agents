import OMAStatements.S_mo_458178_c2

open OMA.S_mo_458178_c2

private theorem boundary_of_rules {T B : Type 1} (p : T)
    (h : ∀ x, x = p) (e : B → False) : Boundary T B p := by
  constructor
  · intro F
    constructor
    · intro f g eq
      funext x
      rw [h x]
      exact eq
    · intro y
      exact ⟨fun x => (h x).symm ▸ y, rfl⟩
  · intro F
    exact ⟨fun x => (e x).elim, trivial, fun _ _ => funext fun x => (e x).elim⟩

private theorem codes {C : Type 2} {T B : Type 1} (p : T)
    (h : ∀ x, x = p) (e : B → False) (a b : C) (ne : a ≠ b) :
    CodeRelations C T B :=
  ⟨⟨fun _ => p, trivial, fun f _ => funext fun x => h (f x)⟩,
   ⟨fun f => e (f a)⟩,
   ⟨fun _ => a, fun _ => b, fun eq => ne (congrFun eq p)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_458178_c2.main := by
  intro U V El Dec small d t b t' b' star point h k e l
  have one : El t ≃ Dec t' :=
    ⟨fun _ => point, fun _ => star, fun x => (h x).symm, fun x => (k x).symm⟩
  have zero : El b ≃ Dec b' :=
    ⟨fun x => (e x).elim, fun x => (l x).elim,
     fun x => (e x).elim, fun x => (l x).elim⟩
  have hu : ∀ x : ULift.{1} (El t), x = ⟨star⟩ :=
    fun x => congrArg ULift.up (h x.down)
  refine ⟨boundary_of_rules _ hu (fun x => e x.down), boundary_of_rules _ k l,
    ⟨one⟩, ⟨zero⟩, ⟨fun f => l (f star)⟩, ⟨fun f => e (f point)⟩,
    codes point k l ⟨d.symm t⟩ ⟨d.symm b⟩ ?_,
    codes _ hu (fun x => e x.down) t' b' ?_, ?_⟩
  · intro eq
    have ht : t = b := d.symm.injective (congrArg ULift.down eq)
    exact e (ht ▸ star)
  · intro eq
    exact l (eq ▸ point)
  · intro liftCode r
    refine ⟨⟨(r t).symm.trans one⟩, ⟨(r b).symm.trans zero⟩, ?_, ?_⟩
    · intro eq
      exact l (eq ▸ (r t star))
    · intro eq
      exact e ((r b).symm (eq.symm ▸ point))
