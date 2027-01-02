import OMAStatements.S_mo_238296_c2
open OMA.S_mo_238296_c2

theorem OMA.solution : type_of% @OMA.S_mo_238296_c2.main := by
  constructor
  · constructor <;> intros <;> rfl
  intro I hI
  constructor
  · let c : Op I := (Countable.exists_injective_nat (I × ℕ)).choose_spec |> fun h => ⟨_, h⟩
    let H : MapS (cylinder (nerve I)) (nerve I) :=
      { app := fun _ z t => if z.2 t = 0 then z.1 t else c
        natural := fun _ _ => rfl }
    exact ⟨fun _ => c, H, fun _ _ => ⟨rfl, rfl⟩⟩
  · intro n x f h
    have e : relabel f (x 0) = x 0 := congrFun h 0
    apply Equiv.ext
    intro i
    exact (Prod.mk.inj ((x 0).injective
      (show x 0 (f i, 0) = x 0 (i, 0) from congrArg (fun a : Op I => a (i, 0)) e))).1
