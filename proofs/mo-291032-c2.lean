import OMAStatements.S_mo_291032_c2
import Mathlib.Init

open OMA.S_mo_291032_c2

theorem OMA.solution : type_of% @OMA.S_mo_291032_c2.main := by
  intro I H K _ _ _ _ L B P hn hall hz hB hsep hp hsym
  have idem (f : I → H) : project P (project P f) = project P f := funext fun i => hp i _
  have symm (f g : I → H) (s : List I) :
      total B (project P f) g s = total B f (project P g) s := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [total, total, ih]
      exact congrArg (fun k => k + total B f (project P g) s) (hsym i _ _)
  have van (f g : I → H) (s : List I) (h : ∀ i ∈ s, B (f i) (g i) = 0) :
      total B f g s = 0 := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [total, h i (by simp), (hz _).1]
      exact ih fun j hj => h j (List.mem_cons_of_mem i hj)
  refine ⟨idem, fun f g => symm f g L, ?_⟩
  intro g
  constructor
  · intro h
    funext i
    apply hsep
    intro y
    let f : I → H := fun j => if j = i then y else 0
    have atPoint (s : List I) (nd : s.Nodup) (mem : i ∈ s) :
        total B f (project P g) s = B y (project P g i) := by
      induction s with
      | nil => cases mem
      | cons j s ih =>
        obtain ⟨hh, ht⟩ := List.nodup_cons.mp nd
        rw [total]
        rcases List.mem_cons.mp mem with e|hm
        · subst j
          have z := van f (project P g) s (by
            intro k hk
            have hki : k ≠ i := fun e => hh (e ▸ hk)
            rw [show f k = 0 from if_neg hki]
            exact (hB _).1)
          rw [z, (hz _).2, show f i = y from if_pos rfl]
        · have hji : j ≠ i := fun e => hh (e.symm ▸ hm)
          rw [show f j = 0 from if_neg hji, (hB _).1, (hz _).1, ih ht hm]
    rw [← atPoint L hn (hall i), ← symm]
    exact h _ (idem f)
  · intro h f hf
    rw [← hf, symm, h]
    exact van _ _ L fun i _ => (hB _).2
