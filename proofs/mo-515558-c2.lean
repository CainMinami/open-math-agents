import OMAStatements.S_mo_515558_c2

namespace OMA.S_mo_515558_c2

private theorem inv {A k p s t} (h : run A k p s = some t) (q) :
    run A k ((p.map undo).reverse ++ q) t = run A k q s := by
  induction p generalizing s q with
  | nil => grind [run]
  | cons c p ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.1 h
    have : step A k (undo c) u = some s := by
      revert hu
      fun_cases step A k c s <;> rintro ⟨⟩ <;> grind [step, undo]
    simp [ih ht, run, this]

private theorem safe {X : Type} {F : Nat → X → X → X} {A k a p s t} (ha : Models F A)
    (h : run A k p s = some t) (hk : s.2.length ≤ k) (hm : Models F s.2) (hs : Holds F (a,s.1)) :
    t.2.length ≤ k ∧ Models F t.2 ∧ Holds F (a,t.1) := by
  induction p generalizing s with
  | nil => grind [run]
  | cons c p ih =>
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.1 h
    have e (v σ t) : eval F v (sub σ t) = eval F (eval F v <| sub σ <| .var ·) t := by
      induction t <;> simp [eval, sub, *]
    revert hu
    fun_cases step A k c s <;> rintro ⟨⟩
    all_goals refine ih ht ?_ ?_ ?_ <;> grind [cases Rule, Models, Holds, ready, result, eval]

end OMA.S_mo_515558_c2

open OMA.S_mo_515558_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_515558_c2.main := by
  refine ⟨fun A k p s t => ?_, fun A k p a b M h => ?_, fun _ _ _ _ _ _ => by simp [step], by decide +kernel⟩
  · have R {p s t} (h : run A k p s = some t) : run A k (backward p) t = some s := by
      simpa [backward, run] using inv h []
    have T : backward (backward p) = p := by
      simp [backward, show undo ∘ undo = id from funext fun c => by cases c <;> rfl]
    exact ⟨T, by simp [backward], R, fun h => T ▸ R h⟩
  · have G {X} (F : Nat → X → X → X) (ha : Models F A) :=
      safe (a := a) ha h (Nat.zero_le _) nofun fun _ => rfl
    exact ⟨(G (fun _ _ _ => ()) fun _ _ _ => rfl).1, fun X F ha => (G F ha).2⟩
