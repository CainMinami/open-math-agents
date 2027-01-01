import OMAStatements.S_mo_40121_c2

open OMA.S_mo_40121_c2

private theorem establish {V : Type} {zero : V} {s : V → V} {goal : V → Prop}
    (P : V → Prop) (base : P zero) (step : ∀ x, P x → P (s x))
    (out : ∀ x, P x → goal x) : ByInduction zero s goal :=
  ⟨⟨P, base, step, out⟩, fun n hn => out n (hn P base step)⟩

theorem OMA.solution : type_of% @OMA.S_mo_40121_c2.main := by
  intro V E zero s empty succ
  refine ⟨?_, ?_, ?_⟩
  · refine establish (fun n => ∀ a b, E a b → E b n → E a n)
      (fun a b _ hb => (empty b hb).elim) ?_ (fun _ h => h)
    intro n ih a b hab hb
    apply (succ a n).mpr
    left
    rcases (succ b n).mp hb with h | rfl
    · exact ih a b hab h
    · exact hab
  · -- No member of n is obtainable from n by zero or more successors.
    let reach := fun x y : V => Natural x s y
    refine establish (fun n => ∀ z, reach n z → ¬ E z n)
      (fun z _ => empty z) ?_ (fun n ih => ih n (fun _ h _ => h))
    intro n ih z hz h
    rcases (succ z n).mp h with old | eq
    · exact ih z (fun P p f => hz P (f n p) f) old
    · have hn : E n z := hz (E n) ((succ n n).mpr (.inr rfl))
        (fun x hx => (succ n x).mpr (.inl hx))
      exact ih n (fun _ p _ => p) (eq ▸ hn)
  · -- No member of n contains n or any of its iterated successors.
    let reach := fun x y : V => Natural x s y
    refine establish (fun n => ∀ a, E a n → ∀ z, reach n z → ¬ E z a)
      (fun a ha => (empty a ha).elim) ?_
      (fun n ih a ha => ih a ha n (fun _ p _ => p))
    intro n ih a ha z hz h
    rcases (succ a n).mp ha with old | eq
    · exact ih a old z (fun P p f => hz P (f n p) f) h
    · have hn : E n z := hz (E n) ((succ n n).mpr (.inr rfl))
        (fun x hx => (succ n x).mpr (.inl hx))
      exact ih z (eq ▸ h) n (fun _ p _ => p) hn
