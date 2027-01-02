import OMAStatements.S_mo_412045_c2

open OMA.S_mo_412045_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_412045_c2.main := by
  intro f g hf hg x
  have cancel (y : ℝ) : g (f (comm f g y)) = f (g y) := by
    change g (f (f.symm (g.symm (f (g y))))) = _
    simp
  have orient : (StrictMono (g ∘ f) ∧ StrictMono (f ∘ g)) ∨
      (StrictAnti (g ∘ f) ∧ StrictAnti (f ∘ g)) := by
    rcases hf.continuous.strictMono_of_inj f.injective with a | a <;>
      rcases hg.continuous.strictMono_of_inj g.injective with b | b
    · exact .inl ⟨b.comp a, a.comp b⟩
    · exact .inr ⟨fun _ _ h => b (a h), fun _ _ h => a (b h)⟩
    · exact .inr ⟨fun _ _ h => b (a h), fun _ _ h => a (b h)⟩
    · exact .inl ⟨b.comp a, a.comp b⟩
  constructor
  · intro r hr
    have h : x - r ≤ x + r := by linarith
    rw [← cancel x, abs_le]
    change _ ↔ (g ∘ f) (comm f g x) ∈ Set.uIcc ((g ∘ f) (x-r)) ((g ∘ f) (x+r))
    rcases orient with ⟨a, _⟩ | ⟨a, _⟩
    · rw [Set.uIcc_of_le (a.monotone h), Set.mem_Icc, a.le_iff_le, a.le_iff_le]
      constructor <;> intro e <;> constructor <;> linarith
    · rw [Set.uIcc_comm, Set.uIcc_of_le (a.antitone h), Set.mem_Icc, a.le_iff_ge, a.le_iff_ge]
      constructor <;> intro e <;> constructor <;> linarith
  have mono : StrictMono (comm f g) := by
    intro u v huv
    rcases orient with ⟨a,b⟩ | ⟨a,b⟩
    · apply a.lt_iff_lt.mp
      simpa only [Function.comp_apply, cancel] using b huv
    · apply a.lt_iff_gt.mp
      simpa only [Function.comp_apply, cancel] using b huv
  have fixed : f (g x) = g (f x) ↔ comm f g x = x := by
    rw [← cancel x, g.injective.eq_iff, f.injective.eq_iff]
  rw [fixed]
  let s := fun n : ℕ => (comm f g)^[n] x
  rcases lt_trichotomy x (comm f g x) with h | h | h
  · have inc : StrictMono s := strictMono_nat_of_lt_succ fun n => mono.iterate n h
    have bad : ¬ Tendsto s atTop (nhds x) := by
      intro t
      obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop 1).and (t.eventually (gt_mem_nhds h))).exists
      exact (inc.monotone hn).not_gt hn'
    exact ⟨⟨fun ⟨n,hn,e⟩ => False.elim ((inc hn).ne e.symm),
      fun e => False.elim (h.ne e.symm)⟩, ⟨fun t => False.elim (bad t),
      fun e => False.elim (h.ne e.symm)⟩⟩
  · have eq : s = fun _ => x := by
      funext n
      exact Function.iterate_fixed h.symm n
    exact ⟨iff_of_true ⟨1, by decide, h.symm⟩ h.symm,
      iff_of_true (show Tendsto s atTop (nhds x) from eq.symm ▸ tendsto_const_nhds) h.symm⟩
  · have dec : StrictAnti s := strictAnti_nat_of_succ_lt fun n => mono.iterate n h
    have bad : ¬ Tendsto s atTop (nhds x) := by
      intro t
      obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop 1).and (t.eventually (lt_mem_nhds h))).exists
      exact (dec.antitone hn).not_gt hn'
    exact ⟨⟨fun ⟨n,hn,e⟩ => False.elim ((dec hn).ne e),
      fun e => False.elim (h.ne e)⟩, ⟨fun t => False.elim (bad t),
      fun e => False.elim (h.ne e)⟩⟩
