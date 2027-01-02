import OMAStatements.S_mo_233433_c2

namespace OMA.S_mo_233433_c2

variable {u v w : Machine}

private theorem shortest (hu : Universal u) (hv : Universal v) :
    ∃ i : Bits, Interprets u v i ∧ i.length = I u v := by
  obtain ⟨i, hi⟩ := hu.2 v hv.1
  exact Nat.sInf_mem (s := {n : ℕ | ∃ j : Bits, Interprets u v j ∧ j.length = n})
    ⟨i.length, i, hi, rfl⟩

private theorem bound {i : Bits} (h : Interprets u v i) : I u v ≤ i.length :=
  Nat.sInf_le (s := {n : ℕ | ∃ j : Bits, Interprets u v j ∧ j.length = n}) ⟨i, h, rfl⟩

private theorem triangle (hw : Universal w) (hu : Universal u) (hv : Universal v) :
    I w v ≤ I w u + I u v := by
  obtain ⟨i, hi, ei⟩ := shortest hw hu
  obtain ⟨j, hj, ej⟩ := shortest hu hv
  rw [← ei, ← ej, ← List.length_append]
  apply bound
  intro s
  rw [List.append_assoc, hi, hj]

private theorem live (hv : Universal v) : ∃ s, (v s).Dom := by
  let f : Bits → Option Bits := fun s => if s = [] then some [] else none
  have hf : Primrec f :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
      (Primrec.const _) (Primrec.const _)
  have hc : Chaitin (fun s => Part.ofOption (f s)) := by
    refine ⟨hf.to_comp.ofOption, {[]}, ?_, ?_⟩
    · intro p hp
      by_contra h
      change p ≠ [] at h
      simp [f, h] at hp
    · intro p q hp hq _
      exact (show p = [] from hp).trans (show q = [] from hq).symm
  obtain ⟨i, hi⟩ := hv.2 _ hc
  exact ⟨i ++ [], by rw [hi]; exact True.intro⟩

private def wrap (b : Bool) (u : Machine) : Machine :=
  fun s => if s.head? = some b then u s.tail else Part.none

private theorem wrapped (b : Bool) (hu : Universal u) : Universal (wrap b u) := by
  obtain ⟨⟨hr, V, hd, hp⟩, hall⟩ := hu
  refine ⟨⟨?_, List.cons b '' V, ?_, ?_⟩, ?_⟩
  · obtain ⟨d, h⟩ := hall (fun _ => Part.none)
      ⟨Partrec.none, ∅, by simp, by simp⟩
    have ed : u d = Part.none := by simpa using h []
    have hg : Primrec (fun s : Bits => if s.head? = some b then s.tail else d) :=
      Primrec.ite (Primrec.eq.comp Primrec.list_head? (Primrec.const (some b)))
        Primrec.list_tail (Primrec.const d)
    apply (hr.comp hg.to_comp).of_eq
    intro s
    unfold wrap
    split
    · rfl
    · exact ed
  · intro p h
    cases p with
    | nil => simp [wrap] at h
    | cons a t =>
      by_cases e : a = b
      · subst a
        exact ⟨t, hd t (by simpa [wrap] using h), rfl⟩
      · simp [wrap, e] at h
  · rintro _ _ ⟨p, h, rfl⟩ ⟨q, k, rfl⟩ ⟨t, ht⟩
    exact congrArg (List.cons b) (hp h k ⟨t, (List.cons.inj ht).2⟩)
  · intro v hv
    obtain ⟨i, hi⟩ := hall v hv
    exact ⟨b :: i, fun s => by simp [wrap, hi s]⟩

private theorem extend (hu : Universal u) (hv : Universal v) (n : ℕ) :
    ∃ w, Universal w ∧ I w u = n ∧ I w v = n + I u v := by
  induction n with
  | zero =>
    have h : I u u ≤ ([] : Bits).length := bound (i := []) (fun _ => rfl)
    exact ⟨u, hu, Nat.eq_zero_of_le_zero h, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, wu, wv⟩ := ih
    obtain ⟨p, hp⟩ := live hv
    obtain ⟨b, hb⟩ : ∃ b : Bool, p.head? ≠ some b := by
      cases p with
      | nil => exact ⟨false, by simp⟩
      | cons a t => exact ⟨!a, by cases a <;> simp⟩
    have hx := wrapped b hw
    have upper : I (wrap b w) u ≤ n + 1 := by
      obtain ⟨i, hi, ei⟩ := shortest hw hu
      have h : Interprets (wrap b w) u (b :: i) := fun s => by simp [wrap, hi s]
      simpa [ei, wu] using bound h
    have lower : I w v + 1 ≤ I (wrap b w) v := by
      obtain ⟨j, hj, ej⟩ := shortest hx hv
      rw [← ej]
      cases j with
      | nil =>
        have h := hj p
        simp [wrap, hb] at h
        rw [← h] at hp
        exact False.elim hp
      | cons a t =>
        by_cases e : a = b
        · subst a
          have hi : Interprets w v t := fun s => by simpa [wrap] using hj s
          exact Nat.succ_le_succ (bound hi)
        · have h := hj p
          simp [wrap, e] at h
          rw [← h] at hp
          exact False.elim hp
    have ht := triangle hx hu hv
    exact ⟨wrap b w, hx, by omega, by omega⟩

private theorem words (n : ℕ) : {p : Bits | p.length ≤ n}.Finite := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    apply ((Set.finite_singleton ([] : Bits)).union
      ((ih.image (List.cons false)).union (ih.image (List.cons true)))).subset
    rintro (_ | ⟨b, t⟩) h
    · exact Or.inl rfl
    · have ht : t.length ≤ n := Nat.le_of_succ_le_succ h
      cases b
      · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)

private theorem ball (hu : Universal u) (n : ℕ) :
    {v | Universal v ∧ I u v ≤ n}.Finite := by
  apply ((words n).image (fun i s => u (i ++ s))).subset
  rintro v ⟨hv, h⟩
  obtain ⟨i, hi, e⟩ := shortest hu hv
  exact ⟨i, e.le.trans h, funext hi⟩

end OMA.S_mo_233433_c2

open OMA.S_mo_233433_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_233433_c2.main := by
  refine ⟨fun _ hu => ball hu, ?_, ?_⟩
  · intro u hu n
    obtain ⟨k, hk⟩ := ((ball hu n).image (fun v => I v u)).bddAbove
    obtain ⟨v, hv, e, _⟩ := extend hu hu (k + 1)
    refine ⟨v, hv, ?_⟩
    by_contra! h
    have bad : k + 1 ≤ k := hk ⟨v, ⟨hv, h⟩, e⟩
    omega
  · intro u v hu hv hne
    refine ⟨?_, fun _ hw => triangle hw hu hv, extend hu hv⟩
    obtain ⟨i, hi, e⟩ := shortest hu hv
    rw [← e]
    cases i with
    | nil => exact (hne (funext hi)).elim
    | cons => exact Nat.succ_pos _
