import OMAStatements.S_mo_369793_c2

namespace OMA.S_mo_369793_c2

private theorem direct (F : Point → Point) (n : ℕ) (p : Point) :
    run F n (iterateFrom n p) = F^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact (ih (F p)).trans (Function.iterate_succ_apply F n p).symm

private def shift (p : Point) : Point := (p.2 + 1, p.1 + 1)

private theorem traceSet (k : ℕ) (a : Strategy k) :
    ∃ s : Finset Point, s.card ≤ k + 1 ∧
      ∀ F : Point → Point, (∀ p ∈ s, F p = shift p) → run F k a ∈ s := by
  classical
  induction k with
  | zero =>
    change Point at a
    exact ⟨{a}, by simp, fun _ _ => Finset.mem_singleton_self a⟩
  | succ k ih =>
    change Point × (Point → Strategy k) at a
    obtain ⟨s, hs, h⟩ := ih (a.2 (shift a.1))
    refine ⟨insert a.1 s, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hs 1), ?_⟩
    intro F e
    change run F k (a.2 (F a.1)) ∈ insert a.1 s
    rw [e a.1 (Finset.mem_insert_self _ _)]
    exact Finset.mem_insert_of_mem (h F fun p hp => e p (Finset.mem_insert_of_mem hp))

private def diag (i : ℕ) : Point := (i, i)

private noncomputable def stopAt (i : ℕ) (p : Point) : Point :=
  if p = diag i then p else shift p

private theorem fixed (i : ℕ) (p : Point) : stopAt i p = p ↔ p = diag i := by
  unfold stopAt
  split
  · simp_all
  · rename_i h
    simp only [h, iff_false]
    intro he
    have e := congrArg Prod.fst he
    have d := congrArg Prod.snd he
    simp only [shift] at e d
    linarith

private theorem reaches (i n : ℕ) :
    (stopAt i)^[n] 0 = diag (min n i) := by
  induction n with
  | zero => simp [diag, Prod.mk_zero_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : i ≤ n
    · rw [min_eq_right h, min_eq_right (by omega : i ≤ n + 1)]
      exact (fixed i _).2 rfl
    · rw [min_eq_left (by omega : n ≤ i), min_eq_left (by omega : n + 1 ≤ i)]
      have hn : diag n ≠ diag i := by
        intro e
        have eq := congrArg Prod.fst e
        simp [diag] at eq
        omega
      rw [stopAt, if_neg hn]
      simp [shift, diag]

end OMA.S_mo_369793_c2

open OMA.S_mo_369793_c2

theorem OMA.solution : type_of% @OMA.S_mo_369793_c2.main := by
  classical
  intro n
  constructor
  · intro f g _ h
    rwa [direct]
  intro k hk a ha
  obtain ⟨s, hs, ht⟩ := traceSet k a
  have hinj : Function.Injective diag := by
    intro i j e
    simpa [diag] using congrArg Prod.fst e
  have missing : ∃ i ∈ Finset.range (n + 1), diag i ∉ s := by
    by_contra! h
    have sub : (Finset.range (n + 1)).image diag ⊆ s := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact h i hi
    have le := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at le
    omega
  obtain ⟨i, hi, hout⟩ := missing
  have le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have unique : ∃! p, stopAt i p = p :=
    ⟨diag i, (fixed i _).2 rfl, fun p hp => (fixed i p).1 hp⟩
  have reached : stopAt i ((stopAt i)^[n] 0) = (stopAt i)^[n] 0 := by
    rw [reaches, min_eq_right le]
    exact (fixed i _).2 rfl
  have ans : stopAt i (run (stopAt i) k a) = run (stopAt i) k a :=
    ha (fun x y => (stopAt i (x,y)).1) (fun x y => (stopAt i (x,y)).2) unique reached
  apply hout
  rw [← (fixed i _).1 ans]
  apply ht
  intro p hp
  exact if_neg (show p ≠ diag i from fun e => hout (e ▸ hp))
