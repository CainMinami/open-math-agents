import OMAStatements.S_mo_513979_c2

open Ordinal OMA.S_mo_513979_c2

private theorem omega_repr : NONote.repr omegaCode = ω := by
  change ONote.repr (ONote.oadd 1 1 0) = ω
  simp

private theorem penalty_repr : NONote.repr penalty = ω ^ (ω : Ordinal.{0}) := by
  rw [penalty, NONote.repr_opow, omega_repr]

private theorem bounded (x : NONote) : NONote.repr x < ε₀ := by
  induction x using NONote.recOn with
  | H0 => exact epsilon_pos 0
  | H1 e k a h he _ =>
    apply lt_of_lt_of_eq _ (omega0_opow_epsilon 0)
    exact opow_mul_add_lt_opow (natCast_lt_omega0 k.val) (ONote.NFBelow.repr_lt h) he

private theorem realize (a : Ordinal.{0}) (ha : a < ε₀) : ∃ z, NONote.repr z = a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    by_cases hz : a = 0
    · exact ⟨0, hz.symm⟩
    have hl : log ω a < a := by
      apply (lt_opow_iff_log_lt one_lt_omega0 hz).mp
      exact lt_of_not_ge fun h => ha.not_ge (epsilon_zero_le_of_omega0_opow_le h)
    have hr := sub_omega0_opow_log_lt hz
    obtain ⟨e, he⟩ := ih _ hl (hl.trans ha)
    obtain ⟨r, hr'⟩ := ih _ hr (hr.trans ha)
    refine ⟨NONote.opow omegaCode e + r, ?_⟩
    rw [NONote.repr_add, NONote.repr_opow, omega_repr, he, hr',
      Ordinal.add_sub_cancel_of_le (opow_log_le_self _ hz)]

private theorem cost {n : ℕ} (x : Assignment n) (f : List (Clause n)) :
    NONote.repr (loss x (f.map fun c => (c, penalty))) =
      ω ^ (ω : Ordinal.{0}) * ((f.filter (fun c => !holds x c)).length : Ordinal) := by
  induction f with
  | nil => simp [loss]; rfl
  | cons c f ih =>
    cases h : holds x c
    · simp only [List.map_cons, loss, h, Bool.false_eq_true, ↓reduceIte,
        NONote.repr_add, penalty_repr, ih, List.filter_cons, Bool.not_false, List.length_cons]
      rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    · simpa [loss, h] using ih

private theorem formula {n : ℕ} (x : Assignment (n+1)) (a : NONote)
    (f : List (Clause (n+1))) :
    NONote.repr (loss x (encode a f)) =
      NONote.repr a + ω ^ (ω : Ordinal.{0}) * ((f.filter (fun c => !holds x c)).length : Ordinal) := by
  cases h : x 0 <;> simp [encode, loss, holds, unitClause, h, NONote.repr_add, cost]

private theorem threshold {n : ℕ} (x : Assignment (n+1)) (a : NONote)
    (f : List (Clause (n+1))) :
    loss x (encode a f) ≤ a ↔ ∀ c ∈ f, holds x c = true := by
  change NONote.repr (loss x (encode a f)) ≤ NONote.repr a ↔ _
  rw [formula]
  have hp : 0 < (ω : Ordinal.{0}) ^ (ω : Ordinal) := opow_pos _ omega0_pos
  constructor
  · intro h
    have hz : (f.filter (fun c => !holds x c)).length = 0 := by
      by_contra hn
      have hc : (0 : Ordinal.{0}) < ((f.filter (fun c => !holds x c)).length : Ordinal) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      have hpos := mul_pos hp hc
      exact h.not_gt (lt_add_of_pos_right _ hpos)
    simpa [List.filter_eq_nil_iff] using List.length_eq_zero_iff.mp hz
  · intro h
    have he : f.filter (fun c => !holds x c) = [] := by simpa [List.filter_eq_nil_iff] using h
    simp [he]

private theorem local_min {n : ℕ} (p : Instance n) (x : Assignment n) :
    loss (descend p x) p ≤ loss x p ∧
    ∀ i, loss (descend p x) p ≤ loss (flipAt (descend p x) i) p := by
  induction x using descend.induct p with
  | case1 x h ih =>
    rw [descend, dif_pos h]
    exact ⟨ih.1.trans h.le, ih.2⟩
  | case2 x h =>
    rw [descend, dif_neg h]
    refine ⟨le_rfl, fun i => ?_⟩
    unfold step at h
    split at h
    next j hj =>
      have hj' := List.find?_some hj
      exact (h (of_decide_eq_true hj')).elim
    next hj =>
      exact le_of_not_gt fun hi =>
        List.find?_eq_none.mp hj i (List.mem_finRange i) (decide_eq_true hi)

theorem OMA.solution : type_of% @OMA.S_mo_513979_c2.main := by
  refine ⟨penalty_repr ▸ bounded penalty, penalty_repr, fun _ _ _ => bounded _, ?_, ?_,
    ?_, fun _ => local_min⟩
  · intro a ha
    obtain ⟨z, hz⟩ := realize a ha
    refine ⟨encode (n := 0) z [], fun x => ?_⟩
    rw [formula]
    simp [hz]
  · intro n a f
    exact ⟨by simp [encode], exists_congr fun x => (threshold x a f).symm,
      fun x => formula x a f⟩
  · refine ⟨[(unitClause true, NONote.ofNat 1), (unitClause true, penalty),
      (unitClause false, penalty), (unitClause false, NONote.ofNat 1)], ?_⟩
    decide
