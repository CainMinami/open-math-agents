import OMAStatements.S_mo_504685_c2

namespace OMA.S_mo_504685_c2
variable {n : Nat} (x : Fin n → Bit) (y : Wire → Bit)

private theorem one_iff (b : Bit) : b = 1 ↔ b ≠ 0 := by
  revert b
  decide

private theorem gate_spec (w : Wire) (m : Mon n) :
    Sat x y (gate w m) ↔ y w = (m.map x).prod := by
  obtain ⟨i,j⟩ := w
  simp [Sat, gate, Holds, one_iff]
  by_cases h : y (i,j) = 0
  · simp [h, eq_comm (a := (0 : Bit))]
  · have hw := (one_iff _).mpr h
    rw [hw]
    simp [eq_comm (a := (1 : Bit)), one_iff]

private theorem sat_cons (c : Constraint n) (l : List (Constraint n)) :
    Sat x y (c :: l) ↔ Holds x y c ∧ Sat x y l := by
  simp [Sat]

private theorem sat_flat {α : Type} (l : List α) (f : α → List (Constraint n)) :
    Sat x y (l.flatMap f) ↔ ∀ a ∈ l, Sat x y (f a) := by
  simp only [Sat, List.mem_flatMap]
  grind

private theorem project {α β : Type} (l : List α) (f : α → β) :
    l.zipIdx.map (fun t => f t.1) = l.map f := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map f) (List.zipIdx_map_fst 0 l)

private theorem row_spec (i : Nat) (p : Poly n) :
    Sat x y (row i p) ↔
      (p.map fun m => (m.map x).prod).sum = 0 ∧
      ∀ t ∈ p.zipIdx, y (i, t.2) = (t.1.map x).prod := by
  simp only [row, sat_cons, Holds, sat_flat, gate_spec, List.map_map, Function.comp_def]
  apply and_congr_left
  intro h
  rw [List.map_congr_left h, project p (fun m => (m.map x).prod)]

private theorem nonzero :
    Holds x y (.clause ((List.finRange n).map fun i => (.inl i, 1))) ↔ x ≠ 0 := by
  simp [Holds, List.mem_finRange, one_iff, funext_iff]

private theorem correct (s : List (Poly n)) :
    Good s x ↔ ∃ z, Sat x z (encode s) := by
  simp only [encode, sat_cons, nonzero, sat_flat, row_spec]
  constructor
  · rintro ⟨hx, hs⟩
    refine ⟨fun w => (((s[w.1]?.getD [])[w.2]?.getD []).map x).prod, hx, ?_⟩
    intro a ha
    constructor
    · apply hs
      exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ha)
    · intro b hb
      simp [List.mem_zipIdx_iff_getElem?.mp ha, List.mem_zipIdx_iff_getElem?.mp hb]
  · rintro ⟨z, hx, hz⟩
    refine ⟨hx, fun p hp => ?_⟩
    rw [← List.zipIdx_map_fst 0 s] at hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact (hz a ha).1

private theorem size_flat {α : Type} (l : List α) (f : α × Nat → List (Constraint n))
    (g : α → Nat) (d : Nat) (h : ∀ a j, d + size (f (a,j)) ≤ 4 * g a) (k : Nat) :
    d * l.length + size ((l.zipIdx k).flatMap f) ≤ 4 * (l.map g).sum := by
  induction l generalizing k with
  | nil => simp [size]
  | cons a l ih =>
    specialize ih (k+1)
    specialize h a k
    simp only [size, List.length_cons, Nat.mul_succ, List.zipIdx_cons,
      List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *
    omega

private theorem gate_size (m : Mon n) (w : Wire) :
    1 + size (gate w m) ≤ 4 * (1 + m.length) := by
  simp [gate, size, cost, Function.comp_def]
  omega

private theorem row_size (p : Poly n) (i : Nat) :
    0 + size (row i p) ≤ 4 * (1 + (p.map fun m => 1 + m.length).sum) := by
  have h := size_flat p (fun t => gate (i,t.2) t.1) (fun m => 1 + m.length)
    1 (fun a j => gate_size a (i,j)) 0
  simp only [row, size, List.map_cons, List.sum_cons, cost, List.length_map,
    List.length_zipIdx] at *
  omega

private theorem bound (s : List (Poly n)) : size (encode s) ≤ 4 * inputSize s := by
  have h := size_flat s (fun t => row t.2 t.1)
    (fun p => 1 + (p.map fun m => 1 + m.length).sum) 0 row_size 0
  simp only [inputSize, encode, size, List.map_cons, List.sum_cons, cost,
    List.length_map, List.length_finRange, zero_mul] at *
  omega

end OMA.S_mo_504685_c2

open OMA.S_mo_504685_c2

theorem OMA.solution : type_of% @OMA.S_mo_504685_c2.main := by
  intro n s
  exact ⟨bound s, fun x => correct x s⟩
