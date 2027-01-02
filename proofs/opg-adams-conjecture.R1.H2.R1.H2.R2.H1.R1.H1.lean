import OMAReductions.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H1_R1

/-!
# Splicing a cycle across a reversed tournament arc

This implements the triangle construction of @TheBeems in the reduction.
Read a new cycle starting at b, remove its first arc b → a and keep the
path from a to b. If c is absent, close that path through c. If c occurs,
split the path at c and close the two parts independently.
-/

namespace TournamentSplice

open OMA.S_opg_adams_conjecture

variable {n : ℕ} {adj : Fin n → Fin n → Prop} {a b c : Fin n}

/-- The arc set from x to z with the listed internal vertices in order. -/
def arcs (x : Fin n) (xs : List (Fin n)) (z : Fin n) : Finset (Fin n × Fin n) :=
  ((x :: xs).zip (xs ++ [z])).toFinset

lemma arcs_nil (x z : Fin n) : arcs x [] z = {(x, z)} := by
  simp [arcs]

lemma arcs_cons (x y : Fin n) (ys : List (Fin n)) (z : Fin n) :
    arcs x (y :: ys) z = insert (x, y) (arcs y ys z) := by
  simp [arcs]

lemma split_arcs (x : Fin n) (xs : List (Fin n)) (y : Fin n) (ys : List (Fin n))
    (z : Fin n) : arcs x (xs ++ y :: ys) z = arcs x xs y ∪ arcs y ys z := by
  induction xs generalizing x with
  | nil => simp [arcs_cons, arcs_nil]
  | cons u us ih => simp only [List.cons_append, arcs_cons, ih, Finset.insert_union]

lemma source {x z : Fin n} {xs : List (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ arcs x xs z) : e.1 ∈ x :: xs :=
  (List.of_mem_zip (List.mem_toFinset.mp he)).1

lemma circle (x : Fin n) (xs : List (Fin n)) :
    ((x :: xs).zip ((x :: xs).rotate 1)).toFinset = arcs x xs x := by
  simp [arcs]

/-- Start a circular reading at a specified vertex without changing any arcs. -/
lemma start_at {x : Fin n} {xs : List (Fin n)}
    (hn : (x :: xs).Nodup) (hb : b ∈ x :: xs) :
    ∃ ys : List (Fin n), (b :: ys).Nodup ∧ ys.length = xs.length ∧
      arcs x xs x = arcs b ys b := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨xs, hn, rfl, rfl⟩
  obtain ⟨us, vs, rfl⟩ := List.mem_iff_append.mp hb
  refine ⟨vs ++ x :: us, ?_, by simp; omega, ?_⟩
  · exact List.nodup_append_comm.mp
      (show ((x :: us) ++ b :: vs).Nodup from hn)
  · rw [split_arcs, split_arcs, Finset.union_comm]

/-- The tail of the reversed cycle is a nontrivial path using only old arcs. -/
lemma cut {C : Finset (Fin n × Fin n)} (hc : C ∈ cycles (reverse adj a b))
    (he : (b, a) ∈ C) :
    ∃ xs : List (Fin n), (b :: a :: xs).Nodup ∧ xs ≠ [] ∧
      (∀ e ∈ arcs a xs b, adj e.1 e.2) ∧ C = insert (b, a) (arcs a xs b) := by
  obtain ⟨l, hn, hl, hr, rfl⟩ := hc
  cases l with
  | nil => simp at hl
  | cons x ys =>
    rw [circle] at he ⊢
    have hr' : ∀ e ∈ arcs x ys x, reverse adj a b e.1 e.2 := by
      rw [← circle]
      exact fun e h => hr e (List.mem_toFinset.mp h)
    obtain ⟨zs, hz, hlen, eq⟩ := start_at hn (source he)
    rw [eq] at he hr' ⊢
    cases zs with
    | nil => simp at hlen hl; omega
    | cons y xs =>
      rw [arcs_cons] at he hr' ⊢
      have no : ∀ e ∈ arcs y xs b, e.1 ≠ b := by
        intro e hm h
        have hs := source hm
        rw [h] at hs
        exact hz.notMem hs
      have ha : a = y := by
        rcases Finset.mem_insert.mp he with h | h
        · exact congrArg Prod.snd h
        · exact (no _ h rfl).elim
      subst y
      refine ⟨xs, hz, ?_, ?_, rfl⟩
      · intro h
        subst xs
        simp at hlen hl
        omega
      · intro e hm
        rcases hr' e (Finset.mem_insert_of_mem hm) with h | h
        · exact h.1
        · exact (no e hm h.1).elim

/-- Add a closing arc to a path with a nonempty list of internal vertices. -/
lemma close_path {xs : List (Fin n)} (hn : (b :: a :: xs).Nodup) (hx : xs ≠ [])
    (hba : adj b a) (h : ∀ e ∈ arcs a xs b, adj e.1 e.2) :
    insert (b, a) (arcs a xs b) ∈ cycles adj := by
  have hl : 0 < xs.length := List.length_pos_iff.mpr hx
  refine ⟨b :: a :: xs, hn, by simp; omega, ?_, ?_⟩
  · intro e he
    have he' := List.mem_toFinset.mpr he
    rw [circle, arcs_cons] at he'
    rcases Finset.mem_insert.mp he' with rfl | hm
    · exact hba
    · exact h e hm
  · rw [circle, arcs_cons]

/-- The closing arc does not occur in the path before it is added. -/
lemma erase_close {xs : List (Fin n)} (hn : (b :: a :: xs).Nodup) :
    (insert (b, a) (arcs a xs b)).erase (b, a) = arcs a xs b :=
  Finset.erase_insert fun h => hn.notMem (source h)

/-- A path closed against a tournament arc must have an internal vertex. -/
lemma internal {xs : List (Fin n)} (hab : ¬ adj a b)
    (h : ∀ e ∈ arcs a xs b, adj e.1 e.2) : xs ≠ [] := by
  rintro rfl
  exact hab (h (a, b) (by simp [arcs_nil]))

end TournamentSplice

open TournamentSplice OMA.S_opg_adams_conjecture

theorem OMA.solution : OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n adj hloop ht pairs a b c hab hbc hca C hc
  have ab : a ≠ b := by rintro rfl; exact hloop _ hab
  have bc : b ≠ c := by rintro rfl; exact hloop _ hbc
  have ca : c ≠ a := by rintro rfl; exact hloop _ hca
  obtain ⟨xs, hn, hxs, hpath, rfl⟩ := cut hc.1 hc.2
  by_cases hmem : c ∈ xs
  · -- Split the original path at c.
    right
    obtain ⟨us, vs, rfl⟩ := List.mem_iff_append.mp hmem
    rw [split_arcs] at hpath ⊢
    have hu : ∀ e ∈ arcs a us c, adj e.1 e.2 :=
      fun e he => hpath e (Finset.mem_union_left _ he)
    have hv : ∀ e ∈ arcs c vs b, adj e.1 e.2 :=
      fun e he => hpath e (Finset.mem_union_right _ he)
    have nd : ((a :: us) ++ c :: vs).Nodup := (List.nodup_cons.mp hn).2
    obtain ⟨nu, nv, sep⟩ := List.nodup_append.mp nd
    have du : (c :: a :: us).Nodup :=
      List.nodup_cons.mpr ⟨fun h => sep c h c (by simp) rfl, nu⟩
    have dv : (b :: c :: vs).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hn.notMem (List.mem_append_right (a :: us) h), nv⟩
    have path₁ := close_path du (internal ((ht _ _ ca).mp hca) hu) hca hu
    have path₂ := close_path dv (internal ((ht _ _ bc).mp hbc) hv) hbc hv
    refine ⟨(insert (c, a) (arcs a us c), insert (b, c) (arcs c vs b)),
      ⟨path₁, path₂, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
    · intro e he d hd eq
      rcases Finset.mem_insert.mp he with rfl | he
      · rfl
      have hs := source he
      rw [eq] at hs
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact (hn.notMem (List.mem_append_left (c :: vs) hs)).elim
      · exact (sep _ hs _ (source hd) rfl).elim
    · simp only [erase_close du, erase_close dv]
  · -- Joining through c yields an old cycle distinct from the triangle.
    left
    have cn : (c :: a :: xs).Nodup :=
      List.nodup_cons.mpr ⟨by simp [ca, hmem], (List.nodup_cons.mp hn).2⟩
    have bn : (b :: c :: a :: xs).Nodup :=
      List.nodup_cons.mpr ⟨by rw [List.mem_cons]; exact not_or.mpr ⟨bc, hn.notMem⟩, cn⟩
    have extpath : ∀ e ∈ arcs c (a :: xs) b, adj e.1 e.2 := by
      intro e he
      rw [arcs_cons] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hca
      · exact hpath e he
    have cyc := close_path bn (List.cons_ne_nil _ _) hbc extpath
    refine ⟨insert (b, c) (arcs c (a :: xs) b),
      ⟨⟨⟨cyc, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp
    · simp [arcs_cons]
    · intro eq
      have h := Set.mem_singleton_iff.mp eq
      cases xs with
      | nil => exact hxs rfl
      | cons x ys =>
        have ax : (a, x) ∈ insert (b, c) (arcs c (a :: x :: ys) b) := by
          simp [arcs_cons]
        rw [h] at ax
        have xb : x ≠ b := by
          intro hxb
          exact hn.notMem (by simp [hxb])
        simp [ab, ca.symm, xb] at ax
    · have fresh : (c, a) ∉ arcs a xs b := fun h => cn.notMem (source h)
      dsimp only
      rw [erase_close bn, arcs_cons, Finset.erase_insert fresh]
