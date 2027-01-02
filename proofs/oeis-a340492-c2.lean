import OMAStatements.S_oeis_a340492_c2
open OMA.S_oeis_a340492_c2

namespace Table
variable {n : ℕ}

def Hit (r : Nat.Partition n) (c : Col n) (d : ℕ) : Prop :=
  0 < d ∧ ∃ j : ℕ, 0 < j ∧ r.parts = c.2.parts + Multiset.replicate j d

lemma weight {r : Nat.Partition n} {c : Col n} {d j : ℕ}
    (h : r.parts = c.2.parts + Multiset.replicate j d) :
    n = c.1.val + j * d := by
  simpa [Multiset.sum_replicate, r.parts_sum, c.2.parts_sum] using
    congrArg Multiset.sum h

lemma unique {r : Nat.Partition n} {c : Col n} {d e : ℕ}
    (hd : Hit r c d) (he : Hit r c e) : d = e := by
  obtain ⟨_, j, hj, h⟩ := hd
  obtain ⟨_, k, _, g⟩ := he
  have eq := add_left_cancel (h.symm.trans g)
  have m : d ∈ Multiset.replicate j d := Multiset.mem_replicate.mpr ⟨hj.ne', rfl⟩
  rw [eq] at m
  exact (Multiset.mem_replicate.mp m).2

open Classical in
noncomputable def entry (r : Nat.Partition n) (c : Col n) :=
  if h : ∃ d, Hit r c d then h.choose else 0

lemma spec {r : Nat.Partition n} {c : Col n} {d : ℕ} (hd : 0 < d) :
    entry r c = d ↔ Hit r c d := by
  unfold entry
  split
  next h =>
    exact ⟨fun e => e ▸ h.choose_spec, unique h.choose_spec⟩
  next h => exact iff_of_false (Ne.symm hd.ne') (fun g => h ⟨d, g⟩)

lemma col_ext (a b : Col n) (h : a.2.parts = b.2.parts) : a = b := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  change p.parts = q.parts at h
  have e : i = j := Fin.ext (p.parts_sum.symm.trans ((congrArg Multiset.sum h).trans q.parts_sum))
  subst j
  rw [Nat.Partition.ext h]

lemma row (r : Nat.Partition n) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun c => entry r c = d)).card = r.parts.count d := by
  let f (c : Col n) := (n - c.1.val) / d
  have index (c : Col n) (j : ℕ) (e : r.parts = c.2.parts + Multiset.replicate j d) :
      f c = j := by
    have w := weight e
    unfold f
    rw [show n - c.1.val = j * d by omega, Nat.mul_div_cancel _ hd]
  have get (c : Col n) (hc : entry r c = d) :
      0 < f c ∧ r.parts = c.2.parts + Multiset.replicate (f c) d := by
    obtain ⟨_, j, hj, e⟩ := (spec hd).mp hc
    rw [index c j e]
    exact ⟨hj, e⟩
  have size : (Finset.Icc 1 (r.parts.count d)).card = r.parts.count d := by
    rw [Nat.card_Icc]; omega
  refine Eq.trans ?_ size
  refine Finset.card_bij (fun c _ => f c) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hp, e⟩ := get c (Finset.mem_filter.mp hc).2
    refine Finset.mem_Icc.mpr ⟨hp, Multiset.le_count_iff_replicate_le.mpr ?_⟩
    rw [e]
    exact le_add_self
  · intro a ha b hb eq
    have ea := (get a (Finset.mem_filter.mp ha).2).2
    have eb := (get b (Finset.mem_filter.mp hb).2).2
    rw [show f a = f b from eq] at ea
    exact col_ext a b (add_right_cancel (ea.symm.trans eb))
  · intro j hj
    obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hj
    let m := r.parts - Multiset.replicate j d
    have e : r.parts = m + Multiset.replicate j d :=
      (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hl)).symm
    have w : n = m.sum + j * d := by
      simpa [r.parts_sum, Multiset.sum_replicate] using congrArg Multiset.sum e
    have lt : m.sum < n := by have := Nat.mul_pos hp hd; omega
    let c : Col n := ⟨⟨m.sum, lt⟩, ⟨m, fun h =>
      r.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h), rfl⟩⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (spec hd).mpr ⟨hd,j,hp,e⟩⟩,
      index c j e⟩

end Table
open Table

theorem OMA.solution : type_of% @OMA.S_oeis_a340492_c2.main := by
  intro n _
  refine ⟨entry, ?_, row, ?_, ?_, ?_⟩
  · unfold Col
    rw [Fintype.card_prod, Fintype.card_sigma,
      ← Fin.sum_univ_eq_sum_range (fun k => Fintype.card (Nat.Partition k)) n]
  · intro c d hd
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨_, j, _, e⟩ := (spec hd).mp hr
      have w := weight e
      exact ⟨j, by rw [Nat.mul_comm d j]; omega⟩
    · rintro ⟨j, hj⟩
      rw [Nat.mul_comm] at hj
      have lt := c.1.isLt
      have hp : 0 < j := Nat.pos_of_ne_zero (by intro z; rw [z, zero_mul] at hj; omega)
      let r : Nat.Partition n := {
        parts := c.2.parts + Multiset.replicate j d
        parts_pos := by
          intro i hi
          rcases Multiset.mem_add.mp hi with h | h
          · exact c.2.parts_pos h
          · exact (Multiset.mem_replicate.mp h).2.symm ▸ hd
        parts_sum := by
          simp only [Multiset.sum_add, c.2.parts_sum, Multiset.sum_replicate, smul_eq_mul]
          omega }
      exact ⟨r, (spec hd).mpr ⟨hd, j, hp, rfl⟩⟩
  · intro c d hd r s hr hs
    obtain ⟨_, j, _, e⟩ := (spec hd).mp hr
    obtain ⟨_, k, _, g⟩ := (spec hd).mp hs
    have eq := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel ((weight e).symm.trans (weight g)))
    subst k
    exact Nat.Partition.ext (e.trans g.symm)
  · apply Finset.sum_congr rfl
    intro r _
    have same : (Finset.univ.filter (fun c => 0 < entry r c)) =
        (Finset.univ.filter (fun c => entry r c ∈ r.parts.toFinset)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
      constructor
      · intro h
        obtain ⟨_, j, hj, e⟩ := (spec h).mp rfl
        exact e.symm ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hj.ne', rfl⟩))
      · exact fun h => r.parts_pos h
    rw [same, ← Finset.sum_card_fiberwise_eq_card_filter, ← Multiset.toFinset_sum_count_eq r.parts]
    exact Finset.sum_congr rfl fun d h => row r d (r.parts_pos (Multiset.mem_toFinset.mp h))
