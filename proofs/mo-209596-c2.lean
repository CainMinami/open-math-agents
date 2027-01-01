import OMAStatements.S_mo_209596_c2

open Finset Module OMA.S_mo_209596_c2

namespace DehnSommerville

private lemma cancelRanks (r : ℕ → ℤ) (m : ℕ) :
    (∑ i ∈ range m, (-1 : ℤ)^(i+1) * (r i + r (i+1))) =
      (-1 : ℤ)^m * r m - r 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

variable {n d : ℕ} {K : Finset (Finset (Fin n))} {s : Finset (Fin n)}

private noncomputable def rk (K : Finset (Finset (Fin n))) (s : Finset (Fin n)) (i : ℕ) : ℤ :=
  finrank (ZMod 2) (LinearMap.range (cob K s i))

private lemma countCells (h : LocalDuality K s d) (i : ℕ) (hi : i < d) :
    ((cells K s (i+1)).card : ℤ) =
      rk K s i + rk K s (i+1) + (if i+1 = d then 1 else 0) := by
  obtain ⟨hle, ⟨e⟩⟩ := h i hi
  have q := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (cob K s i)).comap (LinearMap.ker (cob K s (i+1))).subtype)
  rw [e.finrank_eq, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
    finrank_pi, Fintype.card_fin] at q
  have a := LinearMap.finrank_range_add_finrank_ker (cob K s (i+1))
  rw [← q, finrank_pi, Fintype.card_coe] at a
  unfold rk
  rw [← a]
  push_cast
  split <;> ring

private lemma localSum (hd : 0 < d) (hb : ∀ t ∈ K, t.card ≤ d)
    (hs : s.Nonempty) (h : LocalDuality K s d) :
    (∑ t ∈ K with s ⊆ t, (-1 : ℤ)^t.card) = (-1 : ℤ)^d := by
  have empty0 : cells K s 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨_, hst, ht0⟩ := mem_filter.mp ht
    exact (hs.mono hst).card_pos.ne' ht0
  have emptyTop : cells K s (d+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨htK, _, htd⟩ := mem_filter.mp ht
    have bound := hb t htK
    omega
  have r0 : rk K s 0 = 0 := by
    have a := LinearMap.finrank_range_le (cob K s 0)
    rw [finrank_pi, Fintype.card_coe, Finset.card_eq_zero.mpr empty0] at a
    simp [rk, Nat.eq_zero_of_le_zero a]
  have rd : rk K s d = 0 := by
    have a := (LinearMap.range (cob K s d)).finrank_le
    rw [finrank_pi, Fintype.card_coe, Finset.card_eq_zero.mpr emptyTop] at a
    simp [rk, Nat.eq_zero_of_le_zero a]
  have maps : ∀ t ∈ K.filter (fun t => s ⊆ t), t.card ∈ range (d+1) :=
    fun t ht => mem_range.mpr (Nat.lt_succ_of_le (hb t (mem_filter.mp ht).1))
  calc
    _ = ∑ i ∈ range (d+1), (-1 : ℤ)^i * (cells K s i).card := by
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) maps]
      refine sum_congr rfl fun i _ => ?_
      rw [filter_filter]
      change (∑ t ∈ cells K s i, (-1 : ℤ)^t.card) = _
      calc
        _ = ∑ _t ∈ cells K s i, (-1 : ℤ)^i := by
          refine sum_congr rfl fun t ht => ?_
          rw [(mem_filter.mp ht).2.2]
        _ = _ := by simp [mul_comm]
    _ = (∑ i ∈ range d, (-1 : ℤ)^(i+1) * (rk K s i + rk K s (i+1))) +
        ∑ i ∈ range d, if i+1 = d then (-1 : ℤ)^(i+1) else 0 := by
      rw [sum_range_succ', empty0, card_empty, Nat.cast_zero, mul_zero, add_zero,
        ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [countCells h i (mem_range.mp hi)]
      split <;> ring
    _ = _ := by
      rw [cancelRanks, rd, r0, mul_zero, sub_zero, zero_add,
        sum_eq_single_of_mem (d-1) (mem_range.mpr (by omega : d-1 < d))]
      · simp [Nat.sub_add_cancel hd]
      · intro b _ hne
        rw [if_neg (by omega : b+1 ≠ d)]

end DehnSommerville

open DehnSommerville

theorem OMA.solution : type_of% @OMA.S_mo_209596_c2.main := by
  intro n d K hd he hb hc hp x
  let w (s : Finset (Fin n)) := ∏ v ∈ s, x v
  let a (t : Finset (Fin n)) := (-1 : ℤ)^t.card
  have expand (t : Finset (Fin n)) (ht : t ∈ K) :
      (∏ v ∈ t, (1 + x v)) = ∑ s ∈ K with s ⊆ t, w s := by
    have eq : K.filter (fun s => s ⊆ t) = t.powerset := by
      ext s
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨hc t ht s h, h⟩⟩
    rw [eq, prod_one_add]
  calc
    _ = ∑ t ∈ K, ∑ s ∈ K, if s ⊆ t then a t * w s else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [expand t ht, mul_sum, sum_filter]
    _ = ∑ s ∈ K, (∑ t ∈ K with s ⊆ t, a t) * w s := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_mul, sum_filter]
    _ = ∑ s ∈ K, ((-1 : ℤ)^d * w s +
        if s = ∅ then (∑ t ∈ K, a t) - (-1 : ℤ)^d else 0) := by
      refine sum_congr rfl fun s hs => ?_
      by_cases h : s = ∅
      · subst s
        simp [w]
      · have hn := nonempty_iff_ne_empty.mpr h
        rw [if_neg h, add_zero, show (∑ t ∈ K with s ⊆ t, a t) = (-1 : ℤ)^d from
          localSum hd hb hn (hp s hs hn)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq' K ∅]
      simp [he, a, w]

