import OMAStatements.S_mo_40583_c2

namespace OMA.S_mo_40583_c2
open Finset

variable {d n x y : ℕ}

private lemma bound {a : Cell d → ℕ} (h : a ∈ Sol d n x y) (c : Cell d) :
    a c ≤ n := by
  exact (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans h.2.2.le

private lemma finiteSol (d n x y : ℕ) : (Sol d n x y).Finite := by
  apply (Set.Finite.pi' (fun _ : Cell d => Set.finite_Iic n)).subset
  exact fun _ h c => bound h c

private lemma base (d x y : ℕ) :
    omega d 0 x y = (if x = 0 ∧ y = 0 then 1 else 0) := by
  have h : Sol d 0 x y = if x = 0 ∧ y = 0 then {(0 : Cell d → ℕ)} else ∅ := by
    ext a
    by_cases ha : a = 0
    · subst a
      split <;> simp_all [Sol, eq_comm]
    · have hn : a ∉ Sol d 0 x y := fun hm =>
        ha (funext fun c => Nat.eq_zero_of_le_zero (bound hm c))
      split <;> simp [ha, hn]
  unfold omega
  rw [h]
  split <;> simp

private def bump (c : Cell d) (k : ℕ) (a : Cell d → ℕ) (i : Cell d) :=
  a i + if c = i then k else 0

private lemma addCell (c : Cell d) (k : ℕ) (a : Cell d → ℕ) :
    bump c k a ∈ Sol d n x y ↔
    (∑ i, i.val.1.val * a i) + c.val.1.val*k = x ∧
    (∑ i, i.val.2.val * a i) + c.val.2.val*k = y ∧ (∑ i, a i) + k = n := by
  simp [Sol, bump, mul_add, mul_ite, sum_add_distrib]

private lemma removeCell (c : Cell d) (k : ℕ) (a : Cell d → ℕ) (h : k ≤ a c) :
    ∃ b, bump c k b = a := by
  refine ⟨fun i => a i - if c = i then k else 0, ?_⟩
  funext i
  by_cases hi : c = i
  · subst i
    simp [bump, Nat.sub_add_cancel h]
  · simp [bump, hi]

private lemma layer (c : Cell d) (k : ℕ) (hk : k ≤ n) :
    ((finiteSol d n x y).toFinset.filter (fun a => k ≤ a c)).card =
    if c.val.1.val*k ≤ x ∧ c.val.2.val*k ≤ y then
      omega d (n-k) (x-c.val.1.val*k) (y-c.val.2.val*k) else 0 := by
  split
  next h =>
    unfold omega
    rw [Set.ncard_eq_toFinset_card _ (finiteSol ..)]
    symm
    apply card_bij (fun a _ => bump c k a)
    · intro a ha
      simp only [Set.Finite.mem_toFinset, Sol, Set.mem_ofPred_eq] at ha
      rw [mem_filter, Set.Finite.mem_toFinset, addCell]
      refine ⟨?_, by simp [bump]⟩
      omega
    · intro a _ b _ hab
      funext i
      exact Nat.add_right_cancel (congrFun hab i)
    · intro a ha
      rw [mem_filter, Set.Finite.mem_toFinset] at ha
      obtain ⟨b, rfl⟩ := removeCell c k a ha.2
      have hb := (addCell c k b).mp ha.1
      refine ⟨b, ?_, rfl⟩
      simp only [Set.Finite.mem_toFinset, Sol, Set.mem_ofPred_eq]
      omega
  next h =>
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_filter, Set.Finite.mem_toFinset] at ha
    obtain ⟨b, rfl⟩ := removeCell c k a ha.2
    have hb := (addCell c k b).mp ha.1
    omega

private lemma count (d n x y : ℕ) : n * omega d n x y = lower d n x y := by
  let s := (finiteSol d n x y).toFinset
  calc
    _ = ∑ a ∈ s, ∑ c, a c := by
      rw [sum_congr (s₂ := s) rfl (g := fun _ => n) (fun a ha =>
        ((Set.Finite.mem_toFinset _).mp ha).2.2)]
      simp [s, omega, Set.ncard_eq_toFinset_card _ (finiteSol d n x y), Nat.mul_comm]
    _ = lower d n x y := by
      rw [sum_comm]
      unfold lower
      apply sum_congr rfl
      intro c _
      calc
        _ = ∑ a ∈ s, ∑ r ∈ range n, if r+1 ≤ a c then 1 else 0 := by
          apply sum_congr rfl
          intro a ha
          have h := bound ((Set.Finite.mem_toFinset _).mp ha) c
          have he : (range n).filter (fun r => r+1 ≤ a c) = range (a c) := by
            ext r
            simp only [mem_filter, mem_range]
            omega
          rw [sum_boole, he, card_range, Nat.cast_id]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro r hr
          rw [sum_boole, Nat.cast_id]
          exact layer c (r+1) (mem_range.mp hr)

private abbrev graph (d n x y : ℕ) : Matrix (Box n x y) (Box n x y) ℚ :=
  Matrix.of (edge d)

private lemma stepSum (u : Box n x y) (c : Cell d) (k : ℕ) (hk : k ≤ u.1.val)
    (f : Box n x y → ℚ)
    (hf : ∀ v : Box n x y, v.1.val + k = u.1.val →
      f v = omega d v.1.val v.2.1.val v.2.2.val) :
    (∑ v : Box n x y,
      (if v.1.val + k = u.1.val ∧
       v.2.1.val + c.val.1.val * k = u.2.1.val ∧
       v.2.2.val + c.val.2.val * k = u.2.2.val then (1 : ℚ) else 0) * f v) =
    ↑(if c.val.1.val*k ≤ u.2.1.val ∧ c.val.2.val*k ≤ u.2.2.val then
      omega d (u.1.val-k) (u.2.1.val-c.val.1.val*k) (u.2.2.val-c.val.2.val*k) else 0) := by
  by_cases h : c.val.1.val*k ≤ u.2.1.val ∧ c.val.2.val*k ≤ u.2.2.val
  · let w : Box n x y := (⟨u.1.val-k, by omega⟩,
      ⟨u.2.1.val-c.val.1.val*k, by omega⟩, ⟨u.2.2.val-c.val.2.val*k, by omega⟩)
    rw [if_pos h, sum_eq_single w]
    · rw [if_pos (by dsimp [w]; omega), one_mul, hf w (by dsimp [w]; omega)]
    · intro v _ hv
      rw [if_neg, zero_mul]
      intro he
      apply hv
      apply Prod.ext
      · apply Fin.ext
        dsimp [w]
        omega
      · apply Prod.ext <;> apply Fin.ext <;> dsimp [w] <;> omega
    · simp
  · rw [if_neg h, Nat.cast_zero]
    apply sum_eq_zero
    intro v _
    rw [if_neg (by omega), zero_mul]

private lemma walks (d t : ℕ) (u : Box n x y) (ht : u.1.val ≤ t) :
    (graph d n x y ^ t) u (0,0,0) = ↑(omega d u.1.val u.2.1.val u.2.2.val) := by
  induction t generalizing u with
  | zero =>
    have hu : u.1.val = 0 := by omega
    have he : u = (0,0,0) ↔ u.2.1.val = 0 ∧ u.2.2.val = 0 := by
      constructor
      · rintro rfl
        simp
      · intro h
        exact Prod.ext (Fin.ext hu) (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    rw [pow_zero, Matrix.one_apply, hu, base]
    simp [he]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hu : u.1.val = 0
    · simp [graph, edge, hu]
      simpa [graph, hu] using ih u (by omega)
    · simp only [graph, Matrix.of_apply, edge, if_neg hu, div_mul_eq_mul_div,
        ← Finset.sum_div]
      apply (div_eq_iff (by exact_mod_cast hu : (u.1.val : ℚ) ≠ 0)).mpr
      rw [mul_comm, ← Nat.cast_mul, count]
      unfold lower
      simp only [Nat.cast_sum, Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      have hr' := mem_range.mp hr
      apply stepSum u c (r+1) hr'
      intro v hv
      exact ih v (by omega)

private lemma formula (d n x y : ℕ) : test d n x y = ↑(omega d n x y) :=
  walks d n (n := n) (x := x) (y := y) (Fin.last n, Fin.last x, Fin.last y) le_rfl

end OMA.S_mo_40583_c2

open OMA.S_mo_40583_c2

theorem OMA.solution : type_of% @OMA.S_mo_40583_c2.main := by
  intro d n x y
  refine ⟨?_, ?_, count d n x y, base d x y⟩
  · rw [formula, formula, Nat.cast_inj]
  · rw [← count, ← count]
    ring
