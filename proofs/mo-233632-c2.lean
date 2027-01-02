import OMAStatements.S_mo_233632_c2
namespace OMA.S_mo_233632_c2
variable {X : Type} {n : ℕ}

private theorem copies_size (i : Fin n) (k : ℕ) :
    nodes (copies (X := X) i k) = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies, nodes, ih]; omega

private theorem word_size (m : ℕ) (hm : 0 < m) (x : Fin n → ℤ) (l : List (Fin n)) :
    nodes (word (X := X) m x l) ≤ 1 + l.length * (2*m+2) := by
  induction l with
  | nil => simp [word, nodes]
  | cons i l ih =>
    have h := Int.emod_lt_of_pos (x i) (show (0 : ℤ) < m by omega)
    simp only [word, nodes, copies_size, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem bound (T : Finset (Fin n → ℤ)) :
    work T ≤ (T.card^3 + T.card^2 + 4*T.card) * (11 + n*(2*T.card+2)) := by
  have h (j : Checks T) :
      nodes (equation T j).1 + nodes (equation T j).2 + 1 ≤ 11 + n*(2*T.card+2) := by
    rcases j with ⟨a,b,c⟩ | ⟨a,b⟩ | a | a | a | a
    all_goals simp only [equation, nodes]
    all_goals try omega
    have h := word_size (X := T) T.card (Finset.card_pos.mpr ⟨_, a.property⟩) a.val (List.finRange n)
    rw [List.length_finRange] at h
    omega
  unfold work
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  simp [Checks, Fintype.card_sum, Fintype.card_prod]
  exact le_of_eq (by ring)

private theorem count (T : Finset (Fin n → ℤ)) :
    Fintype.card (Cert T n) = T.card ^ (1 + T.card^2 + T.card + n) := by
  simp only [Cert, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    pow_add, pow_one, sq, pow_mul, mul_assoc]

section
variable [AddCommGroup X]

private def table (g : Fin n → X) : Cert X n := (0, (· + ·), Neg.neg, g)

private theorem copies_eval (g : Fin n → X) (i : Fin n) (k : ℕ) :
    eval (table g) (copies i k) = k • g i := by
  induction k with
  | zero => simp [copies, eval, table]
  | succ k ih =>
    change eval (table g) (copies i k) + g i = _
    rw [ih, succ_nsmul]

private theorem residue [Fintype X] (x : X) (z : ℤ) (m : ℕ) (hm : Fintype.card X = m) :
    (z % (m : ℤ)).toNat • x = z • x := by
  subst m
  have hp : (0 : ℤ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  have h := congrArg (fun a : ℤ => a • x) (Int.emod_add_mul_ediv z (Fintype.card X))
  rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, card_nsmul_eq_zero, smul_zero, add_zero] at h
  exact h

private theorem word_eval [Fintype X] (g : Fin n → X) (m : ℕ) (hm : Fintype.card X = m)
    (x : Fin n → ℤ) :
    eval (table g) (word m x (List.finRange n)) = ∑ i, x i • g i := by
  have aux (l : List (Fin n)) :
      eval (table g) (word m x l) = (l.map fun i => x i • g i).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change eval (table g) (copies i _) + eval (table g) (word m x l) = _
      rw [copies_eval, residue _ _ m hm, ih, List.map_cons, List.sum_cons]
  rw [aux, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

private theorem expansion (f : (Fin n → ℤ) →+ X) (x : Fin n → ℤ) :
    (∑ i, x i • f (Pi.single i 1)) = f x := by
  simp_rw [← map_zsmul, ← Pi.single_smul', zsmul_eq_mul, mul_one, Int.cast_id]
  rw [← map_sum, Finset.univ_sum_single]
end

private theorem sound (T : Finset (Fin n → ℤ)) (c : Cert T n) (h : accepts T c) :
    ∃ L, IsTile T L := by
  let : Zero T := ⟨c.1⟩
  let : Add T := ⟨c.2.1⟩
  let : Neg T := ⟨c.2.2.1⟩
  let : AddCommGroup T := {
    zero := c.1
    add := c.2.1
    neg := c.2.2.1
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := fun a b d => h (.inl (a,b,d))
    add_comm := fun a b => h (.inr (.inl (a,b)))
    zero_add := fun a => h (.inr (.inr (.inl a)))
    add_zero := fun a => h (.inr (.inr (.inr (.inl a))))
    neg_add_cancel := fun a => h (.inr (.inr (.inr (.inr (.inl a))))) }
  let g := c.2.2.2
  let f : (Fin n → ℤ) →+ T := AddMonoidHom.mk' (fun z => ∑ i, z i • g i)
    (by intros; simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib])
  have hf (a : T) : f a.val = a := by
    change (∑ i, a.val i • g i) = a
    rw [← word_eval g T.card (Fintype.card_coe T)]
    exact h (.inr (.inr (.inr (.inr (.inr a)))))
  refine ⟨f.ker, AddSubgroup.finiteIndex_ker f, ?_, ?_⟩
  · intro a b x y he
    have ha : f a.val = 0 := a.property
    have hb : f b.val = 0 := b.property
    have hh := congrArg f he
    rw [map_add, map_add, ha, hb, hf, hf, add_zero, add_zero] at hh
    subst y
    exact Subtype.ext (add_left_cancel he)
  · intro z
    refine ⟨f z, ⟨z - (f z).val, ?_⟩, by dsimp; abel⟩
    change f (z - (f z).val) = 0
    rw [map_sub, hf, sub_self]

private theorem complete (T : Finset (Fin n → ℤ)) (L : AddSubgroup (Fin n → ℤ))
    (h : IsTile T L) : ∃ c, accepts T c := by
  let q := QuotientAddGroup.mk' L
  have bij : Function.Bijective (fun a : T => q a.val) := by
    constructor
    · intro a b he
      have hab : -a.val + b.val ∈ L := QuotientAddGroup.eq.mp he
      let d : L := ⟨_, hab⟩
      have hd : a.val + d.val = b.val + (0 : L).val := by
        change a.val + (-a.val + b.val) = b.val + 0
        abel
      have hz := h.2.1 d 0 a b hd
      rw [hz] at hd
      exact Subtype.ext (add_right_cancel hd)
    · intro y
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective L y
      obtain ⟨a, d, hd⟩ := h.2.2 z
      have hz : q d.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr d.property
      refine ⟨a, ?_⟩
      change q a.val = q z
      rw [hd, map_add, hz, add_zero]
  let e : T ≃ ((Fin n → ℤ) ⧸ L) := Equiv.ofBijective _ bij
  let _ := e.addCommGroup
  let f := e.addEquiv.symm.toAddMonoidHom.comp q
  have hf (a : T) : f a.val = a := e.symm_apply_apply a
  let g := fun i : Fin n => f (Pi.single i 1)
  refine ⟨table g, ?_⟩
  intro j
  rcases j with ⟨a,b,d⟩ | ⟨a,b⟩ | a | a | a | a
  · exact add_assoc a b d
  · exact add_comm a b
  · exact zero_add a
  · exact add_zero a
  · exact neg_add_cancel a
  · change eval (table g) (word T.card a.val (List.finRange n)) = a
    rw [word_eval g _ (Fintype.card_coe T), expansion f, hf]

end OMA.S_mo_233632_c2

open OMA.S_mo_233632_c2

theorem OMA.solution : type_of% @OMA.S_mo_233632_c2.main := by
  intro n T
  refine ⟨?_, count T, bound T⟩
  unfold search
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨c, hc⟩ => sound T c hc, fun ⟨L, hL⟩ => complete T L hL⟩
