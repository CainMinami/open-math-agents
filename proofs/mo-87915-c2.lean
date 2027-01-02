import OMAStatements.S_mo_87915_c2

open OMA.S_mo_87915_c2

theorem OMA.solution : type_of% @OMA.S_mo_87915_c2.main := by
  classical
  intro n hn ho
  have size : Fintype.card (Vertex n) = n := by
    simp only [Vertex, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
    calc
      _ = ∏ p : ↥n.primeFactors, p.val ^ n.factorization p.val := by
        apply Finset.prod_congr rfl
        intro p _
        have h : n.factorization p.val ≠ 0 := Finsupp.mem_support_iff.mp p.property
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p.val)]
      _ = n := by
        rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
        exact Nat.prod_factorization_pow_eq_self (by omega)
  refine ⟨size, ?_, ?_⟩
  · have large (p : ↥n.primeFactors) : 3 ≤ p.val := by
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp p.property
      have h := hp.two_le
      by_contra! hlt
      rw [show p.val = 2 by omega] at hd
      obtain ⟨k, hk⟩ := ho
      obtain ⟨l, hl⟩ := hd
      omega
    let v (i : Fin 3) : Vertex n := fun p =>
      (⟨i.val, lt_of_lt_of_le i.isLt (large p)⟩,
       ⟨0, pow_pos (by have := large p; omega) _⟩)
    refine ⟨v 0, v 1, v 2, ?_, ?_, ?_⟩ <;> intro p he <;>
      have hh := congrArg Fin.val he <;> simp [v] at hh
  intro a b c hab hbc hca
  let S := fun p : ↥n.primeFactors =>
    ({(a p).1, (b p).1, (c p).1} : Finset (Fin p.val))
  let T := fun p : ↥n.primeFactors =>
    ↥(S p)ᶜ × Fin (p.val ^ (n.factorization p.val - 1))
  have good (p : ↥n.primeFactors) (i : Fin p.val) :
      i ∈ (S p)ᶜ ↔ i ≠ (a p).1 ∧ i ≠ (b p).1 ∧ i ≠ (c p).1 := by
    simp [S]
  let e : {x : Vertex n // Adj x a ∧ Adj x b ∧ Adj x c} ≃ (∀ p, T p) :=
    { toFun := fun x p => (⟨(x.val p).1, (good p _).mpr
        ⟨x.property.1 p, x.property.2.1 p, x.property.2.2 p⟩⟩, (x.val p).2)
      invFun := fun y => ⟨fun p => ((y p).1.val, (y p).2),
        fun p => ((good p _).mp (y p).1.property).1,
        fun p => ((good p _).mp (y p).1.property).2.1,
        fun p => ((good p _).mp (y p).1.property).2.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ← Finset.prod_attach,
    ← Finset.univ_eq_attach]
  conv_rhs => lhs; rw [← size]
  simp only [Vertex, T, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  have hs : (S p).card = 3 := by
    simp [S, hab p, hbc p, (hca p).symm]
  have hle := Finset.card_le_univ (S p)
  rw [hs, Fintype.card_fin] at hle
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast (by omega : p.val ≠ 0)
  rw [Finset.card_compl, hs, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hle,
    Nat.cast_mul]
  push_cast
  field_simp
