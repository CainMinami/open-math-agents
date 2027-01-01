import OMAStatements.S_mo_129276_c2

open OMA.S_mo_129276_c2 Set

private lemma closer {a b : ℤ} {u v : ℝ}
    (h : (0 ≤ a ↔ 0 ≤ b)) (hab : |a| < |b|)
    (hu : (a : ℝ) ≤ u ∧ u < (a : ℝ) + 1)
    (hv : (b : ℝ) ≤ v ∧ v < (b : ℝ) + 1) : |u| ≤ |v| := by
  by_cases ha : 0 ≤ a
  · have hb := h.mp ha
    rw [abs_of_nonneg ha, abs_of_nonneg hb] at hab
    have t : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    rw [abs_of_nonneg ((show (0 : ℝ) ≤ a by exact_mod_cast ha).trans hu.1)]
    exact (hu.2.le.trans (t.trans hv.1)).trans (le_abs_self _)
  · have hb : ¬ 0 ≤ b := mt h.mpr ha
    rw [abs_of_neg (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge hb)] at hab
    have t : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    have s : (a : ℝ) + 1 ≤ 0 := by exact_mod_cast (show a + 1 ≤ 0 by omega)
    rw [abs_of_nonpos (hu.2.le.trans s)]
    exact (neg_le_neg (hv.2.le.trans (t.trans hu.1))).trans (neg_le_abs _)

theorem OMA.solution : type_of% @OMA.S_mo_129276_c2.main := by
  classical
  intro d k B E compactE solid inner outer n
  let N := 2^n
  let M : ℕ := 2^(k+n)
  let R : ℕ := B*N+1
  have hn : 0 < N := by unfold N; positivity
  have hm : (0 : ℝ) < M := by unfold M; positivity
  have scale : (M : ℝ) = 2^k * (N : ℝ) := by simp [M, N, pow_add]
  let A := {i : Fin (d+1) → ℤ | (cube M i ∩ E).Nonempty}
  let C := {i : Fin (d+1) → ℤ | cube M i ⊆ E}
  let D := A \ C
  have bound (i) (hi : i ∈ A) (j) : |i j| ≤ (R : ℤ) := by
    obtain ⟨x,hx,he⟩ := hi
    have h := mul_le_mul_of_nonneg_right (outer x he j) (Nat.cast_nonneg (α := ℝ) N)
    rw [mul_assoc, ← scale, ← abs_of_pos hm, ← abs_mul] at h
    rw [abs_le] at h
    have t : |(i j : ℝ)| ≤ (R : ℝ) := by
      unfold R
      push_cast
      rw [abs_le]
      constructor <;> linarith [hx j]
    exact_mod_cast t
  have finA : A.Finite := by
    apply (finite_Icc (fun _ : Fin (d+1) => -(R : ℤ)) (fun _ => (R : ℤ))).subset
    intro i hi
    exact ⟨fun j => (abs_le.mp (bound i hi j)).1, fun j => (abs_le.mp (bound i hi j)).2⟩
  have sub : C ⊆ A := by
    intro i hi
    have hx : (fun j => (i j : ℝ) / M) ∈ cube M i := by
      intro j
      simp [div_mul_cancel₀ _ hm.ne']
    exact ⟨_, hx, hi hx⟩
  have finD : D.Finite := finA.subset sdiff_subset
  change N^d ≤ A.ncard - C.ncard ∧ A.ncard - C.ncard ≤ _ * N^d
  rw [← Set.ncard_sdiff sub (finA.subset sub)]
  let := finD.fintype
  have cardD : (A \ C).ncard = Fintype.card D := by
    change D.ncard = _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [cardD]
  constructor
  · have col (p : Fin d → Fin N) : ∃ i : D, ∀ j : Fin d, i.val j.succ = (p j).val := by
      let z : Fin (d+1) → ℝ := Fin.cons 0 (fun j => ((p j).val : ℝ) / M)
      have hz : z ∈ E := by
        apply inner
        intro j
        cases j using Fin.cases with
        | zero => simp [z]
        | succ j =>
          simp only [z, Fin.cons_succ]
          constructor
          · positivity
          rw [div_mul_eq_mul_div, div_le_iff₀ hm, one_mul, scale, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (p j).isLt.le) (by positivity)
      let F := {x ∈ E | ∀ j : Fin d, x j.succ = z j.succ}
      have closed : IsClosed {x : Fin (d+1) → ℝ | ∀ j : Fin d, x j.succ = z j.succ} := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun j => isClosed_eq (continuous_apply j.succ) continuous_const
      have hf : IsCompact F := compactE.inter_right closed
      obtain ⟨x, hx, top⟩ := hf.exists_isMaxOn (show F.Nonempty from ⟨z,hz,fun _ => rfl⟩)
        (continuous_apply 0).continuousOn
      let i := fun j => ⌊x j * M⌋
      have xi : x ∈ cube M i := fun j => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have bad : i ∉ C := by
        intro good
        let a := (x 0 * M + (i 0 : ℝ) + 1) / 2
        let y := Function.update x 0 (a / M)
        have yi : y ∈ cube M i := by
          intro j
          by_cases h : j = 0
          · subst j
            simp only [y, Function.update_self, div_mul_cancel₀ _ hm.ne']
            unfold a
            constructor <;> linarith [xi 0]
          · simpa [y, h] using xi j
        have yf : y ∈ F := ⟨good yi, fun j => by simpa [y] using hx.2 j⟩
        have t : y 0 ≤ x 0 := top yf
        simp only [y, Function.update_self, div_le_iff₀ hm] at t
        unfold a at t
        linarith [xi 0]
      refine ⟨⟨i, ⟨x,xi,hx.1⟩,bad⟩, ?_⟩
      intro j
      change ⌊x j.succ * M⌋ = _
      rw [hx.2 j]
      simp [z, div_mul_cancel₀ _ hm.ne']
    choose f hf using col
    have inj : Function.Injective f := by
      intro p q e
      funext j
      apply Fin.ext
      have t := hf p j
      rw [e, hf q j] at t
      omega
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
  · let code : D → (Fin (d+1) → Bool) × (Fin d → Fin (2*R+1)) :=
      fun i => (fun j => decide (0 ≤ i.val j), fun j =>
        ⟨(|i.val j.succ| - |i.val 0| + (R : ℤ)).toNat, by
          have := bound i.val i.property.1 0
          have hs := bound i.val i.property.1 j.succ
          have ha := abs_nonneg (i.val 0)
          omega⟩)
    have mono (i l : D) (e : code i = code l) : |i.val 0| ≤ |l.val 0| := by
      by_contra! h
      obtain ⟨x,hx,he⟩ := i.property.1
      apply l.property.2
      intro y hy
      apply solid x he
      intro j
      have s : 0 ≤ l.val j ↔ 0 ≤ i.val j := by
        simpa [code] using congrFun (congrArg Prod.fst e.symm) j
      have t : |l.val j| < |i.val j| := by
        cases j using Fin.cases with
        | zero => exact h
        | succ j =>
          have g := congrArg Fin.val (congrFun (congrArg Prod.snd e) j)
          simp only [code] at g
          have hi := bound i.val i.property.1 0
          have hl := bound l.val l.property.1 0
          have ai := abs_nonneg (i.val j.succ)
          have al := abs_nonneg (l.val j.succ)
          omega
      have r := closer s t (hy j) (hx j)
      rw [abs_mul, abs_mul, abs_of_pos hm] at r
      exact le_of_mul_le_mul_right r hm
    have inj : Function.Injective code := by
      intro i l e
      have eq := le_antisymm (mono i l e) (mono l i e.symm)
      apply Subtype.ext
      funext j
      have s : 0 ≤ i.val j ↔ 0 ≤ l.val j := by
        simpa [code] using congrFun (congrArg Prod.fst e) j
      have t : |i.val j| = |l.val j| := by
        cases j using Fin.cases with
        | zero => exact eq
        | succ j =>
          have g := congrArg Fin.val (congrFun (congrArg Prod.snd e) j)
          simp only [code] at g
          have hi := bound i.val i.property.1 0
          have hl := bound l.val l.property.1 0
          have ai := abs_nonneg (i.val j.succ)
          have al := abs_nonneg (l.val j.succ)
          omega
      by_cases h : 0 ≤ i.val j
      · rwa [abs_of_nonneg h, abs_of_nonneg (s.mp h)] at t
      · rw [abs_of_neg (lt_of_not_ge h), abs_of_neg (lt_of_not_ge (mt s.mpr h))] at t
        exact neg_injective t
    have h := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    refine h.trans ?_
    rw [mul_assoc, ← mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold R
    nlinarith
