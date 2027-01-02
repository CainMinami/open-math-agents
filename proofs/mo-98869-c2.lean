import OMAStatements.S_mo_98869_c2

open MeasureTheory OMA.S_mo_98869_c2

theorem OMA.solution : type_of% @OMA.S_mo_98869_c2.main := by
  intro G _ _ m
  have empty : m.mass ∅ = 0 := by
    have h := m.add ∅ ∅ (by simp)
    rw [Set.empty_union] at h
    linarith
  constructor
  · intro X _ _ _ x y
    classical
    have eq (z : X) : m.mass {g : G | g • x = z} = m.mass {g : G | g • x = y} := by
      obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G z y
      rw [← m.inv a {g : G | g • x = y}]
      congr 1
      ext g
      simp only [Set.mem_ofPred_eq, mul_smul, ← ha]
      exact (MulAction.injective a).eq_iff.symm
    have aux (s : Finset X) :
        m.mass {g : G | g • x ∈ s} = (s.card : ℝ) * m.mass {g : G | g • x = y} := by
      induction s using Finset.induction_on with
      | empty => simp [empty]
      | @insert z s hz ih =>
        have e : {g : G | g • x ∈ insert z s} =
            {g : G | g • x = z} ∪ {g : G | g • x ∈ s} := by ext; simp
        rw [e, m.add, eq, ih, Finset.card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one]
        · ring
        · exact Set.disjoint_left.mpr fun g hg hs => hz ((show g • x = z from hg) ▸
            (show g • x ∈ s from hs))
    have h := aux Finset.univ
    simp only [Finset.mem_univ, Set.ofPred_true, m.total, Finset.card_univ] at h
    let _ : Nonempty X := ⟨x⟩
    exact (eq_div_iff (by positivity : (Fintype.card X : ℝ) ≠ 0)).2 (by rw [mul_comm, ← h])
  · intro X _ _ μ _ hp A hA _
    let R := {g : G | 0 < μ (A ∩ translate g A)}
    change μ.real A ≤ m.mass R
    by_contra! h
    have sub (S T : Set G) : m.mass (S ∪ T) ≤ m.mass S + m.mass T := by
      have e : S ∪ T = S ∪ (T \ S) := by ext; simp
      have f : T = (T \ S) ∪ (T ∩ S) := by ext; simp
      have q := m.add (T \ S) (T ∩ S) (by exact Set.disjoint_left.mpr fun _ a b => a.2 b.2)
      rw [← f] at q
      rw [e, m.add S _ (Set.disjoint_left.mpr fun _ a b => b.2 a)]
      linarith [m.nonneg (T ∩ S)]
    have meas (g : G) : MeasurableSet (translate g A) :=
      (hp g⁻¹).measurable hA
    have pack (n : ℕ) : ∃ B : Set X, ∃ D : Set G,
        μ.real B = n * μ.real A ∧ m.mass D ≤ n * m.mass R ∧
        ∀ g ∉ D, μ (B ∩ translate g A) = 0 := by
      induction n with
      | zero => exact ⟨∅, ∅, by simp, by simp [empty], by simp⟩
      | succ n ih =>
        obtain ⟨B, D, hb, hd, good⟩ := ih
        have small : m.mass D < 1 := by
          by_cases hn : n = 0
          · subst n; simp at hd; linarith
          have hn' : (0 : ℝ) < n := by positivity
          have bound : μ.real B ≤ 1 := measureReal_le_one
          linarith [mul_lt_mul_of_pos_left h hn']
        obtain ⟨a, ha⟩ : ∃ a, a ∉ D := by
          by_contra! all
          rw [Set.eq_univ_of_forall all, m.total] at small
          exact lt_irrefl _ small
        refine ⟨B ∪ translate a A, D ∪ {g | a⁻¹ * g ∈ R}, ?_, ?_, ?_⟩
        · have val : μ.real (translate a A) = μ.real A := by
            unfold Measure.real
            rw [show μ (translate a A) = μ A from (hp a⁻¹).measure_preimage hA.nullMeasurableSet]
          rw [measureReal_union₀ (meas a).nullMeasurableSet (good a ha), val, hb]
          push_cast
          ring
        · apply (sub _ _).trans
          rw [m.inv]
          push_cast
          linarith
        · intro g hg
          rw [Set.union_inter_distrib_right]
          apply measure_union_null (good g (fun t => hg (Or.inl t)))
          have zero : μ (A ∩ translate (a⁻¹ * g) A) = 0 :=
            nonpos_iff_eq_zero.mp (not_lt.mp (fun t => hg (Or.inr t)))
          have e : translate a A ∩ translate g A =
              (fun x : X => a⁻¹ • x) ⁻¹' (A ∩ translate (a⁻¹ * g) A) := by
            ext x
            simp [OMA.S_mo_98869_c2.translate, mul_smul]
          rw [e, (hp a⁻¹).measure_preimage (hA.inter (meas _)).nullMeasurableSet, zero]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / μ.real A)
    obtain ⟨B, _, hb, _, _⟩ := pack n
    have pos := lt_of_le_of_lt (m.nonneg R) h
    exact (not_lt_of_ge (show μ.real B ≤ 1 from measureReal_le_one))
      (by rw [hb]; exact (div_lt_iff₀ pos).mp hn)
