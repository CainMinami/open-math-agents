import OMAStatements.S_mo_449503_c2

open AlgebraicGeometry CategoryTheory OMA.S_mo_449503_c2

private theorem isolatePoint {X : Scheme.{0}} {n : ℕ} (η : Fin n → X)
    (sep : ∀ i j, i ≠ j → ∃ U : X.Opens, η i ∈ U ∧ η j ∉ U)
    (i : Fin n) (A : Finset (Fin n)) :
    ∃ U : X.Opens, η i ∈ U ∧ ∀ j ∈ A, η j ∈ U → i = j := by
  induction A using Finset.induction_on with
  | empty => exact ⟨⊤, trivial, by simp⟩
  | @insert j A _ ih =>
    obtain ⟨U, hi, hu⟩ := ih
    by_cases h : i = j
    · refine ⟨U, hi, fun k hk p => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | ha
      · exact h
      · exact hu k ha p
    obtain ⟨W, hw, hj⟩ := sep i j h
    refine ⟨U ⊓ W, ⟨hi, hw⟩, fun k hk p => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | ha
    · exact (hj p.2).elim
    · exact hu k ha p.1

theorem OMA.solution : type_of% @OMA.S_mo_449503_c2.main := by
  intro X F n η V _ _ E S _ finite localize distinct
  let N : Family F := fun U =>
    { carrier := {s | ∀ i (h : η i ∈ U), (E i).val U h s ∈ S i}
      zero_mem' := fun i h => by rw [map_zero]; exact (S i).zero_mem
      add_mem' := fun {s t} hs ht i h => by
        rw [map_add]
        exact (S i).add_mem (hs i h) (ht i h)
      smul_mem' := fun a s hs i h => by
        rw [(E i).scalar]
        exact (S i).smul_mem _ (hs i h) }
  have restrict : ∀ {U W : X.Opens} (e : W ≤ U) (s : Γ(F, U)), s ∈ N U →
      F.presheaf.map (homOfLE e).op s ∈ N W := by
    intro U W e s hs i h
    rw [(E i).natural e h s]
    exact hs i (e h)
  have coh : CoherentSub F N := by
    refine ⟨restrict, ?_, ?_, ?_⟩
    · intro U s cover i h
      obtain ⟨W, e, hw, hs⟩ := cover (η i) h
      rw [← (E i).natural e hw s]
      exact hs i hw
    · intro U hu
      let : IsNoetherianRing Γ(X, U) :=
        IsLocallyNoetherian.component_noetherian (X := X) ⟨U, hu⟩
      let := finite U hu
      exact IsNoetherian.noetherian _
    · intro U hu f t ht
      obtain ⟨k, s, _, eq⟩ := localize U hu f t (Submodule.mem_top)
      -- One extra factor kills the fibres outside D(f).
      refine ⟨k + 1, f • s, ?_, ?_⟩
      · intro i h
        rw [(E i).scalar]
        by_cases p : η i ∈ X.basicOpen f
        · apply (S i).smul_mem
          rw [← (E i).natural (X.basicOpen_le f) p s, eq, (E i).scalar]
          exact (S i).smul_mem _ (ht i p)
        · rw [(X.evaluation_eq_zero_iff_notMem_basicOpen (η i) h f).mpr p, zero_smul]
          exact (S i).zero_mem
      · rw [F.map_smul, eq, pow_succ', mul_smul]
  have lower : Lower F η V E S N := by
    refine ⟨coh, ?_, ?_⟩
    · intro U away
      exact top_unique fun s _ i h => (away i h).elim
    · intro i v
      constructor
      · intro hv
        obtain ⟨U, h, s, hs⟩ := (E i).lift v
        obtain ⟨W, hw, only⟩ := isolatePoint η distinct i Finset.univ
        have e : U ⊓ W ≤ U := inf_le_left
        have p : η i ∈ U ⊓ W := ⟨h, hw⟩
        have eq := ((E i).natural e p s).trans hs
        refine ⟨U ⊓ W, p, F.presheaf.map (homOfLE e).op s, ?_, eq⟩
        intro j hj
        obtain rfl := only j (Finset.mem_univ j) hj.2
        rw [eq]
        exact hv
      · rintro ⟨U, h, s, hs, rfl⟩
        exact hs i h
  have best : IsGreatest {P | Lower F η V E S P} N := by
    refine ⟨lower, ?_⟩
    intro P hp U s hs i h
    exact (hp.2.2 i _).mpr ⟨U, h, s, hs, rfl⟩
  refine ⟨⟨N, best, fun P hp => hp.unique best⟩, fun P => ?_⟩
  constructor
  · intro hp
    rw [hp.unique best]
    exact fun _ _ => Iff.rfl
  · intro formula
    have eq : P = N := funext fun U => Submodule.ext (formula U)
    exact eq.symm ▸ best
