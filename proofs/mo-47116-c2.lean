import OMAStatements.S_mo_47116_c2

open FirstOrder FirstOrder.Language AlgebraicGeometry Cardinal
open OMA.S_mo_47116_c2

private theorem obstruction (X : Scheme.{0}) (c : Countable (Sec X))
    (U : ℕ → X.Opens) (h : ∀ i j, Disjoint (U i) (U j) ↔ i ≠ j) : False := by
  classical
  let : Nonempty (Sec X) := ⟨⟨⊤, 0⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Sec X)
  let V := ⨆ i, ⨆ (_ : Disjoint (U i) (f i).1), U i
  obtain ⟨n, hn⟩ := hf ⟨V, 0⟩
  have eq : (f n).1 = V := congrArg Sigma.fst hn
  have included (h : Disjoint (U n) (f n).1) : U n ≤ (f n).1 := by
    rw [eq]
    exact le_iSup_of_le n (le_iSup (fun _ : Disjoint (U n) (f n).1 => U n) h)
  have nd : ¬ Disjoint (U n) (f n).1 := fun hd =>
    (h n n).mp (hd.mono_right (included hd)) rfl
  apply nd
  rw [eq]
  refine disjoint_iSup_iff.mpr fun i => disjoint_iSup_iff.mpr fun hi => ?_
  exact (h n i).mpr (fun e => nd (e.symm ▸ hi))

private def delta (i : ℕ) : ℕ → ℤ := fun j => if j = i then 1 else 0

private theorem separated (i j : ℕ) :
    Disjoint (PrimeSpectrum.basicOpen (delta i)) (PrimeSpectrum.basicOpen (delta j)) ↔
      i ≠ j := by
  rw [disjoint_iff, ← PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_eq_bot_iff]
  constructor
  · rintro ⟨n, hn⟩ rfl
    have := congrFun hn i
    simp [Pi.pow_apply, delta] at this
  · intro h
    refine ⟨1, ?_⟩
    ext k
    by_cases e : k = i
    · subst k
      simp [delta, h]
    simp [delta, e]

private theorem smallLanguage : L.card ≤ ℵ₀ := by
  apply mk_le_aleph0_iff.mpr
  let code : (Σ n, Rel n) → ℕ
    | ⟨_, .ext⟩ => 0
    | ⟨_, .same⟩ => 1
    | ⟨_, .apart⟩ => 2
    | ⟨_, .add⟩ => 3
    | ⟨_, .mul⟩ => 4
  have : Countable (Σ n, Rel n) := Function.Injective.countable (f := code) (by
    rintro ⟨n,a⟩ ⟨m,b⟩
    cases a <;> cases b <;> simp [code])
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n, Rel n))
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_47116_c2.main := by
  classical
  let A := Spec (CommRingCat.of (ℕ → ℤ))
  let f : ℕ → Sec A := fun i => ⟨PrimeSpectrum.basicOpen (delta i), 0⟩
  have sep : ∀ i j, Disjoint (f i).1 (f j).1 ↔ i ≠ j := separated
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have d := (sep i j).mpr ne
    rw [e] at d
    exact (sep j j).mp d rfl
  obtain ⟨S, hs, hcard⟩ := L.exists_elementarySubstructure_card_eq
    (Set.range f) (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa using mk_le_aleph0_iff.mpr (Set.countable_range f).to_subtype)
    (by simpa using smallLanguage)
    (by simpa using aleph0_le_mk_iff.mpr (Infinite.of_injective f inj))
  have c : Countable S := mk_le_aleph0_iff.mp (by simpa using hcard.le)
  refine ⟨S, inferInstance, c, ⟨fun φ h => (S.realize_sentence φ).mpr (h A)⟩,
    S.elementarilyEquivalent, ?_⟩
  rintro X ⟨e⟩
  let g : ℕ → S := fun i => ⟨f i, hs (Set.mem_range_self i)⟩
  apply obstruction X e.symm.injective.countable (fun i => (e (g i)).1)
  intro i j
  have he := e.map_rel (n := 2) Rel.apart ![g i, g j]
  exact he.trans (sep i j)
