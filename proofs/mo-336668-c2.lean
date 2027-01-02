import OMAStatements.S_mo_336668_c2

open Filter OMA.S_mo_336668_c2

private theorem uniqueLift (f : ℕ+ → ℕ+ → ℕ+) (E : Beta → Beta → Beta) :
    canonical f E ↔ E = lift₂ f := by
  have h : canonical f (lift₂ f) := by
    refine ⟨fun _ _ => rfl, fun q => ?_, fun x => ?_⟩
    · exact ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr fun s =>
        ultrafilter_isOpen_basic {x | s ∈ q.map (f x)}
    · exact ultrafilterBasis_is_basis.continuous_iff.2 <| Set.forall_mem_range.mpr fun s =>
        ultrafilter_isOpen_basic ((f x) ⁻¹' s)
  refine ⟨fun g => ?_, by rintro rfl; exact h⟩
  have hx (x : ℕ+) : E (pure x) = lift₂ f (pure x) := by
    apply denseRange_pure.equalizer (g.2.2 x) (h.2.2 x)
    exact funext (g.1 x)
  funext p q
  exact congrFun (denseRange_pure.equalizer (g.2.1 q) (h.2.1 q)
    (funext fun x => congrFun (hx x) q)) p

private theorem distinct : ∃ p, baseOuter p p ≠ exponentOuter p p := by
  choose r hr hp using Nat.exists_infinite_primes
  let a : ℕ → ℕ+ := fun n => ⟨r n, (hp n).pos⟩
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have large (n : ℕ) : ∀ᶠ m in u, r n < r m :=
    ((eventually_gt_atTop (r n)).filter_mono (Ultrafilter.of_le _)).mono
      fun m hm => lt_of_lt_of_le hm (hr m)
  let S : Set ℕ+ := {z | ∃ n m, r n < r m ∧ (z : ℕ) = r n ^ r m}
  refine ⟨u.map a, fun e => ?_⟩
  have hs : S ∈ baseOuter (u.map a) (u.map a) := by
    change ∀ᶠ n in u, ∀ᶠ m in u, power (a n) (a m) ∈ S
    exact Eventually.of_forall fun n => (large n).mono fun m hm => ⟨n, m, hm, rfl⟩
  rw [e] at hs
  change ∀ᶠ m in u, ∀ᶠ n in u, power (a n) (a m) ∈ S at hs
  obtain ⟨m, hm⟩ := hs.exists
  obtain ⟨n, hn, i, j, hij, he⟩ := ((large m).and hm).exists
  obtain ⟨h₁, h₂⟩ := (hp n).pow_inj' (hp i) (hp m).ne_zero (hp j).ne_zero he
  exact (not_lt_of_ge hn.le) (h₁.symm ▸ h₂.symm ▸ hij)


private theorem high (u : Beta) (hu : @Add.add Beta Ultrafilter.add u u = u) (n : ℕ) :
    ∀ᶠ (x : ℕ+) in u, n < (x : ℕ) := by
  induction n with
  | zero => exact Eventually.of_forall fun x => x.2
  | succ n ih =>
    rw [← hu]
    change ∀ᶠ x in u, ∀ᶠ y in u, n + 1 < ((x + y : ℕ+) : ℕ)
    exact ih.mono fun x hx => Eventually.of_forall fun y => by
      rw [PNat.add_coe]
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hx) (Nat.lt_add_of_pos_right y.2)

private theorem cell {k : ℕ} (c : ℕ+ → Fin k) (v : Beta) :
    ∃ i, {x | c x = i} ∈ v := by
  obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (v.map c)
  refine ⟨i, ?_⟩
  change {z | z = i} ∈ v.map c
  rw [hi]
  exact Ultrafilter.mem_pure.mpr rfl

theorem OMA.solution : type_of% @OMA.S_mo_336668_c2.main := by
  refine ⟨uniqueLift power, ?_, distinct, ?_⟩
  · intro E
    rw [uniqueLift]
    constructor
    · intro h
      exact funext fun p => funext fun q => congrFun (congrFun h q) p
    · rintro rfl
      rfl
  let addU : Add Beta := Ultrafilter.add
  let semU : AddSemigroup Beta := Ultrafilter.addSemigroup
  obtain ⟨u, hu⟩ := exists_idempotent_of_compact_t2_of_continuous_add_left
    (@Ultrafilter.continuous_add_left ℕ+ _)
  refine ⟨u, ?_⟩
  intro k c
  obtain ⟨d, hd⟩ := cell c u
  obtain ⟨i, hi⟩ := cell c (baseOuter u u)
  obtain ⟨j, hj⟩ := cell c (exponentOuter u u)
  refine ⟨d, i, j, hd, hi, hj, ?_⟩
  change ∀ᶠ x in u, ∀ᶠ y in u, c (power x y) = i at hi
  change ∀ᶠ x in u, ∀ᶠ y in u, c (power y x) = j at hj
  have good : ∀ᶠ x in u, 1 < x ∧ c x = d := (high u hu 1).and hd
  let R (x y : ℕ+) := x < y ∧ c (power x y) = i ∧ c (power y x) = j
  let A : Set ℕ+ := {x | (1 < x ∧ c x = d) ∧ ∀ᶠ y in u, R x y}
  have hA : A ∈ u := by
    refine (good.and (hi.and hj)).mono ?_
    rintro x ⟨hx, h₁, h₂⟩
    exact ⟨hx, (high u hu x).and (h₁.and h₂)⟩
  obtain ⟨a, ha⟩ := Hindman.exists_FS_of_large u hu A hA
  refine ⟨a, fun _ hx => (ha hx).1, ?_⟩
  intro F hF
  have h : ∀ᶠ y in u, ∀ x ∈ F, R x y :=
    (eventually_all_finset F).2 fun _ hx => (ha (hF hx)).2
  let B : Set ℕ+ := {y | 1 < y ∧ c y = d ∧ ∀ x ∈ F, R x y}
  have hB : B ∈ u := (good.and h).mono fun _ hy => ⟨hy.1.1, hy.1.2, hy.2⟩
  obtain ⟨b, hb⟩ := Hindman.exists_FS_of_large u hu B hB
  exact ⟨b, fun _ hy => hb hy⟩
