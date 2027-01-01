import OMAStatements.S_mo_484810_c2

open OMA.S_mo_484810_c2 ArithmeticFunction Filter

noncomputable section

private def partialEuler (A : SeriesFamily) (s : Finset Nat.Primes) :
    ArithmeticFunction ℂ :=
  ∏ p ∈ s, ofPowerSeries p.val (A p)

private lemma stable (A : SeriesFamily) (hA : ∀ p, (A p).constantCoeff = 1) (n : ℕ) :
    ∀ᶠ s in atTop, partialEuler A s n = coefficients A n := by
  let : Northcott (fun p : Nat.Primes => p.val) :=
    ⟨fun b => (Set.finite_Iic b).preimage (Subtype.val_injective.injOn)⟩
  exact tendsTo_eulerProduct_ofPowerSeries (fun p : Nat.Primes => p.val) A hA n

private lemma multCoeff (A : SeriesFamily) (hA : ∀ p, (A p).constantCoeff = 1) :
    (coefficients A).IsMultiplicative :=
  isMultiplicative_eulerProduct _ fun p =>
    isMultiplicative_ofPowerSeries_of_isPrimePow p.val p.property.isPrimePow (A p) (hA p)

private lemma splitEuler (A B : SeriesFamily)
    (hA : ∀ p, (A p).constantCoeff = 1) (hB : ∀ p, (B p).constantCoeff = 1) :
    coefficients (fun p => A p * B p) = coefficients A * coefficients B := by
  ext n
  have leftStable : ∀ᶠ s in atTop, ∀ d ∈ n.divisorsAntidiagonal,
      partialEuler A s d.1 = coefficients A d.1 :=
    (eventually_all_finset _).mpr fun d _ => stable A hA d.1
  have rightStable : ∀ᶠ s in atTop, ∀ d ∈ n.divisorsAntidiagonal,
      partialEuler B s d.2 = coefficients B d.2 :=
    (eventually_all_finset _).mpr fun d _ => stable B hB d.2
  obtain ⟨s, hs, ha, hb⟩ := ((stable (fun p => A p * B p)
    (fun p => by simp [hA, hB]) n).and (leftStable.and rightStable)).exists
  have prodEq : partialEuler (fun p => A p * B p) s =
      partialEuler A s * partialEuler B s := by
    simp only [partialEuler, map_mul, Finset.prod_mul_distrib]
  rw [← hs, prodEq, mul_apply, mul_apply]
  exact Finset.sum_congr rfl fun d hd => congrArg₂ (· * ·) (ha d hd) (hb d hd)

theorem OMA.solution : type_of% @OMA.S_mo_484810_c2.main := by
  intro N k r F w bad hb
  have ha : ∀ p, (firstLocal F r w p).constantCoeff = 1 := by
    intro p
    unfold firstLocal
    split <;> simp [geometric]
  have hc : ∀ p, (restLocal F r w bad p).constantCoeff = 1 := by
    intro p
    unfold restLocal
    split
    · exact hb p ‹_›
    · simp [geometric, map_prod]
  refine ⟨multCoeff _ ha, multCoeff _ hc, ?_⟩
  have localEq : symLocal F r w bad =
      fun p => firstLocal F r w p * restLocal F r w bad p := by
    funext p
    by_cases hp : p.val ∣ N
    · simp [symLocal, firstLocal, restLocal, hp]
    · simp only [symLocal, firstLocal, restLocal, if_neg hp, Finset.prod_range_succ',
        ← F.trace_eq p hp, add_sub_cancel_right, Nat.sub_zero, pow_zero, mul_one]
      exact mul_comm _ _
  rw [localEq]
  exact splitEuler _ _ ha hc
