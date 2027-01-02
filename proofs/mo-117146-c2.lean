import OMAStatements.S_mo_117146_c2

namespace OMA.S_mo_117146_c2
open Finset Polynomial
variable {n : ℕ} {ζ : ℂ}

private theorem grouped (n : ℕ) (ζ : ℂ) :
    words n ζ = ∑ c ∈ piAntidiag (univ : Finset (Fin n)) n,
      if (∑ j, (c j : ℂ) * ζ^j.val) = 0 then Nat.multinomial univ c else 0 := by
  classical
  let f := AddMonoidAlgebra.of ℕ ℂ
  let g := fun j : Fin n => Multiplicative.ofAdd (ζ^j.val)
  have h := (Finset.sum_pow' univ (fun j => f (g j)) n).symm.trans
    (Finset.sum_pow_eq_sum_piAntidiag univ (fun j => f (g j)) n)
  rw [Fintype.piFinset_univ] at h
  simp_rw [← map_pow, ← map_prod, ← nsmul_eq_mul] at h
  have e := congrArg (fun a : AddMonoidAlgebra ℕ ℂ => a.coeff 0) h
  simpa [words, f, g, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finsupp.single_apply, nsmul_eq_mul] using e

private theorem vanishes (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (c : Fin n → ℕ) :
    poly c %ₘ cyclotomic n ℚ = 0 ↔ (∑ j, (c j : ℂ) * ζ^j.val) = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [modByMonic_eq_zero_iff_dvd (cyclotomic.monic n ℚ),
    hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hn)]
  have he : aeval ζ (poly c) = ∑ j, (c j : ℂ) * ζ^j.val := by
    simp [poly, aeval_monomial]
  rw [← he]
  constructor
  · rintro ⟨q, hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  · exact minpoly.dvd ℚ ζ

private theorem allOne (hn : 1 < n) (hz : IsPrimitiveRoot ζ n) :
    valid (fun _ : Fin n => 1) := by
  refine ⟨by simp, (vanishes (by omega) hz _).2 ?_⟩
  simpa using (Fin.sum_univ_eq_sum_range (fun i => ζ^i) n).trans (hz.geom_sum_eq_zero hn)

private def tailPart (c : Fin n → ℕ) (j : Fin n) :=
  if j ∈ freeIndices n then c j else 0

private theorem inTails {c : Fin n → ℕ} (hc : valid c) : tailPart c ∈ tails n := by
  refine mem_biUnion.mpr ⟨∑ j ∈ freeIndices n, c j, mem_range.mpr ?_,
    mem_piAntidiag.mpr ⟨?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le ((sum_le_sum_of_subset (subset_univ _)).trans_eq hc.1)
  · exact sum_congr rfl fun j hj => if_pos hj
  · intro j h
    by_contra hn
    exact h (if_neg hn)

private theorem coeffAt (c : Fin n → ℕ) (j : Fin n) :
    (poly c).coeff j.val = c j := by
  simp [poly, coeff_monomial, Fin.val_inj]

private theorem small (c : Fin n → ℕ) :
    (poly c - poly (tailPart c)).degree <
      (cyclotomic n ℚ * cyclotomic 1 ℚ).degree := by
  rw [degree_eq_natDegree (mul_ne_zero (cyclotomic.monic n ℚ).ne_zero
    (cyclotomic.monic 1 ℚ).ne_zero), natDegree_mul (cyclotomic.monic n ℚ).ne_zero
    (cyclotomic.monic 1 ℚ).ne_zero, natDegree_cyclotomic, natDegree_cyclotomic,
    Nat.totient_one, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub]
  by_cases h : m < n
  · let j : Fin n := ⟨m,h⟩
    change (poly c).coeff j.val - (poly (tailPart c)).coeff j.val = 0
    rw [coeffAt, coeffAt, tailPart, if_pos (show j ∈ freeIndices n from mem_filter.mpr ⟨mem_univ _, hm⟩), sub_self]
  · have hz (a : Fin n → ℕ) : (poly a).coeff m = 0 := by
      rw [poly, finsetSum_coeff]
      exact sum_eq_zero fun i _ => by rw [coeff_monomial, if_neg (by omega)]
    rw [hz, hz, sub_self]

private theorem restored (hn : 1 < n) (hz : IsPrimitiveRoot ζ n)
    {c : Fin n → ℕ} (hc : valid c) : recover (tailPart c) = c := by
  let u := fun _ : Fin n => 1
  have hu : valid u := allOne hn hz
  have hd : cyclotomic n ℚ * cyclotomic 1 ℚ ∣ poly u - poly c := by
    apply (cyclotomic.isCoprime_rat hn.ne').mul_dvd
    · exact dvd_sub ((modByMonic_eq_zero_iff_dvd (cyclotomic.monic n ℚ)).mp hu.2)
        ((modByMonic_eq_zero_iff_dvd (cyclotomic.monic n ℚ)).mp hc.2)
    · rw [cyclotomic_one, ← C_1, dvd_iff_isRoot, IsRoot.def, eval_sub]
      have ev (a : Fin n → ℕ) : eval 1 (poly a) = ↑(∑ j, a j) := by
        simp [poly, eval_finsetSum, eval_monomial]
      rw [ev, ev, hu.1, hc.1, sub_self]
  have mon := (cyclotomic.monic n ℚ).mul (cyclotomic.monic 1 ℚ)
  have hr : (poly u - poly (tailPart c)) %ₘ (cyclotomic n ℚ * cyclotomic 1 ℚ) =
      poly c - poly (tailPart c) := by
    exact (modByMonic_eq_of_dvd_sub mon (by rw [sub_sub_sub_cancel_right]; exact hd)).trans
      ((modByMonic_eq_self_iff mon).mpr (small c))
  funext j
  unfold recover
  rw [hr, coeff_sub, coeffAt, coeffAt]
  by_cases hj : j ∈ freeIndices n <;> simp [tailPart, hj]

private theorem countOn (hn : 0 < n) (hz : IsPrimitiveRoot ζ n)
    (s : Finset (Fin n → ℕ)) (hs : ∀ c, c ∈ s ↔ valid c) :
    words n ζ = ∑ c ∈ s, Nat.multinomial univ c := by
  classical
  rw [grouped, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext c
  rw [hs, mem_filter, mem_piAntidiag, valid, vanishes hn hz]
  simp

private theorem primeCount (hp : n.Prime) (hz : IsPrimitiveRoot ζ n) :
    words n ζ = n.factorial := by
  let u := fun _ : Fin n => 1
  have hu : valid u := allOne hp.one_lt hz
  have ht (a : Fin n → ℕ) : tailPart a = 0 := by
    funext j
    have hj : j.val < n := j.isLt
    have hn := hp.pos
    simp [tailPart, freeIndices, Nat.totient_prime hp, show ¬(n - 1 < j.val) by omega]
  rw [countOn hp.pos hz {u} ?_, sum_singleton]
  · simp [Nat.multinomial, u]
  intro c
  rw [mem_singleton]
  refine ⟨fun h => h.symm ▸ hu, fun hc => ?_⟩
  exact (restored hp.one_lt hz hc).symm.trans ((congrArg recover
    ((ht c).trans (ht u).symm)).trans (restored hp.one_lt hz hu))

end OMA.S_mo_117146_c2

open OMA.S_mo_117146_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_117146_c2.main := by
  classical
  intro n hn ζ hz
  refine ⟨?_, fun hp => primeCount hp hz⟩
  by_cases h : n = 1
  · subst n
    simp [algorithm, words]
  rw [algorithm, if_neg h]
  apply countOn hn hz
  intro c
  rw [mem_filter]
  exact ⟨And.right, fun hc => ⟨mem_image.mpr
    ⟨tailPart c, inTails hc, restored (by omega) hz hc⟩, hc⟩⟩
