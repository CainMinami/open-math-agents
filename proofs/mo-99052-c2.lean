import OMAStatements.S_mo_99052_c2

open MvPolynomial OMA.S_mo_99052_c2

namespace OMA.S_mo_99052_c2
variable {K : Type} [Field K] {n : ℕ}

private theorem expandParity (p : Poly K n) (s : Finset (Fin (n+1))) :
    ∃ b : Finset (Fin (n+1)) → Poly K n, (∑ t, pull (b t) * sf t) = p * sf s := by
  induction p using MvPolynomial.induction_on generalizing s with
  | C a =>
    refine ⟨fun t => if t = s then C a else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · simp [pull]
    · intro t _ h
      simp [h]
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp s
    obtain ⟨c, hc⟩ := hq s
    exact ⟨fun t => b t + c t, by simp only [map_add, add_mul, Finset.sum_add_distrib, hb, hc]⟩
  | mul_X p j hp =>
    by_cases h : j ∈ s
    · obtain ⟨b, hb⟩ := hp (s.erase j)
      have hs : sf s = sf (s.erase j) * (X j : Poly K n) :=
        (Finset.prod_erase_mul s (fun k => (X k : Poly K n)) h).symm
      refine ⟨fun t => X j * b t, ?_⟩
      simp only [map_mul, mul_assoc, ← Finset.mul_sum, hb]
      rw [hs, show pull (X j : Poly K n) = X j ^ 2 from eval₂Hom_X' _ _ _]
      ring
    · obtain ⟨b, hb⟩ := hp (insert j s)
      refine ⟨b, ?_⟩
      rw [hb, mul_assoc, sf, Finset.prod_insert h]
      rfl

private theorem evalPull (x : Fin (n+1) → K) (p : Poly K n) :
    eval x (pull p) = eval (square x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul, eval_X]
    simp [pull, square]

private theorem imageMem [IsAlgClosed K] (V : Set (Fin (n+1) → K)) (p : Poly K n) :
    p ∈ vanishing (square '' V) ↔ pull p ∈ vanishing V := by
  constructor
  · intro hp x hx a
    rw [evalPull, show square (fun i => a * x i) = (fun i => a^2 * square x i)
      by funext i; exact mul_pow _ _ _]
    exact hp _ ⟨x, hx, rfl⟩ _
  · rintro hp _ ⟨x, hx, rfl⟩ a
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
    have h := hp x hx b
    rw [evalPull] at h
    rw [show square (fun i => b * x i) = (fun i => b^2 * square x i)
      by funext i; exact mul_pow _ _ _] at h
    exact h

end OMA.S_mo_99052_c2

theorem OMA.solution : type_of% @OMA.S_mo_99052_c2.main := by
  intro K _ _ n r V _ f _ hV
  refine ⟨IsNoetherian.noetherian _, ?_⟩
  intro G hG
  let π₁ : Vec K n r →ₗ[Poly K n] Poly K n := LinearMap.fst _ _ _
  change vanishing (square '' V) = Submodule.span (Poly K n) (π₁ '' (↑G : Set (Vec K n r)))
  rw [← Submodule.map_span, hG]
  ext p
  rw [imageMem, hV, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    choose b hb using fun i => expandParity (c i) ∅
    refine ⟨(p, b), ?_, rfl⟩
    change pull p = ∑ i, (∑ s, pull (b i s) * sf s) * f i
    simp_rw [hb]
    simpa [sf] using hc.symm
  · rintro ⟨⟨q, b⟩, h, rfl⟩
    exact ⟨fun i => ∑ s, pull (b i s) * sf s, Eq.symm h⟩

