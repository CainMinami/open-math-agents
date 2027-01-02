import OMAStatements.S_mo_324086_c2

open OMA.S_mo_324086_c2 MvPolynomial

private theorem degree_span {n d : ℕ} {s : Set (MvPolynomial (Fin n) ℚ)}
    (hs : ∀ p ∈ s, totalDegree p ≤ d) {p : MvPolynomial (Fin n) ℚ}
    (hp : p ∈ Submodule.span ℚ s) : totalDegree p ≤ d := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact hs p hp
  | zero => simp
  | add p q _ _ hp hq =>
    exact (totalDegree_add p q).trans (max_le hp hq)
  | smul a p _ hp =>
    rw [smul_eq_C_mul]
    exact (totalDegree_mul _ _).trans (by simpa using hp)

private theorem degree_start (n : ℕ) {p : MvPolynomial (Fin n) ℚ}
    (hp : p ∈ V0 n) : totalDegree p ≤ 1 := by
  apply degree_span _ hp
  intro q hq
  rcases hq with rfl | ⟨i, rfl⟩
  · simp
  · simp

private theorem degree_reach {n k V} (h : Reach n k V) :
    ∀ p ∈ V, totalDegree p ≤ 2 ^ k := by
  induction h with
  | zero => simpa using fun p hp => degree_start n (p := p) hp
  | @step k V v w _ hv hw ih =>
    intro p hp
    rw [Submodule.mem_sup] at hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    have hab : totalDegree (v * w) ≤ 2 ^ (k + 1) := by
      calc
        _ ≤ totalDegree v + totalDegree w := totalDegree_mul _ _
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add (ih v hv) (ih w hw)
        _ = _ := by rw [pow_succ]; omega
    refine (totalDegree_add _ _).trans (max_le ?_ (degree_span ?_ hb))
    · exact (ih a ha).trans (by rw [pow_succ]; omega)
    · intro q hq
      rcases Set.mem_singleton_iff.mp hq with rfl
      exact hab

theorem OMA.solution : type_of% @OMA.S_mo_324086_c2.main := by
  let x : MvPolynomial (Fin 1) ℚ := X 0
  have hx : x ∈ V0 1 := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ V0 1 :=
    Submodule.subset_span (Set.mem_insert _ _)
  refine ⟨⟨V0 1 ⊔ Submodule.span ℚ {x * x}, Reach.step x x Reach.zero hx hx, ?_⟩,
    ?_, fun _ _ _ h => degree_reach h⟩
  · change x ^ 2 + x + 1 ∈ _
    rw [pow_two]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.mem_sup_left hx)) (Submodule.mem_sup_left h1)
  · rintro ⟨V, hV, hp⟩
    have hsmall := degree_reach hV _ hp
    have hbig : totalDegree (x ^ 2) ≤ 1 := by
      have heq : x ^ 2 = (x ^ 2 + x + 1) + -(x + 1) := by ring
      rw [heq]
      refine (totalDegree_add _ _).trans (max_le (by simpa [x] using hsmall) ?_)
      rw [totalDegree_neg]
      exact (totalDegree_add _ _).trans (by simp [x])
    simpa [x, X_pow_eq_monomial] using hbig
