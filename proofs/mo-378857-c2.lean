import OMAStatements.S_mo_378857_c2

open Matrix Finset OMA.S_mo_378857_c2

namespace CubeProof
variable {K : Type} [Field K] {n : ℕ}

private theorem square (s : Fin n → Bool) (i : Fin n) :
    vertex K s i * vertex K s i = 1 := by
  unfold vertex
  split <;> simp

private def flipAt (j : Fin n) (s : Fin n → Bool) (i : Fin n) :=
  if i = j then !(s i) else s i

private theorem cancel (f : Fin n → Fin n) (hf : ¬ Function.Bijective f) :
    (∑ s : Fin n → Bool, (∏ i, vertex K s i) * ∏ i, vertex K s (f i)) = 0 := by
  have h : ¬ Function.Surjective f := mt Finite.surjective_iff_bijective.mp hf
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  apply sum_involution (fun s _ => flipAt j s)
  · intro s _
    have he : (∏ i, vertex K (flipAt j s) i) = -(∏ i, vertex K s i) := by
      have hh : ∀ i, vertex K (flipAt j s) i =
          (if i = j then (-1 : K) else 1) * vertex K s i := by
        intro i
        by_cases hi : i = j
        · subst i
          cases hs : s j <;> simp [vertex, flipAt, hs]
        · simp [vertex, flipAt, hi]
      simp_rw [hh]
      rw [prod_mul_distrib]
      simp
    have he' : ∀ i, vertex K (flipAt j s) (f i) = vertex K s (f i) := by
      intro i
      simp [vertex, flipAt, hj i]
    simp_rw [he, he']
    simp
  · intro s _ _ e
    have := congrFun e j
    cases hs : s j <;> simp [flipAt, hs] at this
  · intros
    exact mem_univ _
  · intro s _
    funext i
    by_cases hi : i = j <;> simp [flipAt, hi]

private theorem glynn (U : Matrix (Fin n) (Fin n) K) (h2 : (2 : K) ≠ 0) :
    U.permanent = (∑ s : Fin n → Bool,
        (∏ i, vertex K s i) * ∏ i, (U *ᵥ vertex K s) i) / 2 ^ n := by
  classical
  apply (eq_div_iff (pow_ne_zero n h2)).mpr
  have expand (s : Fin n → Bool) :
      (∏ i, (U *ᵥ vertex K s) i) =
      ∑ f : Fin n → Fin n, (∏ i, U i (f i)) * ∏ i, vertex K s (f i) := by
    simp only [mulVec, dotProduct]
    rw [Fintype.prod_sum (fun i j => U i j * vertex K s j)]
    simp_rw [prod_mul_distrib]
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  let T := fun f : Fin n → Fin n => ∑ s : Fin n → Bool,
    (∏ i, vertex K s i) * ((∏ i, U i (f i)) * ∏ i, vertex K s (f i))
  have factor (f : Fin n → Fin n) : T f = (∏ i, U i (f i)) *
      ∑ s : Fin n → Bool, (∏ i, vertex K s i) * ∏ i, vertex K s (f i) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change _ = ∑ f, T f
  rw [← sum_subset (filter_subset Function.Bijective (univ : Finset (Fin n → Fin n)))
    (fun f hf hn => by
      have h : ¬ Function.Bijective f := fun hb => hn (mem_filter.mpr ⟨hf, hb⟩)
      rw [factor, cancel f h, mul_zero])]
  rw [← Matrix.permanent_transpose U, Matrix.permanent, Finset.sum_mul]
  apply sum_bij (fun (e : Equiv.Perm (Fin n)) _ => ⇑e)
  · exact fun e _ => mem_filter.mpr ⟨mem_univ _, e.bijective⟩
  · exact fun _ _ _ _ h => Equiv.ext (congrFun h)
  · intro f hf
    exact ⟨Equiv.ofBijective f (mem_filter.mp hf).2, mem_univ _, rfl⟩
  · intro e _
    rw [factor]
    have he (s : Fin n → Bool) :
        (∏ i, vertex K s i) * (∏ i, vertex K s (e i)) = 1 := by
      rw [Equiv.prod_comp e (vertex K s), ← prod_mul_distrib]
      simp [square]
    simp_rw [he]
    simp

end CubeProof

theorem OMA.solution : type_of% @OMA.S_mo_378857_c2.main := by
  classical
  intro K _ _ p _ hp n U
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp) hd
  have hneg : (1 : K) ≠ -1 := by
    intro h
    exact h2 (by rw [← one_add_one_eq_two]; exact add_eq_zero_iff_eq_neg.mpr h)
  have hg := CubeProof.glynn U h2
  refine ⟨hg, fun hu => ?_⟩
  have inv (x : Fin n → K) : Uᵀ *ᵥ (U *ᵥ x) = x := by
    rw [mulVec_mulVec, hu, one_mulVec]
  rw [hg]
  congr 1
  apply sum_bij (fun s _ => U *ᵥ vertex K s)
  · intro s _
    unfold rotatedCube
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [dotProduct_mulVec, ← vecMul_transpose U (vertex K s), vecMul_vecMul, hu,
        vecMul_one]
      simp [dotProduct, CubeProof.square]
    · rw [inv]
      intro i
      unfold vertex
      split <;> simp
  · intro s _ t _ e
    have h := congrArg (fun x => Uᵀ *ᵥ x) e
    change Uᵀ *ᵥ (U *ᵥ vertex K s) = Uᵀ *ᵥ (U *ᵥ vertex K t) at h
    rw [inv, inv] at h
    funext i
    have hi := congrFun h i
    cases hs : s i <;> cases ht : t i <;> simp [vertex, hs, ht, hneg, Ne.symm hneg] at hi ⊢
  · intro y hy
    unfold rotatedCube at hy
    have h := (mem_filter.mp hy).2.2
    let s := fun i => decide ((Uᵀ *ᵥ y) i = 1)
    have hs : vertex K s = Uᵀ *ᵥ y := by
      funext i
      rcases h i with e | e <;> simp [vertex, s, e, Ne.symm hneg]
    refine ⟨s, mem_univ _, ?_⟩
    rw [hs, mulVec_mulVec, mul_eq_one_comm.mp hu, one_mulVec]
  · intro s _
    rw [inv]

