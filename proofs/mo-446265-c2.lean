import OMAStatements.S_mo_446265_c2

open OMA.S_mo_446265_c2
namespace OrderTriples

open Matrix
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

private theorem unitOfDet (A : M) (h : A.det ≠ 0) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)

/- Conjugation removes scalar factors. A swap matrix detects the eigenvalue ratio. -/
private theorem diagOrder (D : Mˣ) (z d : ℂ) (hd : d ≠ 0)
    (hD : D.val = diagonal ![d*z, d]) :
    orderOf (MulAut.conj D) = orderOf z := by
  rw [orderOf_eq_orderOf_iff]
  intro k
  rw [← map_pow]
  have hp : (D ^ k).val = diagonal (![d*z, d] ^ k) := by
    rw [Units.val_pow_eq_pow_val, hD, diagonal_pow]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := unitOfDet !![0,1;1,0] (by norm_num [det_fin_two])
    have hc : D ^ k * S = S * D ^ k := by
      apply mul_inv_eq_iff_eq_mul.mp
      exact DFunLike.congr_fun h S
    have he := congrArg (fun U : Mˣ => U.val 0 1) hc
    simp [hp, hS, diagonal_mul, mul_diagonal, mul_pow] at he
    exact mul_left_cancel₀ (pow_ne_zero k hd) (he.trans (mul_one _).symm)
  · intro h
    apply MulEquiv.ext
    intro S
    change D ^ k * S * (D ^ k)⁻¹ = S
    apply mul_inv_eq_iff_eq_mul.mpr
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, hp, diagonal_mul, mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [mul_pow, h, mul_comm]

private theorem eigenOrder (A : Mˣ) (P : M) (z d : ℂ) {n : ℕ} (hn : 1 < n)
    (hz : IsPrimitiveRoot z n) (hd : d ≠ 0) (hP : P.det ≠ 0)
    (he : A.val * P = P * diagonal ![d*z,d]) :
    orderOf (MulAut.conj A) = n := by
  have hz0 := hz.ne_zero (by omega)
  obtain ⟨U, hu⟩ := unitOfDet P hP
  obtain ⟨D, hD⟩ := unitOfDet (diagonal ![d*z,d]) (by
    rw [det_diagonal, Fin.prod_univ_two]
    simp [hd, hz0])
  have hu' : U * D = A * U := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hD, hu, he]
  have hs : SemiconjBy (MulAut.conj U) (MulAut.conj D) (MulAut.conj A) := by
    unfold SemiconjBy
    rw [← map_mul, ← map_mul, hu']
  exact (SemiconjBy.orderOf_eq _ hs).symm.trans ((diagOrder D z d hd hD).trans hz.eq_orderOf.symm)

private theorem root (n : ℕ) (hn : 1 < n) : ∃ z : ℂ, IsPrimitiveRoot z n :=
  ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩

/- Choose triangular A and B with determinants a and b. The free entry t
sets the trace of AB to d*c+d, where d²*c = a*b. -/
private theorem exampleGroup : Realizes (MulAut Mˣ) := by
  intro m n r hm hn hr
  obtain ⟨a, ha⟩ := root m hm
  obtain ⟨b, hb⟩ := root n hn
  obtain ⟨c, hc⟩ := root r hr
  have a0 := ha.ne_zero (by omega)
  have b0 := hb.ne_zero (by omega)
  have c0 := hc.ne_zero (by omega)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a*b/c) (n := 2) (by decide)
  have hd' := (eq_div_iff c0).mp hd
  have d0 : d ≠ 0 := by
    intro e
    apply mul_ne_zero a0 b0
    rw [← hd', e]
    ring
  let t := d*c+d-a*b-1
  obtain ⟨A, hA⟩ := unitOfDet !![a,1;0,1] (by simp [det_fin_two, a0])
  obtain ⟨B, hB⟩ := unitOfDet !![b,0;t,1] (by simp [det_fin_two, b0])
  refine ⟨MulAut.conj A, MulAut.conj B, ?_, ?_, ?_⟩
  · apply eigenOrder A !![1,1;0,1-a] a 1 hm ha one_ne_zero
    · simpa [det_fin_two] using sub_ne_zero.mpr (ha.ne_one hm).symm
    · rw [hA]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  · apply eigenOrder B !![b-1,0;t,1] b 1 hn hb one_ne_zero
    · simpa [det_fin_two] using sub_ne_zero.mpr (hb.ne_one hn)
    · rw [hB]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> ring
  · rw [← map_mul]
    apply eigenOrder (A*B) !![1,1;1-d,1-d*c] c d hr hc d0
    · simp [det_fin_two]
      convert mul_ne_zero d0 (sub_ne_zero.mpr (hc.ne_one hr).symm) using 1
      ring
    · rw [Units.val_mul, hA, hB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, t, ← hd'] <;> ring

variable {G H K : Type} [Group G] [Group H] [Group K]

private theorem extendRealizes (f : G →* H) (hf : Function.Injective f)
    (h : Realizes G) : Realizes H := by
  intro m n r hm hn hr
  obtain ⟨x,y,hx,hy,hxy⟩ := h m n r hm hn hr
  refine ⟨f x, f y, ?_⟩
  rw [← map_mul, orderOf_injective f hf, orderOf_injective f hf, orderOf_injective f hf]
  exact ⟨hx,hy,hxy⟩

private theorem extractCore (h : Realizes G) : ∃ H : Subgroup G, CoreGroup H := by
  let I := {p : ℕ × ℕ × ℕ // 1 < p.1 ∧ 1 < p.2.1 ∧ 1 < p.2.2}
  have hpair (i : I) : ∃ x y : G, orderOf x = i.val.1 ∧ orderOf y = i.val.2.1 ∧
      orderOf (x*y) = i.val.2.2 :=
    h _ _ _ i.property.1 i.property.2.1 i.property.2.2
  choose x y hxy using hpair
  let s := Set.range x ∪ Set.range y
  have cs : s.Countable := (Set.countable_range x).union (Set.countable_range y)
  have hs : ∀ z ∈ s, 0 < orderOf z := by
    rintro z (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · rw [(hxy i).1]
      exact lt_trans Nat.zero_lt_one i.property.1
    · rw [(hxy i).2.1]
      exact lt_trans Nat.zero_lt_one i.property.2.1
  let L := Subgroup.closure s
  refine ⟨L, ?_, ?_, ?_⟩
  · let _ : Countable s := cs.to_subtype
    unfold L
    rw [FreeGroup.closure_eq_range]
    exact (FreeGroup.lift ((↑) : s → G)).rangeRestrict_surjective.countable
  · intro m n r hm hn hr
    let i : I := ⟨(m,n,r),hm,hn,hr⟩
    let u : L := ⟨x i, Subgroup.subset_closure (Or.inl ⟨i,rfl⟩ : x i ∈ s)⟩
    let v : L := ⟨y i, Subgroup.subset_closure (Or.inr ⟨i,rfl⟩ : y i ∈ s)⟩
    refine ⟨u,v,?_⟩
    rw [← Subgroup.orderOf_coe u, ← Subgroup.orderOf_coe v, ← Subgroup.orderOf_coe (u*v)]
    exact hxy i
  · let T := Subgroup.closure {z : L | IsOfFinOrder z}
    apply top_unique
    rintro ⟨z,hz⟩ _
    refine Subgroup.closure_induction (p := fun a ha => (⟨a,ha⟩ : L) ∈ T)
      ?_ T.one_mem (fun _ _ _ _ hu hv => T.mul_mem hu hv) (fun _ _ hu => T.inv_mem hu) hz
    intro a ha
    apply Subgroup.subset_closure
    change IsOfFinOrder _
    rw [← orderOf_pos_iff, Subgroup.orderOf_mk]
    exact hs a ha

/- Every homomorphism to a torsion-free group kills the first factor. -/
private theorem project (hk : CoreGroup K) (hh : TorsionFree H)
    (e : K × G ≃* K × H) (k : K) (g : G) :
    (e (k,g)).2 = (e (1,g)).2 := by
  let f := ((MonoidHom.snd K H).comp e.toMonoidHom).comp (MonoidHom.inl K G)
  have hker : Subgroup.closure {x : K | IsOfFinOrder x} ≤ f.ker := by
    rw [Subgroup.closure_le]
    intro x hx
    change IsOfFinOrder x at hx
    apply hh (f x) (orderOf x) (orderOf_pos_iff.mpr hx)
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [hk.2.2] at hker
  have he : (e (k,1)).2 = 1 := hker (Subgroup.mem_top k)
  calc
    _ = (e ((k,1) * (1,g))).2 := by simp
    _ = _ := by rw [map_mul, Prod.snd_mul, he, one_mul]

private theorem cancelCore (hk : CoreGroup K) (hg : TorsionFree G) (hh : TorsionFree H)
    (e : K × G ≃* K × H) : Nonempty (G ≃* H) := by
  refine ⟨{ toFun := fun g => (e (1,g)).2
            invFun := fun h => (e.symm (1,h)).2
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro g
    dsimp only
    rw [← project hk hg e.symm (e (1,g)).1, Prod.mk.eta, e.symm_apply_apply]
  · intro h
    dsimp only
    rw [← project hk hh e (e.symm (1,h)).1, Prod.mk.eta, e.apply_symm_apply]
  · intro g g'
    change (e (1,g*g')).2 = (e (1,g) * e (1,g')).2
    rw [← map_mul]
    simp

end OrderTriples

open OrderTriples

theorem OMA.solution : type_of% @OMA.S_mo_446265_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ h
    obtain ⟨x,y,hx,hy,hxy⟩ := h 1 2 3 (by decide) (by decide) (by decide)
    rw [orderOf_eq_one_iff.mp hx, one_mul, hy] at hxy
    contradiction
  · intro G _
    refine ⟨extractCore, ?_⟩
    rintro ⟨L,hL⟩
    exact extendRealizes L.subtype Subtype.coe_injective hL.2.1
  · obtain ⟨K,hk⟩ := extractCore exampleGroup
    refine ⟨K, inferInstance, hk, ?_, ?_⟩
    · intro G _
      exact extendRealizes (MonoidHom.inl K G) (fun _ _ h => congrArg Prod.fst h) hk.2.1
    · intro G H _ _ hg hh
      constructor
      · rintro ⟨e⟩
        exact cancelCore hk hg hh e
      · rintro ⟨e⟩
        exact ⟨MulEquiv.prodCongr (MulEquiv.refl K) e⟩
