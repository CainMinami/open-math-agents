import OMAStatements.S_mo_392583_c2

namespace OMA.S_mo_392583_c2
variable {R : Type} [CommRing R]

-- The two clopens cut out by a power of a separate its zero and unit loci.
private theorem pivot [Finite R] (a b c d : R) (h : a*d-b*c = 1) :
    ∃ t : R, IsUnit (a+t*c) := by
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a^n)
  obtain ⟨m,k,hk,hm⟩ : ∃ m k : ℕ, k ≠ 0 ∧ a^m * a^k = a^m := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact ⟨i,j-i,by omega,by rw [← pow_add, Nat.add_sub_of_le hl.le]; exact he.symm⟩
    · exact ⟨j,i-j,by omega,by rw [← pow_add, Nat.add_sub_of_le hl.le]; exact he⟩
  refine ⟨1-a^k, ?_⟩
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hn
  let f := Ideal.Quotient.mk I
  have hz : f (a+(1-a^k)*c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton _)))
  replace hm := congrArg f hm
  replace h := congrArg f h
  simp only [map_add,map_mul,map_sub,map_one,map_pow] at hz hm h
  by_cases ha : f a = 0
  · simp [ha,zero_pow hk] at hz
    simp [ha,hz] at h
  · have hu : f a ^ k = 1 := mul_left_cancel₀ (pow_ne_zero m ha) (hm.trans (mul_one _).symm)
    simp [hu,ha] at hz

-- Product U(-t) L(x) U(y) L(1) U(w) in the two root subgroups.
private def chart (t x y w : R) : SL R :=
  ⟨!![1+y-t*(1+(1+y)*x), y+(1+y)*w-t*(1+x*y+(1+(1+y)*x)*w);
      1+(1+y)*x, 1+x*y+(1+(1+y)*x)*w], by
    rw [Matrix.det_fin_two]
    simp
    ring⟩

private theorem mapChart {S : Type} [CommRing S] (f : R →+* S) (t x y w : R) :
    Matrix.SpecialLinearGroup.map f (chart t x y w) = chart (f t) (f x) (f y) (f w) := by
  ext i j
  change f ((chart t x y w).1 i j) = _
  fin_cases i <;> fin_cases j <;> simp [chart]

private noncomputable def universal : SL (MvPolynomial (Fin 4) ℤ) :=
  chart (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

private theorem evalChart (v : Fin 4 → R) :
    point universal v = chart (v 0) (v 1) (v 2) (v 3) := by
  unfold point universal
  rw [mapChart]
  simp

private theorem cover [Finite R] (g : SL R) : ∃ v : Fin 4 → R, point universal v = g := by
  let a := g.1 0 0
  let b := g.1 0 1
  let c := g.1 1 0
  let d := g.1 1 1
  have h : a*d-b*c = 1 := (Matrix.det_fin_two g.1).symm.trans g.2
  obtain ⟨t,ht⟩ := pivot a b c d h
  let u := a+t*c
  obtain ⟨r,hr⟩ := ht.exists_right_inv
  change u*r = 1 at hr
  let x := r*(c-1)
  let y := u-1
  let w := r*(b+t*d-y)
  have hy : 1+y = u := by unfold y; ring
  have hc : 1+(1+y)*x = c := by unfold x; rw [hy, ← mul_assoc, hr]; ring
  have hb : y+(1+y)*w = b+t*d := by
    unfold w
    rw [hy, ← mul_assoc, hr]
    ring
  have hd : 1+x*y+(1+(1+y)*x)*w = d := by
    apply ht.mul_left_cancel
    change u * _ = u*d
    calc
      _ = 1+(y+(1+y)*w)*(1+(1+y)*x) := by rw [← hy]; ring
      _ = u*d := by rw [hb,hc]; unfold u; linear_combination -h
  refine ⟨![t,x,y,w], ?_⟩
  rw [evalChart]
  change chart t x y w = g
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chart]
  · rw [hc,hy]; unfold u a c; ring
  · rw [hd,hb]; unfold b d; ring
  · exact hc
  · exact hd

private theorem liftPoint (N : ℕ) [NeZero N] (g : SL (ZMod N)) :
    ∃ v : Fin 4 → ℤ, Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
      (point universal v) = g := by
  obtain ⟨v,rfl⟩ := cover g
  refine ⟨fun i => ((v i).val : ℤ), ?_⟩
  rw [evalChart,evalChart]
  rw [mapChart]
  simp

end OMA.S_mo_392583_c2

open OMA.S_mo_392583_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_392583_c2.main := by
  refine ⟨universal, fun R _ _ => cover, ?_, ?_⟩
  · intro N h g
    let : NeZero N := ⟨h.ne'⟩
    exact liftPoint N g
  · intro N h g
    let : NeZero N := ⟨h.ne'⟩
    obtain ⟨v,hv⟩ := liftPoint N g
    exact ⟨point universal v,hv⟩
