import OMAStatements.S_mo_180010_c2

open OMA.S_mo_180010_c2 MvPolynomial
namespace QuadExample
noncomputable section

abbrev R := MvPolynomial (Fin 6) ℂ
abbrev Pt := Fin 6 → ℂ

-- In order the coordinates are x,z,y,b,c,a.
def eqs (t : Bool) : Fin 3 → R :=
  ![X 0 * X 2 - X 1 * X 1, X 5 * X 3 - X 4 * X 4,
    if t then X 0 * X 5 - X 1 * X 4
    else X 0 * X 5 + X 2 * X 3 - (X 1 * X 4 + X 1 * X 4)]

def J (t : Bool) := Ideal.span (Set.range (eqs t))

def curve : R →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i : Fin 6 => Polynomial.X ^ (i.val + 1))

lemma linear_ne {f : R} (h : f.totalDegree = 1) : curve f ≠ 0 := by
  have hs : f.support.Nonempty := by
    by_contra! he
    simp [totalDegree, he] at h
  obtain ⟨d, hd, e⟩ := Finset.exists_mem_eq_sup _ hs (fun s => s.sum fun _ n => n)
  change f.totalDegree = _ at e
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp (e.symm.trans h)
  intro hz
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff (i.val + 1)) hz
  change (curve f).coeff _ = (0 : Polynomial ℂ).coeff _ at hc
  conv_lhs at hc => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem _ hd] at hc
  · simp [← C_mul_X_eq_monomial, curve, Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    exact mem_support_iff.mp hd hc
  · intro b hb hbi
    have hb' := (le_totalDegree hb).trans h.le
    rcases (show (b.sum fun _ n => n) = 0 ∨ (b.sum fun _ n => n) = 1 by omega) with he | he
    · have bz : b = 0 := by
        rw [Finsupp.sum_fintype _ _ (by simp)] at he
        ext j
        exact (Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)).mp he j (Finset.mem_univ j)
      subst b
      simp [← C_apply, curve, Polynomial.algebraMap_eq]
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff b).mp he
      have hij : i.val ≠ j.val := fun a => hbi (by rw [Fin.ext a])
      simp [← C_mul_X_eq_monomial, curve, Polynomial.algebraMap_eq,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij]

lemma noProd (t : Bool) : noLinearProducts (J t) := by
  have hk : J t ≤ RingHom.ker curve := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    cases t <;> fin_cases i <;> norm_num [curve, eqs] <;> ring
  intro k L hd hm
  have he := RingHom.mem_ker.mp (hk hm)
  rw [map_prod] at he
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => linear_ne (hd i)) he

lemma hom (t : Bool) (i : Fin 3) : (eqs t i).IsHomogeneous 2 := by
  have h (a b : Fin 6) : IsHomogeneous (X a * X b : R) 2 :=
    (isHomogeneous_X ℂ a).mul (isHomogeneous_X ℂ b)
  fin_cases i
  · exact (h 0 2).sub (h 1 1)
  · exact (h 5 3).sub (h 4 4)
  · cases t
    · exact ((h 0 5).add (h 2 3)).sub ((h 1 4).add (h 1 4))
    · exact (h 0 5).sub (h 1 4)

lemma irred (t : Bool) (i : Fin 3) : Irreducible (eqs t i) := by
  have hn : eqs t i ≠ 0 := by
    intro he
    have ha := congrArg (aeval (fun j => if j = 1 ∨ j = 4 then 0 else 1 : Pt)) he
    cases t <;> fin_cases i <;> norm_num [eqs, Fin.ext_iff] at ha
  have hd := (hom t i).totalDegree hn
  have unit0 (g : R) (hg : g ≠ 0) (h : g.totalDegree = 0) : IsUnit g := by
    rw [totalDegree_eq_zero_iff_eq_C.mp h]
    exact (isUnit_iff_ne_zero.mpr (show coeff 0 g ≠ 0 from fun e =>
      hg ((totalDegree_eq_zero_iff_eq_C.mp h).trans (by rw [e, map_zero])))).map C
  refine ⟨fun hu => by have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega, ?_⟩
  intro a b hab
  rw [hab] at hn hd
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [totalDegree_mul_of_isDomain ha hb] at hd
  by_cases h : a.totalDegree = 0
  · exact Or.inl (unit0 a ha h)
  by_cases k : b.totalDegree = 0
  · exact Or.inr (unit0 b hb k)
  exfalso
  apply noProd t 2 ![a,b]
  · intro j
    fin_cases j <;> simp <;> omega
  · rw [Fin.prod_univ_two]
    change a * b ∈ J t
    rw [← hab]
    exact Ideal.subset_span (Set.mem_range_self i)

lemma locus (t : Bool) (p : Pt) : p ∈ torusPart (J t) ↔
    (∀ j, p j ≠ 0) ∧ p 0 * p 2 = p 1 * p 1 ∧ p 5 * p 3 = p 4 * p 4 ∧
    p 0 * p 5 = p 1 * p 4 ∧ p 2 * p 3 = p 1 * p 4 := by
  constructor
  · rintro ⟨hp,hn⟩
    have he (i : Fin 3) := mem_zeroLocus_iff.mp hp (eqs t i)
      (Ideal.subset_span (Set.mem_range_self i))
    have h := he 0
    have k := he 1
    have l := he 2
    simp [eqs, sub_eq_zero] at h k
    have m : (p 0 * p 5) * (p 2 * p 3) = (p 1 * p 4) * (p 1 * p 4) := by
      linear_combination p 5 * p 3 * h + p 1 * p 1 * k
    have a : p 0 * p 5 = p 1 * p 4 := by
      cases t
      · simp [eqs, sub_eq_zero] at l
        apply sub_eq_zero.mp
        apply sq_eq_zero_iff.mp
        linear_combination p 0 * p 5 * l - m
      · simpa [eqs, sub_eq_zero] using l
    rw [a] at m
    exact ⟨hn,h,k,a,mul_left_cancel₀ (mul_ne_zero (hn 1) (hn 4)) m⟩
  · rintro ⟨hn,h,k,a,b⟩
    refine ⟨mem_zeroLocus_iff.mpr ?_,hn⟩
    have hk : J t ≤ RingHom.ker (aeval p) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      cases t <;> fin_cases i <;> simp [eqs,h,k,a,b]
    exact fun _ hf => RingHom.mem_ker.mp (hk hf)

set_option maxHeartbeats 800000 in
lemma full (p : Pt) (hp : p ∈ torusPart (J true)) :
    (jacobian (eqs true) p).rank = 3 := by
  suffices h : LinearIndependent ℂ (jacobian (eqs true) p).row by
    simpa using h.rank_matrix
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have a := congrFun hg 2
  have b := congrFun hg 3
  have c := congrFun hg 0
  simp [Fin.sum_univ_three, Matrix.row_apply, jacobian, eqs, pderiv_X,
    Fin.ext_iff] at a b c
  have ha := a.resolve_right (hp.2 0)
  have hb := b.resolve_right (hp.2 5)
  rw [ha, zero_mul, zero_add] at c
  have hc := (mul_eq_zero.mp c).resolve_right (hp.2 5)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

set_option maxHeartbeats 1200000 in
lemma deficient (p : Pt) (hp : p ∈ torusPart (J false)) :
    (jacobian (eqs false) p).rank < 3 := by
  let M := jacobian (eqs false) p
  have le : M.rank ≤ 3 := by simpa using M.rank_le_card_height
  refine lt_of_le_of_ne le ?_
  intro he
  have li : LinearIndependent ℂ M.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row]
    simpa using he.symm
  obtain ⟨hn,h,k,a,b⟩ := (locus false p).mp hp
  let g : Fin 3 → ℂ := ![-(p 4 * p 4), -(p 1 * p 1), p 1 * p 4]
  have rel : ∑ i, g i • M.row i = 0 := by
    ext j
    fin_cases j <;>
      simp [g, M, Fin.sum_univ_three, Matrix.row_apply, jacobian, eqs, pderiv_X,
        Fin.ext_iff]
    · linear_combination p 2 * k - p 5 * b
    · ring
    · linear_combination p 0 * k - p 3 * a
    · linear_combination p 5 * h - p 2 * a
    · ring
    · linear_combination p 3 * h - p 0 * b
  exact mul_ne_zero (hn 1) (hn 4) (Fintype.linearIndependent_iff.mp li g rel 2)

end
end QuadExample

open QuadExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010_c2.main) := by
  intro claim
  have hit (t : Bool) := claim 3 6 (eqs t) (J t) rfl (irred t) ⟨2, hom t⟩ (noProd t)
    ⟨fun _ => 1, (locus t _).mpr (by simp)⟩
  obtain ⟨p,hp,ep⟩ := hit true
  obtain ⟨q,hq,eq⟩ := hit false
  have same : torusPart (J true) = torusPart (J false) := by
    ext x
    rw [locus,locus]
  rw [same, full p hp] at ep
  have e := ep.symm.trans eq
  have h := deficient q hq
  have en : 6 - 3 = 6 - (jacobian (eqs false) q).rank := by exact_mod_cast e
  omega
