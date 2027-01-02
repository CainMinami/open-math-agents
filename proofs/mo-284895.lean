import OMAStatements.S_mo_284895
open Complex

namespace OMA.S_mo_284895
open Matrix Finset
open scoped ComplexOrder Polynomial
def moments {R : Type*} [CommRing R] {n : ℕ} (G : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (G^(i.1+j.1)).trace
private noncomputable def cert {n : ℕ} (M : Mat n) := (moments (Mᴴ*M)).det

lemma moments_eq {n : ℕ} {G : Mat n} (u : Fin n → ℂ)
    (h : ∀ k : ℕ,(G^k).trace=∑ i,u i^k) :
    moments G=(vandermonde u)ᵀ*vandermonde u := by
  ext i j
  change (G^(i.1+j.1)).trace=_
  rw [h]
  simp only [Matrix.mul_apply,transpose_apply,vandermonde_apply,pow_add]

lemma cert_iff {n : ℕ} (M : Mat n) : cert M≠0 ↔ simple M := by
  let G := Mᴴ*M
  have hp : G.PosSemidef := posSemidef_conjTranspose_mul_self _
  let u (i : Fin n) : ℂ := (hp.1.eigenvalues i:ℂ)
  have htr (k : ℕ) : (G^k).trace=∑ i,u i^k := by
    nth_rw 1 [hp.1.spectral_theorem]
    rw [←map_pow,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,
      diagonal_pow,trace_diagonal]
    rfl
  have hv := moments_eq u htr
  change (moments G).det≠0 ↔ Function.Injective (singular M)
  rw [hv,det_mul,det_transpose,mul_self_ne_zero,det_vandermonde_ne_zero_iff]
  have hi (i : Fin n) : singular M i^2 = hp.1.eigenvalues i := Real.sq_sqrt (hp.eigenvalues_nonneg i)
  constructor
  · intro h i j hij
    apply h
    dsimp [u]
    rw [←hi,←hi,hij]
  · intro h i j hij
    apply h
    exact congrArg Real.sqrt (ofReal_injective hij)

lemma direction_ne (n : ℕ) : cert (direction n) ≠ 0 := by
  let u (i : Fin n) : ℂ := (i.1+1:ℂ)^2
  have v0 : (direction n)ᴴ*direction n=diagonal u := by
    simp [direction,u,diagonal_mul_diagonal,sq]
  have htr (k : ℕ) : ((diagonal u)^k).trace=∑ i,u i^k := by simp [diagonal_pow]
  rw [cert,v0,moments_eq u htr,det_mul,det_transpose,mul_self_ne_zero,det_vandermonde_ne_zero_iff]
  intro i j h
  apply Fin.ext
  dsimp [u] at h
  have hh : (i.1+1)^2=(j.1+1)^2 := mod_cast h
  nlinarith only [hh]

lemma scale_ne {n : ℕ} (M : Mat n) {r : ℝ} (hr : r≠0) :
    cert ((r:ℂ) • M)≠0 ↔ cert M≠0 := by
  let q : ℂ := (r:ℂ)^2
  let d := diagonal (fun i : Fin n => q^i.1)
  have hg : ((r:ℂ) • M)ᴴ*((r:ℂ) • M)=q • (Mᴴ*M) := by
    simp only [conjTranspose_smul,star_def,conj_ofReal,Matrix.mul_smul,smul_mul,smul_smul,q,sq]
  have h : moments (q • (Mᴴ*M))=d*moments (Mᴴ*M)*d := by
    ext i j
    simp only [moments,of_apply,d,mul_diagonal,diagonal_mul,smul_pow,trace_smul,smul_eq_mul]
    rw [pow_add q]
    ring
  have hq : q≠0 := pow_ne_zero _ (ofReal_ne_zero.2 hr)
  have hd : d.det≠0 := by
    rw [show d=diagonal _ from rfl,det_diagonal]
    exact prod_ne_zero_iff.2 (fun _ _ => pow_ne_zero _ hq)
  rw [cert,cert,hg,h,det_mul,det_mul]
  exact ⟨fun h => right_ne_zero_of_mul (left_ne_zero_of_mul h),fun h => mul_ne_zero (mul_ne_zero hd h) hd⟩
end OMA.S_mo_284895

namespace OMA.S_mo_284895
open Matrix Polynomial Finset
open scoped ComplexOrder Polynomial Matrix.Norms.L2Operator

lemma pencil_poly {n : ℕ} (A B : Mat n) :
    ∃ p : ℂ[X], ∀ t : ℝ,p.eval (t:ℂ)=cert ((t:ℂ) • A+B) := by
  let pencil (U V : Mat n) : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => X * C (U i j) + C (V i j)
  let G := pencil Aᴴ Bᴴ * pencil A B
  refine ⟨(moments G).det,?_⟩
  intro t
  let e := evalRingHom (t:ℂ)
  have he (U V : Mat n) : e.mapMatrix (pencil U V)=(t:ℂ) • U+V := by
    ext i j
    change (X*C (U i j)+C (V i j)).eval (t:ℂ)=(t:ℂ)*U i j+V i j
    simp only [eval_add,eval_mul,eval_X,eval_C]
  have hg : e.mapMatrix G=((t:ℂ) • A+B)ᴴ*((t:ℂ) • A+B) := by
    dsimp only [G]
    rw [map_mul,he,he,conjTranspose_add,conjTranspose_smul]
    simp
  change e (moments G).det=_
  rw [e.map_det]
  apply congrArg det
  ext i j
  change e (G^(i.1+j.1)).trace=_
  rw [AddMonoidHom.map_trace]
  change (e.mapMatrix (G^(i.1+j.1))).trace=_
  rw [map_pow,hg]
  rfl

lemma finite_bad {n : ℕ} (A : Mat n) : {t : ℝ | ¬simple (A+(t:ℂ) • direction n)}.Finite := by
  obtain ⟨p,hp⟩ := pencil_poly A (direction n)
  have hp0 : p≠0 := fun h => direction_ne n (by simpa [h] using (hp 0).symm)
  have hb := (finite_setOfPred_isRoot hp0).preimage (ofReal_injective.comp inv_injective).injOn
  apply (hb.insert 0).subset
  intro t ht
  rcases eq_or_ne t 0 with rfl | hn
  · exact Set.mem_insert ..
  apply Set.mem_insert_of_mem
  change p.eval ((t⁻¹ : ℝ) : ℂ) = 0
  rw [hp]
  have hh := (scale_ne (A+(t:ℂ) • direction n) (inv_ne_zero hn)).not.2
    ((cert_iff _).not.2 ht)
  simpa only [smul_add, smul_smul, ofReal_inv, inv_mul_cancel₀ (ofReal_ne_zero.mpr hn), one_smul, not_ne_iff] using hh

end OMA.S_mo_284895

open OMA.S_mo_284895
open scoped Matrix.Norms.L2Operator
theorem OMA.solution : type_of% @OMA.S_mo_284895.main := by
  intro n A
  have hf := finite_bad A
  refine ⟨hf,?_⟩
  intro ε hε
  let r := ε/(1+‖direction n‖)
  have hr : 0 < r := div_pos hε (by positivity)
  obtain ⟨t,ht,hn⟩ := (Set.Ioo_infinite hr).exists_notMem_finset hf.toFinset
  have hs : simple (A+(t:ℂ) • direction n) := by simpa using hn
  refine ⟨t,(t:ℂ) • direction n,ht.1,rfl,by simp [direction],?_,hs⟩
  rw [norm_smul,norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
  have := (lt_div_iff₀ (by positivity : 0 < 1+‖direction n‖)).1 ht.2
  linarith [ht.1]

