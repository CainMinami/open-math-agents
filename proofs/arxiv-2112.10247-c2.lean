import OMAStatements.S_arxiv_2112_10247_c2

open OMA.S_arxiv_2112_10247_c2 Matrix CliffordAlgebra

private abbrev D := ℝ × ℝ
private abbrev q : QuadraticForm ℝ ℝ := QuadraticMap.sq

private def splitMap : CliffordAlgebra q →ₐ[ℝ] D :=
  CliffordAlgebra.lift q ⟨(LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod (-LinearMap.id), fun x => by
    change (x, -x) * (x, -x) = (x*x, x*x)
    exact Prod.ext rfl (neg_mul_neg x x)⟩

private theorem onVector (x : ℝ) : splitMap (ι q x) = (x,-x) :=
  CliffordAlgebra.lift_ι_apply _ _ x

private theorem splitIso : Nonempty (CliffordAlgebra q ≃ₐ[ℝ] D) := by
  let a := algebraMap ℝ (CliffordAlgebra q)
  let f := ι q
  have prod (x y : ℝ) : f x * f y = a (x*y) := by
    rw [show f x = x • f 1 by rw [← map_smul]; simp,
        show f y = y • f 1 by rw [← map_smul]; simp,
        smul_mul_assoc, mul_smul_comm]
    rw [show f 1 * f 1 = a (1*1) from ι_sq_scalar q 1]
    simp [Algebra.smul_def, a]
  have span (z : CliffordAlgebra q) : ∃ x y, z = a x + f y := by
    induction z using CliffordAlgebra.induction with
    | algebraMap r => exact ⟨r,0,by simp [a]⟩
    | ι r => exact ⟨0,r,by simp [f]⟩
    | add u v hu hv =>
      obtain ⟨x,y,rfl⟩ := hu
      obtain ⟨s,t,rfl⟩ := hv
      exact ⟨x+s,y+t,by rw [map_add,map_add]; abel⟩
    | mul u v hu hv =>
      obtain ⟨x,y,rfl⟩ := hu
      obtain ⟨s,t,rfl⟩ := hv
      refine ⟨x*s+y*t,x*t+s*y,?_⟩
      have cross (r b : ℝ) : a r * f b = f (r*b) := by
        rw [← Algebra.smul_def, ← map_smul]; rfl
      rw [add_mul,mul_add,mul_add,prod, (show f y * a s = a s * f y from (Algebra.commutes s (f y)).symm),
        cross,cross,map_add a,map_mul a x s,map_add f]
      abel
  have ev (x y : ℝ) : splitMap (a x + f y) = (x+y,x-y) := by
    rw [map_add, splitMap.commutes, onVector]
    exact Prod.ext rfl (sub_eq_add_neg x y).symm
  refine ⟨AlgEquiv.ofBijective splitMap ⟨?_,?_⟩⟩
  · intro u v h
    obtain ⟨x,y,rfl⟩ := span u
    obtain ⟨s,t,rfl⟩ := span v
    rw [ev,ev,Prod.mk.injEq] at h
    rw [show x = s by linarith, show y = t by linarith]
  · rintro ⟨x,y⟩
    refine ⟨a ((x+y)/2) + f ((x-y)/2), ?_⟩
    rw [ev, Prod.mk.injEq]
    constructor <;> ring


private def atomM (x : D) : Herm D :=
  ⟨1, Matrix.of fun _ _ => x, by
    ext i j <;> simp [Matrix.conjTranspose_apply]⟩

private def U : Rect D 2 2 := !![(1,0), (0,1); (0,1), (1,0)]

private theorem paired :
    HermEquivalent (hermSum (atomM (1,0)) (atomM (0,1)))
      (hermSum (atomM 1) (atomM 0)) := by
  refine ⟨rfl, U, ⟨?_,?_⟩,?_⟩
  · change U * Uᴴ = (1 : Matrix (Fin 2) (Fin 2) D)
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [U, Rect, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · change Uᴴ * U = (1 : Matrix (Fin 2) (Fin 2) D)
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [U, Rect, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · have diag (x y : D) : (hermSum (atomM x) (atomM y)).2.1 =
        (!![x,0;0,y] : Matrix (Fin 2) (Fin 2) D) := by
      apply Matrix.ext
      intro i j
      change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> rfl
    change (hermSum (atomM (1,0)) (atomM (0,1))).2.1 =
      U * (show Rect D 2 2 from (hermSum (atomM 1) (atomM 0)).2.1) * Uᴴ
    rw [diag, diag]
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [U, Rect, D, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_10247_c2.main) := by
  intro h
  obtain ⟨G,L,surj,rel,add⟩ := (h.1 ℝ q D splitIso).1
  obtain ⟨E,hE⟩ := surj 0
  have ed : E.1 = 0 := by
    have t := ((rel (hermSum E E) E).mp (by simp [add,hE])).choose
    change E.1 = E.1 + E.1 at t
    omega
  have empty (A : Herm D) (ha : A.1 = 0) : L A = 0 := by
    have eq : A = E := by
      have aux : ∀ B C : Herm D, B.1 = 0 → C.1 = 0 → B = C := by
        rintro ⟨n,b⟩ ⟨m,c⟩ hn hm
        change n = 0 at hn
        change m = 0 at hm
        subst n m
        exact congrArg (fun x => Sigma.mk 0 x : _ → Herm D) (Subsingleton.elim b c)
      exact aux A E ha ed
    rw [eq,hE]
  have single (x : D) : ∃ g : G, L (atomM x) = {g} := by
    generalize he : L (atomM x) = m
    induction m using Multiset.induction_on with
    | empty =>
      have t := ((rel (atomM x) E).mp (he.trans hE.symm)).choose
      change E.1 = 1 at t
      omega
    | cons g s _ =>
      obtain ⟨A,hA⟩ := surj {g}
      obtain ⟨B,hB⟩ := surj s
      have t := ((rel (atomM x) (hermSum A B)).mp (by rw [he,add,hA,hB]; simp)).choose
      change A.1 + B.1 = 1 at t
      have ha : A.1 ≠ 0 := by
        intro hz
        have := (empty A hz).symm.trans hA
        simp at this
      have hs := hB.symm.trans (empty B (by omega))
      exact ⟨g, by simp [hs]⟩
  have nz (x : D) (hx : x ≠ 0) : L (atomM x) ≠ L (atomM 0) := by
    intro e
    obtain ⟨d,V,_,hv⟩ := (rel _ _).mp e
    change Rect D 1 1 at V
    change (atomM x).2.1 = V * (0 : Matrix (Fin 1) (Fin 1) D) * Vᴴ at hv
    rw [mul_zero,zero_mul] at hv
    exact hx (congrArg (fun M : Rect D 1 1 => M 0 0) hv)
  obtain ⟨g,hg⟩ := single 0
  have eq := (rel _ _).mpr paired
  rw [add,add,hg] at eq
  have mem : g ∈ L (atomM (1,0)) + L (atomM (0,1)) := by rw [eq]; simp
  have aux (x : D) (hx : x ≠ 0) (hm : g ∈ L (atomM x)) : False := by
    obtain ⟨k,hk⟩ := single x
    rw [hk,Multiset.mem_singleton] at hm
    exact nz x hx (by rw [hg,hk,hm])
  rcases Multiset.mem_add.mp mem with h1 | h2
  · exact aux _ (by simp) h1
  · exact aux _ (by simp) h2
