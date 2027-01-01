import OMAStatements.S_mo_380963_c2

open Polynomial
namespace ShortProducts
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    (b : PowerBasis F L)

private def shortSet : Set L :=
  {y : L | ∀ i : Fin b.dim, i.val = b.dim - 1 → b.basis.repr y i = 0}

private theorem coord {p : F[X]} (hp : p.natDegree < b.dim) (i : Fin b.dim) :
    b.basis.repr (aeval b.gen p) i = p.coeff i.val := by
  rw [aeval_eq_sum_range' hp, Finset.sum_range]
  simp_rw [← b.basis_eq_pow]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  simp

private theorem rep {x : L} (hx : x ∈ shortSet b) :
    ∃ p : F[X], p.natDegree ≤ b.dim - 2 ∧ x = aeval b.gen p := by
  obtain ⟨p,hp,rfl⟩ := b.exists_eq_aeval x
  refine ⟨p, ?_, rfl⟩
  have h := hx ⟨b.dim - 1, by omega⟩ rfl
  rw [coord b hp] at h
  change p.coeff (b.dim - 1) = 0 at h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = b.dim - 1
  · exact he.symm ▸ h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem linear_ne (hd : 2 ≤ b.dim) (a : F) :
    b.gen - algebraMap F L a ≠ 0 := by
  intro e
  have h := b.dim_le_natDegree_of_root (X_sub_C_ne_zero a) (by simpa using e)
  rw [natDegree_X_sub_C] at h
  omega

private theorem large [CharZero F] (h : ∀ x : L, x ≠ 0 → x ∈ Submonoid.closure (shortSet b)) :
    3 ≤ b.dim := by
  have hp := b.dim_pos
  by_cases hd : b.dim = 1
  · have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    have small (x : L) (hx : x ∈ Submonoid.closure (shortSet b)) : x = 0 ∨ x = 1 := by
      induction hx using Submonoid.closure_induction with
      | mem y hy =>
        left
        apply b.basis.repr.injective
        rw [map_zero]
        ext i
        exact hy i (by omega)
      | one => exact Or.inr rfl
      | mul x y _ _ ih jh => rcases ih with rfl | rfl <;> simp [jh]
    rcases small 2 (h 2 (by norm_num)) with e | e <;> norm_num at e
  by_contra! hd'
  have base (x : L) (hx : x ∈ Submonoid.closure (shortSet b)) :
      ∃ a : F, x = algebraMap F L a := by
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨p,hp',rfl⟩ := rep b hy
      refine ⟨p.coeff 0, ?_⟩
      conv_lhs => rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)]
      rw [aeval_C]
    | one => exact ⟨1, (map_one _).symm⟩
    | mul x y _ _ ih jh =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨c,rfl⟩ := jh
      exact ⟨a*c, (map_mul _ _ _).symm⟩
  have hn := linear_ne b (by omega)
  obtain ⟨a,ha⟩ := base b.gen (h _ (by simpa using hn 0))
  exact hn a (sub_eq_zero.mpr ha)

private def smooth (p : F[X]) : Prop :=
  ∀ q : F[X], Irreducible q → q ∣ p → q.natDegree + 1 < b.dim

private theorem smooth_mul {p r : F[X]} (hp : smooth b p) (hr : smooth b r) :
    smooth b (p*r) := by
  intro q hi hd
  exact (hi.prime.dvd_or_dvd hd).elim (hp q hi) (hr q hi)

private theorem lift_prod (hd : 3 ≤ b.dim) (x : L)
    (hx : x ∈ Submonoid.closure (shortSet b)) (hn : x ≠ 0) :
    ∃ p : F[X], aeval b.gen p = x ∧ smooth b p := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨p,hp,rfl⟩ := rep b hy
    refine ⟨p,rfl,fun q _ hq => ?_⟩
    have := natDegree_le_of_dvd hq (show p ≠ 0 by intro e; simp [e] at hn)
    omega
  | one =>
    exact ⟨1,map_one _,fun q hi hq => (hi.not_isUnit (isUnit_of_dvd_one hq)).elim⟩
  | mul x y _ _ ih jh =>
    obtain ⟨p,ep,hp⟩ := ih (left_ne_zero_of_mul hn)
    obtain ⟨r,er,hr⟩ := jh (right_ne_zero_of_mul hn)
    exact ⟨p*r, by rw [map_mul,ep,er], smooth_mul b hp hr⟩

private theorem low (p : F[X]) (hp : p.natDegree + 1 < b.dim) :
    aeval b.gen p ∈ Submonoid.closure (shortSet b) := by
  apply Submonoid.subset_closure
  intro i hi
  rw [coord b (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem descend (hd : 3 ≤ b.dim) (p : F[X]) (hs : smooth b p) :
    aeval b.gen p ∈ Submonoid.closure (shortSet b) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact low b 0 (by simp; omega)
  | unit u hu => exact low b u (by rw [natDegree_eq_zero_of_isUnit hu]; omega)
  | mul a i _ hi ih =>
    rw [map_mul]
    exact Submonoid.mul_mem _ (low b i (hs i hi (dvd_mul_right _ _)))
      (ih fun q hq dq => hs q hq (dvd_mul_of_dvd_right dq i))

end ShortProducts

open ShortProducts

theorem OMA.solution : type_of% @OMA.S_mo_380963_c2.main := by
  intro F L _ _ _ _ b
  change (∀ x : L, x ≠ 0 → x ∈ Submonoid.closure (shortSet b)) ↔
    (3 ≤ b.dim ∧ ∀ a : F, ∃ P : F[X], P.eval a = 0 ∧
      minpoly F b.gen ∣ P - 1 ∧ smooth b P)
  constructor
  · intro h
    have hd := large b h
    refine ⟨hd, fun a => ?_⟩
    have hn := linear_ne b (by omega) a
    obtain ⟨p,ep,hp⟩ := lift_prod b hd _ (h _ (inv_ne_zero hn)) (inv_ne_zero hn)
    refine ⟨(X - C a) * p, by simp, minpoly.dvd F b.gen ?_, smooth_mul b ?_ hp⟩
    · simp only [map_sub, map_mul, aeval_X, aeval_C, ep, map_one, mul_inv_cancel₀ hn,
        sub_self]
    · intro q _ dq
      have hh := natDegree_le_of_dvd dq (X_sub_C_ne_zero a)
      rw [natDegree_X_sub_C] at hh
      omega
  · rintro ⟨hd,h⟩ x _
    let j : Fin b.dim := ⟨b.dim - 1, by omega⟩
    by_cases hz : b.basis.repr x j = 0
    · apply Submonoid.subset_closure
      intro i hi
      rwa [show i = j from Fin.ext hi]
    let a := b.basis.repr (x * b.gen) j / b.basis.repr x j
    have hy : x * (b.gen - algebraMap F L a) ∈ Submonoid.closure (shortSet b) := by
      apply Submonoid.subset_closure
      intro i hi
      rw [show i = j from Fin.ext hi, mul_sub, mul_comm x (algebraMap F L a),
        ← Algebra.smul_def, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hz).symm
    obtain ⟨P,ha,hm,hs⟩ := h a
    have e : aeval b.gen P = 1 := by
      obtain ⟨r,hr⟩ := hm
      apply sub_eq_zero.mp
      rw [← map_one (aeval b.gen : F[X] →ₐ[F] L), ← map_sub, hr, map_mul,
        minpoly.aeval, zero_mul]
    obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from ha)
    rw [map_mul, map_sub, aeval_X, aeval_C] at e
    have hr := descend b hd r (fun q hq dq => hs q hq (dvd_mul_of_dvd_right dq _))
    simpa only [mul_assoc, e, mul_one] using (Submonoid.closure (shortSet b)).mul_mem hy hr
