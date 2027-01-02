import OMAStatements.S_arxiv_2611_06509_c2
import Mathlib

/-!
Proof of arxiv-2611.06509-c2. Source of the argument: Xiaomin Tang, https://arxiv.org/abs/2611.06509.
Uniqueness: subtract two lifts and take a maximal label of the difference. The paired residues remove
every pole except those of the orbit denominator, so the symmetric coefficient, times a harmless
`u`-free matter factor when a magnetic entry is `-1`, is a Laurent polynomial; bar invariance and positive
order in `u` make it zero. Failure: the operator `u ^ 2 * U (-2, -2)` of Remark 7.5.
-/

namespace OMA.S_arxiv_2611_06509_c2

open MvPolynomial

/-- the embedding of polynomials in rational functions -/
noncomputable abbrev io (m : ℕ) : Poly m →+* Rat m := algebraMap (Poly m) (Rat m)

theorem io_inj {m : ℕ} : Function.Injective (io m) := IsFractionRing.injective (Poly m) (Rat m)

theorem io_ne {m : ℕ} {p : Poly m} (h : p ≠ 0) : io m p ≠ 0 := by
  intro h0
  exact h (io_inj (by rw [h0, map_zero]))

theorem gen_ne {m : ℕ} (i : Idx m) : gen i ≠ (0 : Rat m) := io_ne (X_ne_zero i)
theorem u_ne {m : ℕ} : (u : Rat m) ≠ 0 := gen_ne _
theorem a_ne {m : ℕ} : (a : Rat m) ≠ 0 := gen_ne _
theorem b_ne {m : ℕ} : (b : Rat m) ≠ 0 := gen_ne _
theorem x_ne {m : ℕ} (v : Fin m) : (x v : Rat m) ≠ 0 := gen_ne _

/-! ### algebraic independence of the substituted points -/

theorem isAlg_of {m : ℕ} (y : Idx m → Rat m)
    (h : ∀ i, gen i ∈ Subfield.closure (Set.range y)) :
    Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range y)) (Rat m) := by
  have h1 : ∀ z ∈ Subfield.closure (Set.range y),
      IsAlgebraic (Algebra.adjoin ℤ (Set.range y)) z := by
    intro z hz
    induction hz using Subfield.closure_induction with
    | mem z hz =>
      exact isAlgebraic_algebraMap
        (⟨z, Algebra.subset_adjoin hz⟩ : Algebra.adjoin ℤ (Set.range y))
    | one => exact isAlgebraic_one
    | add z w _ _ hz hw => exact hz.add hw
    | neg z _ hz => exact hz.neg
    | inv z _ hz => exact hz.inv
    | mul z w _ _ hz hw => exact hz.mul hw
  have h2 : ∀ p : Poly m, io m p ∈ Subfield.closure (Set.range y) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : io m (C c) = ((c : ℤ) : Rat m) := by
        rw [show (C c : Poly m) = ((c : ℤ) : Poly m) from by simp]
        exact map_intCast _ _
      rw [this]
      exact intCast_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (h i)
  refine ⟨fun z => h1 z ?_⟩
  obtain ⟨n, d, _, rfl⟩ := IsFractionRing.div_surjective (A := Poly m) z
  exact div_mem (h2 n) (h2 d)

theorem gen_indep {m : ℕ} : AlgebraicIndependent ℤ (gen : Idx m → Rat m) := by
  have := (MvPolynomial.algebraicIndependent_X (Idx m) ℤ).map'
    (f := IsScalarTower.toAlgHom ℤ (Poly m) (Rat m)) io_inj
  exact this

theorem indep_of {m : ℕ} (y : Idx m → Rat m)
    (h : ∀ i, gen i ∈ Subfield.closure (Set.range y)) : AlgebraicIndependent ℤ y := by
  have hg : Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range (gen : Idx m → Rat m))) (Rat m) :=
    isAlg_of _ fun i => Subfield.subset_closure ⟨i, rfl⟩
  have hb : IsTranscendenceBasis ℤ (gen : Idx m → Rat m) :=
    gen_indep.isTranscendenceBasis_iff_isAlgebraic.2 hg
  have hc := hb.cardinalMk_eq_trdeg
  have hy := isAlg_of y h
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℤ y hc.le).1

/-! ### substitution -/

theorem io_num_den {m : ℕ} (f : Rat m) :
    io m (IsFractionRing.num (Poly m) f) / io m (IsFractionRing.den (Poly m) f : Poly m) = f :=
  IsFractionRing.mk'_num_den' (Poly m) f

theorem exists_hom {m : ℕ} (p q r : Rat m)
    (h : ∀ i, gen i ∈ Subfield.closure (Set.range (point p q r))) :
    ∃ φ : Rat m →+* Rat m, (∀ f, subst p q r f = φ f) ∧ ∀ i, φ (gen i) = point p q r i := by
  have hi := indep_of _ h
  have hinj : Function.Injective ((aeval (point p q r) : Poly m →ₐ[ℤ] Rat m) : Poly m →+* Rat m) := hi
  refine ⟨IsFractionRing.lift hinj, fun f => ?_, fun i => ?_⟩
  · conv_rhs => rw [← io_num_den f]
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    rfl
  · rw [gen, IsFractionRing.lift_algebraMap]
    simp

theorem point_mem {m : ℕ} (p q r : Rat m) (hu : u ∈ Subfield.closure (Set.range (point p q r)))
    (ha : a ∈ Subfield.closure (Set.range (point p q r)))
    (hb : b ∈ Subfield.closure (Set.range (point p q r))) :
    ∀ i, gen i ∈ Subfield.closure (Set.range (point p q r)) := by
  intro i
  rcases i with _ | i | v
  · exact hu
  · fin_cases i
    · exact ha
    · exact hb
  · exact Subfield.subset_closure ⟨some (Sum.inr v), rfl⟩

theorem p_mem {m : ℕ} (p q r : Rat m) : p ∈ Subfield.closure (Set.range (point p q r)) :=
  Subfield.subset_closure ⟨none, rfl⟩
theorem q_mem {m : ℕ} (p q r : Rat m) : q ∈ Subfield.closure (Set.range (point p q r)) :=
  Subfield.subset_closure ⟨some (Sum.inl 0), rfl⟩
theorem r_mem {m : ℕ} (p q r : Rat m) : r ∈ Subfield.closure (Set.range (point p q r)) :=
  Subfield.subset_closure ⟨some (Sum.inl 1), rfl⟩

theorem bar_hom (m : ℕ) : ∃ φ : Rat m →+* Rat m, (∀ f, bar f = φ f) ∧ φ u = u⁻¹ ∧ φ a = a ∧
    φ b = b ∧ ∀ v, φ (x v) = x v := by
  obtain ⟨φ, h1, h2⟩ := exists_hom (u⁻¹ : Rat m) a b (point_mem _ _ _
    (by simpa using inv_mem (p_mem (u⁻¹ : Rat m) a b)) (q_mem _ _ _) (r_mem _ _ _))
  exact ⟨φ, h1, h2 none, h2 (some (Sum.inl 0)), h2 (some (Sum.inl 1)), fun v => h2 (some (Sum.inr v))⟩

theorem swap_hom (m : ℕ) : ∃ φ : Rat m →+* Rat m, (∀ f, swap f = φ f) ∧ φ u = u := by
  obtain ⟨φ, h1, h2⟩ := exists_hom (u : Rat m) b a (point_mem _ _ _
    (p_mem _ _ _) (r_mem _ _ _) (q_mem _ _ _))
  exact ⟨φ, h1, h2 none⟩

theorem shift_hom (m : ℕ) (i j : ℤ) : ∃ φ : Rat m →+* Rat m, (∀ f, shift i j f = φ f) ∧ φ u = u ∧
    φ a = u ^ i * a ∧ φ b = u ^ j * b ∧ ∀ v, φ (x v) = x v := by
  have hu := p_mem (u : Rat m) (u ^ i * a) (u ^ j * b)
  obtain ⟨φ, h1, h2⟩ := exists_hom (u : Rat m) (u ^ i * a) (u ^ j * b) (point_mem _ _ _ hu
    (by
      have := mul_mem (inv_mem (zpow_mem hu i)) (q_mem (u : Rat m) (u ^ i * a) (u ^ j * b))
      rwa [inv_mul_cancel_left₀ (zpow_ne_zero _ u_ne)] at this)
    (by
      have := mul_mem (inv_mem (zpow_mem hu j)) (r_mem (u : Rat m) (u ^ i * a) (u ^ j * b))
      rwa [inv_mul_cancel_left₀ (zpow_ne_zero _ u_ne)] at this))
  exact ⟨φ, h1, h2 none, h2 (some (Sum.inl 0)), h2 (some (Sum.inl 1)), fun v => h2 (some (Sum.inr v))⟩

/-! ### evaluation at a point where the denominator does not vanish -/

/-- `f` is regular at `y` with value `v` -/
def Ev {m : ℕ} (y : Idx m → Rat m) (f v : Rat m) : Prop :=
  ∃ n d : Poly m, aeval y d ≠ 0 ∧ f = io m n / io m d ∧ v = aeval y n / aeval y d

theorem ne_of_aeval {m : ℕ} {y : Idx m → Rat m} {d : Poly m} (h : aeval y d ≠ 0) : io m d ≠ 0 := by
  apply io_ne
  rintro rfl
  exact h (map_zero _)

theorem Ev.subst {m : ℕ} {p q r f v : Rat m} (h : Ev (point p q r) f v) : subst p q r f = v := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := h
  have hd0 := ne_of_aeval hd
  set f : Rat m := io m n / io m d with hf
  have h1 := io_num_den f
  have hden0 : io m (IsFractionRing.den (Poly m) f : Poly m) ≠ 0 :=
    io_ne (nonZeroDivisors.coe_ne_zero _)
  have h2 : IsFractionRing.num (Poly m) f * d = n * (IsFractionRing.den (Poly m) f : Poly m) := by
    apply io_inj
    rw [map_mul, map_mul]
    rw [hf, div_eq_div_iff hden0 hd0] at h1
    exact h1
  have h3 : (IsFractionRing.den (Poly m) f : Poly m) ∣ d := by
    have hco := (IsFractionRing.num_den_reduced (Poly m) f).symm
    apply hco.dvd_of_dvd_mul_left
    rw [h2]
    exact dvd_mul_left _ _
  have h4 : aeval (point p q r) (IsFractionRing.den (Poly m) f : Poly m) ≠ 0 := by
    intro h0
    obtain ⟨e, he⟩ := h3
    apply hd
    rw [he, map_mul, h0, zero_mul]
  unfold OMA.S_arxiv_2611_06509_c2.subst
  rw [div_eq_div_iff h4 hd, ← map_mul, ← map_mul, h2]

section Ev
variable {m : ℕ} {y : Idx m → Rat m} {f g v w : Rat m}

theorem Ev.mul (h : Ev y f v) (h' : Ev y g w) : Ev y (f * g) (v * w) := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := h
  obtain ⟨n', d', hd', rfl, rfl⟩ := h'
  refine ⟨n * n', d * d', by rw [map_mul]; exact mul_ne_zero hd hd', ?_, ?_⟩
  · rw [map_mul, map_mul, div_mul_div_comm]
  · rw [map_mul, map_mul, div_mul_div_comm]

theorem Ev.sub (h : Ev y f v) (h' : Ev y g w) : Ev y (f - g) (v - w) := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := h
  obtain ⟨n', d', hd', rfl, rfl⟩ := h'
  refine ⟨n * d' - d * n', d * d', by rw [map_mul]; exact mul_ne_zero hd hd', ?_, ?_⟩
  · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (ne_of_aeval hd) (ne_of_aeval hd')]
  · rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ hd hd']

theorem Ev.inv (h : Ev y f v) (hv : v ≠ 0) : Ev y f⁻¹ v⁻¹ := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := h
  refine ⟨d, n, ?_, by rw [inv_div], by rw [inv_div]⟩
  intro h0
  rw [h0, zero_div] at hv
  exact hv rfl

theorem Ev.one : Ev y 1 1 := ⟨1, 1, by simp, by simp, by simp⟩
theorem Ev.zero : Ev y 0 0 := ⟨0, 1, by simp, by simp, by simp⟩
theorem Ev.gen (i : Idx m) : Ev y (gen i) (y i) :=
  ⟨X i, 1, by simp, by simp [OMA.S_arxiv_2611_06509_c2.gen], by simp⟩

theorem Ev.pow (h : Ev y f v) (k : ℕ) : Ev y (f ^ k) (v ^ k) := by
  induction k with
  | zero => simpa using Ev.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Ev.zpow (h : Ev y f v) (hv : v ≠ 0) (k : ℤ) : Ev y (f ^ k) (v ^ k) := by
  cases k with
  | ofNat k => simpa using h.pow k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact (h.pow _).inv (pow_ne_zero _ hv)

theorem Ev.prod {κ : Type*} (s : Finset κ) (F G : κ → Rat m) (h : ∀ i ∈ s, Ev y (F i) (G i)) :
    Ev y (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ev.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Ev

/-! ### the Laurent ring -/

theorem gen_mem {m : ℕ} (i : Idx m) : gen i ∈ Laurent m :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
theorem gen_inv_mem {m : ℕ} (i : Idx m) : (gen i)⁻¹ ∈ Laurent m :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem zpow_gen_mem {m : ℕ} (i : Idx m) (k : ℤ) : (gen i) ^ k ∈ Laurent m := by
  cases k with
  | ofNat k => simpa using pow_mem (gen_mem i) k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem (gen_inv_mem i) _

theorem io_mem {m : ℕ} (p : Poly m) : io m p ∈ Laurent m := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : io m (C c) = ((c : ℤ) : Rat m) := by
      rw [show (C c : Poly m) = ((c : ℤ) : Poly m) from by simp]
      exact map_intCast _ _
    rw [this]
    exact intCast_mem _ c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (gen_mem i)

theorem root_mem {m : ℕ} (h : ℤ) : (root h : Rat m) ∈ Laurent m := by
  unfold root
  rw [div_eq_mul_inv]
  exact sub_mem (one_mem _) (mul_mem (mul_mem (zpow_gen_mem _ _) (gen_mem _)) (gen_inv_mem _))

/-- the product of all the characters -/
noncomputable def allX (m : ℕ) : Poly m := ∏ i, X i

theorem io_allX {m : ℕ} : io m (allX m) = ∏ i, gen i := map_prod _ _ _
theorem allX_ne {m : ℕ} : io m (allX m) ≠ 0 := by
  rw [io_allX]; exact Finset.prod_ne_zero_iff.2 fun i _ => gen_ne i

theorem inv_allX_mem {m : ℕ} (k : ℕ) : ((io m (allX m)) ^ k)⁻¹ ∈ Laurent m := by
  rw [← inv_pow, io_allX, ← Finset.prod_inv_distrib]
  exact pow_mem (prod_mem fun i _ => gen_inv_mem i) k

theorem repr_of_mem {m : ℕ} {z : Rat m} (hz : z ∈ Laurent m) :
    ∃ (k : ℕ) (p : Poly m), z * (io m (allX m)) ^ k = io m p := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, X i, by simp [gen]⟩
    · refine ⟨1, ∏ j ∈ Finset.univ.erase i, X j, ?_⟩
      rw [pow_one, io_allX, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        inv_mul_cancel_left₀ (gen_ne i), map_prod]
      rfl
  | algebraMap c => exact ⟨0, C c, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨k, p, hp⟩ := hz
    obtain ⟨l, q, hq⟩ := hw
    refine ⟨k + l, p * allX m ^ l + q * allX m ^ k, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    ring
  | mul z w _ _ hz hw =>
    obtain ⟨k, p, hp⟩ := hz
    obtain ⟨l, q, hq⟩ := hw
    refine ⟨k + l, p * q, ?_⟩
    rw [map_mul, ← hp, ← hq]
    ring

theorem hom_mem {m : ℕ} (φ : Rat m →+* Rat m) (h : ∀ i, φ (gen i) ∈ Laurent m)
    (h' : ∀ i, (φ (gen i))⁻¹ ∈ Laurent m) {z : Rat m} (hz : z ∈ Laurent m) : φ z ∈ Laurent m := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact h i
    · show φ (gen i)⁻¹ ∈ _
      rw [map_inv₀]; exact h' i
  | algebraMap c =>
    have : φ (algebraMap ℤ (Rat m) c) = ((c : ℤ) : Rat m) := by simp
    rw [this]; exact intCast_mem _ c
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | mul z w _ _ hz hw => rw [map_mul]; exact mul_mem hz hw

/-! ### walls -/

theorem u_zpow_ne_one {m : ℕ} {k : ℤ} (hk : k ≠ 0) : (u : Rat m) ^ k ≠ 1 := by
  have key : ∀ n : ℕ, n ≠ 0 → (u : Rat m) ^ n ≠ 1 := by
    intro n hn h
    have h1 : (X none : Poly m) ^ n = 1 := by
      apply io_inj
      rw [map_pow, map_one]
      exact h
    have h2 := congrArg (MvPolynomial.aeval (fun _ => (0 : ℤ))) h1
    simp [hn] at h2
  intro h
  rcases Int.natAbs_eq k with h1 | h1
  · rw [h1, zpow_natCast] at h
    exact key _ (Int.natAbs_ne_zero.2 hk) h
  · rw [h1, zpow_neg, zpow_natCast, inv_eq_one] at h
    exact key _ (Int.natAbs_ne_zero.2 hk) h

/-- the wall point -/
noncomputable abbrev wall (m : ℕ) (h : ℤ) : Idx m → Rat m := point u a (u ^ (2 * h) * a)

theorem ev_root {m : ℕ} (h l : ℤ) : Ev (wall m h) (root l) (1 - u ^ (2 * (h - l))) := by
  have h1 : Ev (wall m h) (u : Rat m) u := Ev.gen none
  have h2 : Ev (wall m h) (a : Rat m) a := Ev.gen (some (Sum.inl 0))
  have h3 : Ev (wall m h) (b : Rat m) (u ^ (2 * h) * a) := Ev.gen (some (Sum.inl 1))
  have h4 := Ev.one.sub (((h1.zpow u_ne (-(2 * l))).mul h3).mul (h2.inv a_ne))
  unfold root
  rw [div_eq_mul_inv]
  convert h4 using 2
  have : (2 * (h - l) : ℤ) = -(2 * l) + 2 * h := by ring
  rw [this, zpow_add₀ u_ne]
  field_simp [a_ne (m := m)]

theorem ev_root_ne {m : ℕ} {h l : ℤ} (hl : l ≠ h) : (1 - u ^ (2 * (h - l)) : Rat m) ≠ 0 := by
  rw [sub_ne_zero]
  exact (u_zpow_ne_one (by omega)).symm

theorem residue_zero {m : ℕ} (h : ℤ) : residue h (0 : Rat m) = 0 := by
  unfold residue
  rw [mul_zero]
  exact Ev.zero.subst

theorem root_ne {m : ℕ} (l : ℤ) : (root l : Rat m) ≠ 0 := by
  intro h0
  have h1 := (ev_root (m := m) (l + 1) l).subst
  rw [h0, (Ev.zero (y := wall m (l + 1))).subst] at h1
  exact ev_root_ne (by omega) h1.symm

theorem ev_laurent {m : ℕ} (h : ℤ) {z : Rat m} (hz : z ∈ Laurent m) :
    ∃ (k : ℕ) (p : Poly m), z * (io m (allX m)) ^ k = io m p ∧ aeval (wall m h) (allX m ^ k) ≠ 0 ∧
      Ev (wall m h) z (aeval (wall m h) p / aeval (wall m h) (allX m ^ k)) := by
  obtain ⟨k, p, hp⟩ := repr_of_mem hz
  have h0 : aeval (wall m h) (allX m ^ k) ≠ 0 := by
    rw [map_pow, allX, map_prod]
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [aeval_X]
    rcases i with _ | i | v
    · exact u_ne
    · fin_cases i
      · exact a_ne
      · exact mul_ne_zero (zpow_ne_zero _ u_ne) a_ne
    · exact x_ne v
  refine ⟨k, p, hp, h0, p, allX m ^ k, h0, ?_, rfl⟩
  rw [map_pow, eq_div_iff (pow_ne_zero _ allX_ne)]
  exact hp

theorem wall_kernel {m : ℕ} (h : ℤ) (p : Poly m) :
    ∃ g ∈ Laurent m, io m p - aeval (wall m h) p = root h * g := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨g1, hg1, hg1'⟩ := hq
    exact ⟨g + g1, add_mem hg hg1, by rw [map_add, map_add, mul_add, ← hg', ← hg1']; ring⟩
  | mul_X p i hp =>
    obtain ⟨g, hg, hg'⟩ := hp
    have hX : ∃ g ∈ Laurent m, gen i - wall m h i = root h * g := by
      rcases i with _ | i | v
      · exact ⟨0, zero_mem _, by simp [point, u]⟩
      · fin_cases i
        · exact ⟨0, zero_mem _, by simp [point, a]⟩
        · refine ⟨-(u ^ (2 * h) * a), neg_mem (mul_mem (zpow_gen_mem _ _) (gen_mem _)), ?_⟩
          show b - u ^ (2 * h) * a = _
          unfold root
          have h1 : (u : Rat m) ^ (-(2 * h)) * u ^ (2 * h) = 1 := by
            rw [← zpow_add₀ u_ne]; simp
          have h2 : (u ^ (-(2 * h)) * b / a : Rat m) * (u ^ (2 * h) * a) = b := by
            rw [div_mul_eq_mul_div, div_eq_iff a_ne]
            linear_combination (b * a : Rat m) * h1
          linear_combination -h2
      · exact ⟨0, zero_mem _, by simp [point, x]⟩
    obtain ⟨g1, hg1, hg1'⟩ := hX
    have hval : ∃ w ∈ Laurent m, w = gen i := ⟨_, gen_mem i, rfl⟩
    have hm : aeval (wall m h) p ∈ Laurent m := by
      have : aeval (wall m h) p = io m p - root h * g := by rw [← hg']; ring
      rw [this]
      exact sub_mem (io_mem p) (mul_mem (root_mem h) hg)
    refine ⟨g * gen i + aeval (wall m h) p * g1,
      add_mem (mul_mem hg (gen_mem i)) (mul_mem hm hg1), ?_⟩
    rw [map_mul, map_mul, aeval_X]
    have h3 : io m (X i) = gen i := rfl
    rw [h3]
    linear_combination (gen i) * hg' + (aeval (wall m h) p) * hg1'

theorem prod_root_ne {m : ℕ} (H : Finset ℤ) : (∏ h ∈ H, root h : Rat m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun h _ => root_ne h

theorem mem_mono {m : ℕ} {B : Rat m} {H H' : Finset ℤ} (hH : H ⊆ H')
    (hB : B * ∏ h ∈ H, root h ∈ Laurent m) : B * ∏ h ∈ H', root h ∈ Laurent m := by
  rw [← Finset.prod_sdiff hH, mul_comm (∏ h ∈ H' \ H, root h), ← mul_assoc]
  exact mul_mem hB (prod_mem fun h _ => root_mem h)

/-- removal of a pole with vanishing residue, and regularity of the residue -/
theorem pole {m : ℕ} {B : Rat m} {H : Finset ℤ} {h : ℤ} (hh : h ∈ H)
    (hB : B * ∏ l ∈ H, root l ∈ Laurent m) :
    (∃ v, Ev (wall m h) (root h * B) v) ∧
    (residue h B = 0 → B * ∏ l ∈ H.erase h, root l ∈ Laurent m) := by
  obtain ⟨k, p, hp, h0, hev⟩ := ev_laurent h hB
  have h1 : Ev (wall m h) (∏ l ∈ H.erase h, root l) (∏ l ∈ H.erase h, (1 - u ^ (2 * (h - l)))) :=
    Ev.prod _ _ _ fun l _ => ev_root h l
  have h2 : (∏ l ∈ H.erase h, (1 - u ^ (2 * (h - l))) : Rat m) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l hl => ev_root_ne (Finset.ne_of_mem_erase hl)
  have h3 := hev.mul (h1.inv h2)
  have h4 : B * ∏ l ∈ H, root l = root h * B * ∏ l ∈ H.erase h, root l := by
    rw [← Finset.mul_prod_erase _ _ hh]; ring
  have h5 : B * (∏ l ∈ H, root l) * (∏ l ∈ H.erase h, root l)⁻¹ = root h * B := by
    rw [h4, mul_inv_cancel_right₀ (prod_root_ne _)]
  rw [h5] at h3
  refine ⟨⟨_, h3⟩, fun hr => ?_⟩
  have h6 : residue h B = _ := h3.subst
  rw [hr] at h6
  have h7 : aeval (wall m h) p = 0 := by
    have := (mul_eq_zero.1 h6.symm).resolve_right (inv_ne_zero h2)
    exact (div_eq_zero_iff.1 this).resolve_right h0
  obtain ⟨g, hg, hg'⟩ := wall_kernel h p
  rw [h7, sub_zero, ← hp, h4] at hg'
  have h8 : (B * ∏ l ∈ H.erase h, root l) = g * ((io m (allX m)) ^ k)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ allX_ne)]
    apply mul_left_cancel₀ (root_ne h)
    rw [← hg']; ring
  rw [h8]
  exact mul_mem hg (inv_allX_mem k)

theorem residue_sub {m : ℕ} {B B' : Rat m} {H H' : Finset ℤ} (h : ℤ)
    (hB : B * ∏ l ∈ H, root l ∈ Laurent m) (hB' : B' * ∏ l ∈ H', root l ∈ Laurent m) :
    residue h (B - B') = residue h B - residue h B' := by
  obtain ⟨v, hv⟩ := (pole (Finset.mem_insert_self h H) (mem_mono (Finset.subset_insert h H) hB)).1
  obtain ⟨w, hw⟩ := (pole (Finset.mem_insert_self h H') (mem_mono (Finset.subset_insert h H') hB')).1
  have h1 := hv.sub hw
  rw [← mul_sub] at h1
  have e1 : residue h B = v := hv.subst
  have e2 : residue h B' = w := hw.subst
  have e3 : residue h (B - B') = v - w := h1.subst
  rw [e1, e2, e3]

theorem remove_poles {m : ℕ} {B : Rat m} (I : Finset ℤ) (hr : ∀ h, h ∉ I → residue h B = 0) :
    ∀ (n : ℕ) (H : Finset ℤ), (H \ I).card = n → B * ∏ l ∈ H, root l ∈ Laurent m →
      B * ∏ l ∈ I, root l ∈ Laurent m := by
  intro n
  induction n with
  | zero =>
    intro H hH hB
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hH
    exact mem_mono hH hB
  | succ n ih =>
    intro H hH hB
    obtain ⟨h, hh⟩ : (H \ I).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hh' := Finset.mem_sdiff.1 hh
    refine ih (H.erase h) ?_ ((pole hh'.1 hB).2 (hr h hh'.2))
    have : H.erase h \ I = (H \ I).erase h := by
      ext l; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem hh, hH]; rfl

/-! ### bar invariance against positive order -/

theorem prime_u {m : ℕ} : Prime (X none : Poly m) := X_prime

theorem no_fix {m : ℕ} (φ : Rat m →+* Rat m) (hu : φ u = u⁻¹)
    (hs : ∀ s, φ (gen (some s)) = gen (some s)) (q : Poly m)
    (h : u ^ 2 * io m q = φ (io m q)) : q = 0 := by
  let S := Fin 2 ⊕ Fin m
  let E := optionEquivLeft ℤ S
  let j : MvPolynomial S ℤ →+* Rat m := (aeval fun s => (gen (some s) : Rat m)).toRingHom
  have h1 : io m = (Polynomial.eval₂RingHom j u).comp (E : Poly m →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [E, j]
    · intro i
      rcases i with _ | i
      · simp [E, optionEquivLeft_X_none]; rfl
      · simp [E, j, optionEquivLeft_X_some]; rfl
  have h2 : φ.comp (io m) = (Polynomial.eval₂RingHom j u⁻¹).comp (E : Poly m →+* _) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [E, j]
    · intro i
      rcases i with _ | i
      · simp [E, optionEquivLeft_X_none]; exact hu
      · simp [E, j, optionEquivLeft_X_some]; exact hs i
  have h1' : ∀ p, io m p = Polynomial.eval₂ j u (E p) := fun p => by
    conv_lhs => rw [h1]
    rfl
  have h2' : ∀ p, φ (io m p) = Polynomial.eval₂ j u⁻¹ (E p) := fun p => by
    have := congrArg (fun f => f p) h2
    exact this
  have h3 : Polynomial.eval₂ j u (E q).reverse * (u⁻¹) ^ (E q).natDegree =
      Polynomial.eval₂ j u⁻¹ (E q) := by
    let _ : Invertible (u⁻¹ : Rat m) := invertibleOfNonzero (inv_ne_zero u_ne)
    have := Polynomial.eval₂_reverse_mul_pow j (u⁻¹ : Rat m) (E q)
    rwa [invOf_eq_inv, inv_inv] at this
  have h4 : io m (E.symm (E q).reverse) = io m (X none ^ ((E q).natDegree + 2) * q) := by
    rw [h1' (E.symm _), AlgEquiv.apply_symm_apply, map_mul, map_pow]
    rw [← h2', ← h, inv_pow] at h3
    have h5 := (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ u_ne)).1 h3
    rw [h5]
    have h6 : io m (X none) = u := rfl
    rw [h6]; ring
  have h5 := congrArg E (io_inj h4)
  rw [AlgEquiv.apply_symm_apply, map_mul, map_pow] at h5
  have h6 : E (X none) = Polynomial.X := optionEquivLeft_X_none _ _
  rw [h6] at h5
  by_contra hq
  have hq' : E q ≠ 0 := by
    intro h0
    exact hq (E.injective (by rw [h0, map_zero]))
  have h7 := Polynomial.reverse_natDegree_le (E q)
  rw [h5, Polynomial.natDegree_X_pow_mul _ hq'] at h7
  omega

theorem bar_hom' (m : ℕ) : ∃ φ : Rat m →+* Rat m, (∀ f, bar f = φ f) ∧ φ u = u⁻¹ ∧
    ∀ s, φ (gen (some s)) = gen (some s) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := bar_hom m
  refine ⟨φ, h1, h2, fun s => ?_⟩
  rcases s with i | v
  · fin_cases i
    · exact h3
    · exact h4
  · exact h5 v

theorem key {m : ℕ} {z : Rat m} (hz : z ∈ Laurent m) (hb : bar z = z) (hp : PosOrder z) :
    z = 0 := by
  obtain ⟨φ, h1, h2, h3⟩ := bar_hom' m
  rw [h1] at hb
  obtain ⟨k, p, hk⟩ := repr_of_mem hz
  obtain ⟨n, d, hd, hz'⟩ := hp
  have hd0 : io m d ≠ 0 := io_ne (by rintro rfl; exact hd (dvd_zero _))
  have hall : io m (allX m) = u * ∏ s, gen (some s) := by
    rw [io_allX, Fintype.prod_option]; rfl
  set c : Rat m := ∏ s, gen (some s) with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => gen_ne _
  have hφc : φ c = c := by rw [hc, map_prod]; exact Finset.prod_congr rfl fun s _ => h3 s
  have h4 : p * d = X none ^ (k + 1) * (n * (∏ s, X (some s)) ^ k) := by
    apply io_inj
    have e1 : io m (∏ s, X (some s)) = c := by rw [map_prod]; rfl
    have e2 : io m (X none) = u := rfl
    simp only [map_mul, map_pow, e1, e2]
    rw [← hk, hall, hz', div_mul_eq_mul_div, div_mul_cancel₀ _ hd0]
    ring
  have h5 : (X none : Poly m) ^ (k + 1) ∣ p :=
    prime_u.pow_dvd_of_dvd_mul_right _ hd ⟨_, h4⟩
  obtain ⟨q, rfl⟩ := h5
  have h6 : z * c ^ k = u * io m q := by
    have e2 : io m (X none) = u := rfl
    rw [hall, map_mul, map_pow, e2] at hk
    apply mul_left_cancel₀ (pow_ne_zero k (u_ne (m := m)))
    rw [mul_pow] at hk
    linear_combination hk
  have h7 : z * c ^ k = u⁻¹ * φ (io m q) := by
    have := congrArg φ h6
    rwa [map_mul, map_mul, map_pow, hb, hφc, h2] at this
  have h8 : q = 0 := by
    apply no_fix φ h2 h3
    rw [h6] at h7
    have := congrArg (fun t => u * t) h7
    simp only [mul_inv_cancel_left₀ (u_ne (m := m))] at this
    rw [← this]; ring
  rw [h8, map_zero, mul_zero] at h6
  exact (mul_eq_zero.1 h6).resolve_right (pow_ne_zero _ hc0)

/-! ### orders -/

/-- regular at `u = 0` -/
def IntZero {m : ℕ} (f : Rat m) : Prop :=
  ∃ n d : Poly m, ¬ (X none ∣ d) ∧ f = io m n / io m d

theorem ne_of_ndvd {m : ℕ} {d : Poly m} (h : ¬ (X none ∣ d)) : io m d ≠ 0 :=
  io_ne (by rintro rfl; exact h (dvd_zero _))

theorem ndvd_mul {m : ℕ} {d e : Poly m} (h : ¬ (X none ∣ d)) (h' : ¬ (X none ∣ e)) :
    ¬ (X none ∣ d * e) := fun hh => (prime_u.dvd_or_dvd hh).elim h h'

theorem ndvd_one {m : ℕ} : ¬ ((X none : Poly m) ∣ 1) := fun h =>
  prime_u.not_isUnit (isUnit_of_dvd_one h)

theorem ndvd_X {m : ℕ} (s : Fin 2 ⊕ Fin m) : ¬ ((X none : Poly m) ∣ X (some s)) := by
  rw [X_dvd_X]; simp

theorem IntZero.one {m : ℕ} : IntZero (1 : Rat m) := ⟨1, 1, ndvd_one, by simp⟩

theorem IntZero.mul {m : ℕ} {f g : Rat m} (hf : IntZero f) (hg : IntZero g) : IntZero (f * g) := by
  obtain ⟨n, d, hd, rfl⟩ := hf
  obtain ⟨n', d', hd', rfl⟩ := hg
  exact ⟨n * n', d * d', ndvd_mul hd hd', by rw [map_mul, map_mul, div_mul_div_comm]⟩

theorem IntZero.prod {m : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Rat m)
    (h : ∀ i ∈ s, IntZero (F i)) : IntZero (∏ i ∈ s, F i) :=
  Finset.prod_induction _ _ (fun _ _ => IntZero.mul) IntZero.one h

theorem pos_int {m : ℕ} {f : Rat m} (hf : PosOrder f) : IntZero f := by
  obtain ⟨n, d, hd, rfl⟩ := hf
  exact ⟨X none * n, d, hd, by rw [map_mul]; rfl⟩

theorem pos_mul {m : ℕ} {f g : Rat m} (hf : PosOrder f) (hg : IntZero g) : PosOrder (f * g) := by
  obtain ⟨n, d, hd, rfl⟩ := hf
  obtain ⟨n', d', hd', rfl⟩ := hg
  exact ⟨n * n', d * d', ndvd_mul hd hd', by rw [map_mul, map_mul, div_mul_div_comm, mul_assoc]⟩

theorem pos_sub {m : ℕ} {f g : Rat m} (hf : PosOrder f) (hg : PosOrder g) : PosOrder (f - g) := by
  obtain ⟨n, d, hd, rfl⟩ := hf
  obtain ⟨n', d', hd', rfl⟩ := hg
  refine ⟨n * d' - d * n', d * d', ndvd_mul hd hd', ?_⟩
  rw [map_sub, map_mul, map_mul, map_mul, div_sub_div _ _ (ne_of_ndvd hd) (ne_of_ndvd hd')]
  ring

theorem pos_zero {m : ℕ} : PosOrder (0 : Rat m) := ⟨0, 1, ndvd_one, by simp⟩

/-! ### the matter factors -/

theorem factor_ne {m : ℕ} (s : Fin 2 ⊕ Fin m) (v : Fin m) {k : ℤ} (hk : k ≠ 0) :
    (1 + u ^ k * gen (some s) / x v : Rat m) ≠ 0 := by
  obtain ⟨φ, _, h2, h3⟩ := bar_hom' m
  intro h
  have hxv : φ (x v) = x v := h3 _
  have h4 := congrArg φ h
  rw [map_add, map_one, map_div₀, map_mul, map_zpow₀, h2, h3, hxv, map_zero] at h4
  have h5 : (u ^ k * gen (some s) / x v : Rat m) = u⁻¹ ^ k * gen (some s) / x v := by
    linear_combination h - h4
  rw [div_left_inj' (x_ne v), mul_left_inj' (gen_ne _), inv_zpow', zpow_neg] at h5
  apply u_zpow_ne_one (m := m) (k := k + k) (by omega)
  rw [zpow_add₀ u_ne]
  nth_rewrite 1 [h5]
  exact inv_mul_cancel₀ (zpow_ne_zero _ u_ne)

theorem P_ne {m : ℕ} (d : ℕ) (s : Fin 2 ⊕ Fin m) : P d (gen (some s) : Rat m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    factor_ne s v (by omega)

theorem V_ne {m : ℕ} (h : ℕ) : (V h : Rat m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => root_ne _

theorem J_ne {m : ℕ} (R S : ℤ) : (J R S : Rat m) ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 u_ne)) (P_ne _ _))
    (P_ne _ _)) (V_ne _)

theorem P_zero {m : ℕ} (Z : Rat m) : P 0 Z = 1 := by simp [P]
theorem P_one {m : ℕ} (Z : Rat m) : P 1 Z = ∏ v, (1 + u⁻¹ * Z / x v) := by
  simp [P]
theorem P_two {m : ℕ} (Z : Rat m) :
    P 2 Z = ∏ v, ((1 + u⁻¹ * Z / x v) * (1 + u ^ (-3 : ℤ) * Z / x v)) := by
  unfold P
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

/-- harmless factors -/
def Good {m : ℕ} (T : Rat m) : Prop := T ∈ Laurent m ∧ bar T = T ∧ T ≠ 0 ∧ IntZero T

theorem Good.one {m : ℕ} : Good (1 : Rat m) := by
  obtain ⟨φ, h1, _⟩ := bar_hom' m
  exact ⟨one_mem _, by rw [h1, map_one], one_ne_zero, IntZero.one⟩

theorem Good.mul {m : ℕ} {T U : Rat m} (h : Good T) (h' : Good U) : Good (T * U) := by
  obtain ⟨φ, h1, _⟩ := bar_hom' m
  refine ⟨mul_mem h.1 h'.1, ?_, mul_ne_zero h.2.2.1 h'.2.2.1, h.2.2.2.mul h'.2.2.2⟩
  have e1 := h.2.1
  have e2 := h'.2.1
  rw [h1] at e1 e2 ⊢
  rw [map_mul, e1, e2]

theorem good_base {m : ℕ} (s : Fin 2 ⊕ Fin m) (v : Fin m) :
    Good (1 + gen (some s) / x v : Rat m) := by
  obtain ⟨φ, h1, h2, h3⟩ := bar_hom' m
  have e : (1 + gen (some s) / x v : Rat m) =
      io m (X (some (Sum.inr v)) + X (some s)) / io m (X (some (Sum.inr v))) := by
    rw [map_add]
    show _ = (x v + gen (some s)) / x v
    rw [add_div, div_self (x_ne v)]
  refine ⟨?_, ?_, ?_, ⟨_, _, ndvd_X _, e⟩⟩
  · rw [div_eq_mul_inv]
    exact add_mem (one_mem _) (mul_mem (gen_mem _) (gen_inv_mem _))
  · have hxv : φ (x v) = x v := h3 _
    rw [h1, map_add, map_one, map_div₀, h3, hxv]
  · rw [e]
    refine div_ne_zero (io_ne ?_) (x_ne v)
    intro h0
    have := congrArg (MvPolynomial.aeval (fun _ => (1 : ℤ))) h0
    simp at this

theorem good_P {m : ℕ} (σ : Rat m →+* Rat m) (s : Fin 2 ⊕ Fin m) (R : ℤ) (hR : -1 ≤ R)
    (hu : σ u = u) (hx : ∀ v, σ (x v) = x v) (hs : σ (gen (some s)) = u ^ (-R) * gen (some s)) :
    Good (σ (P (-R).toNat (gen (some s)))) := by
  by_cases h : 0 ≤ R
  · rw [show (-R).toNat = 0 by omega, P_zero, map_one]; exact Good.one
  · obtain rfl : R = -1 := by omega
    rw [show (-(-1 : ℤ)).toNat = 1 by rfl, P_one, map_prod]
    refine Finset.prod_induction _ _ (fun _ _ => Good.mul) Good.one fun v _ => ?_
    have : σ (1 + u⁻¹ * gen (some s) / x v) = 1 + gen (some s) / x v := by
      rw [map_add, map_one, map_div₀, map_mul, map_inv₀, hu, hs, hx, neg_neg, zpow_one,
        inv_mul_cancel_left₀ u_ne]
    rw [this]
    exact good_base s v

theorem shift_mem {m : ℕ} (i j : ℤ) (φ : Rat m →+* Rat m) (hu : φ u = u) (ha : φ a = u ^ i * a)
    (hb : φ b = u ^ j * b) (hx : ∀ v, φ (x v) = x v) {z : Rat m} (hz : z ∈ Laurent m) :
    φ z ∈ Laurent m := by
  have hinv : ∀ (k : ℤ) (l : Idx m), (u ^ k * gen l)⁻¹ ∈ Laurent m := fun k l => by
    rw [mul_inv, ← zpow_neg]; exact mul_mem (zpow_gen_mem _ _) (gen_inv_mem _)
  apply hom_mem φ _ _ hz
  · rintro (_ | i | v)
    · rw [show φ (gen none) = gen none from hu]; exact gen_mem _
    · fin_cases i
      · exact ha ▸ mul_mem (zpow_gen_mem _ _) (gen_mem _)
      · exact hb ▸ mul_mem (zpow_gen_mem _ _) (gen_mem _)
    · rw [show φ (gen (some (Sum.inr v))) = gen _ from hx v]; exact gen_mem _
  · rintro (_ | i | v)
    · rw [show φ (gen none) = gen none from hu]; exact gen_inv_mem _
    · fin_cases i
      · exact ha ▸ hinv _ _
      · exact hb ▸ hinv _ _
    · rw [show φ (gen (some (Sum.inr v))) = gen _ from hx v]; exact gen_inv_mem _

theorem neg_u_zpow_mem {m : ℕ} (k : ℤ) : ((-u) ^ k : Rat m) ∈ Laurent m := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem (neg_mem (gen_mem (m := m) none)) k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, inv_neg]
    exact pow_mem (neg_mem (gen_inv_mem none)) _

/-- the maximal-symbol argument -/
theorem finish {m : ℕ} (R S : ℤ) (hS : -1 ≤ S) (hRS : S ≤ R) (D : Rat m)
    (hL : D * V (R - S).toNat ∈ Laurent m)
    (hbar : bar (shift (-R) (-S) (D / J R S)) = shift (-R) (-S) (D / J R S))
    (hpos : PosOrder (shift (-R) (-S) (D / J R S))) : D = 0 := by
  obtain ⟨σ, h1, hu, ha, hb, hx⟩ := shift_hom m (-R) (-S)
  rw [h1] at hbar hpos
  have g1 := good_P σ (Sum.inl 0) R (by omega) hu hx ha
  have g2 := good_P σ (Sum.inl 1) S hS hu hx hb
  have g := g1.mul g2
  have e : σ (D / J R S) * (σ (P (-R).toNat (gen (some (Sum.inl 0)))) *
      σ (P (-S).toNat (gen (some (Sum.inl 1))))) =
      σ (D * V (R - S).toNat * (-u) ^ S) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have n1 : P (-R).toNat (a : Rat m) ≠ 0 := P_ne _ _
    have n2 : P (-S).toNat (b : Rat m) ≠ 0 := P_ne _ _
    have n3 := V_ne (m := m) (R - S).toNat
    have n4 : ((-u) ^ S : Rat m) ≠ 0 := zpow_ne_zero _ (neg_ne_zero.2 u_ne)
    show D / J R S * (P (-R).toNat a * P (-S).toNat b) = _
    unfold J
    rw [zpow_neg]
    field_simp
  have hz : σ (D / J R S) * (σ (P (-R).toNat (gen (some (Sum.inl 0)))) *
      σ (P (-S).toNat (gen (some (Sum.inl 1))))) = 0 := by
    apply key
    · rw [e]
      exact shift_mem _ _ σ hu ha hb hx (mul_mem hL (neg_u_zpow_mem _))
    · obtain ⟨φ, k1, _⟩ := bar_hom' m
      have e1 := g.2.1
      rw [k1] at hbar e1 ⊢
      rw [map_mul, hbar, e1]
    · exact pos_mul hpos g.2.2.2
  have h0 := (mul_eq_zero.1 hz).resolve_right g.2.2.1
  rw [map_eq_zero] at h0
  exact (div_eq_zero_iff.1 h0).resolve_right (J_ne _ _)

theorem uniq {m : ℕ} (r s : ℤ) (hs : -2 ≤ s) (p : Rat m) :
    (lifts m r s p).Subsingleton := by
  rintro B ⟨hB, hBp, hBt⟩ B' ⟨hB', hBp', hBt'⟩
  by_contra hne
  have hex : ∃ R S, B R S - B' R S ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext₂ fun R S => sub_eq_zero.1 (h R S))
  have hsup : ∀ R S, B R S - B' R S ≠ 0 → R + S = r + s ∧ R ≤ r ∧ S ≤ r := by
    intro R S h
    by_cases h1 : B R S = 0
    · by_cases h2 : B' R S = 0
      · rw [h1, h2, sub_zero] at h; exact absurd rfl h
      · exact hB'.support R S h2
    · exact hB.support R S h1
  have hweyl : ∀ R S, B R S - B' R S ≠ 0 → B S R - B' S R ≠ 0 := by
    obtain ⟨φ, h1, _⟩ := swap_hom m
    intro R S h
    rw [hB.weyl R S, hB'.weyl R S, h1, h1, ← map_sub]
    exact (map_ne_zero φ).2 h
  obtain ⟨R0, S0, hD0⟩ := hex
  obtain ⟨R, ⟨S, hD⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun R => ∃ S, B R S - B' R S ≠ 0) ⟨r, fun z ⟨S, h⟩ => (hsup z S h).2.1⟩ ⟨R0, S0, hD0⟩
  have hSR : S ≤ R := hmax S ⟨R, hweyl R S hD⟩
  have hsum := hsup R S hD
  obtain ⟨σ, h1, hu, ha, hb, hx⟩ := shift_hom m (-R) (-S)
  have hRr : R < r := by
    by_contra hcon
    obtain rfl : R = r := by omega
    obtain rfl : S = s := by omega
    have h2 : symCoeff B R S = symCoeff B' R S := by rw [hBp, hBp']
    unfold symCoeff at h2
    rw [h1, h1] at h2
    have h3 := σ.injective h2
    rw [div_left_inj' (J_ne _ _)] at h3
    exact hD (sub_eq_zero.2 h3)
  have hres : ∀ h, residue h (B R S - B' R S) + residue h (B (S + h) (R - h) - B' (S + h) (R - h)) = 0 := by
    intro h
    obtain ⟨H1, k1⟩ := hB.simplePoles R S
    obtain ⟨H2, k2⟩ := hB'.simplePoles R S
    obtain ⟨H3, k3⟩ := hB.simplePoles (S + h) (R - h)
    obtain ⟨H4, k4⟩ := hB'.simplePoles (S + h) (R - h)
    rw [residue_sub h k1 k2, residue_sub h k3 k4]
    linear_combination hB.paired R S h - hB'.paired R S h
  let I : Finset ℤ := (Finset.range (R - S).toNat).map ⟨fun l : ℕ => (l : ℤ), Nat.cast_injective⟩
  have hI : ∀ h, h ∉ I → residue h (B R S - B' R S) = 0 := by
    intro h hh
    have hh' : ¬ (0 ≤ h ∧ h < R - S) := by
      rintro ⟨h0, h2⟩
      apply hh
      rw [Finset.mem_map]
      refine ⟨h.toNat, Finset.mem_range.2 (by omega), ?_⟩
      show ((h.toNat : ℕ) : ℤ) = h
      omega
    have h3 := hres h
    by_cases h4 : h = R - S
    · rw [show S + h = R by omega, show R - h = S by omega] at h3
      exact add_self_eq_zero.1 h3
    · have h5 : B (S + h) (R - h) - B' (S + h) (R - h) = 0 := by
        by_contra h6
        have h7 := hmax _ ⟨_, h6⟩
        have h8 := hmax _ ⟨_, hweyl _ _ h6⟩
        omega
      rw [h5, residue_zero, add_zero] at h3
      exact h3
  have hV : (B R S - B' R S) * V (R - S).toNat ∈ Laurent m := by
    obtain ⟨H1, k1⟩ := hB.simplePoles R S
    obtain ⟨H2, k2⟩ := hB'.simplePoles R S
    have k3 : (B R S - B' R S) * ∏ l ∈ H1 ∪ H2, root l ∈ Laurent m := by
      rw [sub_mul]
      exact sub_mem (mem_mono Finset.subset_union_left k1) (mem_mono Finset.subset_union_right k2)
    have k4 := remove_poles I hI _ _ rfl k3
    rwa [Finset.prod_map] at k4
  have hf : shift (-R) (-S) ((B R S - B' R S) / J R S) = symCoeff B R S - symCoeff B' R S := by
    unfold symCoeff
    rw [h1, h1, h1, sub_div, map_sub]
  apply hD
  apply finish R S (by omega) hSR _ hV
  · obtain ⟨φ, k1, _⟩ := bar_hom' m
    have e1 := (hBt R S hSR hRr).1
    have e2 := (hBt' R S hSR hRr).1
    rw [hf]
    rw [k1] at e1 e2 ⊢
    rw [map_sub, e1, e2]
  · rw [hf]
    exact pos_sub (hBt R S hSR hRr).2 (hBt' R S hSR hRr).2

/-! ### the pole-free operator on the support `(-1, -3)` -/

theorem zero_lift {m : ℕ} (r s : ℤ) : (0 : ℤ → ℤ → Rat m) ∈ lifts m r s 0 := by
  have h0 : ∀ R S, symCoeff (0 : ℤ → ℤ → Rat m) R S = 0 := by
    intro R S
    obtain ⟨σ, h1, _⟩ := shift_hom m (-R) (-S)
    unfold symCoeff
    rw [h1]; simp
  refine ⟨⟨fun R S h => absurd rfl h, fun R S => ?_, fun R S => ⟨∅, ?_⟩, fun R S h => ?_⟩,
    h0 _ _, fun R S _ _ => ?_⟩
  · obtain ⟨φ, h1, _⟩ := swap_hom m
    rw [h1]; simp
  · simp
  · show residue h (0 : Rat m) + residue h (0 : Rat m) = 0
    rw [residue_zero, add_zero]
  · obtain ⟨φ, k1, _⟩ := bar_hom' m
    rw [h0, k1, map_zero]
    exact ⟨rfl, pos_zero⟩

/-- the operator `u ^ 2 * U (-2, -2)` -/
noncomputable def Del (m : ℕ) : ℤ → ℤ → Rat m := fun R S => if R = -2 ∧ S = -2 then u ^ 2 else 0

/-- a paired matter factor -/
noncomputable def G {m : ℕ} (s : Fin 2 ⊕ Fin m) (v : Fin m) : Rat m :=
  ((1 + u * gen (some s) / x v) * (1 + u⁻¹ * gen (some s) / x v))⁻¹

theorem G_bar {m : ℕ} (φ : Rat m →+* Rat m) (hu : φ u = u⁻¹)
    (hs : ∀ s, φ (gen (some s)) = gen (some s)) (s : Fin 2 ⊕ Fin m) (v : Fin m) :
    φ (G s v) = G s v := by
  have hxv : φ (x v) = x v := hs _
  unfold G
  rw [map_inv₀, map_mul, map_add, map_add, map_one, map_div₀, map_div₀, map_mul, map_mul,
    map_inv₀, hu, hs, hxv, inv_inv, mul_comm]

theorem G_pos {m : ℕ} (s : Fin 2 ⊕ Fin m) (v : Fin m) : PosOrder (G s v : Rat m) := by
  refine ⟨X (some (Sum.inr v)) * X (some (Sum.inr v)),
    (X (some (Sum.inr v)) + X none * X (some s)) * (X none * X (some (Sum.inr v)) + X (some s)),
    ndvd_mul ?_ ?_, ?_⟩
  · intro h
    exact ndvd_X _ ((dvd_add_left (dvd_mul_right _ _)).1 h)
  · intro h
    exact ndvd_X _ ((dvd_add_right (dvd_mul_right _ _)).1 h)
  · simp only [map_mul, map_add]
    show G s v = u * (x v * x v) / ((x v + u * gen (some s)) * (u * x v + gen (some s)))
    have h1 : (1 + u * gen (some s) / x v : Rat m) = (x v + u * gen (some s)) / x v := by
      rw [add_div, div_self (x_ne v)]
    have h2 : (1 + u⁻¹ * gen (some s) / x v : Rat m) = (u * x v + gen (some s)) / (u * x v) := by
      rw [add_div, div_self (mul_ne_zero u_ne (x_ne v))]
      congr 1
      field_simp [u_ne (m := m), x_ne (m := m) v]
    unfold G
    rw [h1, h2, div_mul_div_comm, inv_div]
    congr 1
    ring

theorem shift_P_two {m : ℕ} (σ : Rat m →+* Rat m) (s : Fin 2 ⊕ Fin m) (hu : σ u = u)
    (hx : ∀ v, σ (x v) = x v) (hs : σ (gen (some s)) = u ^ (2 : ℤ) * gen (some s)) :
    (σ (P 2 (gen (some s))))⁻¹ = ∏ v, G s v := by
  rw [P_two, map_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold G
  congr 1
  rw [map_mul, map_add, map_add, map_one, map_div₀, map_div₀, map_mul, map_mul, map_inv₀,
    map_zpow₀, hu, hs, hx]
  have e1 : (u⁻¹ * (u ^ (2 : ℤ) * gen (some s)) : Rat m) = u * gen (some s) := by
    rw [← mul_assoc]; congr 1
    rw [← zpow_neg_one, ← zpow_add₀ u_ne]; norm_num
  have e2 : (u ^ (-3 : ℤ) * (u ^ (2 : ℤ) * gen (some s)) : Rat m) = u⁻¹ * gen (some s) := by
    rw [← mul_assoc]; congr 1
    rw [← zpow_neg_one, ← zpow_add₀ u_ne]; norm_num
  rw [e1, e2]

theorem del_coeff (m : ℕ) : symCoeff (Del m) (-2) (-2) =
    (∏ v, G (Sum.inl 0) v) * ∏ v, G (Sum.inl 1) v := by
  obtain ⟨σ, h1, hu, ha, hb, hx⟩ := shift_hom m 2 2
  have e1 := shift_P_two σ (Sum.inl 0) hu hx ha
  have e2 := shift_P_two σ (Sum.inl 1) hu hx hb
  rw [← e1, ← e2, ← map_inv₀, ← map_inv₀, ← map_mul]
  unfold symCoeff
  show shift 2 2 _ = _
  rw [h1]
  congr 1
  show Del m (-2) (-2) / J (-2) (-2) = (P 2 a)⁻¹ * (P 2 b)⁻¹
  have n1 : P 2 (a : Rat m) ≠ 0 := P_ne _ _
  have n2 : P 2 (b : Rat m) ≠ 0 := P_ne _ _
  have n3 := u_ne (m := m)
  have e3 : Del m (-2) (-2) = u ^ 2 := by simp [Del]
  have e4 : (J (-2) (-2) : Rat m) = u ^ 2 * P 2 a * P 2 b := by
    unfold J
    have : ((-u) ^ (-(-2 : ℤ)) : Rat m) = u ^ 2 := by
      rw [neg_neg]
      have : ((-u) ^ (2 : ℤ) : Rat m) = (-u) ^ (2 : ℕ) := by norm_cast
      rw [this, neg_sq]
    rw [this]
    simp [V]
  rw [e3, e4]
  field_simp

theorem del_lift {m : ℕ} (hm : 1 ≤ m) : Del m ∈ lifts m (-1) (-3) 0 := by
  have hsym0 : ∀ R S, ¬ (R = -2 ∧ S = -2) → symCoeff (Del m) R S = 0 := by
    intro R S h
    obtain ⟨σ, h1, _⟩ := shift_hom m (-R) (-S)
    unfold symCoeff
    rw [h1]; simp [Del, h]
  have hr : ∀ h R S, residue h (Del m R S) = 0 := by
    intro h R S
    by_cases hc : R = -2 ∧ S = -2
    · have e : Del m R S = u ^ 2 := by simp [Del, hc]
      have e1 := (ev_root (m := m) h h).mul ((Ev.gen (y := wall m h) none).pow 2)
      rw [e]
      have e2 : residue h ((u : Rat m) ^ 2) = _ := e1.subst
      rw [e2]; simp
    · have e : Del m R S = 0 := by simp [Del, hc]
      rw [e, residue_zero]
  refine ⟨⟨fun R S h => ?_, fun R S => ?_, fun R S => ⟨∅, ?_⟩, fun R S h => ?_⟩,
    hsym0 _ _ (by omega), fun R S h1 h2 => ?_⟩
  · have hc : R = -2 ∧ S = -2 := by
      by_contra hc; exact h (by simp [Del, hc])
    omega
  · obtain ⟨φ, h1, h2⟩ := swap_hom m
    rw [h1]
    by_cases hc : R = -2 ∧ S = -2
    · simp [Del, hc, h2]
    · have hc' : ¬ (S = -2 ∧ R = -2) := by tauto
      simp [Del, hc, hc']
  · rw [Finset.prod_empty, mul_one]
    unfold Del
    split_ifs
    · exact pow_mem (gen_mem _) _
    · exact zero_mem _
  · rw [hr, hr, add_zero]
  · obtain ⟨φ, k1, k2, k3⟩ := bar_hom' m
    by_cases hc : R = -2 ∧ S = -2
    · obtain ⟨rfl, rfl⟩ := hc
      rw [del_coeff, k1]
      refine ⟨?_, ?_⟩
      · rw [map_mul, map_prod, map_prod]
        simp only [G_bar φ k2 k3]
      · apply pos_mul _ (IntZero.prod _ _ fun v _ => pos_int (G_pos _ v))
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
        exact pos_mul (G_pos _ _) (IntZero.prod _ _ fun v _ => pos_int (G_pos _ v))
    · rw [hsym0 R S hc, k1, map_zero]
      exact ⟨rfl, pos_zero⟩

theorem all {m : ℕ} (hm : 1 ≤ m) :
    (∀ r s : ℤ, s ≤ r → -2 ≤ s → ∀ p : Rat m, (lifts m r s p).Subsingleton) ∧
    ((0 : ℤ → ℤ → Rat m) ∈ lifts m (-1) (-3) 0 ∧
      ∃ B ∈ lifts m (-1) (-3) 0, B ≠ 0 ∧ ∀ R S, B R S ∈ Laurent m) := by
  refine ⟨fun r s _ hs p => uniq r s hs p, zero_lift _ _, Del m, del_lift hm, ?_, fun R S => ?_⟩
  · intro h
    have := congrFun (congrFun h (-2)) (-2)
    simp [Del] at this
    exact u_ne this
  · unfold Del
    split_ifs
    · exact pow_mem (gen_mem _) _
    · exact zero_mem _

end OMA.S_arxiv_2611_06509_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509_c2.main := by
  intro m hm
  exact OMA.S_arxiv_2611_06509_c2.all hm
