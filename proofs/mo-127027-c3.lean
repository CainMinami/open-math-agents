import OMAStatements.S_mo_127027_c3

open AlgebraicGeometry
open OMA.S_mo_127027_c3

namespace OMA.P_mo_127027_c3
noncomputable section

/-!
Counterexample using the projective plane P^2 and its blowup W at the three
torus-invariant points, resolving the standard quadratic Cremona involution
(x, y) ↦ (1/x, 1/y). The varieties X = Y = Z = P^2 with identity morphisms
witness K-equivalence, while the proper birational morphisms t, s : W → P^2
(projection and Cremona contraction) pull back non-isomorphic canonical bundles.
-/

abbrev P := MvPolynomial (Fin 2) ℚ
abbrev K := FractionRing P

def coord (i : Fin 2) : K := algebraMap P K (MvPolynomial.X i)
abbrev x := coord 0
abbrev y := coord 1

lemma coord_ne_zero (i : Fin 2) : coord i ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero i))

lemma x_ne_zero : x ≠ 0 := coord_ne_zero 0
lemma y_ne_zero : y ≠ 0 := coord_ne_zero 1

/-- The six Laurent monomials indexing the hexagon fan of the three-point
blowup of P^2 in cyclic order: x/y, x, y, y/x, x⁻¹, y⁻¹. -/
def m (i : ZMod 6) : K := ![x / y, x, y, y / x, x⁻¹, y⁻¹] i

lemma m_zero : m 0 = x / y := rfl
lemma m_one : m 1 = x := rfl
lemma m_two : m 2 = y := rfl
lemma m_three : m 3 = y / x := rfl
lemma m_four : m 4 = x⁻¹ := rfl
lemma m_five : m 5 = y⁻¹ := rfl

lemma m_ne_zero (i : ZMod 6) : m i ≠ 0 := by
  fin_cases i
  · exact div_ne_zero x_ne_zero y_ne_zero
  · exact x_ne_zero
  · exact y_ne_zero
  · exact div_ne_zero y_ne_zero x_ne_zero
  · exact inv_ne_zero x_ne_zero
  · exact inv_ne_zero y_ne_zero

lemma m_mul_add_two (i : ZMod 6) : m i * m (i + 2) = m (i + 1) := by
  fin_cases i
  · change (x / y) * y = x; field_simp [x_ne_zero, y_ne_zero]
  · change x * (y / x) = y; field_simp [x_ne_zero, y_ne_zero]
  · change y * x⁻¹ = y / x; field_simp [x_ne_zero, y_ne_zero]
  · change (y / x) * y⁻¹ = x⁻¹; field_simp [x_ne_zero, y_ne_zero]
  · change x⁻¹ * (x / y) = y⁻¹; field_simp [x_ne_zero, y_ne_zero]
  · change y⁻¹ * x = x / y; field_simp [x_ne_zero, y_ne_zero]

lemma m_add_three (i : ZMod 6) : m (i + 3) = (m i)⁻¹ := by
  fin_cases i
  · change y / x = (x / y)⁻¹; rw [inv_div]
  · rfl
  · rfl
  · change x / y = (y / x)⁻¹; rw [inv_div]
  · change x = (x⁻¹)⁻¹; rw [inv_inv]
  · change y = (y⁻¹)⁻¹; rw [inv_inv]

lemma m_mul_add_three (i : ZMod 6) : m i * m (i + 3) = 1 := by
  rw [m_add_three, mul_inv_cancel₀ (m_ne_zero i)]

abbrev chart (a : Fin 2 → K) := Algebra.adjoin ℚ (Set.range a)
abbrev C := chart coord

lemma gen (a : Fin 2 → K) (i : Fin 2) : a i ∈ chart a :=
  Algebra.subset_adjoin (Set.mem_range_self i)

lemma C_independent : AlgebraicIndependent ℚ coord :=
  (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (IsFractionRing.injective P K) (f := IsScalarTower.toAlgHom ℚ P K)

def clear (D : Subalgebra ℚ K) (r : D) : Subalgebra ℚ K where
  carrier := {z | ∃ n : ℕ, z * (r : K) ^ n ∈ D}
  mul_mem' := by
    rintro a b ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact D.mul_mem hn₁ hn₂
  add_mem' := by
    rintro a b ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨n₁ + n₂, ?_⟩
    rw [pow_add, add_mul]
    exact D.add_mem
      (by rw [← mul_assoc]; exact D.mul_mem hn₁ (D.pow_mem r.property n₂))
      (by rw [mul_comm ((r : K) ^ n₁), ← mul_assoc]
          exact D.mul_mem hn₂ (D.pow_mem r.property n₁))
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  algebraMap_mem' a := ⟨0, by simpa using D.algebraMap_mem a⟩

lemma le_clear (D : Subalgebra ℚ K) (r : D) : D ≤ clear D r :=
  fun _ hz => ⟨0, by simpa using hz⟩

lemma inv_clear {D : Subalgebra ℚ K} (r : D) (hr : (r : K) ≠ 0) :
    (r : K)⁻¹ ∈ clear D r :=
  ⟨1, by simp [hr]⟩

lemma algebraMap_mem_C (f : P) : algebraMap P K f ∈ C := by
  have hc := (C_independent.aevalEquiv f).property
  change algebraMap C K (C_independent.aevalEquiv f) ∈ C at hc
  rw [C_independent.algebraMap_aevalEquiv] at hc
  have he : MvPolynomial.aeval coord = IsScalarTower.toAlgHom ℚ P K := by
    ext j
    simp [coord]
  rwa [he] at hc

lemma fraction_of_clears_C {D : Subalgebra ℚ K} (r : D) (hr : (r : K) ≠ 0)
    (hC : C ≤ clear D r) : IsFractionRing D K := by
  constructor
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact isUnit_iff_ne_zero.mpr fun hz =>
      (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (Subtype.ext hz)
  · intro z
    obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective P z
    obtain ⟨n₁, hn₁⟩ := hC (algebraMap_mem_C a)
    obtain ⟨n₂, hn₂⟩ := hC (algebraMap_mem_C b)
    have hnum : algebraMap P K a * (r : K) ^ n₁ * (r : K) ^ n₂ ∈ D :=
      D.mul_mem hn₁ (D.pow_mem r.property n₂)
    have hden : algebraMap P K b * (r : K) ^ n₂ * (r : K) ^ n₁ ∈ D :=
      D.mul_mem hn₂ (D.pow_mem r.property n₁)
    have hb0 : algebraMap P K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hden0 : algebraMap P K b * (r : K) ^ n₂ * (r : K) ^ n₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero _ hr)) (pow_ne_zero _ hr)
    refine ⟨(⟨_, hnum⟩, ⟨⟨_, hden⟩, mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
      hden0 (congrArg Subtype.val h)⟩), ?_⟩
    change z * (algebraMap P K b * (r : K) ^ n₂ * (r : K) ^ n₁) =
      algebraMap P K a * (r : K) ^ n₁ * (r : K) ^ n₂
    rw [← hz]
    field_simp [hb0, hr]
  · intro a b hab
    exact ⟨1, by simpa using (Subtype.ext hab : a = b)⟩

lemma chart_independent {a : Fin 2 → K} (h : IsFractionRing (chart a) K) :
    AlgebraicIndependent ℚ a := by
  letI := h
  letI := IsLocalization.isAlgebraic K (nonZeroDivisors (chart a))
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ a
    C_independent.cardinalMk_le_trdeg).1

lemma localizes {D E : Subalgebra ℚ K} (h : D ≤ E) (r : D)
    (hr : (r : K) ≠ 0) (hi : (r : K)⁻¹ ∈ E) (hc : E ≤ clear D r) :
    @IsLocalization.Away D _ r E _ (inclusion h).toRingHom.toAlgebra := by
  letI : Algebra D E := (inclusion h).toRingHom.toAlgebra
  constructor
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have hunit : IsUnit (algebraMap D E r) :=
      isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hr)⟩
    exact (map_pow (algebraMap D E) r n).symm ▸ hunit.pow n
  · intro a
    obtain ⟨n, hn⟩ := hc a.property
    refine ⟨(⟨_, hn⟩, ⟨r ^ n, n, rfl⟩), Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rfl
  · intro a b hab
    exact ⟨1, by simpa using (Subtype.ext (congrArg (fun z : E => (z : K)) hab) : a = b)⟩

lemma cover_overlap {D E : Subalgebra ℚ K} (r : D)
    (hr : (r : K) ≠ 0) (hi : (r : K)⁻¹ ∈ E) (hc : E ≤ clear D r) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : D ≤ D ⊔ E)).toRingHom)) := by
  letI : Algebra D (D ⊔ E : Subalgebra ℚ K) :=
    (inclusion (le_sup_left : D ≤ D ⊔ E)).toRingHom.toAlgebra
  letI := localizes (le_sup_left : D ≤ D ⊔ E) r hr ((le_sup_right : E ≤ D ⊔ E) hi)
    (sup_le (le_clear D r) hc)
  exact IsOpenImmersion.of_isLocalization r

lemma open_self (D : Subalgebra ℚ K) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : D ≤ D ⊔ D)).toRingHom)) := by
  have h : ∀ (E : Subalgebra ℚ K) (hDE : D ≤ E), D = E →
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclusion hDE).toRingHom)) := by
    intro E hDE he
    subst E
    letI : Algebra D D := (inclusion hDE).toRingHom.toAlgebra
    letI : IsLocalization.Away (1 : D) D :=
      IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
    exact IsOpenImmersion.of_isLocalization (1 : D)
  exact h _ _ (sup_idem D).symm

def atlas (cs : Set (Subalgebra ℚ K)) (hf : cs.Finite) (hn : cs.Nonempty)
    (hfrac : ∀ D ∈ cs, IsFractionRing D K)
    (hg : ∀ D ∈ cs, ∃ a : Fin 2 → K, chart a = D)
    (ho : ∀ D ∈ cs, ∀ E ∈ cs, IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : D ≤ D ⊔ E)).toRingHom))) : Model ℚ K where
  charts := cs
  finite := hf
  nonempty := hn
  smooth := by
    intro D hD
    obtain ⟨a, rfl⟩ := hg D hD
    letI : Algebra.Smooth ℚ P := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv (chart_independent (hfrac _ hD)).aevalEquiv
  finiteType := by
    intro D hD
    obtain ⟨a, rfl⟩ := hg D hD
    exact Algebra.FiniteType.equiv inferInstance (chart_independent (hfrac _ hD)).aevalEquiv
  fraction := hfrac
  overlap := ho

/-! The projective plane P^2 with its three standard affine charts. -/

def Pgen : Fin 3 → Fin 2 → K
  | 0 => ![m 1, m 2]
  | 1 => ![m 3, m 4]
  | 2 => ![m 5, m 0]

def Pchart (j : Fin 3) : Subalgebra ℚ K := chart (Pgen j)

lemma Pgen_zero_eq_coord : Pgen 0 = coord := by
  ext i
  fin_cases i <;> rfl

lemma Pchart_zero : Pchart 0 = C := congrArg chart Pgen_zero_eq_coord

lemma Pchart_mem_zero (j : Fin 3) : Pgen j 0 ∈ Pchart j := gen (Pgen j) 0
lemma Pchart_mem_one (j : Fin 3) : Pgen j 1 ∈ Pchart j := gen (Pgen j) 1

lemma Pchart_fraction (j : Fin 3) : IsFractionRing (Pchart j) K := by
  fin_cases j
  · change IsFractionRing (Pchart 0) K
    rw [Pchart_zero]
    exact fraction_of_clears_C (1 : C) one_ne_zero (le_clear C 1)
  · refine fraction_of_clears_C ⟨m 4, Pchart_mem_one 1⟩ (m_ne_zero 4) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨1, ?_⟩
      rw [pow_one]
      change x * x⁻¹ ∈ Pchart 1
      rw [mul_inv_cancel₀ x_ne_zero]
      exact (Pchart 1).one_mem
    · refine ⟨1, ?_⟩
      rw [pow_one]
      have he : y * x⁻¹ = m 3 := by
        change y * x⁻¹ = y / x
        field_simp [x_ne_zero]
      change y * m 4 ∈ Pchart 1
      rw [m_four, he]
      exact Pchart_mem_zero 1
  · refine fraction_of_clears_C ⟨m 5, Pchart_mem_zero 2⟩ (m_ne_zero 5) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨1, ?_⟩
      rw [pow_one]
      have he : x * y⁻¹ = m 0 := by
        change x * y⁻¹ = x / y
        field_simp [y_ne_zero]
      change x * m 5 ∈ Pchart 2
      rw [m_five, he]
      exact Pchart_mem_one 2
    · refine ⟨1, ?_⟩
      rw [pow_one]
      change y * y⁻¹ ∈ Pchart 2
      rw [mul_inv_cancel₀ y_ne_zero]
      exact (Pchart 2).one_mem

lemma Pchart_overlap_pair (k : ZMod 6) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : chart ![m k, m (k + 1)] ≤
        chart ![m k, m (k + 1)] ⊔ chart ![m (k + 2), m (k + 3)])).toRingHom)) := by
  refine cover_overlap ⟨m k, gen ![m k, m (k + 1)] 0⟩ (m_ne_zero k)
    (by rw [← m_add_three]; exact gen ![m (k + 2), m (k + 3)] 1) (Algebra.adjoin_le ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · refine ⟨1, ?_⟩
    change m (k + 2) * (m k) ^ 1 ∈ chart ![m k, m (k + 1)]
    rw [pow_one, mul_comm, m_mul_add_two]
    exact gen ![m k, m (k + 1)] 1
  · exact m_add_three k ▸ inv_clear ⟨m k, gen ![m k, m (k + 1)] 0⟩ (m_ne_zero k)

lemma Pchart_overlap_pair' (k : ZMod 6) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : chart ![m k, m (k + 1)] ≤
        chart ![m k, m (k + 1)] ⊔ chart ![m (k + 4), m (k + 5)])).toRingHom)) := by
  refine cover_overlap ⟨m (k + 1), gen ![m k, m (k + 1)] 1⟩ (m_ne_zero (k + 1))
    (by
      have h : (k + 1) + 3 = k + 4 := by ring
      rw [← m_add_three, h]
      exact gen ![m (k + 4), m (k + 5)] 0)
    (Algebra.adjoin_le ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · have h : (k + 1) + 3 = k + 4 := by ring
    change m (k + 4) ∈ _
    rw [← h, m_add_three]
    exact inv_clear ⟨m (k + 1), gen ![m k, m (k + 1)] 1⟩ (m_ne_zero (k + 1))
  · refine ⟨1, ?_⟩
    have hmul : m (k + 5) * m (k + 1) = m k := by
      have h1 : k + 1 = (k + 5) + 2 := (by decide : ∀ x : ZMod 6, x + 1 = x + 5 + 2) k
      have h2 : (k + 5) + 1 = k := (by decide : ∀ x : ZMod 6, x + 5 + 1 = x) k
      rw [h1, m_mul_add_two, h2]
    change m (k + 5) * (m (k + 1)) ^ 1 ∈ chart ![m k, m (k + 1)]
    rw [pow_one, hmul]
    exact gen ![m k, m (k + 1)] 0

lemma open_congr {D₁ D₂ E₁ E₂ : Subalgebra ℚ K} (hD : D₁ = D₂) (hE : E₁ = E₂)
    (h : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : D₁ ≤ D₁ ⊔ E₁)).toRingHom))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : D₂ ≤ D₂ ⊔ E₂)).toRingHom)) := by
  subst hD
  subst hE
  exact h

lemma chart_pair_eq {a₁ a₂ b₁ b₂ : ZMod 6} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    chart ![m a₁, m a₂] = chart ![m b₁, m b₂] := by
  subst h₁
  subst h₂
  rfl

lemma Pchart_overlap (j₁ j₂ : Fin 3) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : Pchart j₁ ≤ Pchart j₁ ⊔ Pchart j₂)).toRingHom)) := by
  fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [Pchart, Pgen]
  · exact open_self _
  · exact open_congr (chart_pair_eq rfl (by decide))
      (chart_pair_eq (by decide) (by decide)) (Pchart_overlap_pair 1)
  · exact open_congr (chart_pair_eq rfl (by decide))
      (chart_pair_eq (by decide) (by decide)) (Pchart_overlap_pair' 1)
  · exact open_congr (chart_pair_eq rfl (by decide))
      (chart_pair_eq (by decide) (by decide)) (Pchart_overlap_pair' 3)
  · exact open_self _
  · exact open_congr (chart_pair_eq rfl (by decide))
      (chart_pair_eq (by decide) (by decide)) (Pchart_overlap_pair 3)
  · exact open_congr (chart_pair_eq rfl (by decide))
      (chart_pair_eq (by decide) (by decide)) (Pchart_overlap_pair 5)
  · exact open_congr (chart_pair_eq rfl (by decide))
      (chart_pair_eq (by decide) (by decide)) (Pchart_overlap_pair' 5)
  · exact open_self _

def P2 : Model ℚ K :=
  atlas (Set.range Pchart) (Set.finite_range _) (Set.range_nonempty _)
    (by rintro _ ⟨j, rfl⟩; exact Pchart_fraction j)
    (by rintro _ ⟨j, rfl⟩; exact ⟨Pgen j, rfl⟩)
    (by rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩; exact Pchart_overlap j₁ j₂)

/-! The three-point blowup W of P^2 with its six toric affine charts. -/

def Wgen (i : ZMod 6) : Fin 2 → K := ![m i, m (i + 2)]
def Wchart (i : ZMod 6) : Subalgebra ℚ K := chart (Wgen i)

lemma Wchart_mem_zero (i : ZMod 6) : m i ∈ Wchart i := gen (Wgen i) 0
lemma Wchart_mem_two (i : ZMod 6) : m (i + 2) ∈ Wchart i := gen (Wgen i) 1
lemma Wchart_mem_one (i : ZMod 6) : m (i + 1) ∈ Wchart i := by
  rw [← m_mul_add_two]
  exact (Wchart i).mul_mem (Wchart_mem_zero i) (Wchart_mem_two i)

lemma zmod6_cases {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (d : ZMod 6) : P d := by
  fin_cases d
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma m_mem_clear_Wchart (i k : ZMod 6) :
    m k ∈ clear (Wchart i) ⟨m (i + 1), Wchart_mem_one i⟩ := by
  rw [show k = i + (k - i) from (add_sub_cancel i k).symm]
  refine zmod6_cases (P := fun d : ZMod 6 =>
    m (i + d) ∈ clear (Wchart i) ⟨m (i + 1), Wchart_mem_one i⟩) ?_ ?_ ?_ ?_ ?_ ?_ (k - i)
  · rw [add_zero]
    exact le_clear _ _ (Wchart_mem_zero i)
  · exact le_clear _ _ (Wchart_mem_one i)
  · exact le_clear _ _ (Wchart_mem_two i)
  · refine ⟨1, ?_⟩
    change m (i + 3) * (m (i + 1)) ^ 1 ∈ Wchart i
    rw [pow_one, ← m_mul_add_two, ← mul_assoc, mul_comm (m (i + 3)), m_mul_add_three, one_mul]
    exact Wchart_mem_two i
  · refine ⟨1, ?_⟩
    change m (i + 4) * (m (i + 1)) ^ 1 ∈ Wchart i
    have h4 : i + 4 = (i + 1) + 3 := (by decide : ∀ x : ZMod 6, x + 4 = x + 1 + 3) i
    rw [pow_one, h4, mul_comm, m_mul_add_three]
    exact (Wchart i).one_mem
  · refine ⟨1, ?_⟩
    change m (i + 5) * (m (i + 1)) ^ 1 ∈ Wchart i
    have h5 : i + 5 = (i + 2) + 3 := (by decide : ∀ x : ZMod 6, x + 5 = x + 2 + 3) i
    rw [pow_one, h5, ← m_mul_add_two, mul_left_comm, mul_comm (m ((i + 2) + 3)),
      m_mul_add_three, mul_one]
    exact Wchart_mem_zero i

lemma Wchart_le_clear (i j : ZMod 6) :
    Wchart j ≤ clear (Wchart i) ⟨m (i + 1), Wchart_mem_one i⟩ := by
  apply Algebra.adjoin_le
  rintro _ ⟨a, rfl⟩
  fin_cases a
  · exact m_mem_clear_Wchart i j
  · exact m_mem_clear_Wchart i (j + 2)

lemma Wchart_fraction (i : ZMod 6) : IsFractionRing (Wchart i) K := by
  refine fraction_of_clears_C ⟨m (i + 1), Wchart_mem_one i⟩ (m_ne_zero (i + 1))
    (Algebra.adjoin_le ?_)
  rintro _ ⟨a, rfl⟩
  fin_cases a
  · exact m_mem_clear_Wchart i 1
  · exact m_mem_clear_Wchart i 2

lemma Wchart_overlap (i j : ZMod 6) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : Wchart i ≤ Wchart i ⊔ Wchart j)).toRingHom)) := by
  rw [show j = i + (j - i) from (add_sub_cancel i j).symm]
  refine zmod6_cases (P := fun d : ZMod 6 =>
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : Wchart i ≤ Wchart i ⊔ Wchart (i + d))).toRingHom)))
    ?_ ?_ ?_ ?_ ?_ ?_ (j - i)
  · exact open_congr rfl (by rw [add_zero]) (open_self (Wchart i))
  · refine cover_overlap ⟨m i, Wchart_mem_zero i⟩ (m_ne_zero i)
      (by
        have h : i + 3 = (i + 1) + 2 := (by decide : ∀ x : ZMod 6, x + 3 = x + 1 + 2) i
        rw [← m_add_three, h]
        exact Wchart_mem_two (i + 1))
      (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact le_clear _ _ (Wchart_mem_one i)
    · have h : (i + 1) + 2 = i + 3 := (by decide : ∀ x : ZMod 6, x + 1 + 2 = x + 3) i
      change m ((i + 1) + 2) ∈ _
      rw [h, m_add_three]
      exact inv_clear ⟨m i, Wchart_mem_zero i⟩ (m_ne_zero i)
  · refine cover_overlap ⟨m (i + 1), Wchart_mem_one i⟩ (m_ne_zero (i + 1))
      (by
        have h : (i + 1) + 3 = (i + 2) + 2 := (by decide : ∀ x : ZMod 6, x + 1 + 3 = x + 2 + 2) i
        rw [← m_add_three, h]
        exact Wchart_mem_two (i + 2))
      (Wchart_le_clear i (i + 2))
  · refine cover_overlap ⟨m (i + 1), Wchart_mem_one i⟩ (m_ne_zero (i + 1))
      (by
        have h : (i + 1) + 3 = (i + 3) + 1 := (by decide : ∀ x : ZMod 6, x + 1 + 3 = x + 3 + 1) i
        rw [← m_add_three, h]
        exact Wchart_mem_one (i + 3))
      (Wchart_le_clear i (i + 3))
  · refine cover_overlap ⟨m (i + 1), Wchart_mem_one i⟩ (m_ne_zero (i + 1))
      (by
        have h : (i + 1) + 3 = i + 4 := (by decide : ∀ x : ZMod 6, x + 1 + 3 = x + 4) i
        rw [← m_add_three, h]
        exact Wchart_mem_zero (i + 4))
      (Wchart_le_clear i (i + 4))
  · refine cover_overlap ⟨m (i + 2), Wchart_mem_two i⟩ (m_ne_zero (i + 2))
      (by
        have h : (i + 2) + 3 = i + 5 := (by decide : ∀ x : ZMod 6, x + 2 + 3 = x + 5) i
        rw [← m_add_three, h]
        exact Wchart_mem_zero (i + 5))
      (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · have h : i + 5 = (i + 2) + 3 := (by decide : ∀ x : ZMod 6, x + 5 = x + 2 + 3) i
      change m (i + 5) ∈ _
      rw [h, m_add_three]
      exact inv_clear ⟨m (i + 2), Wchart_mem_two i⟩ (m_ne_zero (i + 2))
    · have h : (i + 5) + 2 = i + 1 := (by decide : ∀ x : ZMod 6, x + 5 + 2 = x + 1) i
      change m ((i + 5) + 2) ∈ _
      rw [h]
      exact le_clear _ _ (Wchart_mem_one i)

def W : Model ℚ K :=
  atlas (Set.range Wchart) (Set.finite_range _) (Set.range_nonempty _)
    (by rintro _ ⟨i, rfl⟩; exact Wchart_fraction i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Wgen i, rfl⟩)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact Wchart_overlap i j)

/-! Completeness of W (hence properness of every birational morphism from W). -/

lemma W_complete (V : ValuationSubring K) (hQ : ∀ r : ℚ, algebraMap ℚ K r ∈ V) :
    ∃ i : ZMod 6, (Wchart i).toSubring ≤ V.toSubring := by
  have hsub : ∀ i : ZMod 6, m i ∈ V → m (i + 2) ∈ V → (Wchart i).toSubring ≤ V.toSubring := by
    intro i h1 h2 z hz
    change z ∈ Algebra.adjoin ℚ (Set.range (Wgen i)) at hz
    refine Algebra.adjoin_induction ?_ hQ
      (fun _ _ _ _ hx hy => V.toSubring.add_mem hx hy)
      (fun _ _ _ _ hx hy => V.toSubring.mul_mem hx hy) hz
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact h1
    · exact h2
  rcases V.mem_or_inv_mem x with hx | hxi
  · rcases V.mem_or_inv_mem y with hy | hyi
    · rcases V.mem_or_inv_mem (x / y) with hxy | hyx
      · exact ⟨0, hsub 0 hxy (by change y ∈ V; exact hy)⟩
      · exact ⟨1, hsub 1 hx (by change y / x ∈ V; rw [← inv_div]; exact hyx)⟩
    · exact ⟨5, hsub 5 hyi (by change x ∈ V; exact hx)⟩
  · rcases V.mem_or_inv_mem y with hy | hyi
    · exact ⟨2, hsub 2 hy (by change x⁻¹ ∈ V; exact hxi)⟩
    · rcases V.mem_or_inv_mem (x / y) with hxy | hyx
      · exact ⟨4, hsub 4 hxi (by change x / y ∈ V; exact hxy)⟩
      · exact ⟨3, hsub 3 (by change y / x ∈ V; rw [← inv_div]; exact hyx)
          (by change y⁻¹ ∈ V; exact hyi)⟩

lemma W_arrow_proper {Y : Model ℚ K} (f : Arrow W Y) : f.IsProper := by
  intro V ⟨B, _, hBV⟩
  have hQ : ∀ r : ℚ, algebraMap ℚ K r ∈ V := fun r =>
    hBV ((B.map f.fieldMap.toAlgHom).algebraMap_mem r)
  obtain ⟨i, hi⟩ := W_complete V hQ
  exact ⟨Wchart i, ⟨i, rfl⟩, hi⟩

/-! The Cremona involution σ : K ≃ₐ[ℚ] K sending x ↦ x⁻¹ and y ↦ y⁻¹. -/

def cremonaPoly : P →ₐ[ℚ] K := MvPolynomial.aeval ![x⁻¹, y⁻¹]

lemma cremonaChart_fraction : IsFractionRing (chart ![x⁻¹, y⁻¹]) K := by
  have hprod : x⁻¹ * y⁻¹ ∈ chart ![x⁻¹, y⁻¹] :=
    (chart ![x⁻¹, y⁻¹]).mul_mem (gen ![x⁻¹, y⁻¹] 0) (gen ![x⁻¹, y⁻¹] 1)
  refine fraction_of_clears_C ⟨x⁻¹ * y⁻¹, hprod⟩
    (mul_ne_zero (inv_ne_zero x_ne_zero) (inv_ne_zero y_ne_zero))
    (Algebra.adjoin_le ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · refine ⟨1, ?_⟩
    change x * (x⁻¹ * y⁻¹) ^ 1 ∈ chart ![x⁻¹, y⁻¹]
    rw [pow_one, ← mul_assoc, mul_inv_cancel₀ x_ne_zero, one_mul]
    exact gen ![x⁻¹, y⁻¹] 1
  · refine ⟨1, ?_⟩
    change y * (x⁻¹ * y⁻¹) ^ 1 ∈ chart ![x⁻¹, y⁻¹]
    rw [pow_one, mul_left_comm, mul_inv_cancel₀ y_ne_zero, mul_one]
    exact gen ![x⁻¹, y⁻¹] 0

lemma cremonaPoly_inj : Function.Injective cremonaPoly :=
  fun _ _ h => chart_independent cremonaChart_fraction h

def cremonaRingHom : K →+* K :=
  IsLocalization.lift (M := nonZeroDivisors P) (g := cremonaPoly.toRingHom) fun b =>
    isUnit_iff_ne_zero.mpr fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
        (cremonaPoly_inj (h.trans (map_zero cremonaPoly).symm))

def cremonaHom : K →ₐ[ℚ] K :=
  { cremonaRingHom with
    commutes' := fun r => by
      change cremonaRingHom (algebraMap ℚ K r) = algebraMap ℚ K r
      conv_lhs => rw [IsScalarTower.algebraMap_apply ℚ P K r]
      rw [cremonaRingHom, IsLocalization.lift_eq]
      exact cremonaPoly.commutes r }

lemma cremonaHom_x : cremonaHom x = x⁻¹ := by
  change cremonaRingHom (algebraMap P K (MvPolynomial.X 0)) = x⁻¹
  rw [cremonaRingHom, IsLocalization.lift_eq]
  simp [cremonaPoly]

lemma cremonaHom_y : cremonaHom y = y⁻¹ := by
  change cremonaRingHom (algebraMap P K (MvPolynomial.X 1)) = y⁻¹
  rw [cremonaRingHom, IsLocalization.lift_eq]
  simp [cremonaPoly]

lemma cremonaHom_comp : cremonaHom.comp cremonaHom = AlgHom.id ℚ K := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors P)
  apply MvPolynomial.ringHom_ext
  · intro r
    have hC : algebraMap P K (MvPolynomial.C r) = algebraMap ℚ K r :=
      (IsScalarTower.algebraMap_apply ℚ P K r).symm
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hC, AlgHom.commutes]
  · intro i
    fin_cases i
    · change cremonaHom (cremonaHom x) = x
      rw [cremonaHom_x, map_inv₀, cremonaHom_x, inv_inv]
    · change cremonaHom (cremonaHom y) = y
      rw [cremonaHom_y, map_inv₀, cremonaHom_y, inv_inv]

def cremona : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom cremonaHom cremonaHom cremonaHom_comp cremonaHom_comp

lemma cremona_m (i : ZMod 6) : cremona (m i) = m (i + 3) := by
  fin_cases i
  · change cremonaHom (x / y) = y / x
    rw [map_div₀, cremonaHom_x, cremonaHom_y]
    field_simp [x_ne_zero, y_ne_zero]
  · exact cremonaHom_x
  · exact cremonaHom_y
  · change cremonaHom (y / x) = x / y
    rw [map_div₀, cremonaHom_x, cremonaHom_y]
    field_simp [x_ne_zero, y_ne_zero]
  · change cremonaHom x⁻¹ = x
    rw [map_inv₀, cremonaHom_x, inv_inv]
  · change cremonaHom y⁻¹ = y
    rw [map_inv₀, cremonaHom_y, inv_inv]

lemma map_chart_cremona (a : Fin 2 → K) :
    (chart a).map cremona.toAlgHom = chart (cremona ∘ a) := by
  rw [chart, AlgHom.map_adjoin, ← Set.range_comp]
  rfl

lemma Pchart1_cremona : (Pchart 1).map cremona.toAlgHom = chart ![x / y, x] := by
  rw [Pchart, map_chart_cremona]
  congr 1
  ext i
  fin_cases i
  · exact cremona_m 3
  · exact cremona_m 4

lemma Pchart2_cremona : (Pchart 2).map cremona.toAlgHom = chart ![y, y / x] := by
  rw [Pchart, map_chart_cremona]
  congr 1
  ext i
  fin_cases i
  · exact cremona_m 5
  · exact cremona_m 0

lemma Pchart0_cremona : (Pchart 0).map cremona.toAlgHom = chart ![x⁻¹, y⁻¹] := by
  rw [Pchart, map_chart_cremona]
  congr 1
  ext i
  fin_cases i
  · exact cremona_m 1
  · exact cremona_m 2

/-! Birational morphisms id : P^2 → P^2 and t, s : W → P^2. -/

def mapArrow {T Y : Model ℚ K} (σ : K ≃ₐ[ℚ] K)
    (f : ∀ D ∈ T.charts, {E // E ∈ Y.charts ∧ E.map σ.toAlgHom ≤ D}) : Arrow T Y where
  fieldMap := σ
  piece D hD p :=
    { elem := 1
      avoids := fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
      ring := D
      contains := le_rfl
      away := by
        change IsLocalization.Away (1 : D) D
        exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
      target := (f D hD).1
      mem_target := (f D hD).2.1
      maps := (f D hD).2.2 }

def idP2 : Arrow P2 P2 :=
  mapArrow AlgEquiv.refl fun D hD => ⟨D, hD, by simp⟩

lemma idP2_proper : idP2.IsProper := by
  intro V ⟨B, hB, hBV⟩
  exact ⟨B, hB, by simpa [idP2, mapArrow] using hBV⟩

lemma idP2_iso : PullbacksIso idP2 idP2 := by
  refine ⟨1, fun A hA p q => ?_⟩
  simp [idP2, mapArrow]

lemma chart_le_of_pair {a : Fin 2 → K} {D : Subalgebra ℚ K}
    (h0 : a 0 ∈ D) (h1 : a 1 ∈ D) : chart a ≤ D := by
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h0
  · exact h1

lemma t_exists (i : ZMod 6) :
    ∃ j : Fin 3, (Pchart j).map (AlgEquiv.refl : K ≃ₐ[ℚ] K).toAlgHom ≤ Wchart i := by
  simp only [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]
  fin_cases i
  · exact ⟨0, chart_le_of_pair (Wchart_mem_one 0) (Wchart_mem_two 0)⟩
  · exact ⟨0, chart_le_of_pair (Wchart_mem_zero 1) (Wchart_mem_one 1)⟩
  · exact ⟨1, chart_le_of_pair (Wchart_mem_one 2) (Wchart_mem_two 2)⟩
  · exact ⟨1, chart_le_of_pair (Wchart_mem_zero 3) (Wchart_mem_one 3)⟩
  · exact ⟨2, chart_le_of_pair (Wchart_mem_one 4) (Wchart_mem_two 4)⟩
  · exact ⟨2, chart_le_of_pair (Wchart_mem_zero 5) (Wchart_mem_one 5)⟩

lemma s_exists (i : ZMod 6) :
    ∃ j : Fin 3, (Pchart j).map cremona.toAlgHom ≤ Wchart i := by
  fin_cases i
  · exact ⟨1, Pchart1_cremona ▸ chart_le_of_pair (Wchart_mem_zero 0) (Wchart_mem_one 0)⟩
  · exact ⟨2, Pchart2_cremona ▸ chart_le_of_pair (Wchart_mem_one 1) (Wchart_mem_two 1)⟩
  · exact ⟨2, Pchart2_cremona ▸ chart_le_of_pair (Wchart_mem_zero 2) (Wchart_mem_one 2)⟩
  · exact ⟨0, Pchart0_cremona ▸ chart_le_of_pair (Wchart_mem_one 3) (Wchart_mem_two 3)⟩
  · exact ⟨0, Pchart0_cremona ▸ chart_le_of_pair (Wchart_mem_zero 4) (Wchart_mem_one 4)⟩
  · exact ⟨1, Pchart1_cremona ▸ chart_le_of_pair (Wchart_mem_one 5) (Wchart_mem_two 5)⟩

open Classical in
def chooseTarget (σ : K ≃ₐ[ℚ] K) (D : Subalgebra ℚ K)
    (h : ∃ j : Fin 3, (Pchart j).map σ.toAlgHom ≤ D) :
    {E // E ∈ P2.charts ∧ E.map σ.toAlgHom ≤ D} :=
  if h0 : (Pchart 0).map σ.toAlgHom ≤ D then ⟨Pchart 0, ⟨0, rfl⟩, h0⟩
  else if h1 : (Pchart 1).map σ.toAlgHom ≤ D then ⟨Pchart 1, ⟨1, rfl⟩, h1⟩
  else ⟨Pchart 2, ⟨2, rfl⟩, by
    rcases h with ⟨j, hj⟩
    fin_cases j
    · exact (h0 hj).elim
    · exact (h1 hj).elim
    · exact hj⟩

open Classical in
def chooseTargetS (D : Subalgebra ℚ K)
    (h : ∃ j : Fin 3, (Pchart j).map cremona.toAlgHom ≤ D) :
    {E // E ∈ P2.charts ∧ E.map cremona.toAlgHom ≤ D} :=
  if h1 : (Pchart 1).map cremona.toAlgHom ≤ D then ⟨Pchart 1, ⟨1, rfl⟩, h1⟩
  else if h2 : (Pchart 2).map cremona.toAlgHom ≤ D then ⟨Pchart 2, ⟨2, rfl⟩, h2⟩
  else ⟨Pchart 0, ⟨0, rfl⟩, by
    rcases h with ⟨j, hj⟩
    fin_cases j
    · exact hj
    · exact (h1 hj).elim
    · exact (h2 hj).elim⟩

def tMap : Arrow W P2 :=
  mapArrow AlgEquiv.refl fun D hD =>
    chooseTarget AlgEquiv.refl D (by rcases hD with ⟨i, rfl⟩; exact t_exists i)

def sMap : Arrow W P2 :=
  mapArrow cremona fun D hD =>
    chooseTargetS D (by rcases hD with ⟨i, rfl⟩; exact s_exists i)

/-! Top differential forms and canonical pullback comparison. -/

abbrev Form := TopForm ℚ K
abbrev Diff := Ω[K⁄ℚ]
abbrev d := KaehlerDifferential.D ℚ K

def diffBasis : Module.Basis (Fin 2) K Diff :=
  (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).ofIsLocalizedModule
    K (nonZeroDivisors P) (KaehlerDifferential.map ℚ ℚ P K)

lemma diffBasis_apply (i : Fin 2) : diffBasis i = d (coord i) := by
  simp [diffBasis, coord]

lemma dim_eq : dimK ℚ K = 2 := by
  simpa using Module.finrank_eq_card_basis diffBasis

def indices : Fin (dimK ℚ K) ≃o Fin 2 := Fin.castOrderIso dim_eq

def topAlt : Diff [⋀^Fin 2]→ₗ[K] Form :=
  (exteriorPower.ιMulti K (dimK ℚ K)).domDomCongr indices.toEquiv

def wedge (a b : Diff) : Form := topAlt ![a, b]

lemma wedge_add_left (a b c : Diff) :
    wedge (a + b) c = wedge a c + wedge b c :=
  topAlt.map_vecCons_add ![c] a b

lemma wedge_smul_left (r : K) (a b : Diff) :
    wedge (r • a) b = r • wedge a b :=
  topAlt.map_vecCons_smul ![b] r a

lemma wedge_diag (a : Diff) : wedge a a = 0 :=
  topAlt.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) (by rfl) (by decide)

lemma wedge_swap (a b : Diff) : wedge b a = -wedge a b := by
  have h := topAlt.map_swap ![a, b] (i := 0) (j := 1) (by decide)
  have he : (![a, b] : Fin 2 → Diff) ∘ Equiv.swap 0 1 = ![b, a] := by
    ext i
    fin_cases i <;> simp
  rw [he] at h
  exact h

lemma wedge_add_right (a b c : Diff) :
    wedge a (b + c) = wedge a b + wedge a c := by
  rw [wedge_swap (b + c) a, wedge_add_left, neg_add, ← wedge_swap b a, ← wedge_swap c a]

lemma wedge_smul_right (r : K) (a b : Diff) :
    wedge a (r • b) = r • wedge a b := by
  rw [wedge_swap (r • b) a, wedge_smul_left, ← smul_neg r (wedge b a), ← wedge_swap b a]

def omega (a : Fin 2 → K) : Form := wedge (d (a 0)) (d (a 1))

lemma omegaCoord_ne_zero : omega coord ≠ 0 := by
  let s := Set.powersetCard.ofFinEmbEquiv indices.toOrderEmbedding
  have h := exteriorPower.ιMultiDual_apply_diag K (dimK ℚ K) diffBasis s
  have he : exteriorPower.ιMulti_family K (dimK ℚ K) diffBasis s = omega coord := by
    unfold exteriorPower.ιMulti_family omega wedge topAlt s
    rw [Equiv.symm_apply_apply]
    change exteriorPower.ιMulti K (dimK ℚ K) (fun i => diffBasis (indices i)) =
      exteriorPower.ιMulti K (dimK ℚ K) (fun i => ![d x, d y] (indices i))
    apply congrArg (exteriorPower.ιMulti K (dimK ℚ K))
    funext i
    rw [diffBasis_apply]
    generalize indices i = j
    fin_cases j <;> rfl
  rw [he] at h
  intro hz
  rw [hz, map_zero] at h
  exact zero_ne_one h

lemma omega_s0 : omega ![x / y, x] = (x / y ^ 2) • omega coord := by
  have hx : (x / y) * y = x := div_mul_cancel₀ x y_ne_zero
  have hdx : d x = (x / y) • d y + y • d (x / y) := by
    conv_lhs => rw [← hx]
    exact d.leibniz (x / y) y
  have h1 : wedge (d (x / y)) (d x) = (x / y) • wedge (d (x / y)) (d y) := by
    rw [hdx, wedge_add_right, wedge_smul_right, wedge_smul_right, wedge_diag, smul_zero, add_zero]
  have h2 : omega coord = y • wedge (d (x / y)) (d y) := by
    change wedge (d x) (d y) = y • wedge (d (x / y)) (d y)
    rw [hdx, wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_diag, smul_zero, zero_add]
  change wedge (d (x / y)) (d x) = (x / y ^ 2) • omega coord
  rw [h1, h2, smul_smul]
  congr 1
  field_simp [y_ne_zero]

lemma omega_s1 : omega ![y, y / x] = (y / x ^ 2) • omega coord := by
  have hy : x * (y / x) = y := mul_div_cancel₀ y x_ne_zero
  have hdy : d y = x • d (y / x) + (y / x) • d x := by
    conv_lhs => rw [← hy]
    exact d.leibniz x (y / x)
  have h1 : wedge (d y) (d (y / x)) = (y / x) • wedge (d x) (d (y / x)) := by
    rw [hdy, wedge_add_left, wedge_smul_left, wedge_smul_left, wedge_diag, smul_zero, zero_add]
  have h2 : omega coord = x • wedge (d x) (d (y / x)) := by
    change wedge (d x) (d y) = x • wedge (d x) (d (y / x))
    rw [hdy, wedge_add_right, wedge_smul_right, wedge_smul_right, wedge_diag, smul_zero, add_zero]
  change wedge (d y) (d (y / x)) = (y / x ^ 2) • omega coord
  rw [h1, h2, smul_smul]
  congr 1
  field_simp [x_ne_zero]

lemma diffs_span (a : Fin 2 → K) (z : chart a) :
    d (z : K) ∈ Submodule.span (chart a) ({d (a 0), d (a 1)} : Set Diff) := by
  let Q := Submodule.span (chart a) ({d (a 0), d (a 1)} : Set Diff)
  let e : P →ₐ[ℚ] K := MvPolynomial.aeval a
  have hRange : e.range = chart a := MvPolynomial.aeval_range a
  obtain ⟨f, hf⟩ : ∃ f : P, e f = (z : K) :=
    (congrArg (fun R : Subalgebra ℚ K => (z : K) ∈ R) hRange).mpr z.property
  rw [← hf]
  clear hf z
  change d (e f) ∈ Q
  have hgen (i : Fin 2) : d (a i) ∈ Q := by
    apply Submodule.subset_span
    fin_cases i <;> simp
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [show e (MvPolynomial.C r) = algebraMap ℚ K r from MvPolynomial.aeval_C _ _,
      d.map_algebraMap]
    exact Q.zero_mem
  | add f g hf hg =>
    rw [map_add, map_add]
    exact Q.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, show e (MvPolynomial.X i) = a i by simp [e], d.leibniz]
    have hf' : e f ∈ chart a := by
      rw [← hRange]
      exact ⟨f, rfl⟩
    exact Q.add_mem (Q.smul_mem ⟨_, hf'⟩ (hgen i)) (Q.smul_mem ⟨_, gen a i⟩ hf)

lemma omega_combo {a : Fin 2 → K} (z w : chart a) :
    ∃ r : chart a, wedge (d (z : K)) (d (w : K)) = r • omega a := by
  obtain ⟨b₀, b₁, hb⟩ := Submodule.mem_span_pair.mp (diffs_span a z)
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp (diffs_span a w)
  refine ⟨b₀ * c₁ - b₁ * c₀, ?_⟩
  rw [← hb, ← hc]
  simp only [Subalgebra.smul_def, wedge_add_left, wedge_add_right, wedge_smul_left,
    wedge_smul_right, wedge_diag, smul_zero, zero_add, add_zero, omega,
    wedge_swap (d (a 0)) (d (a 1)), smul_neg, smul_smul, Subalgebra.coe_sub,
    Subalgebra.coe_mul]
  change -((↑c₀ * ↑b₁ : K) • _) + (↑c₁ * ↑b₀ : K) • _ =
    ((↑b₀ * ↑c₁ : K) - ↑b₁ * ↑c₀) • _
  have hsub := sub_smul ((b₀ : K) * c₁) ((b₁ : K) * c₀) (wedge (d (a 0)) (d (a 1)))
  rw [hsub]
  simp only [sub_eq_add_neg]
  rw [mul_comm (c₀ : K), mul_comm (c₁ : K), add_comm]

lemma span_forms {a : Fin 2 → K} {R : Subalgebra ℚ K} (h : chart a ≤ R) (c : K) :
    Submodule.span R ((fun w : Form => c • w) '' chartForms (chart a)) =
      Submodule.span R {c • omega a} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    let z := f (indices.symm 0)
    let w := f (indices.symm 1)
    have hw : exteriorPower.ιMulti K (dimK ℚ K) (fun i => d (f i : K)) =
        wedge (d (z : K)) (d (w : K)) := by
      change exteriorPower.ιMulti K (dimK ℚ K) (fun i => d (f i : K)) =
        exteriorPower.ιMulti K (dimK ℚ K) (fun i => ![d (z : K), d (w : K)] (indices i))
      apply congrArg (exteriorPower.ιMulti K (dimK ℚ K))
      funext j
      obtain ⟨i, rfl⟩ := indices.symm.surjective j
      fin_cases i <;> simp [z, w]
    change c • exteriorPower.ιMulti K (dimK ℚ K) (fun i => d (f i : K)) ∈ _
    rw [hw]
    obtain ⟨r, hr⟩ := omega_combo z w
    rw [hr]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨inclusion h r, ?_⟩
    change (r : K) • (c • omega a) = c • ((r : K) • omega a)
    exact smul_comm (r : K) c (omega a)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    apply Submodule.subset_span
    refine ⟨omega a, ?_, rfl⟩
    refine ⟨fun i => ⟨a (indices i), gen a _⟩, ?_⟩
    change exteriorPower.ιMulti K (dimK ℚ K) (fun i => d (a (indices i))) = omega a
    change _ = exteriorPower.ιMulti K (dimK ℚ K)
      (fun i => ![d (a 0), d (a 1)] (indices i))
    apply congrArg (exteriorPower.ιMulti K (dimK ℚ K))
    funext i
    generalize indices i = j
    fin_cases j <;> rfl

lemma span_forms_plain {a : Fin 2 → K} {R : Subalgebra ℚ K} (h : chart a ≤ R) :
    Submodule.span R (chartForms (chart a)) = Submodule.span R {omega a} := by
  simpa using span_forms h 1

lemma chart_unit_constant {a : Fin 2 → K} (h : IsFractionRing (chart a) K)
    (r : chart a) (hr : IsUnit r) :
    ∃ α : ℚ, α ≠ 0 ∧ (r : K) = algebraMap ℚ K α := by
  let e := (chart_independent h).aevalEquiv
  have hu : IsUnit (e.symm r) := hr.map e.symm.toRingEquiv.toMonoidHom
  obtain ⟨α, hα, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  refine ⟨α, hα.ne_zero, ?_⟩
  have heq : r = e (MvPolynomial.C α) := by rw [← he, AlgEquiv.apply_symm_apply]
  rw [heq]
  change algebraMap (chart a) K (e (MvPolynomial.C α)) = _
  rw [(chart_independent h).algebraMap_aevalEquiv]
  exact MvPolynomial.aeval_C _ _

lemma constant_of_spans {a : Fin 2 → K} (h : IsFractionRing (chart a) K) {c b : K} {w : Form}
    (hb : b ≠ 0) (hw : w ≠ 0)
    (hs : Submodule.span (chart a) {c • w} = Submodule.span (chart a) {b • w}) :
    ∃ α : ℚ, α ≠ 0 ∧ c = algebraMap ℚ K α * b := by
  have h₁ : c • w ∈ Submodule.span (chart a) {b • w} :=
    hs ▸ Submodule.subset_span (Set.mem_singleton _)
  have h₂ : b • w ∈ Submodule.span (chart a) {c • w} :=
    hs.symm ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h₁
  obtain ⟨s, hsr⟩ := Submodule.mem_span_singleton.mp h₂
  have er : (r : K) * b = c :=
    smul_left_injective K hw (by simpa only [Subalgebra.smul_def, mul_smul] using hr)
  have es : (s : K) * c = b :=
    smul_left_injective K hw (by simpa only [Subalgebra.smul_def, mul_smul] using hsr)
  have hrs : r * s = 1 := by
    apply Subtype.ext
    change (r : K) * (s : K) = 1
    apply mul_right_cancel₀ hb
    rw [mul_comm (r : K), mul_assoc, er, es, one_mul]
  obtain ⟨α, hα, he⟩ := chart_unit_constant h r (isUnit_iff_exists_inv.mpr ⟨s, hrs⟩)
  exact ⟨α, hα, by rw [← he, er]⟩

lemma not_Pchart1_cremona_le_Wchart1 : ¬ ((Pchart 1).map cremona.toAlgHom ≤ Wchart 1) := by
  intro hle
  have hxy : x / y ∈ Wchart 1 := hle (Pchart1_cremona.symm ▸ gen ![x / y, x] 0)
  have hyx : y / x ∈ Wchart 1 := Wchart_mem_two 1
  have hu : IsUnit (⟨y / x, hyx⟩ : Wchart 1) :=
    isUnit_iff_exists_inv.mpr ⟨⟨x / y, hxy⟩, Subtype.ext (by
      change (y / x) * (x / y) = 1
      field_simp [x_ne_zero, y_ne_zero])⟩
  obtain ⟨α, _, hα⟩ := chart_unit_constant (Wchart_fraction 1) ⟨y / x, hyx⟩ hu
  have hα' : Wgen 1 1 = algebraMap ℚ K α := hα
  exact (chart_independent (Wchart_fraction 1)).transcendental (1 : Fin 2)
    (hα' ▸ isAlgebraic_algebraMap (A := K) α)

lemma mapArrow_iso {T X Y : Model ℚ K} {σ τ : K ≃ₐ[ℚ] K}
    (f : ∀ D ∈ T.charts, {E // E ∈ X.charts ∧ E.map σ.toAlgHom ≤ D})
    (g : ∀ D ∈ T.charts, {E // E ∈ Y.charts ∧ E.map τ.toAlgHom ≤ D}) :
    PullbacksIso (mapArrow σ f) (mapArrow τ g) →
      ∃ c : Kˣ, ∀ D (hD : D ∈ T.charts),
        Submodule.span D ((fun w : Form => (c : K) • w) ''
            chartForms ((f D hD).1.map σ.toAlgHom)) =
          Submodule.span D (chartForms ((g D hD).1.map τ.toAlgHom)) := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun D hD => ?_⟩
  let p : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  have h := hc D hD p p
  dsimp only [mapArrow] at h
  have compare (U V : Set Form) :
      Submodule.span (D ⊔ D : Subalgebra ℚ K) U =
        Submodule.span (D ⊔ D : Subalgebra ℚ K) V →
        Submodule.span D U = Submodule.span D V := by
    let prop (E : Subalgebra ℚ K) := Submodule.span E U = Submodule.span E V
    change prop (D ⊔ D) → prop D
    rw [sup_idem]
    exact id
  exact compare _ _ h

lemma witness :
    ∃ (Z : Model ℚ K) (q : Arrow Z P2) (p : Arrow Z P2),
      q.IsProper ∧ p.IsProper ∧ PullbacksIso q p :=
  ⟨P2, idP2, idP2, idP2_proper, idP2_proper, idP2_iso⟩

lemma failure : ¬ PullbacksIso tMap sMap := by
  intro hi
  obtain ⟨c, hc⟩ := mapArrow_iso _ _ hi
  have h0 := hc (Wchart 0) ⟨0, rfl⟩
  have h1 := hc (Wchart 1) ⟨1, rfl⟩
  have ht0 : (Pchart 0).map (AlgEquiv.refl : K ≃ₐ[ℚ] K).toAlgHom ≤ Wchart 0 := by
    rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]
    exact chart_le_of_pair (Wchart_mem_one 0) (Wchart_mem_two 0)
  have ht1 : (Pchart 0).map (AlgEquiv.refl : K ≃ₐ[ℚ] K).toAlgHom ≤ Wchart 1 := by
    rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]
    exact chart_le_of_pair (Wchart_mem_zero 1) (Wchart_mem_one 1)
  have hs0 : (Pchart 1).map cremona.toAlgHom ≤ Wchart 0 :=
    Pchart1_cremona ▸ chart_le_of_pair (Wchart_mem_zero 0) (Wchart_mem_one 0)
  have hs1 : (Pchart 2).map cremona.toAlgHom ≤ Wchart 1 :=
    Pchart2_cremona ▸ chart_le_of_pair (Wchart_mem_one 1) (Wchart_mem_two 1)
  dsimp only [chooseTarget, chooseTargetS] at h0 h1
  rw [dif_pos ht0, dif_pos hs0] at h0
  rw [dif_pos ht1, dif_neg not_Pchart1_cremona_le_Wchart1, dif_pos hs1] at h1
  simp only [AlgEquiv.refl_toAlgHom, Subalgebra.map_id] at h0 h1
  rw [Pchart_zero, Pchart1_cremona] at h0
  rw [Pchart_zero, Pchart2_cremona] at h1
  have hC0 : C ≤ Wchart 0 := by simpa [Pchart_zero] using ht0
  have hC1 : C ≤ Wchart 1 := by simpa [Pchart_zero] using ht1
  have hs0' : chart ![x / y, x] ≤ Wchart 0 := Pchart1_cremona ▸ hs0
  have hs1' : chart ![y, y / x] ≤ Wchart 1 := Pchart2_cremona ▸ hs1
  rw [span_forms hC0 (c : K), span_forms_plain hs0', omega_s0] at h0
  rw [span_forms hC1 (c : K), span_forms_plain hs1', omega_s1] at h1
  obtain ⟨α, hα0, hc0⟩ := constant_of_spans (Wchart_fraction 0)
    (div_ne_zero x_ne_zero (pow_ne_zero 2 y_ne_zero)) omegaCoord_ne_zero h0
  obtain ⟨β, hβ0, hc1⟩ := constant_of_spans (Wchart_fraction 1)
    (div_ne_zero y_ne_zero (pow_ne_zero 2 x_ne_zero)) omegaCoord_ne_zero h1
  have hpow : (x / y) ^ 3 = algebraMap ℚ K (β / α) := by
    have hαK : algebraMap ℚ K α ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hα0
    have heq : algebraMap ℚ K α * (x / y ^ 2) = algebraMap ℚ K β * (y / x ^ 2) :=
      hc0.symm.trans hc1
    rw [map_div₀]
    field_simp [x_ne_zero, y_ne_zero, hαK] at heq ⊢
    linear_combination heq
  have halg : IsAlgebraic ℚ (x / y) := by
    refine ⟨Polynomial.X ^ 3 - Polynomial.C (β / α), ?_, ?_⟩
    · intro hz
      have := congrArg (fun f : Polynomial ℚ => f.coeff 3) hz
      simp [Polynomial.coeff_X_pow] at this
    · simp [hpow]
  exact (chart_independent (Wchart_fraction 0)).transcendental (0 : Fin 2) halg

end
end OMA.P_mo_127027_c3

open OMA.P_mo_127027_c3 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127027_c3.main) := by
  intro h
  exact failure (h ℚ K P2 P2 witness W tMap sMap (W_arrow_proper tMap) (W_arrow_proper sMap))
