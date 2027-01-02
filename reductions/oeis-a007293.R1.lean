import OMAStatements.S_oeis_a007293

-- Reduction oeis-a007293.R1 of A007293: Dimension of space of weight systems of chord diagrams.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007293_R1

open OMA.S_oeis_a007293
open PowerSeries

-- The structural question has no prescribed numerical ranks. The extra
-- relations kill concatenations of two nonempty disjoint chord words, so
-- the ranks p in positive degrees count indecomposables. This asks for the
-- graded monomial basis predicted by the polynomial structure of the
-- chord-diagram algebra (Bar-Natan, On the Vassiliev knot invariants).
-- All exponents are at most n in degree n. Only degrees at least two occur.
def H1 : Prop :=
  let S (n : ℕ) : Set (ChordWord n) := {w | ∃ u v : List (Fin n), w.val = u ++ v ∧
    u ≠ [] ∧ v ≠ [] ∧ ∀ i, i ∈ u → i ∉ v}
  let R (n : ℕ) := Submodule.span ℚ (diagramRelations n ∪
    (fun w : ChordWord n => Finsupp.single w (1 : ℚ)) '' (S n))
  let p : ℕ → ℕ := fun m => Module.finrank ℚ (DiagramModule m ⧸ R m)
  ∀ n : ℕ, Nonempty (Module.Basis
    {e : (Σ m : ↥(Finset.Icc 2 n), Fin (p m.val)) → Fin (n+1) //
      (∑ i, i.1.val * (e i).val) = n} ℚ
    (DiagramModule n ⧸ Submodule.span ℚ (diagramRelations n)))

-- An upper bound by straightening. It suffices to reduce one word per
-- rotation and renaming orbit, omitting every cyclically split word.
-- The numbers 1 + d n are computed by an addition-only recurrence.
def H2 : Prop :=
  let S (n : ℕ) : Set (ChordWord n) := {w | ∃ u v : List (Fin n), w.val = u ++ v ∧
    u ≠ [] ∧ v ≠ [] ∧ ∀ i, i ∈ u → i ∉ v}
  let R (n : ℕ) := Submodule.span ℚ (diagramRelations n ∪
    (fun w : ChordWord n => Finsupp.single w (1 : ℚ)) '' (S n))
  let hit (i n : ℕ) := if n = i then 1 else 0
  let shift (k : ℕ) (a : ℕ → ℕ) (n : ℕ) := if k ≤ n then a (n-k) else 0
  ∀ t a b c d : ℕ → ℕ,
    (∀ j, t j = hit 9 j + hit 10 j + hit 11 j + hit 14 j + shift 1 t j + shift 4 t j) →
    (∀ j, a j = hit 4 j + hit 5 j + hit 6 j + hit 7 j + hit 8 j + hit 9 j + hit 13 j +
      t j + shift 1 a j) →
    (∀ j, b j = a j + shift 2 b j) →
    (∀ j, c j = b j + shift 3 c j) →
    (∀ j, d j = c j + shift 6 d j) →
    ∀ n : ℕ, 2 ≤ n →
    ∃ v : Fin (1 + d n) → ChordWord n, ∀ w : ChordWord n,
      (∀ u z : List (Fin n), w.val = u ++ z →
        ∀ e : Equiv.Perm (Fin n), w.val ≤ (z ++ u).map e) →
      (∀ x y z : List (Fin n), w.val = x ++ y ++ z → y ≠ [] → z ++ x ≠ [] →
        ∃ i ∈ y, i ∈ z ++ x) →
      Finsupp.single w (1 : ℚ) ∈ R n ⊔ Submodule.span ℚ
        (Set.range (fun i => Finsupp.single (v i) (1 : ℚ)))

-- For the lower bound it suffices to give vector evaluations on words.
-- Only four-term moves starting at the first letter need to be checked.
-- Invalid words may be assigned zero. A unit vector for each coordinate
-- certifies independence without computing the rank of a relation matrix.
def H3 : Prop :=
  let hit (i n : ℕ) := if n = i then 1 else 0
  let shift (k : ℕ) (a : ℕ → ℕ) (n : ℕ) := if k ≤ n then a (n-k) else 0
  ∀ t a b c d : ℕ → ℕ,
    (∀ j, t j = hit 9 j + hit 10 j + hit 11 j + hit 14 j + shift 1 t j + shift 4 t j) →
    (∀ j, a j = hit 4 j + hit 5 j + hit 6 j + hit 7 j + hit 8 j + hit 9 j + hit 13 j +
      t j + shift 1 a j) →
    (∀ j, b j = a j + shift 2 b j) →
    (∀ j, c j = b j + shift 3 c j) →
    (∀ j, d j = c j + shift 6 d j) →
    ∀ n : ℕ, 2 ≤ n →
    ∃ F : List (Fin n) → Fin (1 + d n) → ℚ,
      (∀ u v, F (u ++ v) = F (v ++ u)) ∧
      (∀ w (e : Equiv.Perm (Fin n)), F w = F (w.map e)) ∧
      (∀ u v, u ≠ [] → v ≠ [] → (∀ i, i ∈ u → i ∉ v) → F (u ++ v) = 0) ∧
      (∀ (m r : List (Fin n)) (x y : Fin n), x ≠ y →
        ValidWord ([y,x] ++ m ++ [x] ++ r) →
        F ([y,x] ++ m ++ [x] ++ r) - F ([x,y] ++ m ++ [x] ++ r) +
        F ([x] ++ m ++ [y,x] ++ r) - F ([x] ++ m ++ [x,y] ++ r) = 0) ∧
      ∀ i, ∃ w : ChordWord n, F w.val = Pi.single i 1

lemma sum_counts {n : ℕ} (w : List (Fin n)) :
    (∑ c : Fin n, w.count c) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih]

lemma valid_len {n : ℕ} (w : ChordWord n) : w.val.length = n * 2 := by
  rw [← sum_counts]
  have hw : ∀ i, w.val.count i = 2 := w.property
  simp [hw]

lemma words_finite (n : ℕ) : Finite (ChordWord n) := by
  let f : ChordWord n → List.Vector (Fin n) (n * 2) := fun w => ⟨w.val, valid_len w⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector (Fin n) (n * 2) => v.val) h))

lemma weights_rank (n : ℕ) : Module.finrank ℚ (WeightSystems n) =
    Module.finrank ℚ (DiagramModule n ⧸ Submodule.span ℚ (diagramRelations n)) := by
  exact Subspace.dual_finrank_eq

lemma basis_valid {n : ℕ} (w : List (Fin n)) (h : ValidWord w) :
    basisWord w = Finsupp.single (⟨w,h⟩ : ChordWord n) (1 : ℚ) := by
  classical
  simp [basisWord, h]

lemma valid_rot {n : ℕ} {u v : List (Fin n)} (h : ValidWord (u ++ v)) :
    ValidWord (v ++ u) := by
  intro i
  rw [← (List.perm_append_comm (l₁ := u) (l₂ := v)).count_eq]
  exact h i

lemma valid_rename {n : ℕ} {w : List (Fin n)} (h : ValidWord w)
    (e : Equiv.Perm (Fin n)) : ValidWord (w.map e) := by
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [List.count_map_of_injective w e e.injective]
  exact h j

-- Choose the least word whose basis vector is congruent to the given one.
-- Its rotations and renamings are competitors. A proper closed interval
-- can be rotated to the front, where the product relation applies.
lemma canonical_span {n : ℕ} (M : Submodule ℚ (DiagramModule n))
    (hr : ∀ r ∈ diagramRelations n, r ∈ M)
    (hs : ∀ w : ChordWord n, (∃ u v : List (Fin n), w.val = u ++ v ∧
        u ≠ [] ∧ v ≠ [] ∧ ∀ i, i ∈ u → i ∉ v) → Finsupp.single w (1 : ℚ) ∈ M)
    (hc : ∀ w : ChordWord n,
      (∀ u z : List (Fin n), w.val = u ++ z →
        ∀ e : Equiv.Perm (Fin n), w.val ≤ (z ++ u).map e) →
      (∀ x y z : List (Fin n), w.val = x ++ y ++ z → y ≠ [] → z ++ x ≠ [] →
        ∃ i ∈ y, i ∈ z ++ x) →
      Finsupp.single w (1 : ℚ) ∈ M) :
    ∀ w : ChordWord n, Finsupp.single w (1 : ℚ) ∈ M := by
  classical
  intro w
  have := words_finite n
  let := Fintype.ofFinite (ChordWord n)
  let C := Finset.univ.filter (fun v : ChordWord n => basisWord w.val - basisWord v.val ∈ M)
  have hw : w ∈ C := by simp [C]
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image C Subtype.val ⟨w,hw⟩
  have hd := (Finset.mem_filter.mp hv).2
  suffices h : Finsupp.single v (1 : ℚ) ∈ M by
    rw [basis_valid _ w.property, basis_valid _ v.property] at hd
    simpa using M.add_mem hd h
  have rot (u z : List (Fin n)) (h : v.val = u ++ z) :
      basisWord v.val - basisWord (z ++ u) ∈ M :=
    hr _ (Or.inl ⟨u,z, h ▸ v.property, by rw [h]⟩)
  have hlex : ∀ u z : List (Fin n), v.val = u ++ z →
        ∀ e : Equiv.Perm (Fin n), v.val ≤ (z ++ u).map e := by
    intro u z h e
    have hz : ValidWord (z ++ u) := valid_rot (h ▸ v.property)
    apply hmin ⟨_,valid_rename hz e⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have he : basisWord (z ++ u) - basisWord ((z ++ u).map e) ∈ M :=
      hr _ (Or.inr (Or.inl ⟨⟨_,hz⟩,e,rfl⟩))
    simpa only [sub_add_sub_cancel] using M.add_mem (M.add_mem hd (rot u z h)) he
  by_cases h : ∀ x y z : List (Fin n), v.val = x ++ y ++ z → y ≠ [] → z ++ x ≠ [] →
        ∃ i ∈ y, i ∈ z ++ x
  · exact hc v hlex h
  push Not at h
  obtain ⟨x,y,z,hv',hy,hzx,hdis⟩ := h
  rw [List.append_assoc] at hv'
  have hz : ValidWord ((y ++ z) ++ x) := valid_rot (hv' ▸ v.property)
  have hm := hs ⟨_,hz⟩ ⟨y,z ++ x,List.append_assoc y z x,hy,hzx,hdis⟩
  have hrot := rot x (y++z) hv'
  rw [basis_valid _ v.property, basis_valid _ hz] at hrot
  simpa using M.add_mem hrot hm

-- In degree at least two the split condition also handles the one-term
-- relation. Rotate a general four-term relation to a leading move and
-- check the multiplicities of all four words before evaluating them.
lemma local_evaluations {n k : ℕ} (hn : 2 ≤ n)
    (F : List (Fin n) → Fin k → ℚ)
    (rot : ∀ u v, F (u ++ v) = F (v ++ u))
    (ren : ∀ w (e : Equiv.Perm (Fin n)), F w = F (w.map e))
    (kill : ∀ u v, u ≠ [] → v ≠ [] → (∀ i, i ∈ u → i ∉ v) → F (u ++ v) = 0)
    (four : ∀ (m r : List (Fin n)) (x y : Fin n), x ≠ y →
        ValidWord ([y,x] ++ m ++ [x] ++ r) →
        F ([y,x] ++ m ++ [x] ++ r) - F ([x,y] ++ m ++ [x] ++ r) +
        F ([x] ++ m ++ [y,x] ++ r) - F ([x] ++ m ++ [x,y] ++ r) = 0)
    (free : ∀ i, ∃ w : ChordWord n, F w.val = Pi.single i 1) :
    ∃ L : DiagramModule n →ₗ[ℚ] (Fin k → ℚ),
      (∀ r ∈ diagramRelations n, L r = 0) ∧
      (∀ w : ChordWord n, (∃ u v : List (Fin n), w.val = u ++ v ∧
        u ≠ [] ∧ v ≠ [] ∧ ∀ i, i ∈ u → i ∉ v) → L (Finsupp.single w 1) = 0) ∧
      Function.Surjective L := by
  let L : DiagramModule n →ₗ[ℚ] (Fin k → ℚ) :=
    Finsupp.linearCombination ℚ (fun w : ChordWord n => F w.val)
  have ev (w : List (Fin n)) (h : ValidWord w) : L (basisWord w) = F w := by
    rw [basis_valid _ h]
    simp [L, Finsupp.linearCombination_single]
  refine ⟨L, ?_, ?_, ?_⟩
  · rintro _ (⟨u,v,h,rfl⟩|⟨w,e,rfl⟩|⟨l,r,c,h,rfl⟩|⟨l,m,r,x,y,hxy,h,rfl⟩)
    · rw [map_sub, ev _ h, ev _ (valid_rot h), rot u v, sub_self]
    · rw [map_sub, ev _ w.property, ev _ (valid_rename w.property e), ren w.val e, sub_self]
    · rw [ev _ h, List.append_assoc, rot, List.append_assoc]
      apply kill
      · simp
      · have len := valid_len (⟨_,h⟩ : ChordWord n)
        simp only [List.length_append, List.length_cons, List.length_nil] at len
        intro he
        have hz := congrArg List.length he
        simp only [List.length_append, List.length_nil] at hz
        omega
      · intro i hi
        simp at hi
        subst i
        have hc := h c
        simp [List.count_append] at hc
        rw [← List.count_eq_zero, List.count_append]
        omega
    · have h2 : ValidWord (l ++ [x,y] ++ m ++ [x] ++ r) := by
        intro i
        have hi := h i
        simp only [List.count_append,List.count_cons,List.count_nil] at hi ⊢
        omega
      have h3 : ValidWord (l ++ [x] ++ m ++ [y,x] ++ r) := by
        intro i
        have hi := h i
        simp only [List.count_append,List.count_cons,List.count_nil] at hi ⊢
        omega
      have h4 : ValidWord (l ++ [x] ++ m ++ [x,y] ++ r) := by
        intro i
        have hi := h i
        simp only [List.count_append,List.count_cons,List.count_nil] at hi ⊢
        omega
      have h0 : ValidWord ([y,x] ++ m ++ [x] ++ (r ++ l)) := by
        intro i
        have hi := h i
        simp only [List.count_append] at hi ⊢
        omega
      rw [map_sub, map_add, map_sub, ev _ h, ev _ h2, ev _ h3, ev _ h4]
      simp only [List.append_assoc]
      rw [rot l, rot l, rot l, rot l]
      simpa only [List.append_assoc] using four m (r++l) x y hxy h0
  · rintro w ⟨u,v,h,hu,hv,hd⟩
    simpa only [L, Finsupp.linearCombination_single, one_smul, h] using kill u v hu hv hd
  · rw [← LinearMap.range_eq_top]
    refine top_unique ?_
    rw [← (Pi.basisFun ℚ (Fin k)).span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨w, hw⟩ := free i
    exact LinearMap.mem_range.mpr ⟨Finsupp.single w 1, by
      simp [L, Finsupp.linearCombination_single, hw, Pi.basisFun_apply]⟩

lemma span_bound {n k : ℕ} (S : Set (ChordWord n))
    (R : Submodule ℚ (DiagramModule n))
    (hs : ∀ w ∈ S, Finsupp.single w (1 : ℚ) ∈ R)
    (v : Fin k → ChordWord n)
    (hv : ∀ w : ChordWord n, w ∉ S →
      Finsupp.single w (1 : ℚ) ∈ R ⊔ Submodule.span ℚ
        (Set.range (fun i => Finsupp.single (v i) (1 : ℚ)))) :
    Module.finrank ℚ (DiagramModule n ⧸ R) ≤ k := by
  let f : (Fin k →₀ ℚ) →ₗ[ℚ] DiagramModule n :=
    Finsupp.linearCombination ℚ (fun i => Finsupp.single (v i) 1)
  have ht : R ⊔ LinearMap.range f = ⊤ := by
    refine top_unique ?_
    rw [← Finsupp.span_single_eq_top, Submodule.span_le]
    rintro _ ⟨w, x, rfl⟩
    have hw : Finsupp.single w (1 : ℚ) ∈ R ⊔ LinearMap.range f := by
      by_cases h : w ∈ S
      · exact Submodule.mem_sup_left (hs w h)
      · unfold f
        rw [Finsupp.range_linearCombination]
        exact hv w h
    simpa using (R ⊔ LinearMap.range f).smul_mem x hw
  have hsur : Function.Surjective (R.mkQ.comp f) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top]
    exact ht
  simpa [Module.finrank_finsupp] using LinearMap.finrank_le_finrank_of_surjective hsur

lemma eval_bound {n k : ℕ} (S : Set (ChordWord n))
    (L : DiagramModule n →ₗ[ℚ] (Fin k → ℚ))
    (hr : ∀ r ∈ diagramRelations n, L r = 0)
    (hs : ∀ w ∈ S, L (Finsupp.single w 1) = 0) (hL : Function.Surjective L) :
    k ≤ Module.finrank ℚ (DiagramModule n ⧸ Submodule.span ℚ (diagramRelations n ∪
        (fun w : ChordWord n => Finsupp.single w (1 : ℚ)) '' S)) := by
  have := words_finite n
  let R := Submodule.span ℚ (diagramRelations n ∪
    (fun w : ChordWord n => Finsupp.single w (1 : ℚ)) '' S)
  have hk : R ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro r (h|⟨w, hw, rfl⟩)
    · exact LinearMap.mem_ker.mpr (hr r h)
    · exact LinearMap.mem_ker.mpr (hs w hw)
  have he : Function.Surjective (R.liftQ L hk) := by
    intro y
    obtain ⟨x, hx⟩ := hL y
    exact ⟨Submodule.Quotient.mk x, hx⟩
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective he

lemma drop_high (n k : ℕ) (hk : n < k) (f : PowerSeries ℚ) :
    coeff n (f * X ^ k) = 0 := by
  rw [PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le_of_lt hk]

-- Truncate one geometric factor at a time, with an arbitrary multiplier.
-- The discarded term is divisible by a power of X of degree above n.
lemma single_factor (m n : ℕ) (hm : 0 < m) (g : PowerSeries ℚ) :
    coeff n (g * (1 - X ^ m)⁻¹) =
      coeff n (g * ∑ j : Fin (n+1), X ^ (m * j.val)) := by
  have h : constantCoeff (1 - X ^ m : PowerSeries ℚ) ≠ 0 := by
    simp [hm.ne']
  have e : (∑ j : Fin (n+1), (X : PowerSeries ℚ) ^ (m * j.val)) =
      (1 - X ^ (m*(n+1))) * (1 - X ^ m)⁻¹ := by
    simp_rw [pow_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => ((X : PowerSeries ℚ) ^ m) ^ j)]
    rw [← geom_sum_mul_neg, mul_assoc, PowerSeries.mul_inv_cancel _ h, mul_one]
  rw [e, show g * ((1 - X ^ (m * (n+1))) * (1 - X ^ m)⁻¹) =
    g * (1 - X ^ m)⁻¹ - (g * (1 - X ^ m)⁻¹) * X ^ (m * (n+1)) by ring,
    map_sub, drop_high, sub_zero]
  exact lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left _ hm)

lemma product_factors {ι : Type} (s : Finset ι) (w : ι → ℕ) (h : ∀ i, 0 < w i)
    (n : ℕ) (g : PowerSeries ℚ) :
    coeff n (g * ∏ i ∈ s, (1 - X ^ w i)⁻¹) =
      coeff n (g * ∏ i ∈ s, ∑ j : Fin (n+1), X ^ (w i * j.val)) := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc, ih,
        mul_right_comm, single_factor (w i) n (h i), mul_right_comm, mul_assoc]

lemma count_monomials {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (h : ∀ i, 0 < w i)
    (n : ℕ) :
    coeff n (∏ i, ((1 : PowerSeries ℚ) - X ^ w i)⁻¹) =
      (Fintype.card {e : ι → Fin (n+1) // (∑ i, w i * (e i).val) = n} : ℚ) := by
  classical
  rw [← one_mul (∏ i, ((1 : PowerSeries ℚ) - X ^ w i)⁻¹), product_factors _ w h, one_mul,
    Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, map_sum, coeff_X_pow]
  rw [Fintype.card_subtype]
  simp [eq_comm, Finset.sum_boole]

lemma euler_count (p : ℕ → ℕ) (n : ℕ) :
    predictedCoefficient p n =
    (Fintype.card {e : (Σ m : ↥(Finset.Icc 2 n), Fin (p m.val)) → Fin (n+1) //
      (∑ i, i.1.val * (e i).val) = n} : ℚ) := by
  classical
  let I := (Σ m : ↥(Finset.Icc 2 n), Fin (p m.val))
  let w : I → ℕ := fun i => i.1.val
  have hw : ∀ i : I, 0 < w i := fun i =>
    lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp i.1.property).1
  rw [← count_monomials w hw n]
  unfold predictedCoefficient
  congr 1
  rw [Fintype.prod_sigma]
  simp [w]
  exact (Finset.prod_attach (Finset.Icc 2 n)
    (fun m => ((1 : PowerSeries ℚ) - X ^ m)⁻¹ ^ p m)).symm

lemma nat_add {f g : PowerSeries ℚ}
    (hf : ∀ n, ∃ k : ℕ, coeff n f = k)
    (hg : ∀ n, ∃ k : ℕ, coeff n g = k) :
    ∀ n, ∃ k : ℕ, coeff n (f + g) = k := by
  intro n
  obtain ⟨i, hi⟩ := hf n
  obtain ⟨j, hj⟩ := hg n
  exact ⟨i+j, by rw [map_add, hi, hj, Nat.cast_add]⟩

lemma nat_Xpow (m : ℕ) : ∀ n, ∃ k : ℕ, coeff n ((X : PowerSeries ℚ) ^ m) = k := by
  intro n
  exact ⟨if n = m then 1 else 0, by simp [coeff_X_pow, apply_ite Nat.cast]⟩

lemma nat_mul {f g : PowerSeries ℚ}
    (hf : ∀ n, ∃ k : ℕ, coeff n f = k)
    (hg : ∀ n, ∃ k : ℕ, coeff n g = k) :
    ∀ n, ∃ k : ℕ, coeff n (f * g) = k := by
  choose a ha using hf
  choose b hb using hg
  intro n
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2, ?_⟩
  simp [coeff_mul, ha, hb]

lemma nat_geom (m : ℕ) (hm : 0 < m) :
    ∀ n, ∃ k : ℕ, coeff n (((1 : PowerSeries ℚ) - X ^ m)⁻¹) = (k : ℚ) := by
  let f : PowerSeries ℚ := (1 - X ^ m)⁻¹
  have e : f = 1 + f * X ^ m := by
    have h : (1 - X ^ m) * f = (1 : PowerSeries ℚ) :=
      PowerSeries.mul_inv_cancel _ (by simp [hm.ne'])
    rw [← h]
    ring
  intro n
  change ∃ k : ℕ, coeff n f = k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [e, map_add, coeff_one, coeff_mul_X_pow']
    split_ifs with h0 hle
    · omega
    · exact ⟨1, by norm_num⟩
    · obtain ⟨k, hk⟩ := ih (n-m) (by omega)
      exact ⟨k, by rw [hk, zero_add]⟩
    · exact ⟨0, by norm_num⟩

lemma nat_tiles :
    ∀ n, ∃ k : ℕ, coeff n (((1 : PowerSeries ℚ) - X - X ^ 4)⁻¹) = (k : ℚ) := by
  let f : PowerSeries ℚ := (1 - X - X ^ 4)⁻¹
  have e : f = 1 + f * X ^ 1 + f * X ^ 4 := by
    have h : (1 - X - X ^ 4) * f = (1 : PowerSeries ℚ) :=
      PowerSeries.mul_inv_cancel _ (by simp)
    rw [← h]
    ring
  intro n
  change ∃ k : ℕ, coeff n f = k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (i : ℕ) (hi : 0 < i) : ∃ k : ℕ, coeff n (f * X ^ i) = (k : ℚ) := by
      rw [coeff_mul_X_pow']
      split
      · exact ih _ (by omega)
      · exact ⟨0, by simp⟩
    obtain ⟨a, ha⟩ := aux 1 (by decide)
    obtain ⟨b, hb⟩ := aux 4 (by decide)
    obtain ⟨c, hc⟩ := nat_Xpow 0 n
    rw [pow_zero] at hc
    exact ⟨c+a+b, by rw [e, map_add, map_add, ha, hb, hc, Nat.cast_add, Nat.cast_add]⟩

-- Factor the inverse only at series with nonzero constant coefficient.
lemma sep_inv (a b : PowerSeries ℚ) (ha : constantCoeff a ≠ 0) (hb : constantCoeff b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : constantCoeff (a*b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
  calc
    (a*b)⁻¹ = (a*b)⁻¹ * ((a * a⁻¹) * (b * b⁻¹)) := by
      rw [PowerSeries.mul_inv_cancel a ha, PowerSeries.mul_inv_cancel b hb, one_mul, mul_one]
    _ = (a*b * (a*b)⁻¹) * (a⁻¹ * b⁻¹) := by ac_rfl
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hab, one_mul]

set_option maxHeartbeats 600000 in
lemma excess_positive_formula :
    primitiveExcess =
    (X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 13 +
      (X ^ 9 + X ^ 10 + X ^ 11 + X ^ 14) * (1 - X - X ^ 4)⁻¹) *
        (1 - X ^ 1)⁻¹ * (1 - X ^ 2)⁻¹ * (1 - X ^ 3)⁻¹ * (1 - X ^ 6)⁻¹ := by
  have ht : (1-X-X^4 : PowerSeries ℚ) * (1-X-X^4)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hp : (X^4 - X^8 - X^10 - X^12 - X^17 : PowerSeries ℚ) * (1-X-X^4)⁻¹ =
      X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 + X ^ 13 +
      (X ^ 9 + X ^ 10 + X ^ 11 + X ^ 14) * (1 - X - X ^ 4)⁻¹ := by
    linear_combination (X^4 + X^5 + X^6 + X^7 + X^8 + X^9 + X^13) * ht
  unfold primitiveExcess
  dsimp only
  rw [← hp, pow_one, sep_inv _ _ (by simp) (by simp), sep_inv _ _ (by simp) (by simp),
      sep_inv _ _ (by simp) (by simp), sep_inv _ _ (by simp) (by simp)]
  ac_rfl

-- The two positive polynomials A and B below satisfy
-- A * (1-X-X^4) + B = X^4-X^8-X^10-X^12-X^17.
-- First expand B into tiles of length 1 and 4, then add A and sum
-- successively in strides 1, 2, 3 and 6. This constructs all five
-- natural-valued sequences used in the two independent bounds.
lemma positive_recurrence :
  let hit (i n : ℕ) := if n = i then 1 else 0
  let shift (k : ℕ) (a : ℕ → ℕ) (n : ℕ) := if k ≤ n then a (n-k) else 0
  ∃ t a b c d : ℕ → ℕ,
    (∀ j, t j = hit 9 j + hit 10 j + hit 11 j + hit 14 j + shift 1 t j + shift 4 t j) ∧
    (∀ j, a j = hit 4 j + hit 5 j + hit 6 j + hit 7 j + hit 8 j + hit 9 j + hit 13 j +
      t j + shift 1 a j) ∧
    (∀ j, b j = a j + shift 2 b j) ∧
    (∀ j, c j = b j + shift 3 c j) ∧
    (∀ j, d j = c j + shift 6 d j) ∧
    (∀ n, coeff n primitiveExcess = (d n : ℚ)) := by
  let A : PowerSeries ℚ := X^4 + X^5 + X^6 + X^7 + X^8 + X^9 + X^13
  let B : PowerSeries ℚ := X^9 + X^10 + X^11 + X^14
  let T := B * (1-X-X^4)⁻¹
  let P := (A+T) * (1-X^1)⁻¹
  let Q := P * (1-X^2)⁻¹
  let U := Q * (1-X^3)⁻¹
  let V := U * (1-X^6)⁻¹
  have hp : primitiveExcess = V := excess_positive_formula
  have na := nat_add (nat_add (nat_add (nat_add (nat_add (nat_add
    (nat_Xpow 4) (nat_Xpow 5)) (nat_Xpow 6)) (nat_Xpow 7)) (nat_Xpow 8))
    (nat_Xpow 9)) (nat_Xpow 13)
  have nb := nat_add (nat_add (nat_add (nat_Xpow 9)
    (nat_Xpow 10)) (nat_Xpow 11)) (nat_Xpow 14)
  have nt : ∀ n, ∃ k : ℕ, coeff n T = k := nat_mul nb nat_tiles
  have np : ∀ n, ∃ k : ℕ, coeff n P = k :=
    nat_mul (nat_add na nt) (nat_geom 1 (by decide))
  have nq : ∀ n, ∃ k : ℕ, coeff n Q = k := nat_mul np (nat_geom 2 (by decide))
  have nu : ∀ n, ∃ k : ℕ, coeff n U = k := nat_mul nq (nat_geom 3 (by decide))
  have nv : ∀ n, ∃ k : ℕ, coeff n V = k := nat_mul nu (nat_geom 6 (by decide))
  choose t ht using nt
  choose a ha using np
  choose b hb using nq
  choose c hc using nu
  choose d hd using nv
  have tile : T = B + T * X^1 + T * X^4 := by
    have h : (1-X-X^4 : PowerSeries ℚ) * (1-X-X^4)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    unfold T
    linear_combination B * h
  have step (g : PowerSeries ℚ) (k : ℕ) (hk : 0 < k) :
      g * (1-X^k)⁻¹ = g + (g * (1-X^k)⁻¹) * X^k := by
    have h : (1-X^k : PowerSeries ℚ) * (1-X^k)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [hk.ne'])
    linear_combination g * h
  have ep : P = A + T + P * X^1 := step _ 1 (by decide)
  have eq : Q = P + Q * X^2 := step _ 2 (by decide)
  have eu : U = Q + U * X^3 := step _ 3 (by decide)
  have ev : V = U + V * X^6 := step _ 6 (by decide)
  refine ⟨t,a,b,c,d,?_,?_,?_,?_,?_, by rw [hp]; exact hd⟩
  · intro j
    have h := congrArg (coeff j) tile
    simp only [B, map_add, coeff_mul_X_pow', coeff_X_pow, ht] at h
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one] using h
  · intro j
    have h := congrArg (coeff j) ep
    simp only [A, map_add, coeff_mul_X_pow', coeff_X_pow, ha, ht] at h
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one] using h
  · intro j
    have h := congrArg (coeff j) eq
    simp only [map_add, coeff_mul_X_pow', ha, hb] at h
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using h
  · intro j
    have h := congrArg (coeff j) eu
    simp only [map_add, coeff_mul_X_pow', hb, hc] at h
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using h
  · intro j
    have h := congrArg (coeff j) ev
    simp only [map_add, coeff_mul_X_pow', hc, hd] at h
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a007293.main := by
  intro structure_basis upper lower
  obtain ⟨t,a,b,c,d,ht,ha,hb,hc,hd,hex⟩ := positive_recurrence
  let p : ℕ → ℕ := fun m => 1 + d m
  refine ⟨p, ?_, ?_⟩
  · intro m _
    simp [p, hex]
  · let S (n : ℕ) : Set (ChordWord n) := {w | ∃ u v : List (Fin n), w.val = u ++ v ∧
      u ≠ [] ∧ v ≠ [] ∧ ∀ i, i ∈ u → i ∉ v}
    let R (n : ℕ) := Submodule.span ℚ (diagramRelations n ∪
      (fun w : ChordWord n => Finsupp.single w (1 : ℚ)) '' (S n))
    let q : ℕ → ℕ := fun m => Module.finrank ℚ (DiagramModule m ⧸ R m)
    have counts (m : ℕ) (hm : 2 ≤ m) : q m = p m := by
      apply Nat.le_antisymm
      · obtain ⟨v,hv⟩ := upper t a b c d ht ha hb hc hd m hm
        have hs : ∀ w ∈ S m, Finsupp.single w (1 : ℚ) ∈ R m :=
          fun w hw => Submodule.subset_span (Or.inr ⟨w,hw,rfl⟩)
        apply span_bound (S m) (R m) hs v
        intro w _
        apply canonical_span _ _ _ hv w
        · exact fun r h => Submodule.mem_sup_left (Submodule.subset_span (Or.inl h))
        · exact fun z h => Submodule.mem_sup_left (hs z h)
      · obtain ⟨F,hrot,hren,hkill,hfour,hfree⟩ := lower t a b c d ht ha hb hc hd m hm
        obtain ⟨L,hr,hs,hl⟩ := local_evaluations hm F hrot hren hkill hfour hfree
        exact eval_bound (S m) L hr hs hl
    intro n
    obtain ⟨B⟩ := structure_basis n
    rw [weights_rank, Module.finrank_eq_card_basis B, ← euler_count q n]
    unfold predictedCoefficient
    congr 1
    exact Finset.prod_congr rfl fun m hm => by rw [counts m (Finset.mem_Icc.mp hm).1]

end OMA.R_oeis_a007293_R1
