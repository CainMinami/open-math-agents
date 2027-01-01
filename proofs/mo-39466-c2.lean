import OMAStatements.S_mo_39466_c2
open OMA.S_mo_39466_c2 MvPolynomial
open scoped Classical
noncomputable section
variable {n k : ℕ} (c : Fin k → Fin n → ℂ)

private theorem simultaneous {ι R : Type} [Fintype ι] {S : ℕ → Finset R}
    (hm : Monotone S) (f : ι → R) (h : ∀ i, ∃ d, f i ∈ S d) :
    ∃ d, ∀ i, f i ∈ S d := by
  choose b hb using h
  exact ⟨Finset.univ.sup b, fun i => hm (Finset.le_sup (f := b) (Finset.mem_univ i)) (hb i)⟩

private theorem grows {R : Type} [CommRing R] {S : ℕ → Finset R}
    (h : ∀ d, grow (S d) ⊆ S (d+1)) : Monotone S := by
  exact monotone_nat_of_le_succ fun d _ hx => h d (Finset.mem_union_left _ hx)

private theorem combine {R : Type} [CommRing R] {S : ℕ → Finset R}
    (h : ∀ d, grow (S d) ⊆ S (d+1)) {x y : R}
    (hx : ∃ d, x ∈ S d) (hy : ∃ d, y ∈ S d) :
    (∃ d, x + y ∈ S d) ∧ (∃ d, x * y ∈ S d) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have u := grows h (le_max_left a b) ha
  have v := grows h (le_max_right a b) hb
  exact ⟨⟨max a b + 1, h _ (Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image₂.mpr ⟨x,u,y,v,rfl⟩)))⟩, ⟨max a b + 1, h _
    (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_image₂.mpr ⟨x,u,y,v,rfl⟩)))⟩⟩

private theorem pg : ∀ d, grow (polys c d) ⊆ polys c (d+1) := by
  intro d
  rw [polys]
  exact Finset.subset_union_left

private def fieldOf : Subfield ℂ where
  carrier := {z | ∃ d, Polynomial.C z ∈ polys c d}
  zero_mem' := ⟨0, by simp [polys]⟩
  one_mem' := ⟨0, by simp [polys]⟩
  add_mem' := by
    intro x y hx hy
    change ∃ d, Polynomial.C (x+y) ∈ polys c d
    rw [map_add]
    exact (combine (pg c) hx hy).1
  mul_mem' := by
    intro x y hx hy
    change ∃ d, Polynomial.C (x*y) ∈ polys c d
    rw [map_mul]
    exact (combine (pg c) hx hy).2
  neg_mem' := by
    rintro x ⟨d, hd⟩
    refine ⟨d+1, ?_⟩
    rw [polys]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hd, by simp⟩)
  inv_mem' := by
    rintro x ⟨d, hd⟩
    refine ⟨d+1, ?_⟩
    rw [polys]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hd, by simp⟩)

private theorem closedField : IsAlgClosed (fieldOf c) := by
  apply IsAlgClosed.of_exists_root
  intro p hmon hp
  let f := (fieldOf c).subtype
  have gen : ∃ d, p.map f ∈ polys c d := by
    clear hmon hp
    induction p using Polynomial.induction_on with
    | C a => rw [Polynomial.map_C]; exact a.property
    | add p q ih jh => rw [Polynomial.map_add]; exact (combine (pg c) ih jh).1
    | monomial m a ih =>
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X]
      exact (combine (pg c) ih ⟨0, by simp [polys]⟩).2
  obtain ⟨d, hd⟩ := gen
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (p.map f)
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hp).ne')
  have xm : x ∈ fieldOf c := by
    refine ⟨d+1, ?_⟩
    rw [polys]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hd, ?_⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Polynomial.map_ne_zero hp.ne_zero)).mpr hx), rfl⟩))
  refine ⟨⟨x,xm⟩, f.injective ?_⟩
  rw [← Polynomial.eval_map_apply, map_zero]
  exact hx

private theorem mg : ∀ d, grow (multipliers c d) ⊆ multipliers c (d+1) := by
  intro d
  rw [multipliers]
  exact Finset.subset_union_left

private theorem generated (p : MvPolynomial (Vars n) (fieldOf c)) :
    ∃ d, MvPolynomial.map (fieldOf c).subtype p ∈ multipliers c d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C]
    obtain ⟨d, hd⟩ := a.property
    refine ⟨d+1, ?_⟩
    rw [multipliers]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
      ⟨_,hd,Polynomial.eval_C⟩, rfl⟩)
  | add p q ih jh => rw [map_add]; exact (combine (mg c) ih jh).1
  | mul_X p i ih =>
    rw [map_mul, map_X]
    exact (combine (mg c) ih ⟨0, by simp [multipliers]⟩).2

private theorem dichotomy {K ι σ : Type} [Field K] [IsAlgClosed K] [Fintype ι] [Finite σ]
    (g : ι → MvPolynomial σ K) :
    (∃ y : σ → K, ∀ r, eval y (g r) = 0) ∨ (∃ w : ι → MvPolynomial σ K, ∑ r, w r * g r = 1) := by
  let I := Ideal.span (Set.range g)
  by_cases h : (zeroLocus K I).Nonempty
  · obtain ⟨y, hy⟩ := h
    refine Or.inl ⟨y, fun r => ?_⟩
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hy _ (Ideal.subset_span (Set.mem_range_self r))
  · have hr : (1 : MvPolynomial σ K) ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      exact mem_vanishingIdeal_iff.mpr fun y hy => (h ⟨y,hy⟩).elim
    obtain ⟨d, hd⟩ := hr
    rw [one_pow] at hd
    exact Or.inr (Ideal.mem_span_range_iff_exists_fun.mp hd)

private theorem search (a : Fin k → ℕ) (t : Bool) :
    ∃ d, (hits a c t d).Nonempty ∨ refutes a c t d := by
  let := closedField c
  let b : Fin k → Fin n → fieldOf c := fun j i => ⟨c j i, 0, by
    rw [polys]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩)))⟩
  let f := (fieldOf c).subtype
  rcases dichotomy (rows a b t) with ⟨y,hy⟩ | ⟨w, hw⟩
  · let x := fun i => f (y (.inl i))
    have hx : solves a c t x := by
      constructor
      · intro j
        have e := congrArg f (hy (.inl j))
        simpa [rows, map_sum, x, f, b] using e
      · intro ht i hi
        have e := congrArg f (hy (.inr i))
        change f (y (.inl i)) = 0 at hi
        simp [rows, ht, hi] at e
    obtain ⟨d,hd⟩ := simultaneous (grows (pg c)) (fun i => Polynomial.C (x i))
      (fun i => (y (.inl i)).property)
    refine ⟨d, Or.inl ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hx⟩⟩⟩
    exact fun i => Finset.mem_image.mpr ⟨_,hd i,Polynomial.eval_C⟩
  · let F := MvPolynomial.map (σ := Vars n) f
    have he : ∀ r, F (rows a b t r) = rows a c t r := by
      rintro (j|i)
      · simp [F, rows, map_sum, f, b]
      · cases t <;> simp [F, rows]
    obtain ⟨d,hd⟩ := simultaneous (grows (mg c)) (fun r => F (w r)) (fun r => generated c (w r))
    refine ⟨d, Or.inr ⟨_, Fintype.mem_piFinset.mpr hd, ?_⟩⟩
    simpa only [map_sum, map_mul, he, map_one] using congrArg F hw

private theorem sound (a : Fin k → ℕ) (t : Bool) (d : ℕ) :
    refutes a c t d → ¬ ∃ x, solves a c t x := by
  rintro ⟨w,_,hw⟩ ⟨x,hx,ht⟩
  let y : Vars n → ℂ := Sum.elim x (fun i => (x i)⁻¹)
  have hz : ∀ r, eval y (rows a c t r) = 0 := by
    rintro (j|i)
    · simpa [rows, map_sum, y] using hx j
    · cases t with
      | false => simp [rows]
      | true => simp [rows,y,mul_inv_cancel₀ (ht rfl i)]
  have e := congrArg (eval y) hw
  simp [map_sum, hz] at e

private theorem fibers (a : Fin k → ℕ) (t : Bool) (j : Fin k) (i : Fin n)
    (ha : 0 < a j) (hc : c j i ≠ 0) (y x : Fin n → ℂ) :
    x ∈ fiber a c t j i y ↔ solves a c t x ∧ ∀ l, l ≠ i → x l = y l := by
  unfold fiber
  dsimp only
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z,_,rfl⟩,hx⟩
    exact ⟨hx,fun l hl => Function.update_of_ne hl _ _⟩
  · rintro ⟨hx,hy⟩
    refine ⟨⟨x i, ?_, ?_⟩,hx⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero ha _)]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, eq_div_iff hc]
      have e := hx.1 j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
      rw [mul_comm, eq_neg_iff_add_eq_zero]
      convert e using 2
      exact Finset.sum_congr rfl fun l hl => by rw [hy l (Finset.mem_erase.mp hl).1]
    · funext l
      by_cases h : l = i
      · subst l; simp
      · exact (Function.update_of_ne h _ _).trans (hy l h).symm

theorem OMA.solution : type_of% @OMA.S_mo_39466_c2.main := by
  intro n k _ a c t
  refine ⟨?_, search c a t, fun _ _ h => (Finset.mem_filter.mp h).2, sound c a t⟩
  intro j i ha hc
  have hf := fibers c a t j i ha hc
  refine ⟨hf, ?_, ?_⟩
  · obtain ⟨d, h⟩ := search c a t
    refine ⟨d, h.imp_left ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨hg,hs⟩ := Finset.mem_filter.mp hx
    refine ⟨x, Finset.mem_biUnion.mpr ⟨Function.update x i 0, Fintype.mem_piFinset.mpr ?_,
      (hf _ x).mpr ⟨hs, fun l hl => (Function.update_of_ne hl _ _).symm⟩⟩⟩
    intro l
    by_cases hli : l = i
    · subst l; simp
    · rw [if_neg hli, Function.update_of_ne hli]
      exact Fintype.mem_piFinset.mp hg l
  · intro d x hx
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hx
    exact ((hf y x).mp hy).1
