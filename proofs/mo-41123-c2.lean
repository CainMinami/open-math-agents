import OMAStatements.S_mo_41123_c2

open Finset MvPolynomial Module OMA.S_mo_41123_c2

namespace KernelBound

noncomputable section
variable {α ι K : Type} [Field K] (u : Option α → K) (r : ℕ)

private def roots (A : Finset α) : Polynomial K :=
  ∏ x ∈ A, (Polynomial.X - Polynomial.C (u (some x)))

private lemma deg (A : Finset α) : (roots u A).natDegree = A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [roots]
  | @insert a A ha ih =>
    unfold roots at *
    rw [prod_insert ha, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
      (prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, ih, card_insert_of_notMem ha, add_comm]

private def point (A : Finset α) (i : Fin (r+1)) : K := (roots u A).coeff i.val

private def formAt (x : Option α) : MvPolynomial (Fin (r+1)) K :=
  ∑ i, C (u x ^ i.val) * X i

private lemma formHom (x : Option α) : (formAt u r x).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

private lemma formEval (hu : Function.Injective u) (A : Finset α) (hA : A.card ≤ r)
    (x : Option α) : eval (point u r A) (formAt u r x) = 0 ↔ ∃ a ∈ A, x = some a := by
  classical
  have he : eval (point u r A) (formAt u r x) = (roots u A).eval (u x) := by
    rw [Polynomial.eval_eq_sum_range' (n := r+1) (by rw [deg]; omega),
      ← Fin.sum_univ_eq_sum_range]
    simp only [formAt, map_sum, map_mul, eval_C, eval_X, point]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  simp [roots, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hu.eq_iff]

private def space (E : ι → Finset α) (S : Finset α) (k : ℕ) :
    Submodule K (MvPolynomial (Fin (r+1)) K) where
  carrier := {p | p.IsHomogeneous k ∧ ∀ i, (E i).Nonempty → E i ⊆ S →
    eval (point u r (E i)) p = 0}
  zero_mem' := ⟨isHomogeneous_zero _ _ _, by simp⟩
  add_mem' := by
    rintro p q ⟨hp, vp⟩ ⟨hq, vq⟩
    exact ⟨hp.add hq, fun i hi hs => by rw [map_add, vp i hi hs, vq i hi hs, zero_add]⟩
  smul_mem' := by
    rintro c p ⟨hp, vp⟩
    simp only [Set.mem_ofPred_eq, MvPolynomial.smul_eq_C_mul]
    exact ⟨hp.C_mul c, fun i hi hs => by rw [map_mul, vp i hi hs, mul_zero]⟩

variable (E : ι → Finset α)

private lemma dim (S : Finset α) (k : ℕ) :
    FiniteDimensional K (space u r E S k) ∧
    finrank K (space u r E S k) ≤ (r+1).multichoose k := by
  let e := Sym.equivNatSum (Fin (r+1)) k
  let f : space u r E S k →ₗ[K] (Sym (Fin (r+1)) k → K) :=
    LinearMap.pi fun i => (lcoeff K (e i).val).comp (space u r E S k).subtype
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    by_cases hd : d.degree = k
    · obtain ⟨i, hi⟩ := e.surjective ⟨d, hd⟩
      have hh : coeff (e i).val p.val = coeff (e i).val q.val := congrFun h i
      rwa [hi] at hh
    · rw [p.property.1.coeff_eq_zero hd, q.property.1.coeff_eq_zero hd]
  refine ⟨Module.Finite.of_injective f hf, ?_⟩
  simpa only [Module.finrank_pi, Sym.card_sym_eq_multichoose, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hf

private def budget (S : Finset α) := ∑ k ∈ range r, finrank K (space u r E S k)

private lemma start : budget u r E ∅ ≤ r.centralBinom := by
  unfold budget
  apply le_trans (sum_le_sum fun k _ => (dim u r E ∅ k).2)
  cases r with
  | zero => simp
  | succ n =>
    rw [Nat.sum_range_multichoose, show n + (n+1+1) = 2 * (n+1) by omega]
    exact Nat.choose_le_centralBinom _ _

/- Each missing pair gives a separating polynomial in every degree from
the size of one old trace upwards. The extra factor pads the degree
without introducing any roots at the vertex labels. -/
private lemma decrease [DecidableEq α] (hu : Function.Injective u) (hc : Clique r E)
    (S T : Finset α) (hst : S ⊆ T) (i j : ι) (hne : i ≠ j) (hi : E i ⊆ T)
    (miss : ∀ x ∈ S, x ∈ E i → x ∉ E j) :
    budget u r E T + (E j \ S).card ≤ budget u r E S := by
  let B := E j ∩ S
  have hb : B.card ≤ r := (card_le_card inter_subset_left).trans (hc.1 j)
  have step (k : ℕ) : finrank K (space u r E T k) + 1 ≤
      finrank K (space u r E S k) + (if k < B.card then 1 else 0) := by
    have le : space u r E T k ≤ space u r E S k :=
      fun _ hp => ⟨hp.1, fun a ha h => hp.2 a ha (h.trans hst)⟩
    have := (dim u r E S k).1
    split
    · exact Nat.add_le_add_right (Submodule.finrank_mono le) _
    next hk =>
      rw [add_zero]
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_not_ge le ?_
      intro rev
      let p := (∏ x ∈ B, formAt u r (some x)) * formAt u r none ^ (k - B.card)
      have hp : p ∈ space u r E S k := by
        constructor
        · have hprod := IsHomogeneous.prod B (fun x => formAt u r (some x))
            (fun _ => 1) (fun x _ => formHom u r (some x))
          have hh := hprod.mul ((formHom u r none).pow (k - B.card))
          simp only [sum_const, smul_eq_mul, mul_one, one_mul,
            Nat.add_sub_of_le (Nat.le_of_not_gt hk)] at hh
          exact hh
        · intro a ha hs
          obtain ⟨x, hx, hj⟩ : ∃ x ∈ E a, x ∈ E j := by
            by_cases e : a = j
            · obtain ⟨x, hx⟩ := ha
              exact ⟨x, hx, e ▸ hx⟩
            exact hc.2 a j e
          unfold p
          rw [map_mul, map_prod, prod_eq_zero (mem_inter.mpr ⟨hj, hs hx⟩)
            ((formEval u r hu _ (hc.1 a) (some x)).2 ⟨x, hx, rfl⟩), zero_mul]
      obtain ⟨x, hx, _⟩ := hc.2 i j hne
      have hz := (rev hp).2 i ⟨x, hx⟩ hi
      unfold p at hz
      rw [map_mul, map_prod, map_pow] at hz
      apply (mul_ne_zero (prod_ne_zero_iff.mpr ?_) (pow_ne_zero _ ?_)) hz
      · intro y hy he
        obtain ⟨z, hz', eq⟩ := (formEval u r hu _ (hc.1 i) (some y)).1 he
        obtain rfl := Option.some.inj eq
        exact miss y (mem_inter.mp hy).2 hz' (mem_inter.mp hy).1
      · simp [formEval u r hu _ (hc.1 i)]
  have sumStep := sum_le_sum (s := range r) fun k _ => step k
  have hfilter : (range r).filter (fun k => k < B.card) = range B.card := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  simp only [sum_add_distrib, sum_boole, hfilter, sum_const, card_range, smul_eq_mul,
    mul_one, Nat.cast_id] at sumStep
  have hj := card_sdiff_add_card_inter (E j) S
  have hj' := hc.1 j
  unfold budget
  unfold B at sumStep
  omega

private theorem upperAux (hu : Function.Injective u) (hc : Clique r E) :
    ∃ S, Kernel E S ∧ S.card ≤ 2 * r.centralBinom := by
  classical
  let P := fun n => ∃ S : Finset α, budget u r E S = n ∧ S.card + 2*n ≤ 2*r.centralBinom
  have ex : ∃ n, P n := ⟨_, ∅, rfl, by simpa using Nat.mul_le_mul_left 2 (start u r E)⟩
  obtain ⟨S, he, hs⟩ := Nat.find_spec ex
  refine ⟨S, ?_, by omega⟩
  intro i j hij
  by_contra! miss
  let T := S ∪ (E i ∪ E j)
  have st : S ⊆ T := subset_union_left
  have it : E i ⊆ T := subset_union_left.trans subset_union_right
  have jt : E j ⊆ T := subset_union_right.trans subset_union_right
  have dj := decrease u r E hu hc S T st i j hij it miss
  have di := decrease u r E hu hc S T st j i hij.symm jt
    (fun x hx hj hi => miss x hx hi hj)
  obtain ⟨x, xi, xj⟩ := hc.2 i j hij
  have pos : 0 < (E j \ S).card := card_pos.mpr
    ⟨x, mem_sdiff.mpr ⟨xj, fun hx => miss x hx xi xj⟩⟩
  have ct : T.card ≤ S.card + ((E i \ S).card + (E j \ S).card) := by
    have et : T = S ∪ ((E i \ S) ∪ (E j \ S)) := by
      ext y
      simp only [T, mem_union, mem_sdiff]
      tauto
    rw [et]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  exact Nat.find_min ex (show budget u r E T < Nat.find ex by omega) ⟨T, rfl, by omega⟩

private theorem upper (hc : Clique r E) :
    ∃ S, Kernel E S ∧ S.card ≤ 2 * r.centralBinom := by
  let R := MvPolynomial (Option α) ℚ
  let F := FractionRing R
  exact upperAux (fun x => algebraMap R F (X x)) r E
    ((IsFractionRing.injective R F).comp X_injective) hc

private lemma growth (n : ℕ) : (n+1).centralBinom ≤ 4 * n.centralBinom := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [Nat.succ_mul_centralBinom_succ, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/- For each n-subset A of a 2n-set, use A on the left and its complement
on the right. The two sides have separate hubs. A matching pair shares
only its own marker, and off-diagonal pairs meet on the ground set. -/
private theorem lower (n : ℕ) :
    ∃ (α ι : Type) (E : ι → Finset α), Clique (n+2) E ∧
      ∀ S, Kernel E S → (n+2).centralBinom ≤ 16 * S.card := by
  let V := Fin (2*n)
  let U : Finset V := univ
  let L := U.powersetCard n
  let W := V ⊕ (Bool ⊕ Finset V)
  let mark : Finset V → W := fun A => .inr (.inr A)
  let hub : Bool → W := fun b => .inr (.inl b)
  let base : V → W := Sum.inl
  let D : Bool × ↥L → Finset V := fun (b, A) => if b then U \ A.val else A.val
  let E : Bool × ↥L → Finset W := fun p =>
    insert (mark p.2.val) (insert (hub p.1) ((D p).image base))
  have sz (A : ↥L) : A.val.card = n := (mem_powersetCard.mp A.property).2
  have cross (A B : ↥L) : ∃ x, x ∈ E (false, A) ∧ x ∈ E (true, B) := by
    by_cases eq : A.val = B.val
    · exact ⟨mark A.val, mem_insert_self .., by rw [eq]; exact mem_insert_self ..⟩
    have ns : ¬ A.val ⊆ B.val := fun h => eq (eq_of_subset_of_card_le h (by rw [sz, sz]))
    obtain ⟨x, ha, hb⟩ := not_subset.mp ns
    exact ⟨base x, mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ ha)),
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _
        (show x ∈ U \ B.val from mem_sdiff.mpr ⟨mem_univ _, hb⟩)))⟩
  refine ⟨W, Bool × ↥L, E, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b,A⟩
    have hd : (D (b,A)).card = n := by
      cases b
      · exact sz A
      · change (U \ A.val).card = n
        rw [card_sdiff_of_subset (mem_powersetCard.mp A.property).1, sz]
        simp only [U, V, card_univ, Fintype.card_fin]
        omega
    exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans hd.le))))
  · rintro ⟨b,A⟩ ⟨c,B⟩ _
    by_cases h : b = c
    · subst c
      exact ⟨hub b, mem_insert_of_mem (mem_insert_self ..),
        mem_insert_of_mem (mem_insert_self ..)⟩
    cases b <;> cases c
    · contradiction
    · exact cross A B
    · obtain ⟨x, hx, hy⟩ := cross B A
      exact ⟨x, hy, hx⟩
    · contradiction
  · intro S hs
    have sub : L.image mark ⊆ S := by
      intro y hy
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hy
      let a : ↥L := ⟨A,hA⟩
      obtain ⟨x, hx, hl, hr⟩ := hs (false,a) (true,a) (by simp)
      have eq : x = mark A := by
        rcases mem_insert.mp hl with e | hl
        · exact e
        rcases mem_insert.mp hr with e | hr
        · exact e
        rcases mem_insert.mp hl with l | l
        · rcases mem_insert.mp hr with h | h
          · cases l.symm.trans h
          · obtain ⟨z, _, hz⟩ := mem_image.mp h
            cases hz.trans l
        obtain ⟨y, hy, hyx⟩ := mem_image.mp l
        rcases mem_insert.mp hr with h | h
        · cases hyx.trans h
        obtain ⟨z, hz, hzx⟩ := mem_image.mp h
        have yz : y = z := Sum.inl.inj (hyx.trans hzx.symm)
        subst z
        exact ((mem_sdiff.mp (show y ∈ U \ A from hz)).2 hy).elim
      exact eq ▸ hx
    have inj : Function.Injective mark := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
    have h := card_le_card sub
    rw [card_image_of_injective _ inj] at h
    have hn : n.centralBinom ≤ S.card := by
      simpa [L, U, V, card_powersetCard, Nat.centralBinom] using h
    have := growth n
    have hstep : (n+2).centralBinom ≤ 4 * (n+1).centralBinom := growth (n+1)
    omega

end
end KernelBound

theorem OMA.solution : type_of% @OMA.S_mo_41123_c2.main := by
  refine ⟨fun r _ _ E hc => KernelBound.upper r E hc, ?_⟩
  intro r hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n+2 := ⟨r-2, by omega⟩
  exact KernelBound.lower n
