import OMAStatements.S_mo_239959_c2

open Finset OMA.S_mo_239959_c2
namespace CubeCount

variable {X I : Type} [DecidableEq X] [Fintype I]
variable (F : I → Finset X) (C : Finset X) (q : ℝ)

private lemma in_support (i : I) : F i ⊆ supportOf F :=
  fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, hx⟩

private lemma collisions :
    (∑ i, ∑ j, ((F i ∩ F j).card : ℝ)) / (Fintype.card I : ℝ) ^ 2 =
      ∑ x ∈ supportOf F, hit F x ^ 2 := by
  let a := fun (i : I) (x : X) => if x ∈ F i then (1 : ℝ) else 0
  have h (i j : I) : ((F i ∩ F j).card : ℝ) =
      ∑ x ∈ supportOf F, a i x * a j x := by
    calc
      _ = ∑ _x ∈ F i ∩ F j, (1 : ℝ) := by simp
      _ = ∑ x ∈ supportOf F, if x ∈ F i ∩ F j then (1 : ℝ) else 0 := by
        rw [sum_ite_mem, inter_eq_right.mpr (inter_subset_left.trans (in_support F i))]
      _ = _ := by
        apply sum_congr rfl
        intro x _
        by_cases hi : x ∈ F i <;> simp [a, hi]
  simp_rw [h, hit, div_pow]
  rw [← sum_div]
  congr 1
  calc
    _ = ∑ i, ∑ x ∈ supportOf F, ∑ j, a i x * a j x := by
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ x ∈ supportOf F, ∑ i, ∑ j, a i x * a j x := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [sq, sum_mul]
      simp_rw [mul_sum]
      rfl

omit [DecidableEq X] in
private lemma invert (U : Finset X) (d : ℕ) :
    (∑ S ∈ U.powerset, weight d q S.card) =
      if ((d - U.card : ℕ) : ℝ) < q then 1 else 0 := by
  rw [sum_powerset]
  have block (j : ℕ) : (∑ S ∈ powersetCard j U, weight d q S.card) =
      (U.card.choose j : ℝ) * weight d q j := by
    rw [sum_congr rfl (g := fun _ => weight d q j)
      (fun _ h => congrArg (weight d q) (mem_powersetCard.mp h).2)]
    simp [card_powersetCard]
  simp_rw [block]
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, weight.eq_1 d q U.card,
    sum_attach (range U.card) (fun j => (U.card.choose j : ℝ) * weight d q j)]
  ring

private lemma covered_sub {k : ℕ} (f : Fin k → I) :
    covered F C f ⊆ C ∩ supportOf F := by
  intro x hx
  obtain ⟨hc, hu⟩ := mem_inter.mp hx
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hu
  exact mem_inter.mpr ⟨hc, in_support F (f j) hj⟩

private lemma expand_indicator {k : ℕ} (f : Fin k → I) :
    let D := C ∩ supportOf F
    (if ((covered F C f).card : ℝ) < q then (1 : ℝ) else 0) =
      ∑ S ∈ D.powerset, weight D.card q S.card *
        ∏ j, if Disjoint S (F (f j)) then (1 : ℝ) else 0 := by
  intro D
  let U := D \ covered F C f
  have sub : covered F C f ⊆ D := covered_sub F C f
  have hcard : D.card - U.card = (covered F C f).card := by
    unfold U
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have h := invert q U D.card
  rw [hcard] at h
  rw [← h]
  have hp : U.powerset ⊆ D.powerset :=
    fun _ hs => mem_powerset.mpr ((mem_powerset.mp hs).trans sdiff_subset)
  rw [← inter_eq_right.mpr hp, ← sum_ite_mem]
  apply sum_congr rfl
  intro S hs
  have hsd := mem_powerset.mp hs
  have iffS : S ∈ U.powerset ↔ ∀ j ∈ (univ : Finset (Fin k)), Disjoint S (F (f j)) := by
    rw [mem_powerset]
    constructor
    · intro hu j _
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (hu hx)).2 (mem_inter.mpr
        ⟨(mem_inter.mp (hsd hx)).1, mem_biUnion.mpr ⟨j, mem_univ _, hy⟩⟩)
    · intro ha x hx
      refine mem_sdiff.mpr ⟨hsd hx, ?_⟩
      intro hy
      obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp (mem_inter.mp hy).2
      exact disjoint_left.mp (ha j hj) hx hjx
  rw [prod_ite_zero, prod_const_one]
  by_cases hmem : S ∈ U.powerset
  · rw [if_pos hmem, if_pos (iffS.mp hmem), mul_one]
  · rw [if_neg hmem, if_neg (mt iffS.mpr hmem), mul_zero]

private lemma tail (k : ℕ) :
    tailProb F C q k = failureFormula F (C ∩ supportOf F) q k := by
  unfold tailProb failureFormula
  simp_rw [expand_indicator F C q]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum, ← Fintype.prod_sum
    (κ := fun _ : Fin k => I)
    (fun _ i => if Disjoint S (F i) then (1 : ℝ) else 0)]
  rw [prod_const, card_univ, Fintype.card_fin, avoid, div_pow, mul_div_assoc]

variable [Nonempty I]

private lemma avoid_lt (S : Finset X) (hS : S ⊆ supportOf F) (hne : S ≠ ∅) :
    avoid F S < 1 := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hS hx)
  have h : ¬Disjoint S (F i) := fun hd => disjoint_left.mp hd hx hi
  unfold avoid
  rw [div_lt_one (by positivity : (0 : ℝ) < Fintype.card I)]
  calc
    _ < ∑ _j : I, (1 : ℝ) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
      · split <;> simp
      · simp [h]
    _ = _ := by simp

private lemma mean (hq : q ≤ ((C ∩ supportOf F).card : ℝ)) :
    HasSum (tailProb F C q) (meanFormula F (C ∩ supportOf F) q) := by
  let D := C ∩ supportOf F
  have hw : weight D.card q 0 = 0 := by
    rw [weight.eq_1]
    simp [not_lt.mpr (show q ≤ (D.card : ℝ) from hq)]
  have heq : tailProb F C q = fun k =>
      ∑ S ∈ D.powerset.erase ∅, weight D.card q S.card * avoid F S ^ k := by
    funext k
    rw [tail, failureFormula]
    symm
    apply sum_subset (erase_subset _ _)
    intro S hS hn
    have : S = ∅ := by
      by_contra hs
      exact hn (mem_erase.mpr ⟨hs, hS⟩)
    subst S
    rw [card_empty, hw, zero_mul]
  rw [heq]
  unfold meanFormula
  apply hasSum_sum
  intro S hs
  obtain ⟨hn, hsub⟩ := mem_erase.mp hs
  have hlt := avoid_lt F S ((mem_powerset.mp hsub).trans inter_subset_right) hn
  have hpos : 0 ≤ avoid F S := by
    unfold avoid
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    split <;> simp
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one hpos hlt).mul_left _

private lemma all_fail (k : ℕ)
    (h : ∀ f : Fin k → I, ((covered F C f).card : ℝ) < q) :
    tailProb F C q k = 1 := by
  unfold tailProb
  simp only [if_pos (h _), sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact div_self (by positivity)

private lemma possible (k : ℕ) :
    failureFormula F (C ∩ supportOf F) q k < 1 ↔
      ∃ f : Fin k → I, q ≤ ((covered F C f).card : ℝ) := by
  rw [← tail]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact (ne_of_lt h) (all_fail F C q k hn)
  · rintro ⟨f, hf⟩
    unfold tailProb
    rw [div_lt_one (by positivity : (0 : ℝ) < (Fintype.card I : ℝ) ^ k)]
    calc
      _ < ∑ _g : Fin k → I, (1 : ℝ) := by
        refine sum_lt_sum (fun g _ => ?_) ⟨f, mem_univ _, ?_⟩
        · split <;> simp
        · simp [not_lt.mpr hf]
      _ = _ := by simp

private lemma minimum_count (hq : q ≤ ((C ∩ supportOf F).card : ℝ)) :
    let m := minimumFormula F (C ∩ supportOf F) q
    IsLeast {k : ℕ | ∃ f : Fin k → I, q ≤ ((covered F C f).card : ℝ)} m ∧
    m ≤ Fintype.card I := by
  intro m
  let A := {k : ℕ | k ≤ Fintype.card I ∧ failureFormula F (C ∩ supportOf F) q k < 1}
  have ha : Fintype.card I ∈ A := by
    refine ⟨le_rfl, (possible F C q _).mpr ⟨(Fintype.equivFin I).symm, ?_⟩⟩
    have he : covered F C (Fintype.equivFin I).symm = C ∩ supportOf F := by
      ext x
      simp only [covered, supportOf, mem_inter, mem_biUnion, mem_univ, true_and]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨_, hj⟩
      · rintro ⟨i, hi⟩
        exact ⟨Fintype.equivFin I i, by simpa using hi⟩
    rwa [he]
  have hm : m ∈ A := Nat.sInf_mem (show A.Nonempty from ⟨_, ha⟩)
  refine ⟨⟨(possible F C q m).mp hm.2, ?_⟩, hm.1⟩
  intro k hk
  rcases le_total k (Fintype.card I) with h | h
  · exact Nat.sInf_le (show k ∈ A from ⟨h, (possible F C q k).mpr hk⟩)
  · exact hm.1.trans h

private lemma mean_bound {m : ℕ} {e : ℝ} (hs : HasSum (tailProb F C q) e)
    (hl : IsLeast {k : ℕ | ∃ f : Fin k → I, q ≤ ((covered F C f).card : ℝ)} m) :
    (m : ℝ) ≤ e := by
  have hnonneg (k : ℕ) : 0 ≤ tailProb F C q k := by
    unfold tailProb
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro f _
    split <;> simp
  calc
    (m : ℝ) = ∑ _k ∈ range m, (1 : ℝ) := by simp
    _ = ∑ k ∈ range m, tailProb F C q k := by
      apply sum_congr rfl
      intro k hk
      apply Eq.symm
      apply all_fail
      intro f
      exact lt_of_not_ge fun hf => (not_le.mpr (mem_range.mp hk)) (hl.2 ⟨f, hf⟩)
    _ ≤ e := by
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun k _ => hnonneg k)

private lemma identity_available (n : ℕ) (b : ℝ) (hb : 1 ≤ b) :
    (matrices n b).Nonempty := by
  have hb' : (1 : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by simpa using hb)
  refine ⟨1, mem_filter.mpr ⟨?_, by simp⟩⟩
  refine mem_image.mpr ⟨fun i j => (1 : Matrix (Fin n) (Fin n) ℤ) i j, ?_, rfl⟩
  rw [mem_Icc]
  constructor <;> intro i j <;> simp only [Matrix.one_apply] <;> split <;> omega

private lemma cube_size (n : ℕ) (a : ℝ) :
    ((cube n a).card : ℝ) = ((⌊a⌋ + 1).toNat : ℝ) ^ n := by
  simp [cube, Pi.card_Icc, Int.card_Icc]

private lemma copy_size {n : ℕ} {c ε : ℝ} (i : ↥(matrices n (c + ε))) :
    (copies n c ε i).card = (cube n (c - ε)).card := by
  have hd : |i.val.det| = 1 := (mem_filter.mp i.property).2
  apply card_image_of_injective
  intro x y hxy
  have heq := congrArg (fun v => i.val.adjugate.mulVec v) hxy
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at heq
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hd with h | h <;> simpa [h] using heq

private lemma volume {n k : ℕ} {c ε : ℝ} (f : Fin k → ↥(matrices n (c + ε))) :
    (covered (copies n c ε) (cube n c) f).card ≤ k * (cube n (c - ε)).card := by
  unfold covered
  refine (card_le_card inter_subset_right).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j : Fin k, (cube n (c - ε)).card := by
      exact sum_le_sum fun j _ => (copy_size (c := c) (ε := ε) (f j)).le
    _ = _ := by simp

end CubeCount

open CubeCount

theorem OMA.solution : type_of% @OMA.S_mo_239959_c2.main := by
  intro n c ε α _hn _hc _hε _hα hb M F C D q m
  have hM : M.Nonempty := identity_available n _ hb
  have : Nonempty ↥M := hM.to_subtype
  refine ⟨hM, fun i => copy_size (c := c) (ε := ε) i, ?_, tail F C q, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using collisions F
  · intro h
    have hf (k : ℕ) (f : Fin k → ↥M) : ((covered F C f).card : ℝ) < q :=
      lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (covered_sub F C f))) h
    refine ⟨fun k => all_fail F C q k (hf k), ?_⟩
    rintro ⟨k, f, hs⟩
    exact not_lt.mpr hs (hf k f)
  · intro h
    obtain ⟨hl, hu⟩ := minimum_count F C q h
    have hs := mean F C q h
    refine ⟨hs, hl, ?_, mean_bound F C q hs hl, ?_⟩
    · simpa only [Fintype.card_coe] using hu
    · obtain ⟨f, hf⟩ := hl.1
      rw [← cube_size, ← cube_size]
      apply le_trans hf
      exact_mod_cast volume (n := n) (c := c) (ε := ε) f
