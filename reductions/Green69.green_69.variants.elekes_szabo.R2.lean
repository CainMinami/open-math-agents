import FormalConjectures.GreensOpenProblems.«69»

/-! Ordered systems, paired triples and a cubic pencil. -/
-- Reduction Green69.green_69.variants.elekes_szabo.R2 of Elekes–Szabó conjecture.
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R2

open Green69 MvPolynomial SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Finset

/-- Geometric extraction. The scale n need only exceed the requested
    threshold. Each vertex link is a monotone matching, of either sign.
    Compare Sections 5 and 6 of hexagon:2612.01655v1. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∃ N : ℕ,
    ∀ A : Finset (ℝ × ℝ), N < #A → AtMostOnLine 3 A →
    c * (#A : ℝ)^2 ≤ (tripleLines A).ncard →
    ∃ n : ℕ, M < n ∧ ∃ P : Fin 3 → Fin n → ℝ × ℝ,
      (∀ i x, P i x ∈ A) ∧ (∀ i x j y, P i x = P j y → i = j ∧ x = y) ∧
      ∃ T : Finset (Fin n × Fin n × Fin n),
        let mono := fun R : Fin n → Fin n → Prop =>
          (∀ i j k l, R i j → R k l → i < k → j < l) ∨
          (∀ i j k l, R i j → R k l → i < k → l < j)
        d * (n:ℝ)^2 ≤ #T ∧ ExplicitDisjoint T ∧
        (∀ a, mono (fun b c => (a,b,c) ∈ T)) ∧
        (∀ b, mono (fun a c => (a,b,c) ∈ T)) ∧
        (∀ c, mono (fun a b => (a,b,c) ∈ T)) ∧
        ∀ a b c, (a,b,c) ∈ T → P 2 c ∈ line[ℝ,P 0 a,P 1 b]

/-- Pure combinatorics. Pack many corners on consistently paired labels.
    The block argument of Solymosi (arXiv:2206.00889, Lemma 8) suggests
    first obtaining bounded pair distances. One can then select disjoint
    pairs in each part by coloring the bounded-degree pair graphs. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ e : ℝ, 0 < e ∧ ∀ K : ℕ, ∃ M : ℕ,
    ∀ n : ℕ, M < n → ∀ T : Finset (Fin n × Fin n × Fin n),
        let mono := fun R : Fin n → Fin n → Prop =>
          (∀ i j k l, R i j → R k l → i < k → j < l) ∨
          (∀ i j k l, R i j → R k l → i < k → l < j)
        d * (n:ℝ)^2 ≤ #T → ExplicitDisjoint T →
        (∀ a, mono (fun b c => (a,b,c) ∈ T)) →
        (∀ b, mono (fun a c => (a,b,c) ∈ T)) →
        (∀ c, mono (fun a b => (a,b,c) ∈ T)) →
        ∃ s : ℕ, K < s ∧ ∃ q : Fin 3 → Fin s → Bool → Fin n,
          (∀ i x b y t, q i x b = q i y t → x = y ∧ b = t) ∧
          ∃ U : Finset (Fin s × Fin s × Fin s), e * (s:ℝ)^2 ≤ #U ∧ ExplicitDisjoint U ∧
          ∀ a b c, (a,b,c) ∈ U →
            (q 0 a true, q 1 b false, q 2 c false) ∈ T ∧
            (q 0 a false, q 1 b true, q 2 c false) ∈ T ∧
            (q 0 a false, q 1 b false, q 2 c true) ∈ T

lemma corner_exists (d : ℝ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ T : Finset (Fin n × Fin n × Fin n),
      ExplicitDisjoint T → d * (n:ℝ)^2 ≤ #T →
      ∃ a a' b b' c c', (a',b,c) ∈ T ∧ (a,b',c) ∈ T ∧ (a,b,c') ∈ T ∧
        a ≠ a' ∧ b ≠ b' ∧ c ≠ c' := by
  let δ := triangleRemovalBound (d/9)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (1/δ)
  refine ⟨N,?_⟩
  intro n hn T ht hsize
  by_contra! hcon
  have hnacc : NoAccidental T := by
    constructor
    intro a a' b b' c c' ha hb hc
    by_cases h : a = a'
    · exact Or.inl h
    by_cases g : b = b'
    · exact Or.inr (Or.inl g)
    exact Or.inr (Or.inr (hcon a a' b b' c c' ha hb hc h g))
  have hfar : (TripartiteFromTriangles.graph T).FarFromTriangleFree (d/9) := by
    apply farFromTriangleFree
    simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_add]
    linarith only [hsize]
  have hlo := hfar.le_card_cliqueFinset
  rw [card_triangles] at hlo
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at hlo
  have hbound : #T ≤ n^2 := by
    have h := Finset.card_le_card_of_injOn (fun x : Fin n × Fin n × Fin n => (x.1,x.2.1))
      (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [sq]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
    apply h
    rintro ⟨a,b,c⟩ hx ⟨a',b',c'⟩ hy he
    change (a,b) = (a',b') at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [ht.inj₂ hx hy]
  have hlt : 1 < (n:ℝ)*δ := (div_lt_iff₀ hδ).mp
    (hN.trans_lt (by exact_mod_cast hn))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhi : (#T : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hbound
  change δ * _ ≤ _ at hlo
  nlinarith [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hn')]

/-- A nonzero polynomial of degree at most one vanishing on the line through two distinct points. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/Green69.green_69.variants.elekes_szabo.R1.lean (via LTS Wiki)
lemma exists_linear_form {x y : ℝ × ℝ} (hxy : x ≠ y) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
      ∀ z ∈ line[ℝ, x, y], eval ![z.1, z.2] F = 0 := by
  refine ⟨C (y.2 - x.2) * (X 0 - C x.1) - C (y.1 - x.1) * (X 1 - C x.2), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (eval ![x.1 + 1, x.2]) h
    have h2 := congrArg (eval ![x.1, x.2 + 1]) h
    simp at h1 h2
    apply hxy
    ext <;> linarith
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_X _).le
      · simp
  · intro z hz
    rw [← vsub_vadd z x, vadd_left_mem_affineSpan_pair] at hz
    obtain ⟨r, hr⟩ := hz
    have h1 : r * (y.1 - x.1) = z.1 - x.1 := by simpa using congrArg Prod.fst hr
    have h2 : r * (y.2 - x.2) = z.2 - x.2 := by simpa using congrArg Prod.snd hr
    simp
    linear_combination (-(y.2 - x.2)) * h1 + (y.1 - x.1) * h2

/-- The line through two distinct points of a line is that line. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/Green69.green_69.variants.elekes_szabo.R1.lean (via LTS Wiki)
lemma line_eq_of_mem {x y p q : ℝ × ℝ} (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y])
    (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, x, y] := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s • (y - x) = p - x := by
    have := hp
    rw [← vsub_vadd p x, vadd_left_mem_affineSpan_pair] at this
    simpa using this
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t • (y - x) = q - x := by
    have := hq
    rw [← vsub_vadd q x, vadd_left_mem_affineSpan_pair] at this
    simpa using this
  have hst : t - s ≠ 0 := by
    intro h
    apply hpq
    have hst' : s = t := by linarith
    subst hst'
    exact sub_left_injective (hs.symm.trans ht)
  have hqp : q - p = (t - s) • (y - x) := by
    rw [sub_smul, hs, ht]; abel
  refine le_antisymm (affineSpan_pair_le_of_mem_of_mem hp hq)
    (affineSpan_pair_le_of_mem_of_mem ?_ ?_)
  · rw [← vsub_vadd x p, vadd_left_mem_affineSpan_pair]
    refine ⟨-s / (t - s), ?_⟩
    simp only [vsub_eq_sub]
    rw [hqp, smul_smul, div_mul_cancel₀ _ hst, neg_smul, hs]; abel
  · rw [← vsub_vadd y p, vadd_left_mem_affineSpan_pair]
    refine ⟨(1 - s) / (t - s), ?_⟩
    simp only [vsub_eq_sub]
    rw [hqp, smul_smul, div_mul_cancel₀ _ hst, sub_smul, one_smul, hs]; abel
/-- If there are more triple lines than `#T * #A`, some triple line misses `T`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/Green69.green_69.variants.elekes_szabo.R1.lean (via LTS Wiki)
lemma exists_tripleLine_avoiding (A T : Finset (ℝ × ℝ))
    (h : #T * #A < (tripleLines A).ncard) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y] ∧
      x ∉ T ∧ y ∉ T ∧ z ∉ T := by
  classical
  set bad : Finset (AffineSubspace ℝ (ℝ × ℝ)) :=
    (T ×ˢ A).image fun p : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, p.1, p.2] with hbad
  have hcard : (bad : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard < (tripleLines A).ncard := by
    rw [Set.ncard_coe_finset]
    refine lt_of_le_of_lt (Finset.card_image_le.trans ?_) h
    rw [Finset.card_product]
  obtain ⟨L, hL, hLbad⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hcard bad.finite_toSet
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, rfl⟩ := hL
  have key : ∀ p ∈ T, ∀ q ∈ A, line[ℝ, p, q] ≠ line[ℝ, x, y] := by
    intro p hp q hq he
    exact hLbad (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, he⟩))
  refine ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, ?_, ?_, ?_⟩
  · exact fun hxT => key x hxT y hy rfl
  · exact fun hyT => key y hyT x hx (line_eq_of_mem (right_mem_affineSpan_pair _ _ _)
      (left_mem_affineSpan_pair _ _ _) hxy.symm)
  · exact fun hzT => key z hzT x hx (line_eq_of_mem hzL (left_mem_affineSpan_pair _ _ _) hzx)

/-- Adding a triple line to a curve: three more points, one more degree. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/Green69.green_69.variants.elekes_szabo.R1.lean (via LTS Wiki)
lemma extend_by_line (A T : Finset (ℝ × ℝ)) (hTA : T ⊆ A) (d : ℕ)
    (h : #T * #A < (tripleLines A).ncard)
    (hT : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ a ∈ T, eval ![a.1, a.2] F = 0) :
    ∃ T' ⊆ A, #T' = #T + 3 ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d + 1 ∧
      ∀ a ∈ T', eval ![a.1, a.2] F = 0 := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, hxT, hyT, hzT⟩ :=
    exists_tripleLine_avoiding A T h
  obtain ⟨F, hF0, hFd, hF⟩ := hT
  obtain ⟨G, hG0, hGd, hG⟩ := exists_linear_form hxy
  refine ⟨T ∪ {x, y, z}, ?_, ?_, F * G, mul_ne_zero hF0 hG0, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hTA ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_union_of_disjoint]
    · congr 1
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hzy.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxy, hzx.symm⟩
    · rw [Finset.disjoint_right]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hFd hGd)
  · intro a ha
    rw [map_mul]
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [hF a ha, zero_mul]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have : a ∈ line[ℝ, x, y] := by
        rcases ha with rfl | rfl | rfl
        · exact left_mem_affineSpan_pair _ _ _
        · exact right_mem_affineSpan_pair _ _ _
        · exact hzL
      rw [hG a this, mul_zero]

/-- Four collinear points lie on a curve of degree one. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/Green69.green_69.variants.elekes_szabo.R1.lean (via LTS Wiki)
lemma linear_of_not_atMostOnLine {A : Finset (ℝ × ℝ)} (h : ¬ AtMostOnLine 3 A) :
    ∃ T ⊆ A, #T = 4 ∧ ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
      ∀ a ∈ T, eval ![a.1, a.2] F = 0 := by
  classical
  unfold AtMostOnLine at h
  push Not at h
  obtain ⟨S, hSA, hcol, hcard⟩ := h
  obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq (show 4 ≤ #S by omega)
  have hcolT : Collinear ℝ (T : Set (ℝ × ℝ)) := hcol.subset (Finset.coe_subset.2 hTS)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < #T by omega)
  obtain ⟨F, hF0, hFd, hF⟩ := exists_linear_form hxy
  exact ⟨T, hTS.trans hSA, hT4, F, hF0, hFd, fun a ha =>
    hF a (hcolT.mem_affineSpan_of_mem_of_ne (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
      (Finset.mem_coe.2 ha) hxy)⟩

/-- Nine points carrying two independent cubics, plus any tenth point, lie on a cubic. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/reductions/Green69.green_69.variants.elekes_szabo.R1.lean (via LTS Wiki)
lemma ten_of_pencil (A T : Finset (ℝ × ℝ)) (hTA : T ⊆ A) (hT : #T = 9) (hA : 10 ≤ #A)
    (F G : MvPolynomial (Fin 2) ℝ) (hF : F.totalDegree ≤ 3) (hG : G.totalDegree ≤ 3)
    (hFT : ∀ a ∈ T, eval ![a.1, a.2] F = 0) (hGT : ∀ a ∈ T, eval ![a.1, a.2] G = 0)
    (hind : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a • F + b • G ≠ 0) :
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S := by
  classical
  obtain ⟨p, hpA, hpT⟩ : ∃ p ∈ A, p ∉ T := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (show A ⊆ T from hcon)
    omega
  refine ⟨insert p T, Finset.insert_subset hpA hTA, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hpT, hT]
  · by_cases hab : eval ![p.1, p.2] G ≠ 0 ∨ -eval ![p.1, p.2] F ≠ 0
    · refine ⟨eval ![p.1, p.2] G • F + (-eval ![p.1, p.2] F) • G, hind _ _ hab, ?_, ?_⟩
      · exact (totalDegree_add _ _).trans (max_le ((totalDegree_smul_le _ _).trans hF)
          ((totalDegree_smul_le _ _).trans hG))
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · simp only [map_add, smul_eval]
          ring
        · simp only [map_add, smul_eval, hFT q hq, hGT q hq]
          ring
    · push Not at hab
      refine ⟨F, ?_, hF, ?_⟩
      · have := hind 1 0 (Or.inl one_ne_zero)
        simpa using this
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · have := hab.2
          linarith
        · exact hFT q hq


lemma prime_linear {F : MvPolynomial (Fin 2) ℝ} (hf : F ≠ 0) (hd : F.totalDegree ≤ 1)
    {x : Fin 2 → ℝ} (hx : eval x F = 0) : Prime F := by
  have hn : F.totalDegree ≠ 0 := by
    intro he
    have hc := totalDegree_eq_zero_iff_eq_C.mp he
    rw [hc,eval_C] at hx
    exact hf (hc.trans (by rw [hx,map_zero]))
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one (by omega)
  intro x h
  apply isUnit_iff_ne_zero.mpr
  intro he
  subst x
  apply hf
  ext i
  simpa using h i

lemma independent_products {F X Y U V W : MvPolynomial (Fin 2) ℝ}
    (hf : Prime F) (hx : X ≠ 0) (hy : Y ≠ 0)
    (hu : ¬ F ∣ U) (hv : ¬ F ∣ V) (hw : ¬ F ∣ W) :
    ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • (F * X * Y) + b • (U * V * W) ≠ 0 := by
  intro a b hab he
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at he
    exact (smul_ne_zero (hab.resolve_right (not_not.mpr hb))
      (mul_ne_zero (mul_ne_zero hf.ne_zero hx) hy)) he
  have hd : F ∣ b • (U * V * W) := by
    rw [eq_neg_of_add_eq_zero_right he, dvd_neg, smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  rw [smul_eq_C_mul] at hd
  have hc : IsUnit (C b : MvPolynomial (Fin 2) ℝ) := (isUnit_iff_ne_zero.mpr hb).map C
  have ht := (hf.dvd_or_dvd (hc.dvd_mul_left.mp hd)).resolve_right hw
  exact hv ((hf.dvd_or_dvd ht).resolve_left hu)

lemma four_zeros {A : Finset (ℝ × ℝ)} (hlines : 7 * #A < (tripleLines A).ncard)
    (T : Finset (ℝ × ℝ)) (hTA : T ⊆ A) (hT4 : #T = 4)
    (F : MvPolynomial (Fin 2) ℝ) (hf : F ≠ 0) (hd : F.totalDegree ≤ 1)
    (hz : ∀ a ∈ T, eval ![a.1,a.2] F = 0) :
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S := by
  obtain ⟨T', hT'A, hT'c, hF'⟩ := extend_by_line A T hTA 1
    (by rw [hT4]; omega) ⟨F,hf,hd,hz⟩
  obtain ⟨T'', hT''A, hT''c, G, hG0, hGd, hGv⟩ := extend_by_line A T' hT'A 2
    (by rw [hT'c, hT4]; omega) hF'
  exact ⟨T'', hT''A, by omega, G, hG0, hGd, hGv⟩


lemma three_factors {F G H : MvPolynomial (Fin 2) ℝ}
    (hf : F.totalDegree ≤ 1) (hg : G.totalDegree ≤ 1) (hh : H.totalDegree ≤ 1) :
    (F * G * H).totalDegree ≤ 3 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add hf hg)) hh)

set_option maxHeartbeats 900000 in
lemma grid {A : Finset (ℝ × ℝ)} (hA : 10 ≤ #A) (hlines : 7 * #A < (tripleLines A).ncard)
    (P : Fin 3 → Fin 3 → ℝ × ℝ)
    (hmem : ∀ i j, P i j ∈ A)
    (hinj : ∀ i j k l, P i j = P k l → i = k ∧ j = l)
    (h0 : P 2 0 ∈ line[ℝ,P 0 0,P 1 0])
    (h1 : P 2 1 ∈ line[ℝ,P 0 1,P 1 1])
    (h2 : P 2 2 ∈ line[ℝ,P 0 2,P 1 2])
    (h3 : P 2 1 ∈ line[ℝ,P 0 0,P 1 2])
    (h4 : P 2 2 ∈ line[ℝ,P 0 1,P 1 0])
    (h5 : P 2 0 ∈ line[ℝ,P 0 2,P 1 1]) :
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S := by
  classical
  by_contra hn
  let f := fun u : Fin 3 × Fin 3 => P u.1 u.2
  have fi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    exact Prod.ext (hinj i j k l he).1 (hinj i j k l he).2
  have sub : ∀ s : Finset (Fin 3 × Fin 3), s.image f ⊆ A := by
    intro s x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact hmem _ _
  have make : ∀ i j k, P 2 k ∈ line[ℝ,P 0 i,P 1 j] →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
        eval ![(P 0 i).1,(P 0 i).2] F = 0 ∧ eval ![(P 1 j).1,(P 1 j).2] F = 0 ∧
        eval ![(P 2 k).1,(P 2 k).2] F = 0 := by
    intro i j k h
    obtain ⟨F,hf,hd,hz⟩ := exists_linear_form (show P 0 i ≠ P 1 j from
      fun he => (by decide : (0 : Fin 3) ≠ 1) (hinj _ _ _ _ he).1)
    exact ⟨F,hf,hd,hz _ (left_mem_affineSpan_pair _ _ _),
      hz _ (right_mem_affineSpan_pair _ _ _),hz _ h⟩
  obtain ⟨F0,n0,d0,x0,y0,z0⟩ := make _ _ _ h0
  obtain ⟨F1,n1,d1,x1,y1,z1⟩ := make _ _ _ h1
  obtain ⟨F2,n2,d2,x2,y2,z2⟩ := make _ _ _ h2
  obtain ⟨F3,n3,d3,x3,y3,z3⟩ := make _ _ _ h3
  obtain ⟨F4,n4,d4,x4,y4,z4⟩ := make _ _ _ h4
  obtain ⟨F5,n5,d5,x5,y5,z5⟩ := make _ _ _ h5
  have nd : ∀ i j, j ≠ 0 → ∀ G : MvPolynomial (Fin 2) ℝ,
      G ≠ 0 → G.totalDegree ≤ 1 → eval ![(P i j).1,(P i j).2] G = 0 → ¬ F0 ∣ G := by
    intro i j hj G hgn hgd hg hd
    let s : Finset (Fin 3 × Fin 3) := {(i,j),(0,0),(1,0),(2,0)}
    have hc : #(s.image f) = 4 := by
      rw [Finset.card_image_of_injective _ fi]
      unfold s
      rw [Finset.card_insert_of_notMem]
      · decide
      · simp [hj]
    apply hn (four_zeros hlines _ (sub s) hc G hgn hgd ?_)
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hg
    all_goals obtain ⟨Q,hQ⟩ := hd
    all_goals simp [f,hQ,x0,y0,z0]
  have hind := independent_products (prime_linear n0 d0 x0) n1 n2
    (nd 1 2 (by decide) _ n3 d3 y3) (nd 0 1 (by decide) _ n4 d4 x4) (nd 0 2 (by decide) _ n5 d5 x5)
  apply hn
  refine ten_of_pencil A _ (sub Finset.univ) ?_ hA _ _
    (three_factors d0 d1 d2) (three_factors d3 d4 d5) ?_ ?_ hind
  · rw [Finset.card_image_of_injective _ fi]; simp
  · intro a ha
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
    fin_cases i <;> fin_cases j <;> simp [f,x0,y0,z0,x1,y1,z1,x2,y2,z2]
  · intro a ha
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
    fin_cases i <;> fin_cases j <;> simp [f,x3,y3,z3,x4,y4,z4,x5,y5,z5]


lemma three_distinct {α : Type} {x y z : α} (h : x ≠ y) (g : x ≠ z) (u : y ≠ z) :
    Function.Injective ![x,y,z] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h,g,u,h.symm,g.symm,u.symm]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @Green69.green_69.variants.elekes_szabo := by
  intro h1 h2 c hc
  obtain ⟨d,hd,hgeom⟩ := h1 c hc
  obtain ⟨e,he,hpack⟩ := h2 d hd
  obtain ⟨K,hK⟩ := corner_exists e he
  obtain ⟨M,hM⟩ := hpack K
  obtain ⟨N,hN⟩ := hgeom M
  obtain ⟨R,hR⟩ := exists_nat_ge (7/c)
  refine ⟨N + R + 10,?_⟩
  intro A hA hsize
  have hn : 10 ≤ #A := by omega
  have hlt : 7 < (#A:ℝ) * c := (div_lt_iff₀ hc).mp (hR.trans_lt
    (by exact_mod_cast (show R < #A by omega)))
  have hlines : 7 * #A < (tripleLines A).ncard := by
    have ha : 0 < (#A:ℝ) := by exact_mod_cast (show 0 < #A by omega)
    have h : 7 * (#A:ℝ) < (tripleLines A).ncard := by
      linarith [mul_lt_mul_of_pos_right hlt ha]
    exact_mod_cast h
  by_cases hL : AtMostOnLine 3 A
  swap
  · obtain ⟨T,ht,h4,F,hf,hd,hz⟩ := linear_of_not_atMostOnLine hL
    exact four_zeros hlines T ht h4 F hf hd hz
  obtain ⟨n,hn',P,hmem,hinj,T,hT,ht,hu,hv,hw,hcol⟩ := hN A (by omega) hL hsize
  obtain ⟨s,hs,q,hq,U,hU,hu',hpair⟩ := hM n hn' T hT ht hu hv hw
  obtain ⟨a,a',b,b',z,z',hA',hB',hC',ha,hb,hz⟩ := hK s hs U hu' hU
  obtain ⟨_,h01,h02⟩ := hpair _ _ _ hA'
  obtain ⟨h10,_,h12⟩ := hpair _ _ _ hB'
  obtain ⟨h20,h21,_⟩ := hpair _ _ _ hC'
  let r : Fin 3 → Fin 3 → Fin n :=
    ![![q 0 a' false,q 0 a false,q 0 a true],
      ![q 1 b true,q 1 b' false,q 1 b false],
      ![q 2 z false,q 2 z true,q 2 z' false]]
  have hr : ∀ i, Function.Injective (r i) := by
    intro i
    fin_cases i
    · exact three_distinct (fun h => ha (hq 0 a false a' false h.symm).1)
        (fun h => ha (hq 0 a true a' false h.symm).1)
        (fun h => Bool.false_ne_true (hq 0 a false a true h).2)
    · exact three_distinct (fun h => hb (hq 1 b true b' false h).1)
        (fun h => Bool.false_ne_true (hq 1 b false b true h.symm).2)
        (fun h => hb (hq 1 b false b' false h.symm).1)
    · exact three_distinct (fun h => Bool.false_ne_true (hq 2 z false z true h).2)
        (fun h => hz (hq 2 z false z' false h).1)
        (fun h => hz (hq 2 z true z' false h).1)
  apply grid hn hlines (fun i j => P i (r i j)) (fun _ _ => hmem _ _)
  · intro i j k l h
    obtain ⟨rfl,h'⟩ := hinj _ _ _ _ h
    exact ⟨rfl, hr _ h'⟩
  · exact hcol _ _ _ h01
  · exact hcol _ _ _ h12
  · exact hcol _ _ _ h20
  · exact hcol _ _ _ h02
  · exact hcol _ _ _ h21
  · exact hcol _ _ _ h10

end OMA.R_Green69_green_69_variants_elekes_szabo_R2

