import OMAStatements.S_arxiv_2611_19322_c2

open scoped BigOperators Matrix
open Filter MeasureTheory OMA.S_arxiv_2611_19322_c2

namespace Proof_2611_19322

/-! ### Section A: Frobenius norm, `Omega`, `proj`, `B`, `Sd` (Part 1) -/

private lemma frob_nonneg {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ frob A :=
  Real.sqrt_nonneg _

private lemma frob_sq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frob A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  unfold frob
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma frob_eq_zero_iff {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    frob A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i, ∑ j, A i j ^ 2 = 0 := by
      have := congrArg (· ^ 2) h
      rwa [frob_sq, zero_pow (by norm_num)] at this
    ext i j
    have hi : ∑ j, A i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        hsq i (Finset.mem_univ _)
    have hij : A i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp [frob]

private lemma frob_sub_comm {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    frob (A - B) = frob (B - A) := by
  unfold frob
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (A i j - B i j) ^ 2 = (B i j - A i j) ^ 2
  ring

private lemma frob_smul {p : ℕ} (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    frob (c • A) = |c| * frob A := by
  unfold frob
  have h : ∑ i, ∑ j, ((c • A) i j) ^ 2 = c ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frob_add_le {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    frob (A + B) ≤ frob A + frob B := by
  have hnn : 0 ≤ frob A + frob B := add_nonneg (frob_nonneg A) (frob_nonneg B)
  have hcs : (∑ x : Fin p × Fin p, A x.1 x.2 * B x.1 x.2) ^ 2 ≤
      (∑ x : Fin p × Fin p, A x.1 x.2 ^ 2) * (∑ x : Fin p × Fin p, B x.1 x.2 ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
      (fun x : Fin p × Fin p => A x.1 x.2) (fun x : Fin p × Fin p => B x.1 x.2)
  have hprod_A : ∑ x : Fin p × Fin p, A x.1 x.2 ^ 2 = frob A ^ 2 := by
    rw [frob_sq, Fintype.sum_prod_type]
  have hprod_B : ∑ x : Fin p × Fin p, B x.1 x.2 ^ 2 = frob B ^ 2 := by
    rw [frob_sq, Fintype.sum_prod_type]
  have hcross : ∑ x : Fin p × Fin p, A x.1 x.2 * B x.1 x.2 ≤ frob A * frob B := by
    rw [hprod_A, hprod_B] at hcs
    have h1 : (∑ x : Fin p × Fin p, A x.1 x.2 * B x.1 x.2) ^ 2 ≤ (frob A * frob B) ^ 2 := by
      simpa [mul_pow] using hcs
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg (frob_nonneg A) (frob_nonneg B))).2
  have hsq : frob (A + B) ^ 2 ≤ (frob A + frob B) ^ 2 := by
    have hAB : frob (A + B) ^ 2 = frob A ^ 2 + frob B ^ 2 +
        2 * ∑ x : Fin p × Fin p, A x.1 x.2 * B x.1 x.2 := by
      rw [frob_sq, frob_sq, frob_sq, Fintype.sum_prod_type]
      have hexp : ∀ i j : Fin p, (A i j + B i j) ^ 2 =
          A i j ^ 2 + B i j ^ 2 + 2 * (A i j * B i j) := fun i j => by ring
      simp only [Matrix.add_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  nlinarith [frob_nonneg (A + B)]

private lemma frob_sub_le_add {p : ℕ} (A B C : Matrix (Fin p) (Fin p) ℝ) :
    frob (A - C) ≤ frob (A - B) + frob (B - C) := by
  have : A - C = (A - B) + (B - C) := by abel
  rw [this]
  exact frob_add_le _ _

private lemma dF_nonneg {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    (C : Set (Matrix (Fin p) (Fin p) ℝ)) : 0 ≤ dF Y C :=
  Real.sInf_nonneg (by rintro _ ⟨Z, _, rfl⟩; exact frob_nonneg _)

private lemma dF_bddBelow {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    (C : Set (Matrix (Fin p) (Fin p) ℝ)) : BddBelow ((fun Z => frob (Y - Z)) '' C) :=
  ⟨0, by rintro _ ⟨Z, _, rfl⟩; exact frob_nonneg _⟩

private lemma dF_le_frob {p : ℕ} (Y Z : Matrix (Fin p) (Fin p) ℝ)
    {C : Set (Matrix (Fin p) (Fin p) ℝ)} (hZ : Z ∈ C) :
    dF Y C ≤ frob (Y - Z) :=
  csInf_le (dF_bddBelow Y C) ⟨Z, hZ, rfl⟩

private lemma dF_mono {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    {C D : Set (Matrix (Fin p) (Fin p) ℝ)} (hC : C.Nonempty) (hCD : C ⊆ D) :
    dF Y D ≤ dF Y C :=
  csInf_le_csInf (dF_bddBelow Y D) (hC.image _) (Set.image_mono hCD)

private lemma dF_lip {p : ℕ} (Y Y' : Matrix (Fin p) (Fin p) ℝ)
    {C : Set (Matrix (Fin p) (Fin p) ℝ)} (hC : C.Nonempty) :
    |dF Y C - dF Y' C| ≤ frob (Y - Y') := by
  have h1 : ∀ A B : Matrix (Fin p) (Fin p) ℝ, dF A C ≤ frob (A - B) + dF B C := by
    intro A B
    have hle : dF A C - frob (A - B) ≤ dF B C := by
      refine le_csInf (hC.image _) ?_
      rintro _ ⟨Z, hZ, rfl⟩
      have := dF_le_frob A Z hZ
      have := frob_sub_le_add A B Z
      linarith
    linarith
  have ha := h1 Y Y'
  have hb := h1 Y' Y
  rw [frob_sub_comm Y' Y] at hb
  rw [abs_le]
  constructor <;> linarith

private lemma sum_symm_eq_diag_add_two_lt {p : ℕ} (f : Fin p → Fin p → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have hsplit : ∀ i j : Fin p, f i j =
      (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i, ∑ j, if i = j then f i j else 0) +
        (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ i, f i i) + (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if i < j then f i j else 0) := by
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun i _ => by simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i < j <;> simp [h, hf j i]
    _ = (∑ i, f i i) + 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by ring

private lemma proj_mem_Omega {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) : proj Y E ∈ Omega E := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, proj, Matrix.of_apply, Sym2.eq_swap]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      have hsym : Y j i = Y i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hY i) j
      simp [h, h', hsym]
  · intro i j hij hE
    simp [proj, hij, hE]

private lemma frob_sq_sub_proj {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) :
    frob (Y - proj Y E) ^ 2 = 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0 := by
  rw [frob_sq]
  have hsym : ∀ i j : Fin p, (Y - proj Y E) i j ^ 2 = (Y - proj Y E) j i ^ 2 := by
    intro i j
    have hYij : Y j i = Y i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hY i) j
    simp only [Matrix.sub_apply, proj, Matrix.of_apply, hYij, Sym2.eq_swap]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [sum_symm_eq_diag_add_two_lt _ hsym]
  have hdiag : ∑ i, (Y - proj Y E) i i ^ 2 = 0 := by simp [proj]
  rw [hdiag, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j
  · by_cases hE : s(i, j) ∈ E
    · simp [hlt, hE, proj]
    · simp [hlt, hE, proj, ne_of_lt hlt]
  · simp [hlt]

private lemma frob_sub_proj_le {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ Omega E) :
    frob (Y - proj Y E) ≤ frob (Y - S) := by
  have hsq : frob (Y - proj Y E) ^ 2 ≤ frob (Y - S) ^ 2 := by
    rw [frob_sq, frob_sq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply, proj, Matrix.of_apply]
    by_cases h : i = j ∨ s(i, j) ∈ E
    · simp [h, sq_nonneg]
    · push Not at h
      have hSij : S i j = 0 := hS.2 i j h.1 h.2
      simp [h.1, h.2, hSij]
  nlinarith [frob_nonneg (Y - proj Y E), frob_nonneg (Y - S)]

private lemma frob_sub_eq_proj_iff {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    (E : Finset (Sym2 (Fin p))) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ Omega E) :
    frob (Y - S) = frob (Y - proj Y E) ↔ S = proj Y E := by
  constructor
  · intro heq
    have hsq : ∑ i, ∑ j, ((Y - S) i j ^ 2 - (Y - proj Y E) i j ^ 2) = 0 := by
      have h1 : frob (Y - S) ^ 2 = frob (Y - proj Y E) ^ 2 := by rw [heq]
      rw [frob_sq, frob_sq] at h1
      simp only [Finset.sum_sub_distrib, h1, sub_self]
    have hnn : ∀ i j, 0 ≤ (Y - S) i j ^ 2 - (Y - proj Y E) i j ^ 2 := by
      intro i j
      simp only [Matrix.sub_apply, proj, Matrix.of_apply]
      by_cases h : i = j ∨ s(i, j) ∈ E
      · simp [h, sq_nonneg]
      · push Not at h
        simp [h.1, h.2, hS.2 i j h.1 h.2]
    ext i j
    have hi : ∑ j, ((Y - S) i j ^ 2 - (Y - proj Y E) i j ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp
        hsq i (Finset.mem_univ _)
    have hij : (Y - S) i j ^ 2 - (Y - proj Y E) i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp hi j (Finset.mem_univ _)
    simp only [Matrix.sub_apply, proj, Matrix.of_apply] at hij ⊢
    by_cases h : i = j ∨ s(i, j) ∈ E
    · simp only [h, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero] at hij ⊢
      linarith [sq_eq_zero_iff.mp hij]
    · push Not at h
      simp [h.1, h.2, hS.2 i j h.1 h.2]
  · rintro rfl; rfl

private lemma dF_Omega_eq {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) :
    dF Y (Omega E) = frob (Y - proj Y E) := by
  refine le_antisymm (dF_le_frob Y (proj Y E) (proj_mem_Omega Y hY E)) ?_
  refine le_csInf ⟨_, proj Y E, proj_mem_Omega Y hY E, rfl⟩ ?_
  rintro _ ⟨S, hS, rfl⟩
  exact frob_sub_proj_le Y hY E hS

private lemma frob_sq_sub_proj_eq_W_sub_wt {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (E : Finset (Sym2 (Fin p))) :
    frob (Y - proj Y E) ^ 2 = W Y - wt Y E := by
  rw [frob_sq_sub_proj Y hY E, W, wt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j <;> by_cases hE : s(i, j) ∈ E <;> simp [hlt, hE]

private lemma empty_mem_B (p d : ℕ) : (∅ : Finset (Sym2 (Fin p))) ∈ B p d := by
  simp [B]

private lemma zero_mem_Sd (p d : ℕ) : (0 : Matrix (Fin p) (Fin p) ℝ) ∈ Sd p d :=
  Set.mem_biUnion (empty_mem_B p d) ⟨by simp [Matrix.IsSymm], by simp⟩

private lemma finite_B (p d : ℕ) : (B p d).Finite :=
  Set.toFinite _

private lemma dF_union_Omega_eq {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (F : Set (Finset (Sym2 (Fin p)))) (hF : F.Nonempty) :
    ∃ E ∈ F, dF Y (⋃ E' ∈ F, Omega E') = frob (Y - proj Y E) ∧
      ∀ E' ∈ F, frob (Y - proj Y E) ≤ frob (Y - proj Y E') := by
  have hfin : F.Finite := Set.toFinite F
  have hsub : (hfin.toFinset).Nonempty := by
    obtain ⟨E₀, hE₀⟩ := hF
    exact ⟨E₀, hfin.mem_toFinset.mpr hE₀⟩
  obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun E => frob (Y - proj Y E)) hsub
  have hEF : E ∈ F := hfin.mem_toFinset.mp hE
  refine ⟨E, hEF, ?_, fun E' hE' => hmin E' (hfin.mem_toFinset.mpr hE')⟩
  refine le_antisymm ?_ ?_
  · exact dF_le_frob Y (proj Y E) (Set.mem_biUnion hEF (proj_mem_Omega Y hY E))
  · refine le_csInf ⟨_, proj Y E, Set.mem_biUnion hEF (proj_mem_Omega Y hY E), rfl⟩ ?_
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨E', hE', hZE'⟩ := Set.mem_iUnion₂.mp hZ
    exact (hmin E' (hfin.mem_toFinset.mpr hE')).trans (frob_sub_proj_le Y hY E' hZE')

private lemma isGreatest_wt_union {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    (F : Set (Finset (Sym2 (Fin p)))) (hF : F.Nonempty) :
    IsGreatest {m | ∃ E ∈ F, m = wt Y E} (W Y - dF Y (⋃ E ∈ F, Omega E) ^ 2) := by
  obtain ⟨E, hEF, hdF, hmin⟩ := dF_union_Omega_eq Y hY F hF
  refine ⟨⟨E, hEF, ?_⟩, ?_⟩
  · rw [hdF, frob_sq_sub_proj_eq_W_sub_wt Y hY E]; ring
  · rintro _ ⟨E', hE', rfl⟩
    have hle : frob (Y - proj Y E) ^ 2 ≤ frob (Y - proj Y E') ^ 2 := by
      have := hmin E' hE'
      nlinarith [frob_nonneg (Y - proj Y E), frob_nonneg (Y - proj Y E')]
    rw [hdF, frob_sq_sub_proj_eq_W_sub_wt Y hY E]
    rw [frob_sq_sub_proj_eq_W_sub_wt Y hY E, frob_sq_sub_proj_eq_W_sub_wt Y hY E'] at hle
    linarith

private lemma part1 : ∀ (p d : ℕ) (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
    (∀ E : Finset (Sym2 (Fin p)),
      proj Y E ∈ Omega E ∧ frob (Y - proj Y E) = dF Y (Omega E) ∧
      dF Y (Omega E) ^ 2 = 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0) ∧
    IsGreatest {m | ∃ E ∈ B p d, m = wt Y E} (W Y - dF Y (Sd p d) ^ 2) := by
  intro p d Y hY
  refine ⟨fun E => ⟨proj_mem_Omega Y hY E, (dF_Omega_eq Y hY E).symm, ?_⟩, ?_⟩
  · rw [dF_Omega_eq Y hY E, frob_sq_sub_proj Y hY E]
  · exact isGreatest_wt_union Y hY (B p d) ⟨∅, empty_mem_B p d⟩

/-! ### Section B: Metric distance, certification, confidence sets (Parts 2–4) -/

private lemma part2 : ∀ (E : Type*) [NormedAddCommGroup E] (M : ℕ → Set E),
    Monotone M → (∀ r, (M r).Nonempty) →
    (∀ (Y : E) (r s : ℕ), r ≤ s → Metric.infDist Y (M s) ≤ Metric.infDist Y (M r)) ∧
    (∀ (Y Y' : E) (r : ℕ), |Metric.infDist Y (M r) - Metric.infDist Y' (M r)| ≤ ‖Y - Y'‖) ∧
    (∀ (Y : E) (r : ℕ) (M' : Set E) (h : ℝ),
      M'.Nonempty → 0 ≤ h →
      (∀ z ∈ M r, ∃ z' ∈ M', ‖z - z'‖ ≤ h) →
      (∀ z' ∈ M', ∃ z ∈ M r, ‖z' - z‖ ≤ h) →
      |Metric.infDist Y M' - Metric.infDist Y (M r)| ≤ h) := by
  intro E _ M hM hne
  refine ⟨?_, ?_, ?_⟩
  · intro Y r s hrs
    exact Metric.infDist_le_infDist_of_subset (hM hrs) (hne r)
  · intro Y Y' r
    rw [abs_le]
    constructor
    · have := Metric.infDist_le_infDist_add_dist (x := Y') (y := Y) (s := M r)
      rw [dist_eq_norm, norm_sub_rev] at this
      linarith
    · have := Metric.infDist_le_infDist_add_dist (x := Y) (y := Y') (s := M r)
      rw [dist_eq_norm] at this
      linarith
  · intro Y r M' h hM' hh h1 h2
    have hside : ∀ (A B : Set E), A.Nonempty → (∀ z ∈ A, ∃ z' ∈ B, ‖z - z'‖ ≤ h) →
        Metric.infDist Y B ≤ Metric.infDist Y A + h := by
      intro A B hA hAB
      have : Metric.infDist Y B - h ≤ Metric.infDist Y A := by
        rw [Metric.le_infDist hA]
        intro z hz
        obtain ⟨z', hz', hd⟩ := hAB z hz
        have hle := Metric.infDist_le_dist_of_mem (x := Y) hz'
        have htri := dist_triangle Y z z'
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
        rw [dist_eq_norm] at hle ⊢
        linarith [hle, htri, hd]
      linarith
    rw [abs_le]
    constructor
    · linarith [hside M' (M r) hM' h2]
    · linarith [hside (M r) M' (hne r) h1]

private lemma part3 : ∀ (E : Type*) [NormedAddCommGroup E] (M : Set E) (Y Yhat : E) (ε dL dU : ℝ),
    M.Nonempty → ‖Yhat - Y‖ ≤ ε →
    dL ≤ Metric.infDist Yhat M → Metric.infDist Yhat M ≤ dU →
    max (dL - ε) 0 ≤ Metric.infDist Y M ∧
    Metric.infDist Y M ≤ dU + ε ∧
    (ε < dL → Y ∉ M) := by
  intro E _ M Y Yhat ε dL dU hM hε hL hU
  have h1 := Metric.infDist_le_infDist_add_dist (x := Yhat) (y := Y) (s := M)
  have h2 := Metric.infDist_le_infDist_add_dist (x := Y) (y := Yhat) (s := M)
  rw [dist_eq_norm] at h1 h2
  rw [norm_sub_rev] at h2
  refine ⟨max_le (by linarith) Metric.infDist_nonneg, by linarith, ?_⟩
  intro hlt hYM
  have h0 : Metric.infDist Y M = 0 := Metric.infDist_zero_of_mem hYM
  linarith

private lemma part4 : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
    (D : Fin (p + 1) → ℝ) (Blo Bhi : Ω → Fin (p + 1) → ℝ) (τ α : ℝ)
    (rStar : Fin (p + 1)),
    Antitone D →
    IsLeast {r : Fin (p + 1) | D r ≤ τ} rStar →
    ENNReal.ofReal (1 - α) ≤ μ {ω | ∀ r, Blo ω r ≤ D r ∧ D r ≤ Bhi ω r} →
    ENNReal.ofReal (1 - α) ≤ μ {ω |
      (∀ j : Fin (p + 1), rStar ≤ j → Blo ω j ≤ τ) ∧
      (∀ j : Fin (p + 1), j < rStar → τ < Bhi ω j)} := by
  intro Ω _ μ p D Blo Bhi τ α rStar hD hrStar hμ
  refine hμ.trans (measure_mono ?_)
  intro ω hω
  refine ⟨?_, ?_⟩
  · intro j hj
    calc Blo ω j ≤ D j := (hω j).1
      _ ≤ D rStar := hD hj
      _ ≤ τ := hrStar.1
  · intro j hj
    have hnot : ¬ D j ≤ τ := fun hDj => (not_le_of_gt hj) (hrStar.2 hDj)
    exact lt_of_lt_of_le (lt_of_not_ge hnot) (hω j).2

/-! ### Section C: Bouligand contingent cones and local subspace unions (Parts 5–6) -/

private lemma zero_mem_tangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {x : E} (hx : x ∈ C) : (0 : E) ∈ tangentCone C x := by
  refine ⟨fun n => 1 / ((n : ℝ) + 1), fun _ => 0, fun n => by positivity, ?_, tendsto_const_nhds, ?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n; simpa using hx

private lemma isClosed_tangentCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) : IsClosed (tangentCone C x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u h hu hlim
  have hex : ∀ k : ℕ, ∃ (t : ℝ) (w : E),
      0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧ ‖w - u k‖ < 1 / ((k : ℝ) + 1) ∧ x + t • w ∈ C := by
    intro k
    obtain ⟨t, w, htpos, ht0, hw, hC⟩ := hu k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev1 : ∀ᶠ n in atTop, t n < 1 / ((k : ℝ) + 1) :=
      ht0.eventually (gt_mem_nhds hpos)
    have hev2 : ∀ᶠ n in atTop, ‖w n - u k‖ < 1 / ((k : ℝ) + 1) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hw).eventually (gt_mem_nhds hpos)
      exact this
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    exact ⟨t n, w n, htpos n, hn1, hn2, hC n⟩
  choose t w htpos htlt hwlt hC using hex
  refine ⟨t, w, htpos, ?_, ?_, hC⟩
  · exact squeeze_zero (fun k => le_of_lt (htpos k)) (fun k => le_of_lt (htlt k))
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖w k - h‖ ≤ 1 / ((k : ℝ) + 1) + ‖u k - h‖ := fun k => by
      have : w k - h = (w k - u k) + (u k - h) := by abel
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (le_of_lt (hwlt k)) le_rfl)
    refine squeeze_zero (fun k => norm_nonneg _) hbound ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim)

private lemma exists_closest_of_isClosed {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {C : Set E} (hC : IsClosed C) (hne : C.Nonempty) (y : E) :
    ∃ c ∈ C, ‖y - c‖ = Metric.infDist y C := by
  obtain ⟨c, hc, hdist⟩ := hC.exists_infDist_eq_dist hne y
  exact ⟨c, hc, by rw [← dist_eq_norm, ← hdist]⟩

private lemma part5_exact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set E) (x h : E) (hC : IsClosed C) (hx : x ∈ C) :
    Filter.liminf (fun t : ℝ => Metric.infDist (x + t • h) C / t)
      (nhdsWithin 0 (Set.Ioi 0)) = Metric.infDist h (tangentCone C x) := by
  let f : ℝ → ℝ := fun t => Metric.infDist (x + t • h) C / t
  let T := tangentCone C x
  have hTne : T.Nonempty := ⟨0, zero_mem_tangentCone hx⟩
  have hTcl : IsClosed T := isClosed_tangentCone C x
  have hbd_bot : IsBoundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) f := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg (le_of_lt ht)
  have hcobd : IsCoboundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) f := by
    refine ⟨‖h‖, fun a ha => ?_⟩
    have ha' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ f t := Filter.eventually_map.mp ha
    have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), f t ≤ ‖h‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hd := Metric.infDist_le_dist_of_mem (x := x + t • h) hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at hd
      exact (div_le_iff₀ ht).mpr (by linarith)
    obtain ⟨t, ht1, ht2⟩ := (ha'.and hle).exists
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hwT, hwd⟩ := exists_closest_of_isClosed hTcl hTne h
    obtain ⟨t, wn, htpos, ht0, hwn, hCmem⟩ := hwT
    have hft : ∀ n, f (t n) ≤ ‖h - wn n‖ := fun n => by
      have hd := Metric.infDist_le_dist_of_mem (x := x + t n • h) (hCmem n)
      rw [dist_eq_norm] at hd
      have heq : x + t n • h - (x + t n • wn n) = t n • (h - wn n) := by
        rw [smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt (htpos n))] at hd
      exact (div_le_iff₀ (htpos n)).mpr (by linarith)
    have hnorm_lim : Tendsto (fun n => ‖h - wn n‖) atTop (nhds ‖h - w‖) :=
      (tendsto_const_nhds.sub hwn).norm
    have ht_within : Tendsto t atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0
        (Eventually.of_forall htpos)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hfreq : ∃ᶠ s in nhdsWithin 0 (Set.Ioi 0), f s ≤ Metric.infDist h T + ε := by
      have hev : ∀ᶠ n in atTop, f (t n) ≤ Metric.infDist h T + ε := by
        filter_upwards [hnorm_lim.eventually (gt_mem_nhds (by linarith [hwd] : ‖h - w‖ < Metric.infDist h T + ε))] with n hn
        exact (hft n).trans (le_of_lt hn)
      rw [Filter.frequently_iff]
      intro U hU
      have hU' := ht_within.eventually hU
      obtain ⟨n, hn1, hn2⟩ := (hU'.and hev).exists
      exact ⟨t n, hn1, hn2⟩
    exact Filter.liminf_le_of_frequently_le hfreq hbd_bot
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ f t := by
      by_contra hnot
      have hfreq : ∃ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) ∧ f t < a := by
        have := Filter.not_eventually.mp hnot
        refine (this.and_eventually self_mem_nhdsWithin).mono fun t ⟨h1, h2⟩ => ⟨h2, lt_of_not_ge h1⟩
      have hex : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧ f t < a := by
        intro n
        have hmem : Set.Iio (1 / ((n : ℝ) + 1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
        obtain ⟨t, ⟨htpos, hft⟩, htlt⟩ := (hfreq.and_eventually hmem).exists
        exact ⟨t, htpos, htlt, hft⟩
      choose t htpos htlt hft using hex
      have hcl : ∀ n, ∃ c ∈ C, ‖x + t n • h - c‖ = Metric.infDist (x + t n • h) C :=
        fun n => exists_closest_of_isClosed hC ⟨x, hx⟩ _
      choose c hc hcd using hcl
      let w : ℕ → E := fun n => (t n)⁻¹ • (c n - x)
      have hdiff : ∀ n, ‖h - w n‖ = f (t n) := fun n => by
        have heq : h - w n = (t n)⁻¹ • (x + t n • h - c n) := by
          simp only [w, smul_sub, smul_add, inv_smul_smul₀ (ne_of_gt (htpos n))]
          abel
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (htpos n))), hcd n]
        simp [f, div_eq_inv_mul]
      have hball : ∀ n, w n ∈ Metric.closedBall h a := fun n => by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hdiff n]
        exact le_of_lt (hft n)
      obtain ⟨w₀, hw₀ball, φ, hφmono, hφlim⟩ :=
        (isCompact_closedBall h a).tendsto_subseq hball
      have htlim : Tendsto (fun n => t (φ n)) atTop (nhds 0) := by
        refine squeeze_zero (fun n => le_of_lt (htpos (φ n))) (fun n => le_of_lt (htlt (φ n))) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφmono.tendsto_atTop
      have hw₀T : w₀ ∈ T := by
        refine ⟨fun n => t (φ n), fun n => w (φ n), fun n => htpos (φ n), htlim, hφlim, ?_⟩
        intro n
        simp only [w, smul_inv_smul₀ (ne_of_gt (htpos (φ n))), add_sub_cancel]
        exact hc (φ n)
      have hle1 : Metric.infDist h T ≤ ‖h - w₀‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := h) hw₀T
      have hle2 : ‖h - w₀‖ ≤ a := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hw₀ball
        exact hw₀ball
      linarith
    exact Filter.le_liminf_of_le hcobd hev

private lemma part5 : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set E) (x h : E),
    IsClosed C → x ∈ C → h ≠ 0 →
    Filter.liminf (fun t : ℝ => Metric.infDist (x + t • h) C / t)
      (nhdsWithin 0 (Set.Ioi 0)) = Metric.infDist h (tangentCone C x) ∧
    ∀ e : ℝ → E,
      Tendsto (fun t : ℝ => ‖e t‖ / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      Filter.liminf (fun t : ℝ => Metric.infDist (x + t • h + e t) C / t)
        (nhdsWithin 0 (Set.Ioi 0)) = Metric.infDist h (tangentCone C x) := by
  intro E _ _ _ C x h hC hx _
  have hexact := part5_exact C x h hC hx
  refine ⟨hexact, ?_⟩
  intro e he
  let f : ℝ → ℝ := fun t => Metric.infDist (x + t • h) C / t
  let g : ℝ → ℝ := fun t => Metric.infDist (x + t • h + e t) C / t
  let L := Metric.infDist h (tangentCone C x)
  have hdiff : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), |g t - f t| ≤ ‖e t‖ / t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := Metric.infDist_le_infDist_add_dist (x := x + t • h + e t) (y := x + t • h) (s := C)
    have h2 := Metric.infDist_le_infDist_add_dist (x := x + t • h) (y := x + t • h + e t) (s := C)
    rw [dist_eq_norm, add_sub_cancel_left] at h1
    rw [dist_eq_norm, show x + t • h - (x + t • h + e t) = -e t by abel, norm_neg] at h2
    rw [abs_le]
    constructor
    · have : Metric.infDist (x + t • h) C - ‖e t‖ ≤ Metric.infDist (x + t • h + e t) C := by linarith
      have := div_le_div_of_nonneg_right this (le_of_lt ht)
      rw [sub_div] at this
      linarith
    · have : Metric.infDist (x + t • h + e t) C ≤ Metric.infDist (x + t • h) C + ‖e t‖ := by linarith
      have := div_le_div_of_nonneg_right this (le_of_lt ht)
      rw [add_div] at this
      linarith
  have hfg : ∀ ε > 0, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), f t - ε ≤ g t ∧ g t ≤ f t + ε := by
    intro ε hε
    filter_upwards [hdiff, he.eventually (gt_mem_nhds hε)] with t hd hlt
    have := abs_le.mp hd
    constructor <;> linarith
  have hbd_g : IsBoundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) g := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg (le_of_lt ht)
  have hcobd_g : IsCoboundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) g := by
    refine ⟨‖h‖ + 1, fun a ha => ?_⟩
    have ha' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ g t := Filter.eventually_map.mp ha
    have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), g t ≤ ‖h‖ + 1 := by
      filter_upwards [self_mem_nhdsWithin, hfg 1 one_pos] with t (ht : 0 < t) ⟨_, hgf⟩
      have hd := Metric.infDist_le_dist_of_mem (x := x + t • h) hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at hd
      have hft : f t ≤ ‖h‖ := (div_le_iff₀ ht).mpr (by linarith)
      linarith
    obtain ⟨t, ht1, ht2⟩ := (ha'.and hle).exists
    linarith
  have hbd_f : IsBoundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) f := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_nonneg Metric.infDist_nonneg (le_of_lt ht)
  have hcobd_f : IsCoboundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) f := by
    refine ⟨‖h‖, fun a ha => ?_⟩
    have ha' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), a ≤ f t := Filter.eventually_map.mp ha
    have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), f t ≤ ‖h‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hd := Metric.infDist_le_dist_of_mem (x := x + t • h) hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at hd
      exact (div_le_iff₀ ht).mpr (by linarith)
    obtain ⟨t, ht1, ht2⟩ := (ha'.and hle).exists
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt_f : Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) < L + ε / 2 := by
      rw [hexact]; linarith
    have hfreq_f : ∃ᶠ t in nhdsWithin 0 (Set.Ioi 0), f t < L + ε / 2 :=
      Filter.frequently_lt_of_liminf_lt hcobd_f hlt_f
    have hfreq_g : ∃ᶠ t in nhdsWithin 0 (Set.Ioi 0), g t ≤ L + ε := by
      refine (hfreq_f.and_eventually (hfg (ε / 2) (by linarith))).mono fun t ⟨h1, _, h2⟩ => ?_
      linarith
    exact Filter.liminf_le_of_frequently_le hfreq_g hbd_g
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have haL : a < L := ha
    let ε := (L - a) / 2
    have hε : 0 < ε := by change 0 < (L - a) / 2; linarith
    have ha_lt : a + ε < Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [hexact]; change a + (L - a) / 2 < L; linarith
    have hev_f : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), a + ε < f t :=
      Filter.eventually_lt_of_lt_liminf ha_lt hbd_f
    have hev_g : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), a ≤ g t := by
      filter_upwards [hev_f, hfg ε hε] with t hf ⟨hgf, _⟩
      linarith
    exact Filter.le_liminf_of_le hcobd_g hev_g

private lemma part6 : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set E) (x : E) (K : ℕ) (V : Fin K → Submodule ℝ E) (U : Set E),
    x ∈ C → U ∈ nhds x →
    C ∩ U = (⋃ k : Fin K, (fun y => x + y) '' (V k : Set E)) ∩ U →
    tangentCone C x = (⋃ k : Fin K, (V k : Set E)) ∧
    ∀ h : E, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Metric.infDist (x + t • h) C = t * Metric.infDist h (tangentCone C x) := by
  intro E _ _ _ C x K V U hx hU hCU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hxCU : x ∈ C ∩ U := ⟨hx, mem_of_mem_nhds hU⟩
  have hKpos : 0 < K := by
    rw [hCU] at hxCU
    obtain ⟨k, _⟩ := Set.mem_iUnion.mp hxCU.1
    exact Fin.pos k
  have htan : tangentCone C x = ⋃ k : Fin K, (V k : Set E) := by
    ext h
    constructor
    · rintro ⟨t, w, htpos, ht0, hw, hCm⟩
      have hdist0 : Tendsto (fun n => ‖t n • w n‖) atTop (nhds 0) := by
        have := ht0.mul hw.norm
        simpa [norm_smul, Real.norm_of_nonneg (le_of_lt (htpos _))] using this
      have hev : ∀ᶠ n in atTop, x + t n • w n ∈ U := by
        filter_upwards [hdist0.eventually (gt_mem_nhds hr)] with n hn
        exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hn)
      have hevU : ∀ᶠ n in atTop, ∃ k : Fin K, w n ∈ (V k : Set E) := by
        filter_upwards [hev] with n hn
        have hmem : x + t n • w n ∈ C ∩ U := ⟨hCm n, hn⟩
        rw [hCU] at hmem
        obtain ⟨k, y, hy, hyx⟩ := Set.mem_iUnion.mp hmem.1
        have hyeq : y = t n • w n := add_left_cancel hyx
        refine ⟨k, ?_⟩
        rw [← inv_smul_smul₀ (ne_of_gt (htpos n)) (w n), ← hyeq]
        exact (V k).smul_mem _ hy
      have hfreq : ∃ k : Fin K, ∃ᶠ n in atTop, w n ∈ (V k : Set E) := by
        by_contra hno
        push Not at hno
        have hall : ∀ᶠ n in atTop, ∀ k : Fin K, w n ∉ (V k : Set E) := by
          exact Filter.eventually_all.mpr hno
        obtain ⟨n, ⟨k, hk⟩, hnot⟩ := (hevU.and hall).exists
        exact hnot k hk
      obtain ⟨k, hk⟩ := hfreq
      have hcl : IsClosed (V k : Set E) := Submodule.closed_of_finiteDimensional (V k)
      exact Set.mem_iUnion.mpr ⟨k, hcl.mem_of_frequently_of_tendsto hk hw⟩
    · intro hh
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hh
      let t : ℕ → ℝ := fun n => r / (2 * ((n : ℝ) + 1) * (‖h‖ + 1))
      refine ⟨t, fun _ => h, fun n => by positivity, ?_, tendsto_const_nhds, ?_⟩
      · have hle : ∀ n, t n ≤ (r / 2) * (1 / ((n : ℝ) + 1)) := fun n => by
          simp only [t]
          have h1 : (1 : ℝ) ≤ ‖h‖ + 1 := by linarith [norm_nonneg h]
          have h2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
          calc r / (2 * ((n : ℝ) + 1) * (‖h‖ + 1))
              ≤ r / (2 * ((n : ℝ) + 1) * 1) :=
                div_le_div_of_nonneg_left (le_of_lt hr) (by linarith)
                  (mul_le_mul_of_nonneg_left h1 (le_of_lt h2))
            _ = (r / 2) * (1 / ((n : ℝ) + 1)) := by field_simp
        refine squeeze_zero (fun n => by positivity) hle ?_
        simpa using (tendsto_const_nhds (x := r / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      · intro n
        have hmemU : x + t n • h ∈ U := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity)]
          have hlt : ‖h‖ < ‖h‖ + 1 := by linarith
          have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) * (‖h‖ + 1) := by positivity
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hcalc : t n * ‖h‖ < r / 2 := by
            simp only [t]
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
            have hden' : 0 < 2 * ((n : ℝ) + 1) := by positivity
            have hlt' : 2 * ‖h‖ < 2 * (‖h‖ + 1) := by linarith
            have hmul : ‖h‖ < ((n : ℝ) + 1) * (‖h‖ + 1) := by nlinarith [norm_nonneg h, h1]
            nlinarith [hr, hmul]
          linarith
        have hmemR : x + t n • h ∈ (⋃ j : Fin K, (fun y => x + y) '' (V j : Set E)) ∩ U :=
          ⟨Set.mem_iUnion.mpr ⟨k, t n • h, (V k).smul_mem _ hk, rfl⟩, hmemU⟩
        rw [← hCU] at hmemR
        exact hmemR.1
  refine ⟨htan, ?_⟩
  intro h
  rw [htan]
  have hTne : (⋃ k : Fin K, (V k : Set E)).Nonempty :=
    ⟨0, Set.mem_iUnion.mpr ⟨⟨0, hKpos⟩, (V ⟨0, hKpos⟩).zero_mem⟩⟩
  have hev_r : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * t * ‖h‖ < r := by
    have hcont : Tendsto (fun t : ℝ => 2 * t * ‖h‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 : ℝ) * t) (nhds (0 : ℝ)) (nhds (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      have h2 : Tendsto (fun t : ℝ => (2 : ℝ) * t * ‖h‖) (nhds (0 : ℝ)) (nhds (2 * 0 * ‖h‖)) :=
        h1.mul tendsto_const_nhds
      simpa using h2.mono_left nhdsWithin_le_nhds
    exact hcont.eventually (gt_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hev_r] with t (ht : 0 < t) htr
  refine le_antisymm ?_ ?_
  · have hbound : ∀ k : Fin K, Metric.infDist (x + t • h) C ≤ t * Metric.infDist h (V k : Set E) := by
      intro k
      have hVcl : IsClosed (V k : Set E) := Submodule.closed_of_finiteDimensional (V k)
      obtain ⟨y, hyV, hyd⟩ := exists_closest_of_isClosed hVcl ⟨0, (V k).zero_mem⟩ h
      have hyle : ‖y‖ ≤ 2 * ‖h‖ := by
        have h1 : ‖h - y‖ ≤ ‖h‖ := by
          rw [hyd]
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := h) (V k).zero_mem
        have := norm_sub_le h (h - y)
        have h2 : h - (h - y) = y := by abel
        rw [h2] at this
        linarith
      have hmemU : x + t • y ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht)]
        calc t * ‖y‖ ≤ t * (2 * ‖h‖) := mul_le_mul_of_nonneg_left hyle (le_of_lt ht)
          _ = 2 * t * ‖h‖ := by ring
          _ < r := htr
      have hmemC : x + t • y ∈ C := by
        have hmemR : x + t • y ∈ (⋃ j : Fin K, (fun z => x + z) '' (V j : Set E)) ∩ U :=
          ⟨Set.mem_iUnion.mpr ⟨k, t • y, (V k).smul_mem _ hyV, rfl⟩, hmemU⟩
        rw [← hCU] at hmemR
        exact hmemR.1
      have hd := Metric.infDist_le_dist_of_mem (x := x + t • h) hmemC
      rw [dist_eq_norm] at hd
      have heq : x + t • h - (x + t • y) = t • (h - y) := by rw [smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt ht), hyd] at hd
      exact hd
    have hle' : Metric.infDist (x + t • h) C / t ≤ Metric.infDist h (⋃ k : Fin K, (V k : Set E)) := by
      rw [Metric.le_infDist hTne]
      intro y hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
      have hb := hbound k
      have h1 : Metric.infDist h (V k : Set E) ≤ dist h y := Metric.infDist_le_dist_of_mem hk
      exact (div_le_iff₀ ht).mpr (by nlinarith)
    have h1 := (div_le_iff₀ ht).mp hle'; linarith
  · have hCne : C.Nonempty := ⟨x, hx⟩
    have hgoal : t * Metric.infDist h (⋃ k : Fin K, (V k : Set E)) ≤ Metric.infDist (x + t • h) C := by
      rw [Metric.le_infDist hCne]
      intro c hc
      by_cases hcx : ‖c - x‖ < r
      · have hmemR : c ∈ (⋃ k : Fin K, (fun y => x + y) '' (V k : Set E)) ∩ U := by
          rw [← hCU]
          exact ⟨hc, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hcx)⟩
        obtain ⟨k, y, hyV, rfl⟩ := Set.mem_iUnion.mp hmemR.1
        have hyT : t⁻¹ • y ∈ ⋃ j : Fin K, (V j : Set E) :=
          Set.mem_iUnion.mpr ⟨k, (V k).smul_mem _ hyV⟩
        have h1 : Metric.infDist h (⋃ j : Fin K, (V j : Set E)) ≤ ‖h - t⁻¹ • y‖ := by
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := h) hyT
        have h2 : t * ‖h - t⁻¹ • y‖ = dist (x + t • h) (x + y) := by
          rw [dist_eq_norm]
          calc t * ‖h - t⁻¹ • y‖ = ‖t‖ * ‖h - t⁻¹ • y‖ := by rw [Real.norm_of_nonneg (le_of_lt ht)]
            _ = ‖t • (h - t⁻¹ • y)‖ := (norm_smul t _).symm
            _ = ‖x + t • h - (x + y)‖ := by
                congr 1; rw [smul_sub, smul_inv_smul₀ (ne_of_gt ht)]; abel
        linarith [mul_le_mul_of_nonneg_left h1 (le_of_lt ht)]
      · push Not at hcx
        have hdt : t * ‖h‖ < ‖c - x‖ := by linarith
        have htri : ‖c - x‖ ≤ ‖x + t • h - c‖ + ‖t • h‖ := by
          have : c - x = -(x + t • h - c) + t • h := by abel
          rw [this]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at htri
        have hdist_ge : t * ‖h‖ ≤ dist (x + t • h) c := by
          rw [dist_eq_norm]; linarith
        have hinf_le : Metric.infDist h (⋃ j : Fin K, (V j : Set E)) ≤ ‖h‖ := by
          simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem
            (x := h) (Set.mem_iUnion.mpr (⟨⟨0, hKpos⟩, (V ⟨0, hKpos⟩).zero_mem⟩ :
              ∃ k : Fin K, (0 : E) ∈ (V k : Set E)))
        nlinarith
    exact hgoal

/-! ### Section D: `ex:sr`, `prop:slack`, `cor:energy` (Parts 7–9) -/

private lemma card_edges_le_mul_div_two {p d : ℕ} {E : Finset (Sym2 (Fin p))} (hE : E ∈ B p d) :
    2 * E.card ≤ p * d := by
  have hdouble : ∑ i : Fin p, (E.filter (fun e => i ∈ e)).card = 2 * E.card := by
    calc ∑ i : Fin p, (E.filter (fun e => i ∈ e)).card
        = ∑ i : Fin p, ∑ e ∈ E, if i ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
      _ = ∑ e ∈ E, ∑ i : Fin p, if i ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hnd : ¬ e.IsDiag := hE.1 e he
            induction e using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
              have hset : Finset.univ.filter (fun i : Fin p => i ∈ s(u, v)) = {u, v} := by
                ext i; simp [Sym2.mem_iff]
              rw [← Finset.card_filter, hset, Finset.card_pair huv]
      _ = 2 * E.card := by simp [mul_comm]
  calc 2 * E.card = ∑ i : Fin p, (E.filter (fun e => i ∈ e)).card := hdouble.symm
    _ ≤ ∑ _i : Fin p, d := Finset.sum_le_sum fun i _ => hE.2 i
    _ = p * d := by simp

private lemma wt_eq_sum_card_const {p : ℕ} {E : Finset (Sym2 (Fin p))}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) (c : ℝ) :
    ∑ i : Fin p, ∑ j : Fin p, (if i < j ∧ s(i, j) ∈ E then c else 0) = (E.card : ℝ) * c := by
  have hbij : (Finset.univ.filter (fun x : Fin p × Fin p => x.1 < x.2 ∧ s(x.1, x.2) ∈ E)).card =
      E.card := by
    refine Finset.card_bij (fun x _ => s(x.1, x.2)) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2.2
    · intro x hx y hy hxy
      have hxlt : x.1 < x.2 := (Finset.mem_filter.mp hx).2.1
      have hylt : y.1 < y.2 := (Finset.mem_filter.mp hy).2.1
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact (lt_asymm hxlt) (h1 ▸ h2 ▸ hylt)
    · intro e he
      have hnd' := hnd e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd'
        rcases lt_or_gt_of_ne huv with h | h
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by rwa [Sym2.eq_swap]⟩,
            Sym2.eq_swap⟩
  calc ∑ i : Fin p, ∑ j : Fin p, (if i < j ∧ s(i, j) ∈ E then c else 0)
      = ∑ x : Fin p × Fin p, (if x.1 < x.2 ∧ s(x.1, x.2) ∈ E then c else 0) :=
          (Fintype.sum_prod_type (fun x : Fin p × Fin p =>
            if x.1 < x.2 ∧ s(x.1, x.2) ∈ E then c else 0)).symm
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Fin p × Fin p => x.1 < x.2 ∧ s(x.1, x.2) ∈ E), c := by
          rw [Finset.sum_filter]
    _ = (E.card : ℝ) * c := by simp [hbij]

private lemma part7 : ∀ (p d : ℕ) (a : ℝ), 2 ≤ p → 1 ≤ d → 0 < a →
    let v1 : Fin p → ℝ := fun i => if i.val = 0 ∨ i.val = 1 then 1 / Real.sqrt 2 else 0
    let v2 : Fin p → ℝ := fun _ => 1 / Real.sqrt (p : ℝ)
    dF (a • Matrix.vecMulVec v1 v1) (Sd p d) = 0 ∧
    (d < p - 1 →
      0 < a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) ∧
      a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) ≤ dF (a • Matrix.vecMulVec v2 v2) (Sd p d) ^ 2) := by
  intro p d a hp hd ha
  dsimp only
  set v1 : Fin p → ℝ := fun i => if i.val = 0 ∨ i.val = 1 then 1 / Real.sqrt 2 else 0
  set v2 : Fin p → ℝ := fun _ => 1 / Real.sqrt (p : ℝ)
  constructor
  · let i0 : Fin p := ⟨0, by omega⟩
    let i1 : Fin p := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let E : Finset (Sym2 (Fin p)) := {s(i0, i1)}
    have hEB : E ∈ B p d := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [E, Finset.mem_singleton] at he
        subst he
        rwa [Sym2.mk_isDiag_iff]
      · intro i
        calc (E.filter (fun e => i ∈ e)).card ≤ E.card := Finset.card_filter_le _ _
          _ = 1 := by simp [E]
          _ ≤ d := hd
    have hmem : a • Matrix.vecMulVec v1 v1 ∈ Omega E := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp [Matrix.transpose_apply, Matrix.vecMulVec_apply]
        left; ring
      · intro i j hij hnotE
        simp only [E, Finset.mem_singleton, Sym2.eq_iff] at hnotE
        push Not at hnotE
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, v1]
        by_cases hi : i.val = 0 ∨ i.val = 1 <;> by_cases hj : j.val = 0 ∨ j.val = 1
        · rcases hi with hi | hi <;> rcases hj with hj | hj
          · exfalso; apply hij; ext; omega
          · exfalso; exact hnotE.1 (Fin.ext hi) (Fin.ext hj)
          · exfalso; exact hnotE.2 (Fin.ext hi) (Fin.ext hj)
          · exfalso; apply hij; ext; omega
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
    refine le_antisymm ?_ (dF_nonneg _ _)
    have h1 : dF (a • Matrix.vecMulVec v1 v1) (Sd p d) ≤
        frob (a • Matrix.vecMulVec v1 v1 - a • Matrix.vecMulVec v1 v1) :=
      dF_le_frob _ _ (Set.mem_biUnion hEB hmem)
    simpa [frob] using h1
  · intro hdp
    have hppos : (0 : ℝ) < p := by positivity
    have hYsym : (a • Matrix.vecMulVec v2 v2).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, Matrix.vecMulVec_apply]; left; ring
    have hpos : 0 < a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) := by
      have h1 : (1 + (d : ℝ)) / (p : ℝ) < 1 := by
        rw [div_lt_one hppos]; exact_mod_cast (show 1 + d < p by omega)
      nlinarith [sq_pos_of_pos ha]
    refine ⟨hpos, ?_⟩
    have hG := isGreatest_wt_union (a • Matrix.vecMulVec v2 v2) hYsym (B p d) ⟨∅, empty_mem_B p d⟩
    obtain ⟨E, hEB, hwtE⟩ := hG.1
    have hW : W (a • Matrix.vecMulVec v2 v2) = a ^ 2 * (1 - 1 / (p : ℝ)) := by
      have hterm : ∀ i j : Fin p, 2 * ((a • Matrix.vecMulVec v2 v2) i j) ^ 2 =
          2 * a ^ 2 / (p : ℝ) ^ 2 := by
        intro i j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, v2, one_div]
        have hs : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hppos)]
        rw [hs]; ring
      unfold W
      simp_rw [hterm]
      -- card handled below
      have heq_sum : ∑ i : Fin p, ∑ j : Fin p,
            (if i < j then 2 * a ^ 2 / (p : ℝ) ^ 2 else 0) =
          ∑ i : Fin p, ∑ j : Fin p,
            (if i < j ∧ s(i, j) ∈ completeEdgesOn (Finset.univ : Finset (Fin p))
              then 2 * a ^ 2 / (p : ℝ) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i < j
        · have hm : s(i, j) ∈ completeEdgesOn (Finset.univ : Finset (Fin p)) := by
            simp [completeEdgesOn, Sym2.mk_isDiag_iff, ne_of_lt h]
          simp [h, hm]
        · simp [h]
      rw [heq_sum]
      have hKcard : (completeEdgesOn (Finset.univ : Finset (Fin p))).card = p * (p - 1) / 2 := by
        have h1 : 2 * (completeEdgesOn (Finset.univ : Finset (Fin p))).card = p * (p - 1) := by
          calc 2 * (completeEdgesOn (Finset.univ : Finset (Fin p))).card
              = ∑ i : Fin p, ((completeEdgesOn Finset.univ).filter (fun e => i ∈ e)).card := by
                  symm
                  calc ∑ i : Fin p, ((completeEdgesOn Finset.univ).filter (fun e => i ∈ e)).card
                      = ∑ i : Fin p, ∑ e ∈ completeEdgesOn Finset.univ, if i ∈ e then 1 else 0 := by
                          refine Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
                    _ = ∑ e ∈ completeEdgesOn Finset.univ, ∑ i : Fin p, if i ∈ e then 1 else 0 :=
                          Finset.sum_comm
                    _ = ∑ _e ∈ completeEdgesOn Finset.univ, 2 := by
                          refine Finset.sum_congr rfl fun e he => ?_
                          have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2.1
                          induction e using Sym2.ind with
                          | _ u v =>
                            have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
                            rw [← Finset.card_filter,
                              show Finset.univ.filter (fun i : Fin p => i ∈ s(u, v)) = {u, v} by
                                ext i; simp [Sym2.mem_iff],
                              Finset.card_pair huv]
                    _ = 2 * (completeEdgesOn Finset.univ).card := by simp [mul_comm]
            _ = ∑ _i : Fin p, (p - 1) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have : (completeEdgesOn (Finset.univ : Finset (Fin p))).filter (fun e => i ∈ e) =
                      (Finset.univ.erase i).image (fun j => s(i, j)) := by
                    ext e; induction e using Sym2.ind with
                    | _ u v =>
                      simp only [Finset.mem_filter, completeEdgesOn, Finset.mem_univ, true_and,
                        and_true, Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_image,
                        Finset.mem_erase, ne_eq, Sym2.eq_iff]
                      constructor
                      · rintro ⟨huv, rfl | rfl⟩
                        · exact ⟨v, Ne.symm huv.1, Or.inl ⟨rfl, rfl⟩⟩
                        · exact ⟨u, huv.1, Or.inr ⟨rfl, rfl⟩⟩
                      · rintro ⟨j, hji, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                        · exact ⟨⟨Ne.symm hji, by simp⟩, Or.inl rfl⟩
                        · exact ⟨⟨hji, by simp⟩, Or.inr rfl⟩
                  rw [this, Finset.card_image_of_injOn]
                  · simp
                  · intro j1 _ j2 _ heq
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
            _ = p * (p - 1) := by simp
        omega
      rw [wt_eq_sum_card_const (fun e he => (Finset.mem_filter.mp he).2.1), hKcard]
      have hcast : ((p * (p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
        have heven : 2 ∣ p * (p - 1) := Nat.even_mul_pred_self p |>.two_dvd
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
        simp
      rw [hcast]; field_simp
    have hwt_le : wt (a • Matrix.vecMulVec v2 v2) E ≤ a ^ 2 * ((d : ℝ) / (p : ℝ)) := by
      have hterm : ∀ i j : Fin p, 2 * ((a • Matrix.vecMulVec v2 v2) i j) ^ 2 =
          2 * a ^ 2 / (p : ℝ) ^ 2 := by
        intro i j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, v2, one_div]
        have hs : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hppos)]
        rw [hs]; ring
      unfold wt
      simp_rw [hterm]
      rw [wt_eq_sum_card_const hEB.1]
      have hcle : (2 : ℝ) * (E.card : ℝ) ≤ (p : ℝ) * (d : ℝ) := by
        exact_mod_cast card_edges_le_mul_div_two hEB
      have : (E.card : ℝ) * (2 * a ^ 2 / (p : ℝ) ^ 2) =
          (2 * (E.card : ℝ)) * (a ^ 2 / (p : ℝ) ^ 2) := by ring
      rw [this]
      calc (2 * (E.card : ℝ)) * (a ^ 2 / (p : ℝ) ^ 2)
          ≤ ((p : ℝ) * (d : ℝ)) * (a ^ 2 / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcle (by positivity)
        _ = a ^ 2 * ((d : ℝ) / (p : ℝ)) := by field_simp
    have heq_sub : a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) =
        a ^ 2 * (1 - 1 / (p : ℝ)) - a ^ 2 * ((d : ℝ) / (p : ℝ)) := by field_simp; ring
    change a ^ 2 * (1 - (1 + (d : ℝ)) / (p : ℝ)) ≤ dF (a • Matrix.vecMulVec v2 v2) (Sd p d) ^ 2
    change W (a • Matrix.vecMulVec v2 v2) - dF (a • Matrix.vecMulVec v2 v2) (Sd p d) ^ 2 =
      wt (a • Matrix.vecMulVec v2 v2) E at hwtE
    linarith

private lemma suppEdges_mem_B {p d : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀ ∈ Sd p d) :
    suppEdges S₀ ∈ B p d := by
  obtain ⟨E, hEB, hSE⟩ := Set.mem_iUnion₂.mp hS₀
  have hsub : suppEdges S₀ ⊆ E := by
    intro e he
    have hnd : ¬ e.IsDiag := by
      simp only [suppEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he.1
    have hnz : Sym2.lift ⟨fun i j => S₀ i j ≠ 0 ∨ S₀ j i ≠ 0, fun i j => by simp [or_comm]⟩ e := by
      simp only [suppEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact he.2
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
      by_contra hnot
      have h1 : S₀ i j = 0 := hSE.2 i j hij hnot
      have h2 : S₀ j i = 0 := hSE.2 j i hij.symm (by rwa [Sym2.eq_swap])
      exact hnz.elim (· h1) (· h2)
  exact ⟨fun e he => hEB.1 e (hsub he), fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hEB.2 i)⟩

private lemma mem_Omega_suppEdges {p : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hSym : S₀.IsSymm) :
    S₀ ∈ Omega (suppEdges S₀) := by
  refine ⟨hSym, ?_⟩
  intro i j hij hnot
  by_contra hnz
  apply hnot
  simp only [suppEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
  exact ⟨hij, Or.inl hnz⟩

private lemma symm_of_mem_Sd {p d : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀ ∈ Sd p d) :
    S₀.IsSymm := by
  obtain ⟨_, _, hSE⟩ := Set.mem_iUnion₂.mp hS₀
  exact hSE.1

private lemma empty_mem_slackEdges {p d : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀ ∈ Sd p d) :
    (∅ : Finset (Sym2 (Fin p))) ∈ slackEdges d (suppEdges S₀) := by
  refine ⟨Finset.disjoint_empty_left _, by simp, ?_⟩
  simpa using (suppEdges_mem_B hS₀).2

private lemma suppEdges_union_mem_B {p d : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀ ∈ Sd p d)
    {E' : Finset (Sym2 (Fin p))} (hE' : E' ∈ slackEdges d (suppEdges S₀)) :
    suppEdges S₀ ∪ E' ∈ B p d := by
  refine ⟨fun e he => ?_, hE'.2.2⟩
  rcases Finset.mem_union.mp he with h | h
  · exact (suppEdges_mem_B hS₀).1 e h
  · exact hE'.2.1 e h

private lemma local_Sd_eq_tanSd {p d : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀ ∈ Sd p d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Matrix (Fin p) (Fin p) ℝ, frob (S - S₀) < δ →
      (S ∈ Sd p d ↔ S ∈ tanSd p d S₀) := by
  have hSym0 := symm_of_mem_Sd hS₀
  have hE0B := suppEdges_mem_B hS₀
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin p, i ≠ j → s(i, j) ∈ suppEdges S₀ → δ ≤ |S₀ i j| := by
    by_cases he : (suppEdges S₀).Nonempty
    · let vals := Finset.univ.filter (fun x : Fin p × Fin p => x.1 ≠ x.2 ∧ s(x.1, x.2) ∈ suppEdges S₀)
      have hvne : vals.Nonempty := by
        obtain ⟨e, he'⟩ := he
        have hnd := hE0B.1 e he'
        induction e using Sym2.ind with
        | _ i j =>
          exact ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rwa [Sym2.mk_isDiag_iff] at hnd, he'⟩⟩
      obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image vals (fun x => |S₀ x.1 x.2|) hvne
      have hxf := (Finset.mem_filter.mp hx).2
      have hpos : 0 < |S₀ x.1 x.2| := by
        have hmem := hxf.2
        simp only [suppEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hsym_ij : S₀ x.2 x.1 = S₀ x.1 x.2 := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hSym0 x.1) x.2
        have hnz : S₀ x.1 x.2 ≠ 0 := hmem.2.elim id (fun h => by rwa [hsym_ij] at h)
        exact abs_pos.mpr hnz
      exact ⟨|S₀ x.1 x.2|, hpos, fun i j hij hm => hmin (i, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hm⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      exact ⟨1, one_pos, fun _ _ _ hm => by simp [he] at hm⟩
  obtain ⟨δ, hδpos, hδlb⟩ := hδ
  refine ⟨δ, hδpos, fun S hSlt => ?_⟩
  constructor
  · intro hS
    obtain ⟨E, hEB, hSE⟩ := Set.mem_iUnion₂.mp hS
    have hE0sub : suppEdges S₀ ⊆ E := by
      intro e he
      have hnd := hE0B.1 e he
      induction e using Sym2.ind with
      | _ i j =>
        have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
        have hlb := hδlb i j hij he
        have hdiff : |S i j - S₀ i j| < δ := by
          have h1 : (S i j - S₀ i j) ^ 2 ≤ frob (S - S₀) ^ 2 := by
            rw [frob_sq]
            calc (S i j - S₀ i j) ^ 2
                ≤ ∑ j' : Fin p, (S - S₀) i j' ^ 2 :=
                  Finset.single_le_sum (f := fun j' => (S - S₀) i j' ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              _ ≤ ∑ i' : Fin p, ∑ j' : Fin p, (S - S₀) i' j' ^ 2 :=
                  Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, (S - S₀) i' j' ^ 2)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    (Finset.mem_univ i)
          have h2 : frob (S - S₀) ^ 2 < δ ^ 2 := by nlinarith [frob_nonneg (S - S₀)]
          have : |S i j - S₀ i j| ^ 2 < δ ^ 2 := by rw [sq_abs]; linarith
          nlinarith [abs_nonneg (S i j - S₀ i j)]
        have hSnz : S i j ≠ 0 := by
          intro h0; rw [h0, zero_sub, abs_neg] at hdiff; linarith
        by_contra hnot
        exact hSnz (hSE.2 i j hij hnot)
    refine Set.mem_biUnion (show E \ suppEdges S₀ ∈ slackEdges d (suppEdges S₀) from ?_) ?_
    · refine ⟨Finset.sdiff_disjoint, fun e he => hEB.1 e (Finset.mem_sdiff.mp he).1, ?_⟩
      rw [Finset.union_sdiff_of_subset hE0sub]
      exact hEB.2
    · rwa [Finset.union_sdiff_of_subset hE0sub]
  · intro hS
    obtain ⟨E', hE', hSE'⟩ := Set.mem_iUnion₂.mp hS
    exact Set.mem_biUnion (suppEdges_union_mem_B hS₀ hE') hSE'

private lemma S0_mem_Omega_union {p d : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀ ∈ Sd p d)
    {E' : Finset (Sym2 (Fin p))} : S₀ ∈ Omega (suppEdges S₀ ∪ E') := by
  have h := mem_Omega_suppEdges (symm_of_mem_Sd hS₀)
  exact ⟨h.1, fun i j hij hnot => h.2 i j hij (fun hm => hnot (Finset.mem_union_left _ hm))⟩

private lemma part8 : ∀ (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ), S₀ ∈ Sd p d →
    frobTangentCone (Sd p d) S₀ = tanSd p d S₀ ∧
    ∀ h : Matrix (Fin p) (Fin p) ℝ, h.IsSymm →
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        dF (S₀ + t • h) (Sd p d) = t * dF h (tanSd p d S₀) := by
  intro p d S₀ hS₀
  obtain ⟨δ, hδpos, hloc⟩ := local_Sd_eq_tanSd hS₀
  have hE0 := empty_mem_slackEdges hS₀
  have htan_eq : frobTangentCone (Sd p d) S₀ = tanSd p d S₀ := by
    ext h
    constructor
    · rintro ⟨t, w, htpos, ht0, hw0, hmem⟩
      have hev_r : ∀ᶠ n in atTop, frob (t n • w n) < δ := by
        have hwn : Tendsto (fun n => frob (w n)) atTop (nhds (frob h)) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hw0
          simp only [Real.norm_eq_abs]
          rw [abs_le]
          constructor
          · have h1 := frob_add_le (w n) (h - w n)
            rw [add_sub_cancel] at h1
            have h2 : frob (h - w n) = frob (w n - h) := frob_sub_comm h (w n)
            linarith
          · have h1 := frob_add_le h (w n - h)
            rw [add_sub_cancel] at h1
            linarith
        have hprod := ht0.mul hwn
        simp only [zero_mul] at hprod
        filter_upwards [hprod.eventually (gt_mem_nhds hδpos)] with n hn
        rwa [frob_smul, abs_of_pos (htpos n)]
      have hev_tan : ∀ᶠ n in atTop, ∃ E' ∈ slackEdges d (suppEdges S₀),
          w n ∈ Omega (suppEdges S₀ ∪ E') := by
        filter_upwards [hev_r] with n hn
        have hn' : frob ((S₀ + t n • w n) - S₀) < δ := by simpa using hn
        have hT := (hloc _ hn').mp (hmem n)
        obtain ⟨E', hE', hOE'⟩ := Set.mem_iUnion₂.mp hT
        refine ⟨E', hE', ?_⟩
        have hS0O := S0_mem_Omega_union (E' := E') hS₀
        refine ⟨?_, ?_⟩
        · ext i j
          have h1 := congrFun (congrFun hOE'.1 i) j
          have h2 := congrFun (congrFun hS0O.1 i) j
          simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
          have : t n * w n j i = t n * w n i j := by linarith
          exact mul_left_cancel₀ (ne_of_gt (htpos n)) this
        · intro i j hij hnot
          have h1 := hOE'.2 i j hij hnot
          have h2 := hS0O.2 i j hij hnot
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h2, zero_add] at h1
          exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt (htpos n))
      have hfin : (slackEdges d (suppEdges S₀)).Finite := Set.toFinite _
      have hfreq : ∃ E' ∈ slackEdges d (suppEdges S₀),
          ∃ᶠ n in atTop, w n ∈ Omega (suppEdges S₀ ∪ E') := by
        by_contra hno
        push Not at hno
        have hall : ∀ᶠ n in atTop, ∀ E' ∈ hfin.toFinset, w n ∉ Omega (suppEdges S₀ ∪ E') := by
          have : ∀ E' : {E' // E' ∈ hfin.toFinset}, ∀ᶠ n in atTop, w n ∉ Omega (suppEdges S₀ ∪ E'.1) :=
            fun E' => hno E'.1 (hfin.mem_toFinset.mp E'.2)
          filter_upwards [Filter.eventually_all.mpr this] with n hn E' hE'
          exact hn ⟨E', hE'⟩
        obtain ⟨n, ⟨E', hE', hO⟩, hnot⟩ := (hev_tan.and hall).exists
        exact hnot E' (hfin.mem_toFinset.mpr hE') hO
      obtain ⟨E', hE', hfreqE'⟩ := hfreq
      refine Set.mem_biUnion hE' ⟨?_, ?_⟩
      · ext i j
        have hzero : frob (hᵀ - h) = 0 := by
          refine le_antisymm ?_ (frob_nonneg _)
          refine le_of_forall_pos_le_add fun ε hε => ?_
          rw [zero_add]
          obtain ⟨n, hO, hlt⟩ := (hfreqE'.and_eventually (hw0.eventually (gt_mem_nhds (by linarith : 0 < ε / 2)))).exists
          have hwt : frob ((w n)ᵀ - w n) = 0 := by
            rw [frob_eq_zero_iff]; exact sub_eq_zero.mpr hO.1
          have ht_eq : frob (hᵀ - (w n)ᵀ) = frob (w n - h) := by
            unfold frob; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.sub_apply, Matrix.transpose_apply]; ring
          have h1 := frob_sub_le_add hᵀ (w n)ᵀ h
          have h2 := frob_sub_le_add (w n)ᵀ (w n) h
          linarith
        have := (frob_eq_zero_iff _).mp hzero
        exact congrFun (congrFun (sub_eq_zero.mp this) i) j
      · intro i j hij hnot
        have hzero : |h i j| = 0 := by
          refine le_antisymm ?_ (abs_nonneg _)
          refine le_of_forall_pos_le_add fun ε hε => ?_
          rw [zero_add]
          obtain ⟨n, hO, hlt⟩ := (hfreqE'.and_eventually (hw0.eventually (gt_mem_nhds hε))).exists
          have h1 := hO.2 i j hij hnot
          have h2 : |w n i j - h i j| ≤ frob (w n - h) := by
            have hsq : (w n i j - h i j) ^ 2 ≤ frob (w n - h) ^ 2 := by
              rw [frob_sq]
              calc (w n i j - h i j) ^ 2
                  ≤ ∑ j' : Fin p, (w n - h) i j' ^ 2 :=
                    Finset.single_le_sum (f := fun j' => (w n - h) i j' ^ 2)
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
                _ ≤ ∑ i' : Fin p, ∑ j' : Fin p, (w n - h) i' j' ^ 2 :=
                    Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, (w n - h) i' j' ^ 2)
                      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                      (Finset.mem_univ i)
            rw [← sq_abs] at hsq
            nlinarith [abs_nonneg (w n i j - h i j), frob_nonneg (w n - h)]
          rw [h1, zero_sub, abs_neg] at h2
          linarith
        exact abs_eq_zero.mp hzero
    · intro hh
      obtain ⟨E', hE', hhO⟩ := Set.mem_iUnion₂.mp hh
      let t : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 1) * (frob h + 1))
      refine ⟨t, fun _ => h, fun n => div_pos hδpos (mul_pos (by positivity) (by linarith [frob_nonneg h])),
        ?_, by simp [frob], ?_⟩
      · have hle : ∀ n, t n ≤ (δ / 2) * (1 / ((n : ℝ) + 1)) := fun n => by
          simp only [t]
          have h1 : (1 : ℝ) ≤ frob h + 1 := by linarith [frob_nonneg h]
          have h2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
          calc δ / (2 * ((n : ℝ) + 1) * (frob h + 1))
              ≤ δ / (2 * ((n : ℝ) + 1) * 1) :=
                div_le_div_of_nonneg_left (le_of_lt hδpos) (by linarith)
                  (mul_le_mul_of_nonneg_left h1 (le_of_lt h2))
            _ = (δ / 2) * (1 / ((n : ℝ) + 1)) := by field_simp
        refine squeeze_zero (fun n => le_of_lt (div_pos hδpos (mul_pos (by positivity) (by linarith [frob_nonneg h])))) hle ?_
        simpa using (tendsto_const_nhds (x := δ / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      · intro n
        have hS0O := S0_mem_Omega_union (E' := E') hS₀
        refine Set.mem_biUnion (suppEdges_union_mem_B hS₀ hE') ⟨?_, ?_⟩
        · ext i j
          have h1 := congrFun (congrFun hS0O.1 i) j
          have h2 := congrFun (congrFun hhO.1 i) j
          simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
          rw [h1, h2]
        · intro i j hij hnot
          simp [hS0O.2 i j hij hnot, hhO.2 i j hij hnot]
  refine ⟨htan_eq, ?_⟩
  intro h hSym
  have hev_r : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * t * frob h < δ := by
    have hcont : Tendsto (fun t : ℝ => 2 * t * frob h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 : ℝ) * t) (nhds (0 : ℝ)) (nhds (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      have h2 : Tendsto (fun t : ℝ => (2 : ℝ) * t * frob h) (nhds (0 : ℝ)) (nhds (2 * 0 * frob h)) :=
        h1.mul tendsto_const_nhds
      simpa using h2.mono_left nhdsWithin_le_nhds
    exact hcont.eventually (gt_mem_nhds hδpos)
  filter_upwards [self_mem_nhdsWithin, hev_r] with t (ht : 0 < t) htr
  have hS0T : S₀ ∈ tanSd p d S₀ := Set.mem_biUnion hE0 (S0_mem_Omega_union hS₀)
  have hshift : ∀ E' ∈ slackEdges d (suppEdges S₀),
      proj (S₀ + t • h) (suppEdges S₀ ∪ E') = S₀ + t • proj h (suppEdges S₀ ∪ E') := by
    intro E' _
    ext i j
    simp only [proj, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hcond : i = j ∨ s(i, j) ∈ suppEdges S₀ ∪ E'
    · rcases hcond with h | h <;> simp [h]
    · push Not at hcond
      have h0 : S₀ i j = 0 := (S0_mem_Omega_union (E' := E') hS₀).2 i j hcond.1 hcond.2
      simp [hcond.1, hcond.2, h0]
  have hfrob_shift : ∀ E' ∈ slackEdges d (suppEdges S₀),
      frob (S₀ + t • h - proj (S₀ + t • h) (suppEdges S₀ ∪ E')) =
        t * frob (h - proj h (suppEdges S₀ ∪ E')) := by
    intro E' hE'
    rw [hshift E' hE', show S₀ + t • h - (S₀ + t • proj h (suppEdges S₀ ∪ E')) =
      t • (h - proj h (suppEdges S₀ ∪ E')) by rw [smul_sub]; abel,
      frob_smul, abs_of_pos ht]
  have hFne : (slackEdges d (suppEdges S₀)).Nonempty := ⟨∅, hE0⟩
  have hsymYt : (S₀ + t • h).IsSymm := (symm_of_mem_Sd hS₀).add (hSym.smul t)
  refine le_antisymm ?_ ?_
  · have hle : ∀ E' ∈ slackEdges d (suppEdges S₀),
        dF (S₀ + t • h) (Sd p d) ≤ t * frob (h - proj h (suppEdges S₀ ∪ E')) := by
      intro E' hE'
      rw [← hfrob_shift E' hE']
      exact dF_le_frob _ _ (Set.mem_biUnion (suppEdges_union_mem_B hS₀ hE')
        (proj_mem_Omega _ hsymYt _))
    obtain ⟨E', hE', hdF, _⟩ := dF_union_Omega_eq h hSym
      ((fun E' => suppEdges S₀ ∪ E') '' slackEdges d (suppEdges S₀))
      ⟨suppEdges S₀ ∪ ∅, ∅, hE0, rfl⟩
    obtain ⟨E'', hE'', rfl⟩ := hE'
    have htan_eq' : tanSd p d S₀ =
        ⋃ E ∈ (fun E' => suppEdges S₀ ∪ E') '' slackEdges d (suppEdges S₀), Omega E := by
      simp [tanSd]
    rw [htan_eq', hdF]
    exact hle E'' hE''
  · obtain ⟨E, hEB, hdF, _⟩ := dF_union_Omega_eq (S₀ + t • h) hsymYt (B p d) ⟨∅, empty_mem_B p d⟩
    change dF (S₀ + t • h) (Sd p d) = frob (S₀ + t • h - proj (S₀ + t • h) E) at hdF
    have hle_th : frob (S₀ + t • h - proj (S₀ + t • h) E) ≤ t * frob h := by
      rw [← hdF]
      have := dF_le_frob (S₀ + t • h) S₀ hS₀
      simpa [frob_smul, abs_of_pos ht] using this
    have hnear : frob (proj (S₀ + t • h) E - S₀) < δ := by
      have htri := frob_sub_le_add (proj (S₀ + t • h) E) (S₀ + t • h) S₀
      rw [frob_sub_comm (proj (S₀ + t • h) E) (S₀ + t • h)] at htri
      have h2 : frob (S₀ + t • h - S₀) = t * frob h := by
        simpa [frob_smul, abs_of_pos ht] using (rfl : frob (S₀ + t • h - S₀) = _)
      linarith
    have hmemT := (hloc _ hnear).mp (Set.mem_biUnion hEB (proj_mem_Omega _ hsymYt E))
    obtain ⟨E', hE', hOE'⟩ := Set.mem_iUnion₂.mp hmemT
    have h1 : t * dF h (tanSd p d S₀) ≤ t * frob (h - proj h (suppEdges S₀ ∪ E')) :=
      mul_le_mul_of_nonneg_left
        (dF_le_frob h _ (Set.mem_biUnion hE' (proj_mem_Omega h hSym _))) (le_of_lt ht)
    rw [← hfrob_shift E' hE'] at h1
    have h2 : frob (S₀ + t • h - proj (S₀ + t • h) (suppEdges S₀ ∪ E')) ≤
        frob (S₀ + t • h - proj (S₀ + t • h) E) :=
      frob_sub_proj_le (S₀ + t • h) hsymYt (suppEdges S₀ ∪ E') hOE'
    linarith [hdF]

private lemma wt_union_disjoint {p : ℕ} (Y : Matrix (Fin p) (Fin p) ℝ)
    {E₁ E₂ : Finset (Sym2 (Fin p))} (hd : Disjoint E₁ E₂) :
    wt Y (E₁ ∪ E₂) = wt Y E₁ + wt Y E₂ := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j
  · by_cases h1 : s(i, j) ∈ E₁
    · have h2 : s(i, j) ∉ E₂ := Finset.disjoint_left.mp hd h1
      simp [hlt, h1, h2]
    · by_cases h2 : s(i, j) ∈ E₂ <;> simp [hlt, h1, h2]
  · simp [hlt]

private lemma W_vecMulVec_unit {p : ℕ} {v : Fin p → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    frob (Matrix.vecMulVec v v) = 1 ∧
    W (Matrix.vecMulVec v v) = 1 - ∑ i, v i ^ 4 := by
  have hsq : frob (Matrix.vecMulVec v v) ^ 2 = 1 := by
    rw [frob_sq]
    have : ∑ i : Fin p, ∑ j : Fin p, (v i * v j) ^ 2 = (∑ i, v i ^ 2) * (∑ j, v j ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.vecMulVec_apply]
    rw [this, hv, one_mul]
  refine ⟨by nlinarith [frob_nonneg (Matrix.vecMulVec v v)], ?_⟩
  have hsym := sum_symm_eq_diag_add_two_lt (fun i j : Fin p => (v i * v j) ^ 2)
    (fun i j => by ring)
  have hsum_sq : ∑ i : Fin p, ∑ j : Fin p, (v i * v j) ^ 2 = 1 := by
    simpa [frob_sq, Matrix.vecMulVec_apply] using hsq
  rw [hsum_sq] at hsym
  have hdiag : ∑ i : Fin p, (v i * v i) ^ 2 = ∑ i, v i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hW : W (Matrix.vecMulVec v v) = 2 * ∑ i : Fin p, ∑ j : Fin p,
      if i < j then (v i * v j) ^ 2 else 0 := by
    unfold W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h, Matrix.vecMulVec_apply]
  linarith

private lemma part9 : ∀ (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ),
    S₀ ∈ Sd p d → (∑ i, v i ^ 2 = 1) →
    let h := Matrix.vecMulVec v v
    frob h = 1 ∧
    IsGreatest {m | ∃ E' ∈ slackEdges d (suppEdges S₀), m = wt h E'}
      (1 - ∑ i, v i ^ 4 - wt h (suppEdges S₀) - dF h (tanSd p d S₀) ^ 2) := by
  intro p d S₀ v hS₀ hv
  dsimp only
  set h := Matrix.vecMulVec v v
  have ⟨hfrob, hW⟩ := W_vecMulVec_unit hv
  have hsym : h.IsSymm := by ext i j; simp [h, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  refine ⟨hfrob, ?_⟩
  let F : Set (Finset (Sym2 (Fin p))) := (fun E' => suppEdges S₀ ∪ E') '' slackEdges d (suppEdges S₀)
  have htan : tanSd p d S₀ = ⋃ E ∈ F, Omega E := by simp [tanSd, F]
  have hFne : F.Nonempty := ⟨suppEdges S₀ ∪ ∅, ∅, empty_mem_slackEdges hS₀, rfl⟩
  have hG := isGreatest_wt_union h hsym F hFne
  rw [← htan, hW] at hG
  refine ⟨?_, ?_⟩
  · obtain ⟨E, ⟨E', hE', rfl⟩, hwt⟩ := hG.1
    refine ⟨E', hE', ?_⟩
    rw [wt_union_disjoint h hE'.1.symm] at hwt
    linarith
  · rintro _ ⟨E', hE', rfl⟩
    have hmem : wt h (suppEdges S₀ ∪ E') ≤ 1 - ∑ i, v i ^ 4 - dF h (tanSd p d S₀) ^ 2 :=
      hG.2 ⟨suppEdges S₀ ∪ E', ⟨E', hE', rfl⟩, rfl⟩
    rw [wt_union_disjoint h hE'.1.symm] at hmem
    linarith

/-! ### Section E: `lem:factor`, `thm:spike`, `prop:clique` (Parts 10–12) -/

private lemma mod_eq_sub_or {a k : ℕ} (ha : a < 2 * k) :
    a % k = if a < k then a else a - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma circulant_edges_spec (k t : ℕ) (hk : 2 * t < k) :
    let E : Finset (Sym2 (Fin k)) :=
      Finset.univ.biUnion fun i : Fin k =>
        (Finset.Icc 1 t).image fun m => s(i, ⟨(i.val + m) % k, Nat.mod_lt _ (by omega)⟩)
    (∀ e ∈ E, ¬ e.IsDiag) ∧
    (∀ i : Fin k, (E.filter (fun e => i ∈ e)).card = 2 * t) ∧
    E.card = k * t := by
  intro E
  have hnd : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_Icc] at he
    obtain ⟨i, m, ⟨hm1, hmt⟩, rfl⟩ := he
    rw [Sym2.mk_isDiag_iff]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    rw [mod_eq_sub_or (by omega)] at hv
    split_ifs at hv <;> omega
  have hdeg : ∀ i : Fin k, (E.filter (fun e => i ∈ e)).card = 2 * t := by
    intro i
    let fwd : Finset (Sym2 (Fin k)) := (Finset.Icc 1 t).image fun m =>
      s(i, ⟨(i.val + m) % k, Nat.mod_lt _ (by omega)⟩)
    let bwd : Finset (Sym2 (Fin k)) := (Finset.Icc 1 t).image fun m =>
      s(⟨(i.val + k - m) % k, Nat.mod_lt _ (by omega)⟩, i)
    have hset : E.filter (fun e => i ∈ e) = fwd ∪ bwd := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, E, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Finset.mem_Icc, fwd, bwd]
      constructor
      · rintro ⟨⟨j, m, ⟨hm1, hmt⟩, rfl⟩, hmem⟩
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | hji
        · exact Or.inl ⟨m, ⟨hm1, hmt⟩, rfl⟩
        · refine Or.inr ⟨m, ⟨hm1, hmt⟩, ?_⟩
          have hv : i.val = (j.val + m) % k := congrArg Fin.val hji
          have hjv : j.val = (i.val + k - m) % k := by
            rw [mod_eq_sub_or (by omega)] at hv
            rw [mod_eq_sub_or (by omega)]
            split_ifs at hv ⊢ <;> omega
          have hj_eq : j = ⟨(i.val + k - m) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hjv
          rw [← hj_eq, ← hji]
      · rintro (⟨m, ⟨hm1, hmt⟩, rfl⟩ | ⟨m, ⟨hm1, hmt⟩, rfl⟩)
        · exact ⟨⟨i, m, ⟨hm1, hmt⟩, rfl⟩, by simp [Sym2.mem_iff]⟩
        · refine ⟨⟨⟨(i.val + k - m) % k, Nat.mod_lt _ (by omega)⟩, m, ⟨hm1, hmt⟩, ?_⟩,
            by simp [Sym2.mem_iff]⟩
          have hv' : ((i.val + k - m) % k + m) % k = i.val := by
            have h1 : (i.val + k - m) % k = if i.val + k - m < k then i.val + k - m else i.val - m := by
              rw [mod_eq_sub_or (by omega)]; split_ifs <;> omega
            rw [h1]
            split_ifs with hlt
            · rw [show i.val + k - m + m = i.val + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt i.isLt]
            · rw [show i.val - m + m = i.val by omega, Nat.mod_eq_of_lt i.isLt]
          congr 2
    have hdisj : Disjoint fwd bwd := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [fwd, bwd, Finset.mem_image, Finset.mem_Icc] at h1 h2
      obtain ⟨m1, ⟨h1a, h1b⟩, rfl⟩ := h1
      obtain ⟨m2, ⟨h2a, h2b⟩, heq⟩ := h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · have := congrArg Fin.val ha
        simp only [Fin.val_mk] at this
        have hme := mod_eq_sub_or (a := i.val + k - m2) (k := k) (by omega)
        rw [hme] at this; split_ifs at this <;> omega
      · have := congrArg Fin.val ha
        simp only [Fin.val_mk] at this
        have hme1 := mod_eq_sub_or (a := i.val + m1) (k := k) (by omega)
        have hme2 := mod_eq_sub_or (a := i.val + k - m2) (k := k) (by omega)
        rw [hme1, hme2] at this; split_ifs at this <;> omega
    have hcfwd : fwd.card = t := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hb⟩ | ⟨ha, _⟩
        · have := congrArg Fin.val hb; dsimp only at this
          have h1 := mod_eq_sub_or (a := i.val + m1) (k := k) (by omega)
          have h2 := mod_eq_sub_or (a := i.val + m2) (k := k) (by omega)
          rw [h1, h2] at this; split_ifs at this <;> omega
        · have := congrArg Fin.val ha; dsimp only at this
          have h2 := mod_eq_sub_or (a := i.val + m2) (k := k) (by omega)
          rw [h2] at this; split_ifs at this <;> omega
    have hcbwd : bwd.card = t := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · have := congrArg Fin.val ha; dsimp only at this
          have h1 := mod_eq_sub_or (a := i.val + k - m1) (k := k) (by omega)
          have h2 := mod_eq_sub_or (a := i.val + k - m2) (k := k) (by omega)
          rw [h1, h2] at this; split_ifs at this <;> omega
        · have := congrArg Fin.val hb; dsimp only at this
          have h2 := mod_eq_sub_or (a := i.val + k - m2) (k := k) (by omega)
          rw [h2] at this; split_ifs at this <;> omega
    rw [hset, Finset.card_union_of_disjoint hdisj, hcfwd, hcbwd]; ring
  have hcard : E.card = k * t := by
    have hdouble : 2 * E.card = ∑ i : Fin k, (E.filter (fun e => i ∈ e)).card := by
      symm
      calc ∑ i : Fin k, (E.filter (fun e => i ∈ e)).card
          = ∑ i : Fin k, ∑ e ∈ E, if i ∈ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
        _ = ∑ e ∈ E, ∑ i : Fin k, if i ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ _e ∈ E, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              have := hnd e he
              induction e using Sym2.ind with
              | _ u v =>
                have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at this
                rw [← Finset.card_filter,
                  show Finset.univ.filter (fun i : Fin k => i ∈ s(u, v)) = {u, v} by
                    ext i; simp [Sym2.mem_iff], Finset.card_pair huv]
        _ = 2 * E.card := by simp [mul_comm]
    simp_rw [hdeg] at hdouble
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdouble
    have : 2 * E.card = 2 * (k * t) := by rw [hdouble]; ring
    omega
  exact ⟨hnd, hdeg, hcard⟩

private lemma part10 : ∀ (k d : ℕ), 1 ≤ k → d ≤ k - 1 →
    IsGreatest {m | ∃ E ∈ B k d, m = E.card} (k * d / 2) := by
  intro k d hk hdk
  refine ⟨?_, ?_⟩
  · by_cases htop : d = k - 1
    · subst htop
      refine ⟨completeEdgesOn (Finset.univ : Finset (Fin k)), ⟨?_, ?_⟩, ?_⟩
      · intro e he; exact (Finset.mem_filter.mp he).2.1
      · intro i
        have : (completeEdgesOn (Finset.univ : Finset (Fin k))).filter (fun e => i ∈ e) =
            (Finset.univ.erase i).image (fun j => s(i, j)) := by
          ext e; induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, completeEdgesOn, Finset.mem_univ, true_and, and_true,
              Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_image, Finset.mem_erase, ne_eq,
              Sym2.eq_iff]
            constructor
            · rintro ⟨huv, rfl | rfl⟩
              · exact ⟨v, Ne.symm huv.1, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨u, huv.1, Or.inr ⟨rfl, rfl⟩⟩
            · rintro ⟨j, hji, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact ⟨⟨Ne.symm hji, by simp⟩, Or.inl rfl⟩
              · exact ⟨⟨hji, by simp⟩, Or.inr rfl⟩
        rw [this, Finset.card_image_of_injOn]
        · simp
        · intro j1 _ j2 _ heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
      · have hdouble : 2 * (completeEdgesOn (Finset.univ : Finset (Fin k))).card = k * (k - 1) := by
          calc 2 * (completeEdgesOn (Finset.univ : Finset (Fin k))).card
              = ∑ i : Fin k, ((completeEdgesOn Finset.univ).filter (fun e => i ∈ e)).card := by
                  symm
                  calc ∑ i : Fin k, ((completeEdgesOn Finset.univ).filter (fun e => i ∈ e)).card
                      = ∑ i : Fin k, ∑ e ∈ completeEdgesOn Finset.univ, if i ∈ e then 1 else 0 := by
                          refine Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
                    _ = ∑ e ∈ completeEdgesOn Finset.univ, ∑ i : Fin k, if i ∈ e then 1 else 0 :=
                          Finset.sum_comm
                    _ = ∑ _e ∈ completeEdgesOn Finset.univ, 2 := by
                          refine Finset.sum_congr rfl fun e he => ?_
                          have hnd := (Finset.mem_filter.mp he).2.1
                          induction e using Sym2.ind with
                          | _ u v =>
                            have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
                            rw [← Finset.card_filter,
                              show Finset.univ.filter (fun i : Fin k => i ∈ s(u, v)) = {u, v} by
                                ext i; simp [Sym2.mem_iff], Finset.card_pair huv]
                    _ = 2 * (completeEdgesOn Finset.univ).card := by simp [mul_comm]
            _ = ∑ _i : Fin k, (k - 1) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have : (completeEdgesOn (Finset.univ : Finset (Fin k))).filter (fun e => i ∈ e) =
                      (Finset.univ.erase i).image (fun j => s(i, j)) := by
                    ext e; induction e using Sym2.ind with
                    | _ u v =>
                      simp only [Finset.mem_filter, completeEdgesOn, Finset.mem_univ, true_and,
                        and_true, Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_image,
                        Finset.mem_erase, ne_eq, Sym2.eq_iff]
                      constructor
                      · rintro ⟨huv, rfl | rfl⟩
                        · exact ⟨v, Ne.symm huv.1, Or.inl ⟨rfl, rfl⟩⟩
                        · exact ⟨u, huv.1, Or.inr ⟨rfl, rfl⟩⟩
                      · rintro ⟨j, hji, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                        · exact ⟨⟨Ne.symm hji, by simp⟩, Or.inl rfl⟩
                        · exact ⟨⟨hji, by simp⟩, Or.inr rfl⟩
                  rw [this, Finset.card_image_of_injOn]
                  · simp
                  · intro j1 _ j2 _ heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
            _ = k * (k - 1) := by simp
        omega
    · have hlt : d < k - 1 := lt_of_le_of_ne hdk htop
      rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hkt : 2 * t < k := by omega
        obtain ⟨hnd, hdeg, hcard⟩ := circulant_edges_spec k t hkt
        refine ⟨_, ⟨hnd, fun i => by rw [hdeg i]; omega⟩, ?_⟩
        rw [hcard]; rw [show t + t = 2 * t by omega, show k * (2 * t) = 2 * (k * t) by ring]; omega
      · rcases Nat.even_or_odd k with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · have hts : t < s := by omega
          have hkt : 2 * t < s + s := by omega
          obtain ⟨hndG, hdegG, hcardG⟩ := circulant_edges_spec (s + s) t hkt
          let G : Finset (Sym2 (Fin (s + s))) :=
            Finset.univ.biUnion fun i : Fin (s + s) =>
              (Finset.Icc 1 t).image fun m => s(i, ⟨(i.val + m) % (s + s), Nat.mod_lt _ (by omega)⟩)
          let M : Finset (Sym2 (Fin (s + s))) :=
            (Finset.range s).image fun j =>
              s(⟨j % (s + s), Nat.mod_lt _ (by omega)⟩, ⟨(j + s) % (s + s), Nat.mod_lt _ (by omega)⟩)
          have hdisj : Disjoint G M := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            simp only [G, M, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_Icc, Finset.mem_range] at h1 h2
            obtain ⟨i, m, ⟨hm1, hmt⟩, rfl⟩ := h1
            obtain ⟨j, hj, heq⟩ := h2
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              (have h1' := congrArg Fin.val ha; have h2' := congrArg Fin.val hb;
               dsimp only at h1' h2';
               try rw [Nat.mod_eq_of_lt (by omega : j < s + s)] at h1'
               try rw [Nat.mod_eq_of_lt (by omega : j < s + s)] at h2'
               try rw [Nat.mod_eq_of_lt (by omega : j + s < s + s)] at h1'
               try rw [Nat.mod_eq_of_lt (by omega : j + s < s + s)] at h2'
               try rw [mod_eq_sub_or (by omega)] at h1'
               try rw [mod_eq_sub_or (by omega)] at h2'
               split_ifs at h1' h2' <;> omega)
          have hndM : ∀ e ∈ M, ¬ e.IsDiag := by
            intro e he
            simp only [M, Finset.mem_image, Finset.mem_range] at he
            obtain ⟨j, hj, rfl⟩ := he
            rw [Sym2.mk_isDiag_iff]
            intro heq; have := congrArg Fin.val heq; dsimp only at this
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
          have hdegM : ∀ i : Fin (s + s), (M.filter (fun e => i ∈ e)).card ≤ 1 := by
            intro i
            refine Finset.card_le_one.mpr fun e1 h1 e2 h2 => ?_
            simp only [Finset.mem_filter, M, Finset.mem_image, Finset.mem_range] at h1 h2
            obtain ⟨⟨j1, hj1, rfl⟩, hi1⟩ := h1
            obtain ⟨⟨j2, hj2, rfl⟩, hi2⟩ := h2
            rw [Sym2.mem_iff] at hi1 hi2
            have hj : j1 = j2 := by
              rcases hi1 with rfl | rfl <;> rcases hi2 with h | h <;>
                (have := congrArg Fin.val h; dsimp only at this;
                 rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
            subst hj; rfl
          have hcardM : M.card = s := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro j1 hj1 j2 hj2 heq
              simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
                (have := congrArg Fin.val ha; dsimp only at this;
                 rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
          refine ⟨G ∪ M, ⟨fun e he => (Finset.mem_union.mp he).elim (hndG e) (hndM e), fun i => ?_⟩, ?_⟩
          · rw [Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj), hdegG i]
            have := hdegM i; omega
          · rw [Finset.card_union_of_disjoint hdisj, hcardG, hcardM]
            have : (s + s) * (2 * t + 1) = 2 * ((s + s) * t + s) := by ring
            omega
        · have hts : t < s := by omega
          have hkt : 2 * t < 2 * s + 1 := by omega
          obtain ⟨hndG, hdegG, hcardG⟩ := circulant_edges_spec (2 * s + 1) t hkt
          let G : Finset (Sym2 (Fin (2 * s + 1))) :=
            Finset.univ.biUnion fun i : Fin (2 * s + 1) =>
              (Finset.Icc 1 t).image fun m =>
                s(i, ⟨(i.val + m) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩)
          let mkV (r : ℕ) : Fin (2 * s + 1) := ⟨(r * s) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
          have hmkV_inj : ∀ r1 r2 : ℕ, r1 < 2 * s + 1 → r2 < 2 * s + 1 →
              mkV r1 = mkV r2 → r1 = r2 := by
            intro r1 r2 h1 h2 heq
            have hv : (r1 * s) % (2 * s + 1) = (r2 * s) % (2 * s + 1) := congrArg Fin.val heq
            have h2s : (2 * r1 * s) % (2 * s + 1) = (2 * r2 * s) % (2 * s + 1) := by
              have ha : 2 * r1 * s = 2 * (r1 * s) := by ring
              have hb : 2 * r2 * s = 2 * (r2 * s) := by ring
              rw [ha, hb, Nat.mul_mod, hv, ← Nat.mul_mod]
            have hneg : ∀ r : ℕ, r < 2 * s + 1 →
                (2 * r * s + r) % (2 * s + 1) = 0 := by
              intro r _
              have : 2 * r * s + r = r * (2 * s + 1) := by ring
              rw [this, Nat.mul_mod_left]
            have ha := hneg r1 h1
            have hb := hneg r2 h2
            have heq_r : (2 * r1 * s + r1) % (2 * s + 1) = (2 * r2 * s + r2) % (2 * s + 1) := by omega
            have hmod : r1 % (2 * s + 1) = r2 % (2 * s + 1) := by
              have hsum : ((2 * r1 * s) % (2 * s + 1) + r1) % (2 * s + 1) = 0 := by
                calc ((2 * r1 * s) % (2 * s + 1) + r1) % (2 * s + 1)
                    = ((2 * r1 * s) % (2 * s + 1) + r1 % (2 * s + 1)) % (2 * s + 1) := by
                        rw [Nat.mod_eq_of_lt h1]
                  _ = (2 * r1 * s + r1) % (2 * s + 1) := (Nat.add_mod _ _ _).symm
                  _ = 0 := ha
              have hsum2 : ((2 * r2 * s) % (2 * s + 1) + r2) % (2 * s + 1) = 0 := by
                calc ((2 * r2 * s) % (2 * s + 1) + r2) % (2 * s + 1)
                    = ((2 * r2 * s) % (2 * s + 1) + r2 % (2 * s + 1)) % (2 * s + 1) := by
                        rw [Nat.mod_eq_of_lt h2]
                  _ = (2 * r2 * s + r2) % (2 * s + 1) := (Nat.add_mod _ _ _).symm
                  _ = 0 := hb
              rw [h2s] at hsum
              set c := (2 * r2 * s) % (2 * s + 1)
              have hc : c < 2 * s + 1 := Nat.mod_lt _ (by omega)
              have h1eq : (c + r1) % (2 * s + 1) = if c + r1 < 2 * s + 1 then c + r1 else c + r1 - (2 * s + 1) :=
                mod_eq_sub_or (by omega)
              have h2eq : (c + r2) % (2 * s + 1) = if c + r2 < 2 * s + 1 then c + r2 else c + r2 - (2 * s + 1) :=
                mod_eq_sub_or (by omega)
              rw [h1eq] at hsum; rw [h2eq] at hsum2
              have h_r1 : c + r1 = 0 ∨ c + r1 = 2 * s + 1 := by
                split_ifs at hsum <;> omega
              have h_r2 : c + r2 = 0 ∨ c + r2 = 2 * s + 1 := by
                split_ifs at hsum2 <;> omega
              have hreq : r1 = r2 := by
                rcases h_r1 with hr1 | hr1 <;> rcases h_r2 with hr2 | hr2 <;> omega
              rw [hreq]
            rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          let M : Finset (Sym2 (Fin (2 * s + 1))) :=
            (Finset.range s).image fun j => s(mkV (2 * j), mkV (2 * j + 1))
          have hdisj : Disjoint G M := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            simp only [G, M, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_Icc, Finset.mem_range] at h1 h2
            obtain ⟨i, m, ⟨hm1, hmt⟩, rfl⟩ := h1
            obtain ⟨j, hj, heq⟩ := h2
            have hdiff_s : ∀ a b : Fin (2 * s + 1), a = mkV (2 * j) → b = mkV (2 * j + 1) →
                (b.val + (2 * s + 1) - a.val) % (2 * s + 1) = s := by
              rintro _ _ rfl rfl
              simp only [mkV]
              have hstep : ((2 * j + 1) * s) % (2 * s + 1) =
                  ((2 * j * s) % (2 * s + 1) + s) % (2 * s + 1) := by
                have : (2 * j + 1) * s = 2 * j * s + s := by ring
                rw [this, Nat.add_mod]
                conv_rhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _)]
              rw [hstep]
              set a0 := (2 * j * s) % (2 * s + 1)
              have ha_lt : a0 < 2 * s + 1 := Nat.mod_lt _ (by omega)
              have h1eq : (a0 + s) % (2 * s + 1) = if a0 + s < 2 * s + 1 then a0 + s else a0 + s - (2 * s + 1) :=
                mod_eq_sub_or (by omega)
              rw [h1eq]
              split_ifs with hlt
              · rw [show a0 + s + (2 * s + 1) - a0 = s + (2 * s + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [show a0 + s - (2 * s + 1) + (2 * s + 1) - a0 = s by omega,
                  Nat.mod_eq_of_lt (by omega)]
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have hd := hdiff_s _ _ ha.symm hb.symm
              dsimp only at hd
              have hme : (i.val + m) % (2 * s + 1) =
                  if i.val + m < 2 * s + 1 then i.val + m else i.val + m - (2 * s + 1) :=
                mod_eq_sub_or (by omega)
              rw [hme] at hd
              split_ifs at hd
              · rw [show i.val + m + (2 * s + 1) - i.val = m + (2 * s + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd; omega
              · rw [show i.val + m - (2 * s + 1) + (2 * s + 1) - i.val = m by omega,
                  Nat.mod_eq_of_lt (by omega)] at hd; omega
            · have hd := hdiff_s _ _ ha.symm hb.symm
              dsimp only at hd
              have hme : (i.val + m) % (2 * s + 1) =
                  if i.val + m < 2 * s + 1 then i.val + m else i.val + m - (2 * s + 1) :=
                mod_eq_sub_or (by omega)
              rw [hme] at hd
              split_ifs at hd
              · rw [show i.val + (2 * s + 1) - (i.val + m) = 2 * s + 1 - m by omega,
                  Nat.mod_eq_of_lt (by omega)] at hd; omega
              · rw [show i.val + (2 * s + 1) - (i.val + m - (2 * s + 1)) = 2 * (2 * s + 1) - m by omega] at hd
                have h2eq := mod_eq_sub_or (a := 2 * (2 * s + 1) - m) (k := 2 * s + 1) (by omega)
                rw [h2eq] at hd; split_ifs at hd <;> omega
          have hndM : ∀ e ∈ M, ¬ e.IsDiag := by
            intro e he
            simp only [M, Finset.mem_image, Finset.mem_range] at he
            obtain ⟨j, hj, rfl⟩ := he
            rw [Sym2.mk_isDiag_iff]
            intro heq
            have := hmkV_inj (2 * j) (2 * j + 1) (by omega) (by omega) heq
            omega
          have hdegM : ∀ i : Fin (2 * s + 1), (M.filter (fun e => i ∈ e)).card ≤ 1 := by
            intro i
            refine Finset.card_le_one.mpr fun e1 h1 e2 h2 => ?_
            simp only [Finset.mem_filter, M, Finset.mem_image, Finset.mem_range] at h1 h2
            obtain ⟨⟨j1, hj1, rfl⟩, hi1⟩ := h1
            obtain ⟨⟨j2, hj2, rfl⟩, hi2⟩ := h2
            rw [Sym2.mem_iff] at hi1 hi2
            have hj : j1 = j2 := by
              rcases hi1 with rfl | rfl <;> rcases hi2 with h | h
              · have := hmkV_inj _ _ (by omega) (by omega) h; omega
              · have := hmkV_inj _ _ (by omega) (by omega) h; omega
              · have := hmkV_inj _ _ (by omega) (by omega) h; omega
              · have := hmkV_inj _ _ (by omega) (by omega) h; omega
            subst hj; rfl
          have hcardM : M.card = s := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro j1 hj1 j2 hj2 heq
              simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
              · have := hmkV_inj _ _ (by omega) (by omega) ha; omega
              · have := hmkV_inj _ _ (by omega) (by omega) ha; omega
          refine ⟨G ∪ M, ⟨fun e he => (Finset.mem_union.mp he).elim (hndG e) (hndM e), fun i => ?_⟩, ?_⟩
          · rw [Finset.filter_union, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter hdisj), hdegG i]
            have := hdegM i; omega
          · rw [Finset.card_union_of_disjoint hdisj, hcardG, hcardM]
            have : (2 * s + 1) * (2 * t + 1) = 2 * ((2 * s + 1) * t + s) + 1 := by ring
            omega
  · rintro _ ⟨E, hEB, rfl⟩
    have := card_edges_le_mul_div_two hEB
    omega

private lemma transport_B_sub {p d : ℕ} (K : Finset (Fin p)) (e : Fin K.card ≃ K) :
    (∀ E ∈ B K.card d,
      E.image (Sym2.map (fun i => (e i).1)) ∈ B p d ∧
      E.image (Sym2.map (fun i => (e i).1)) ⊆ completeEdgesOn K ∧
      (E.image (Sym2.map (fun i => (e i).1))).card = E.card) ∧
    (∀ E ∈ B p d,
      E.preimage (Sym2.map (fun i => (e i).1)) (by
        intro x _ y _ hxy
        exact Sym2.map.injective (fun a b hab => e.injective (Subtype.ext hab)) hxy) ∈ B K.card d ∧
      (E.preimage (Sym2.map (fun i => (e i).1)) (by
        intro x _ y _ hxy
        exact Sym2.map.injective (fun a b hab => e.injective (Subtype.ext hab)) hxy)).card =
        (E ∩ completeEdgesOn K).card) := by
  let f : Fin K.card → Fin p := fun i => (e i).1
  have hfinj : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hfinj
  constructor
  · intro E hEB
    let E' := E.image (Sym2.map f)
    refine ⟨⟨?_, ?_⟩, ?_, Finset.card_image_of_injective _ hmap_inj⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      induction y using Sym2.ind with
      | _ a b =>
        have hnd : a ≠ b := by
          have := hEB.1 s(a, b) hy
          rwa [Sym2.mk_isDiag_iff] at this
        rw [Sym2.map_pair_eq, Sym2.mk_isDiag_iff]
        exact hfinj.ne hnd
    · intro i
      by_cases hi : i ∈ K
      · let a := e.symm ⟨i, hi⟩
        have hfa : f a = i := by simp [f, a]
        have heq : E'.filter (fun x => i ∈ x) =
            (E.filter (fun y => a ∈ y)).image (Sym2.map f) := by
          ext x
          simp only [Finset.mem_filter, E', Finset.mem_image]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hix⟩
            refine ⟨y, ⟨hy, ?_⟩, rfl⟩
            induction y using Sym2.ind with
            | _ u v =>
              simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hix ⊢
              rcases hix with h | h
              · exact Or.inl (hfinj (by rw [← hfa] at h; exact h))
              · exact Or.inr (hfinj (by rw [← hfa] at h; exact h))
          · rintro ⟨y, ⟨hy, hay⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, by rw [← hfa]; exact Sym2.mem_map.mpr ⟨a, hay, rfl⟩⟩
        rw [heq, Finset.card_image_of_injective _ hmap_inj]
        exact hEB.2 a
      · have hempty : E'.filter (fun x => i ∈ x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hy_img, hix⟩ := Finset.mem_filter.mp hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy_img
          induction y using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hix
            rcases hix with h | h
            · exact hi (h ▸ (e u).2)
            · exact hi (h ▸ (e v).2)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      induction y using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          have hnd := hEB.1 s(u, v) hy
          rwa [Sym2.mk_isDiag_iff] at hnd
        simp only [completeEdgesOn, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.map_pair_eq, Sym2.mk_isDiag_iff, Sym2.mem_iff]
        refine ⟨hfinj.ne huv, ?_⟩
        rintro i (rfl | rfl)
        · exact (e u).2
        · exact (e v).2
  · intro E hEB
    let P := E.preimage (Sym2.map f) hmap_inj.injOn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro y hy
      have hm := Finset.mem_preimage.mp hy
      induction y using Sym2.ind with
      | _ u v =>
        have hnd := hEB.1 _ hm
        simp only [Sym2.map_pair_eq, Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun h => hnd (congrArg f h)
    · intro a
      have hsub : (P.filter (fun y => a ∈ y)).image (Sym2.map f) ⊆
          E.filter (fun x => f a ∈ x) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hyP, hay⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hyP, Sym2.mem_map.mpr ⟨_, hay, rfl⟩⟩
      rw [← Finset.card_image_of_injective (P.filter (fun y => a ∈ y)) hmap_inj]
      exact (Finset.card_le_card hsub).trans (hEB.2 (f a))
    · have heq : P.image (Sym2.map f) = E ∩ completeEdgesOn K := by
        ext x
        simp only [Finset.mem_image, P, Finset.mem_preimage, Finset.mem_inter, completeEdgesOn,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hyE, rfl⟩
          refine ⟨hyE, ?_, ?_⟩
          · induction y using Sym2.ind with
            | _ u v =>
              have hnd := hEB.1 _ hyE
              simpa [Sym2.map_pair_eq, Sym2.mk_isDiag_iff] using hnd
          · induction y using Sym2.ind with
            | _ u v =>
              simp only [Sym2.map_pair_eq, Sym2.mem_iff]
              rintro i (rfl | rfl)
              · exact (e u).2
              · exact (e v).2
        · rintro ⟨hxE, _, hxK⟩
          induction x using Sym2.ind with
          | _ u v =>
            have hu : u ∈ K := hxK u (by simp)
            have hv : v ∈ K := hxK v (by simp)
            refine ⟨s(e.symm ⟨u, hu⟩, e.symm ⟨v, hv⟩), ?_, ?_⟩
            · simpa [Sym2.map_pair_eq, f] using hxE
            · simp [Sym2.map_pair_eq, f]
      rw [← Finset.card_image_of_injective P hmap_inj, heq]

private lemma equal_loadings_props {p : ℕ} {K : Finset (Fin p)} {v : Fin p → ℝ}
    (hKpos : 1 ≤ K.card)
    (hvK : ∀ i ∈ K, |v i| = 1 / Real.sqrt (K.card : ℝ))
    (hvout : ∀ i ∉ K, v i = 0) :
    (∀ i, v i ^ 2 = if i ∈ K then 1 / (K.card : ℝ) else 0) ∧
    (∑ i, v i ^ 2 = 1) ∧
    (∑ i, v i ^ 4 = 1 / (K.card : ℝ)) ∧
    (∀ E : Finset (Sym2 (Fin p)),
      wt (Matrix.vecMulVec v v) E =
        ((E ∩ completeEdgesOn K).card : ℝ) * (2 / (K.card : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < K.card := by positivity
  have hvsq : ∀ i, v i ^ 2 = if i ∈ K then 1 / (K.card : ℝ) else 0 := fun i => by
    by_cases hi : i ∈ K
    · rw [if_pos hi, ← sq_abs, hvK i hi, one_div, inv_pow, Real.sq_sqrt (le_of_lt hkpos), one_div]
    · rw [if_neg hi, hvout i hi, zero_pow (by norm_num)]
  have hsum2 : ∑ i, v i ^ 2 = 1 := by
    simp_rw [hvsq]
    simp [hkpos.ne']
  have hsum4 : ∑ i, v i ^ 4 = 1 / (K.card : ℝ) := by
    have h4 : ∀ i, v i ^ 4 = if i ∈ K then 1 / (K.card : ℝ) ^ 2 else 0 := fun i => by
      have : v i ^ 4 = (v i ^ 2) ^ 2 := by ring
      rw [this, hvsq i]
      by_cases hi : i ∈ K <;> simp [hi, pow_two]
    simp_rw [h4]
    simp [pow_two, hkpos.ne']
  have hwt : ∀ E : Finset (Sym2 (Fin p)),
      wt (Matrix.vecMulVec v v) E =
        ((E ∩ completeEdgesOn K).card : ℝ) * (2 / (K.card : ℝ) ^ 2) := fun E => by
    unfold wt
    have hterm : ∀ i j : Fin p,
        (if i < j ∧ s(i, j) ∈ E then 2 * (Matrix.vecMulVec v v i j) ^ 2 else 0) =
        (if i < j ∧ s(i, j) ∈ E ∩ completeEdgesOn K then 2 / (K.card : ℝ) ^ 2 else 0) := by
      intro i j
      by_cases hlt : i < j <;> by_cases hE : s(i, j) ∈ E
      · by_cases hK : i ∈ K ∧ j ∈ K
        · have hm : s(i, j) ∈ completeEdgesOn K := by
            simp only [completeEdgesOn, Finset.mem_filter, Finset.mem_univ, true_and,
              Sym2.mk_isDiag_iff, Sym2.mem_iff]
            exact ⟨ne_of_lt hlt, fun _ h => h.elim (· ▸ hK.1) (· ▸ hK.2)⟩
          simp only [hlt, hE, hm, and_self, ↓reduceIte, Finset.mem_inter, Matrix.vecMulVec_apply,
            mul_pow, hvsq i, hvsq j, hK.1, hK.2]
          ring
        · have hnm : s(i, j) ∉ completeEdgesOn K := by
            simp only [completeEdgesOn, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
            intro ⟨_, hall⟩
            exact hK ⟨hall i (Or.inl rfl), hall j (Or.inr rfl)⟩
          simp only [hlt, hE, hnm, and_self, and_false, ↓reduceIte, Finset.mem_inter,
            Matrix.vecMulVec_apply, mul_pow, hvsq i, hvsq j]
          by_cases hi : i ∈ K
          · have hj : j ∉ K := fun hj => hK ⟨hi, hj⟩
            simp [hi, hj]
          · simp [hi]
      · simp [hlt, hE]
      · simp [hlt]
      · simp [hlt]
    simp_rw [hterm]
    exact wt_eq_sum_card_const (fun e he => (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.1) _
  exact ⟨hvsq, hsum2, hsum4, hwt⟩

private lemma part11 : ∀ (p d : ℕ) (S₀ : Matrix (Fin p) (Fin p) ℝ) (K : Finset (Fin p)) (v : Fin p → ℝ),
    S₀ ∈ Sd p d → suppEdges S₀ = ∅ → 1 ≤ K.card → d ≤ K.card - 1 →
    (∀ i ∈ K, |v i| = 1 / Real.sqrt (K.card : ℝ)) →
    (∀ i ∉ K, v i = 0) →
    let h := Matrix.vecMulVec v v
    let g := K.card - 1 - d
    dF h (tanSd p d S₀) ^ 2 =
      2 * (((K.card * g + 1) / 2 : ℕ) : ℝ) / (K.card : ℝ) ^ 2 ∧
    (g : ℝ) / (K.card : ℝ) ≤ dF h (tanSd p d S₀) ^ 2 ∧
    dF h (tanSd p d S₀) ^ 2 ≤ (g : ℝ) / (K.card : ℝ) + 1 / (K.card : ℝ) ^ 2 := by
  intro p d S₀ K v hS₀ hE0 hKpos hdk hvK hvout
  dsimp only
  set h := Matrix.vecMulVec v v
  set k := K.card
  set g := k - 1 - d
  have ⟨_, hsum2, hsum4, hwt⟩ := equal_loadings_props hKpos hvK hvout
  have ⟨_, hG⟩ := part9 p d S₀ v hS₀ hsum2
  rw [hE0, hsum4] at hG
  have hwt0 : wt h ∅ = 0 := by simp [wt]
  rw [hwt0, sub_zero] at hG
  have hslack_eq : slackEdges d (∅ : Finset (Sym2 (Fin p))) = B p d := by
    ext E; simp [slackEdges, B]
  rw [hslack_eq] at hG
  let e : Fin k ≃ K := (Fintype.equivFinOfCardEq (by simp [k])).symm
  have ⟨hfwd, hback⟩ := transport_B_sub (d := d) K e
  have hfac := part10 k d hKpos hdk
  obtain ⟨Eopt, hEoptB, hEoptC⟩ := hfac.1
  have hmax : 1 - 1 / (k : ℝ) - dF h (tanSd p d S₀) ^ 2 =
      ((k * d / 2 : ℕ) : ℝ) * (2 / (k : ℝ) ^ 2) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨E, hEB, hwtE⟩ := hG.1
      rw [hwtE, hwt E]
      have ⟨hPB, hPC⟩ := hback E hEB
      have hle : (E ∩ completeEdgesOn K).card ≤ k * d / 2 := by
        rw [← hPC]
        exact hfac.2 ⟨_, hPB, rfl⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    · have ⟨hEB, hsub, hC⟩ := hfwd Eopt hEoptB
      have hle := hG.2 ⟨_, hEB, rfl⟩
      rw [hwt, Finset.inter_eq_left.mpr hsub, hC, ← hEoptC] at hle
      exact hle
  have hkpos : (0 : ℝ) < k := by positivity
  have hnat : k * (k - 1) = k * d + k * g := by
    have : k - 1 = d + g := by omega
    rw [this, mul_add]
  have hdiv_eq : k * (k - 1) / 2 - k * d / 2 = (k * g + 1) / 2 := by
    have hev1 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    omega
  have hsub_cast : (1 - 1 / (k : ℝ)) - ((k * d / 2 : ℕ) : ℝ) * (2 / (k : ℝ) ^ 2) =
      2 * (((k * g + 1) / 2 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
    have hev1 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have hc1 : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rw [Nat.cast_div hev1 (by norm_num), Nat.cast_mul, Nat.cast_sub hKpos]; simp
    have hle_div : k * d / 2 ≤ k * (k - 1) / 2 := Nat.div_le_div_right (by omega)
    have hdiv_r : (((k * g + 1) / 2 : ℕ) : ℝ) =
        ((k * (k - 1) / 2 : ℕ) : ℝ) - ((k * d / 2 : ℕ) : ℝ) := by
      rw [← hdiv_eq, Nat.cast_sub hle_div]
    rw [hdiv_r, hc1]
    field_simp
  have hexact : dF h (tanSd p d S₀) ^ 2 = 2 * (((k * g + 1) / 2 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
    linarith
  refine ⟨hexact, ?_, ?_⟩
  · rw [hexact]
    have h1 : k * g ≤ 2 * ((k * g + 1) / 2) := by omega
    have h1r : (k : ℝ) * (g : ℝ) ≤ 2 * (((k * g + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    calc (g : ℝ) / (k : ℝ) = (k : ℝ) * (g : ℝ) / (k : ℝ) ^ 2 := by field_simp
      _ ≤ 2 * (((k * g + 1) / 2 : ℕ) : ℝ) / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h1r (by positivity)
  · rw [hexact]
    have h2 : 2 * ((k * g + 1) / 2) ≤ k * g + 1 := by omega
    have h2r : 2 * (((k * g + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * (g : ℝ) + 1 := by exact_mod_cast h2
    calc 2 * (((k * g + 1) / 2 : ℕ) : ℝ) / (k : ℝ) ^ 2
        ≤ ((k : ℝ) * (g : ℝ) + 1) / (k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h2r (by positivity)
      _ = (g : ℝ) / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by field_simp

private lemma card_completeEdgesOn {p : ℕ} (K : Finset (Fin p)) :
    2 * (completeEdgesOn K).card = K.card * (K.card - 1) := by
  have hdeg : ∀ i ∈ K, ((completeEdgesOn K).filter (fun e => i ∈ e)).card = K.card - 1 := by
    intro i hi
    have heq : (completeEdgesOn K).filter (fun e => i ∈ e) =
        (K.erase i).image (fun j => s(i, j)) := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, completeEdgesOn, Finset.mem_univ, true_and,
          Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_image, Finset.mem_erase, ne_eq,
          Sym2.eq_iff]
        constructor
        · rintro ⟨⟨huv, hall⟩, rfl | rfl⟩
          · exact ⟨v, ⟨Ne.symm huv, hall v (Or.inr rfl)⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨u, ⟨huv, hall u (Or.inl rfl)⟩, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨j, ⟨hji, hjK⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨⟨Ne.symm hji, fun _ h => h.elim (· ▸ hi) (· ▸ hjK)⟩, Or.inl rfl⟩
          · exact ⟨⟨hji, fun _ h => h.elim (· ▸ hjK) (· ▸ hi)⟩, Or.inr rfl⟩
    rw [heq, Finset.card_image_of_injOn]
    · exact Finset.card_erase_of_mem hi
    · intro j1 _ j2 _ heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
  have hdouble : 2 * (completeEdgesOn K).card =
      ∑ i ∈ K, ((completeEdgesOn K).filter (fun e => i ∈ e)).card := by
    symm
    calc ∑ i ∈ K, ((completeEdgesOn K).filter (fun e => i ∈ e)).card
        = ∑ i ∈ K, ∑ e ∈ completeEdgesOn K, if i ∈ e then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
      _ = ∑ e ∈ completeEdgesOn K, ∑ i ∈ K, if i ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ completeEdgesOn K, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have ⟨hnd, hall⟩ := (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
              have hset : K.filter (fun i => i ∈ s(u, v)) = {u, v} := by
                ext i; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => ⟨hall i (by simpa [Sym2.mem_iff] using h), h⟩⟩
              rw [← Finset.card_filter, hset, Finset.card_pair huv]
      _ = 2 * (completeEdgesOn K).card := by simp [mul_comm]
  rw [hdouble, Finset.sum_congr rfl hdeg]
  simp only [Finset.sum_const, smul_eq_mul]

private lemma perfMatching_subset_complete {p : ℕ} {K : Finset (Fin p)}
    {M : Finset (Sym2 (Fin p))} (hM : IsPerfMatchingOn K M) :
    M ⊆ completeEdgesOn K := by
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 e he⟩

private lemma card_perfMatchings {p : ℕ} :
    ∀ (m : ℕ) (K : Finset (Fin p)), K.card = 2 * m →
      {M : Finset (Sym2 (Fin p)) | IsPerfMatchingOn K M}.ncard =
        Nat.doubleFactorial (2 * m - 1) := by
  intro m
  induction m with
  | zero =>
    intro K hK
    have hKe : K = ∅ := Finset.card_eq_zero.mp (by simpa using hK)
    subst hKe
    have hset : {M : Finset (Sym2 (Fin p)) | IsPerfMatchingOn ∅ M} = {∅} := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, IsPerfMatchingOn, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true]
      constructor
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v => exact (h _ he).2 u (by simp)
      · rintro rfl; simp
    rw [hset, Set.ncard_singleton]; rfl
  | succ m ih =>
    intro K hK
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hKne
    let S (b : Fin p) : Set (Finset (Sym2 (Fin p))) :=
      {M | IsPerfMatchingOn K M ∧ s(a, b) ∈ M}
    have hcover : {M : Finset (Sym2 (Fin p)) | IsPerfMatchingOn K M} =
        ⋃ b ∈ (K.erase a : Set (Fin p)), S b := by
      ext M
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, S]
      constructor
      · intro hM
        have h1 := hM.2 a ha
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
        have hmem : e ∈ M.filter (fun x => a ∈ x) := by rw [he]; simp
        obtain ⟨heM, hae⟩ := Finset.mem_filter.mp hmem
        have hnd := (hM.1 e heM).1
        have hall := (hM.1 e heM).2
        induction e using Sym2.ind with
        | _ u v =>
          rw [Sym2.mk_isDiag_iff] at hnd
          rw [Sym2.mem_iff] at hae
          rcases hae with rfl | rfl
          · exact ⟨v, ⟨Ne.symm hnd, hall v (by simp)⟩, hM, heM⟩
          · exact ⟨u, ⟨hnd, hall u (by simp)⟩, hM, by rwa [Sym2.eq_swap]⟩
      · rintro ⟨_, _, hM, _⟩; exact hM
    have hdisj : Set.PairwiseDisjoint (K.erase a : Set (Fin p)) S := by
      intro b1 hb1 b2 hb2 hne
      refine Set.disjoint_left.mpr fun M ⟨hM, hm1⟩ ⟨_, hm2⟩ => ?_
      have hcard := hM.2 a ha
      have hsub1 : s(a, b1) ∈ M.filter (fun e => a ∈ e) := Finset.mem_filter.mpr ⟨hm1, by simp⟩
      have hsub2 : s(a, b2) ∈ M.filter (fun e => a ∈ e) := Finset.mem_filter.mpr ⟨hm2, by simp⟩
      have heq : s(a, b1) = s(a, b2) :=
        Finset.card_le_one.mp (le_of_eq hcard) s(a, b1) hsub1 s(a, b2) hsub2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hb⟩ | ⟨h1, _⟩
      · exact hne hb
      · exact (Finset.mem_erase.mp hb2).1 h1.symm
    have hcard_S : ∀ b ∈ K.erase a, (S b).ncard = Nat.doubleFactorial (2 * m - 1) := by
      intro b hb
      obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb
      let K' := (K.erase a).erase b
      have hK'card : K'.card = 2 * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, hbK⟩),
            Finset.card_erase_of_mem ha]
        omega
      have hbij : Set.BijOn (fun M : Finset (Sym2 (Fin p)) => M.erase s(a, b))
          (S b) {M' | IsPerfMatchingOn K' M'} := by
        refine ⟨?_, ?_, ?_⟩
        · intro M ⟨hM, habM⟩
          refine ⟨?_, ?_⟩
          · intro e he
            obtain ⟨hene, heM⟩ := Finset.mem_erase.mp he
            refine ⟨(hM.1 e heM).1, fun i hie => ?_⟩
            have hiK : i ∈ K := (hM.1 e heM).2 i hie
            have hia : i ≠ a := by
              intro h_eq; subst h_eq
              have hcard := hM.2 i hiK
              have h1 : e ∈ M.filter (fun x => i ∈ x) := Finset.mem_filter.mpr ⟨heM, hie⟩
              have h2 : s(i, b) ∈ M.filter (fun x => i ∈ x) := Finset.mem_filter.mpr ⟨habM, by simp⟩
              exact hene (Finset.card_le_one.mp (le_of_eq hcard) e h1 s(i, b) h2)
            have hib : i ≠ b := by
              intro h_eq; subst h_eq
              have hcard := hM.2 i hiK
              have h1 : e ∈ M.filter (fun x => i ∈ x) := Finset.mem_filter.mpr ⟨heM, hie⟩
              have h2 : s(a, i) ∈ M.filter (fun x => i ∈ x) := Finset.mem_filter.mpr ⟨habM, by simp⟩
              exact hene (Finset.card_le_one.mp (le_of_eq hcard) e h1 s(a, i) h2)
            exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hiK⟩⟩
          · intro i hi
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hiK : i ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
            have heq : (M.erase s(a, b)).filter (fun e => i ∈ e) = M.filter (fun e => i ∈ e) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
              exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun heq => by
                rw [heq, Sym2.mem_iff] at h
                exact h.2.elim hia hib, h.1⟩, h.2⟩⟩
            rw [heq]; exact hM.2 i hiK
        · intro M1 ⟨_, h1⟩ M2 ⟨_, h2⟩ heq
          dsimp only at heq
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        · intro M' hM'
          have hnot : s(a, b) ∉ M' := by
            intro hm
            have := (hM'.1 _ hm).2 a (by simp)
            simp [K'] at this
          refine ⟨insert s(a, b) M', ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩,
            Finset.erase_insert hnot⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | heM'
            · refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hba.symm, fun i hi => ?_⟩
              rw [Sym2.mem_iff] at hi; exact hi.elim (· ▸ ha) (· ▸ hbK)
            · refine ⟨(hM'.1 e heM').1, fun i hi => ?_⟩
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((hM'.1 e heM').2 i hi)).2).2
          · intro i hiK
            by_cases hia : i = a
            · subst hia
              have hf : (insert s(i, b) M').filter (fun e => i ∈ e) = {s(i, b)} := by
                ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | heM', hie⟩
                  · rfl
                  · exfalso; have := (hM'.1 e heM').2 i hie; simp [K'] at this
                · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
              rw [hf, Finset.card_singleton]
            · by_cases hib : i = b
              · subst hib
                have hf : (insert s(a, i) M').filter (fun e => i ∈ e) = {s(a, i)} := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | heM', hie⟩
                    · rfl
                    · exfalso; have := (hM'.1 e heM').2 i hie; simp [K'] at this
                  · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
                rw [hf, Finset.card_singleton]
              · have hf : (insert s(a, b) M').filter (fun e => i ∈ e) =
                    M'.filter (fun e => i ∈ e) := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | heM', hie⟩
                    · exfalso; rw [Sym2.mem_iff] at hie; exact hie.elim hia hib
                    · exact ⟨heM', hie⟩
                  · rintro ⟨heM', hie⟩; exact ⟨Or.inr heM', hie⟩
                rw [hf]
                exact hM'.2 i (Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, hiK⟩⟩)
      rw [hbij.ncard_eq, ih K' hK'card]
    rw [hcover]
    have hnc : (⋃ b ∈ (K.erase a : Set (Fin p)), S b).ncard = ∑ b ∈ K.erase a, (S b).ncard := by
      have hfu : (⋃ b ∈ (K.erase a : Set (Fin p)), S b).Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card _ hfu]
      have hteq : hfu.toFinset = (K.erase a).biUnion (fun b => (Set.toFinite (S b)).toFinset) := by
        ext M; simp [Set.Finite.mem_toFinset, and_comm]
      rw [hteq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => (Set.ncard_eq_toFinset_card (S b) (Set.toFinite _)).symm
      · intro b1 hb1 b2 hb2 hne
        exact Finset.disjoint_left.mpr fun M hm1 hm2 =>
          Set.disjoint_left.mp (hdisj hb1 hb2 hne)
            ((Set.toFinite (S b1)).mem_toFinset.mp hm1)
            ((Set.toFinite (S b2)).mem_toFinset.mp hm2)
    rw [hnc, Finset.sum_congr rfl hcard_S, Finset.sum_const, Finset.card_erase_of_mem ha, hK]
    simp only [smul_eq_mul]
    cases m with
    | zero => simp
    | succ m' =>
      have h1 : 2 * (m' + 1 + 1) - 1 = (2 * m' + 1) + 2 := by omega
      have h2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      rw [h1, h2, Nat.doubleFactorial_add_two]

private lemma part12 : ∀ (p : ℕ) (K : Finset (Fin p)) (v : Fin p → ℝ) (S₀ : Matrix (Fin p) (Fin p) ℝ),
    2 ≤ K.card → Even K.card →
    (∀ i ∈ K, |v i| = 1 / Real.sqrt (K.card : ℝ)) →
    (∀ i ∉ K, v i = 0) →
    S₀ ∈ Sd p (K.card - 2) →
    let h := Matrix.vecMulVec v v
    (suppEdges S₀ = ∅ →
      dF h (tanSd p (K.card - 2) S₀) ^ 2 = 1 / (K.card : ℝ) ∧
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        let Yt := S₀ + t • h
        let closest := {Z ∈ Sd p (K.card - 2) | frob (Yt - Z) = dF Yt (Sd p (K.card - 2))}
        closest = (fun M => proj Yt (completeEdgesOn K \ M)) '' {M | IsPerfMatchingOn K M} ∧
        closest.ncard = Nat.doubleFactorial (K.card - 1)) ∧
    ((∃ P : Finset (Sym2 (Fin p)), IsPerfMatchingOn K P ∧
        suppEdges S₀ ∩ completeEdgesOn K = completeEdgesOn K \ P) →
      dF h (tanSd p (K.card - 2) S₀) ^ 2 = 1 / (K.card : ℝ) ∧
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        let Yt := S₀ + t • h
        ∃! Z, Z ∈ Sd p (K.card - 2) ∧ frob (Yt - Z) = dF Yt (Sd p (K.card - 2))) := by
  intro p K v S₀ hK2 hKeven hvK hvout hS₀
  dsimp only
  set k := K.card
  set d := k - 2
  set h := Matrix.vecMulVec v v
  have hkpos : (0 : ℝ) < k := by positivity
  have ⟨hvsq, hsum2, hsum4, hwt⟩ := equal_loadings_props (by omega : 1 ≤ k) hvK hvout
  have hSymh : h.IsSymm := by
    ext i j; simp [h, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hSym0 := symm_of_mem_Sd hS₀
  obtain ⟨δ, hδpos, hloc⟩ := local_Sd_eq_tanSd hS₀
  obtain ⟨_, hlin⟩ := part8 p d S₀ hS₀
  have hev_r : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * t * frob h < δ := by
    have hcont : Tendsto (fun t : ℝ => 2 * t * frob h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 : ℝ) * t) (nhds (0 : ℝ)) (nhds (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      have h2 : Tendsto (fun t : ℝ => (2 : ℝ) * t * frob h) (nhds (0 : ℝ)) (nhds (2 * 0 * frob h)) :=
        h1.mul tendsto_const_nhds
      simpa using h2.mono_left nhdsWithin_le_nhds
    exact hcont.eventually (gt_mem_nhds hδpos)
  constructor
  · intro hE0
    have hangle : dF h (tanSd p d S₀) ^ 2 = 1 / (k : ℝ) := by
      have ⟨hex, _, _⟩ := part11 p d S₀ K v hS₀ hE0 (by omega) (by omega) hvK hvout
      rw [hex]
      obtain ⟨m, hm⟩ := hKeven
      have hkg : k * (k - 1 - d) = k := by
        have : k - 1 - d = 1 := by omega
        rw [this, mul_one]
      rw [hkg]
      have hdiv : (k + 1) / 2 = m := by omega
      rw [hdiv]
      have h2m : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show k = 2 * m by omega)
      have hmpos : (0 : ℝ) < m := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      rw [h2m]; field_simp
    refine ⟨hangle, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hlin h hSymh, hev_r] with t (ht : 0 < t) hdt htr
    set Yt := S₀ + t • h
    have hSymYt : Yt.IsSymm := hSym0.add (hSymh.smul t)
    have hfrob_h : frob h = 1 := (W_vecMulVec_unit hsum2).1
    have hYt_dF_sq : dF Yt (Sd p d) ^ 2 = t ^ 2 / (k : ℝ) := by
      rw [hdt, mul_pow, hangle]; ring
    have hS0_diag : ∀ i j : Fin p, i ≠ j → S₀ i j = 0 := fun i j hij => by
      have hmem := mem_Omega_suppEdges hSym0
      rw [hE0] at hmem
      exact hmem.2 i j hij (by simp)
    have hdeg_complete : ∀ i ∈ K, ((completeEdgesOn K).filter (fun e => i ∈ e)).card = k - 1 := by
      intro i hi
      have heq : (completeEdgesOn K).filter (fun e => i ∈ e) =
          (K.erase i).image (fun j => s(i, j)) := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, completeEdgesOn, Finset.mem_univ, true_and,
            Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_image, Finset.mem_erase, ne_eq,
            Sym2.eq_iff]
          constructor
          · rintro ⟨⟨huv, hall⟩, rfl | rfl⟩
            · exact ⟨v, ⟨Ne.symm huv, hall v (Or.inr rfl)⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨u, ⟨huv, hall u (Or.inl rfl)⟩, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨j, ⟨hji, hjK⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨⟨Ne.symm hji, fun _ h => h.elim (· ▸ hi) (· ▸ hjK)⟩, Or.inl rfl⟩
            · exact ⟨⟨hji, fun _ h => h.elim (· ▸ hjK) (· ▸ hi)⟩, Or.inr rfl⟩
      rw [heq, Finset.card_image_of_injOn]
      · exact Finset.card_erase_of_mem hi
      · intro j1 _ j2 _ heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
    have hproj_eq_inter : ∀ E : Finset (Sym2 (Fin p)),
        proj Yt E = proj Yt (E ∩ completeEdgesOn K) := fun E => by
      ext i j
      simp only [proj, Matrix.of_apply, Finset.mem_inter]
      by_cases hij : i = j
      · simp [hij]
      · by_cases hKij : i ∈ K ∧ j ∈ K
        · have hm : s(i, j) ∈ completeEdgesOn K := by
            simp only [completeEdgesOn, Finset.mem_filter, Finset.mem_univ, true_and,
              Sym2.mk_isDiag_iff, Sym2.mem_iff]
            exact ⟨hij, fun _ h => h.elim (· ▸ hKij.1) (· ▸ hKij.2)⟩
          simp [hij, hm]
        · have h0 : Yt i j = 0 := by
            simp only [Yt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hS0_diag i j hij,
              zero_add, h, Matrix.vecMulVec_apply]
            by_cases hi : i ∈ K
            · have hj : j ∉ K := fun hj => hKij ⟨hi, hj⟩
              simp [hvout j hj]
            · simp [hvout i hi]
          simp [h0]
    have hM_to_B : ∀ M : Finset (Sym2 (Fin p)), IsPerfMatchingOn K M →
        completeEdgesOn K \ M ∈ B p d := by
      intro M hM
      refine ⟨fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2.1, fun i => ?_⟩
      by_cases hi : i ∈ K
      · have hsub := perfMatching_subset_complete hM
        have hf : (completeEdgesOn K \ M).filter (fun e => i ∈ e) =
            (completeEdgesOn K).filter (fun e => i ∈ e) \ M.filter (fun e => i ∈ e) := by
          ext e; simp [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [hf, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub), hdeg_complete i hi, hM.2 i hi]
        omega
      · have hf : (completeEdgesOn K \ M).filter (fun e => i ∈ e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨hs, hie⟩ := Finset.mem_filter.mp he
          exact hi ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2.2 i hie)
        simp [hf]
    have hM_card : ∀ M : Finset (Sym2 (Fin p)), IsPerfMatchingOn K M → 2 * M.card = k := by
      intro M hM
      calc 2 * M.card = ∑ i ∈ K, (M.filter (fun e => i ∈ e)).card := by
            symm
            calc ∑ i ∈ K, (M.filter (fun e => i ∈ e)).card
                = ∑ i ∈ K, ∑ e ∈ M, if i ∈ e then 1 else 0 :=
                    Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
              _ = ∑ e ∈ M, ∑ i ∈ K, if i ∈ e then 1 else 0 := Finset.sum_comm
              _ = ∑ _e ∈ M, 2 := by
                    refine Finset.sum_congr rfl fun e he => ?_
                    have ⟨hnd, hall⟩ := hM.1 e he
                    induction e using Sym2.ind with
                    | _ u v =>
                      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
                      have hset : K.filter (fun i => i ∈ s(u, v)) = {u, v} := by
                        ext i; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                          Finset.mem_singleton]
                        exact ⟨fun h => h.2, fun h => ⟨hall i (by simpa [Sym2.mem_iff] using h), h⟩⟩
                      rw [← Finset.card_filter, hset, Finset.card_pair huv]
              _ = 2 * M.card := by simp [mul_comm]
        _ = ∑ _i ∈ K, 1 := Finset.sum_congr rfl hM.2
        _ = k := by simp [k]
    have hclosest_eq :
        {Z ∈ Sd p d | frob (Yt - Z) = dF Yt (Sd p d)} =
          (fun M => proj Yt (completeEdgesOn K \ M)) '' {M | IsPerfMatchingOn K M} := by
      ext Z
      constructor
      · rintro ⟨hZSd, hZdist⟩
        obtain ⟨E, hEB, hZE⟩ := Set.mem_iUnion₂.mp hZSd
        have hproj_le : frob (Yt - proj Yt E) ≤ frob (Yt - Z) := frob_sub_proj_le Yt hSymYt E hZE
        have hproj_ge : dF Yt (Sd p d) ≤ frob (Yt - proj Yt E) :=
          dF_le_frob Yt _ (Set.mem_biUnion hEB (proj_mem_Omega Yt hSymYt E))
        have hfeq : frob (Yt - Z) = frob (Yt - proj Yt E) := by linarith
        have hZproj : Z = proj Yt E := (frob_sub_eq_proj_iff Yt E hZE).mp hfeq
        have hwt_eq : wt h E = 1 - 1 / (k : ℝ) - 1 / (k : ℝ) := by
          have h1 : frob (Yt - proj Yt E) ^ 2 = t ^ 2 / (k : ℝ) := by
            rw [← hfeq, hZdist, hYt_dF_sq]
          have h2 : frob (Yt - proj Yt E) ^ 2 = t ^ 2 * frob (h - proj h E) ^ 2 := by
            have hsh : proj Yt E = S₀ + t • proj h E := by
              ext i j
              simp only [proj, Matrix.of_apply, Yt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              by_cases hc : i = j ∨ s(i, j) ∈ E
              · simp [hc]
              · push Not at hc; simp [hc.1, hc.2, hS0_diag i j hc.1]
            rw [hsh, show Yt - (S₀ + t • proj h E) = t • (h - proj h E) by simp [Yt, smul_sub],
              frob_smul, abs_of_pos ht, mul_pow]
          have h3 : frob (h - proj h E) ^ 2 = 1 / (k : ℝ) := by
            have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht)
            rw [h2] at h1
            exact mul_left_cancel₀ ht2 (by rw [h1]; field_simp)
          rw [frob_sq_sub_proj_eq_W_sub_wt h hSymh E, (W_vecMulVec_unit hsum2).2, hsum4] at h3
          linarith
        have hcard_inter : 2 * (E ∩ completeEdgesOn K).card = k * d := by
          rw [hwt E] at hwt_eq
          have hcast : ((E ∩ completeEdgesOn K).card : ℝ) * (2 / (k : ℝ) ^ 2) =
              ((k * d : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
            rw [hwt_eq]
            have hdk_r : (d : ℝ) = (k : ℝ) - 2 := by
              rw [Nat.cast_sub hK2]; simp
            rw [Nat.cast_mul, hdk_r]
            field_simp; ring
          have hmul : (2 * ((E ∩ completeEdgesOn K).card : ℝ)) = ((k * d : ℕ) : ℝ) := by
            have hk2 : (k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hkpos.ne'
            have := congrArg (· * (k : ℝ) ^ 2) hcast
            field_simp at this
            linarith
          exact_mod_cast hmul
        let E' := E ∩ completeEdgesOn K
        let M := completeEdgesOn K \ E'
        have hM_perf : IsPerfMatchingOn K M := by
          have hdeg_le : ∀ i ∈ K, (E'.filter (fun e => i ∈ e)).card ≤ d := fun i _ =>
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans
              (hEB.2 i)
          have hsum_deg : ∑ i ∈ K, (E'.filter (fun e => i ∈ e)).card = k * d := by
            calc ∑ i ∈ K, (E'.filter (fun e => i ∈ e)).card
                = ∑ i ∈ K, ∑ e ∈ E', if i ∈ e then 1 else 0 :=
                    Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
              _ = ∑ e ∈ E', ∑ i ∈ K, if i ∈ e then 1 else 0 := Finset.sum_comm
              _ = ∑ _e ∈ E', 2 := by
                    refine Finset.sum_congr rfl fun e he => ?_
                    have ⟨hnd, hall⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
                    induction e using Sym2.ind with
                    | _ u v =>
                      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
                      have hset : K.filter (fun i => i ∈ s(u, v)) = {u, v} := by
                        ext i; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                          Finset.mem_singleton]
                        exact ⟨fun h => h.2, fun h => ⟨hall i (by simpa [Sym2.mem_iff] using h), h⟩⟩
                      rw [← Finset.card_filter, hset, Finset.card_pair huv]
              _ = 2 * E'.card := by simp [mul_comm]
              _ = k * d := hcard_inter
          have hdeg_eq : ∀ i ∈ K, (E'.filter (fun e => i ∈ e)).card = d := by
            have := (Finset.sum_eq_sum_iff_of_le hdeg_le).mp (by simpa [k] using hsum_deg)
            exact this
          refine ⟨fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2, fun i hi => ?_⟩
          have hf : M.filter (fun e => i ∈ e) =
              (completeEdgesOn K).filter (fun e => i ∈ e) \ E'.filter (fun e => i ∈ e) := by
            ext e; simp [M, Finset.mem_filter, Finset.mem_sdiff]; tauto
          rw [hf, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ Finset.inter_subset_right),
              hdeg_complete i hi, hdeg_eq i hi]
          omega
        refine ⟨M, hM_perf, ?_⟩
        have hcomp : completeEdgesOn K \ M = E' :=
          Finset.sdiff_sdiff_eq_self Finset.inter_subset_right
        dsimp only; rw [hcomp, hZproj, hproj_eq_inter E]
      · rintro ⟨M, hM, rfl⟩
        have hEB := hM_to_B M hM
        refine ⟨Set.mem_biUnion hEB (proj_mem_Omega Yt hSymYt _), ?_⟩
        refine le_antisymm ?_ (dF_le_frob Yt _ (Set.mem_biUnion hEB (proj_mem_Omega Yt hSymYt _)))
        have hsh : proj Yt (completeEdgesOn K \ M) = S₀ + t • proj h (completeEdgesOn K \ M) := by
          ext i j
          simp only [proj, Matrix.of_apply, Yt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hc : i = j ∨ s(i, j) ∈ completeEdgesOn K \ M
          · rcases hc with hc | hc <;> simp [hc]
          · push Not at hc; simp [hc.1, hc.2, hS0_diag i j hc.1]
        have hsq : frob (Yt - proj Yt (completeEdgesOn K \ M)) ^ 2 = t ^ 2 / (k : ℝ) := by
          rw [hsh, show Yt - (S₀ + t • proj h (completeEdgesOn K \ M)) =
            t • (h - proj h (completeEdgesOn K \ M)) by simp [Yt, smul_sub],
            frob_smul, abs_of_pos ht, mul_pow,
            frob_sq_sub_proj_eq_W_sub_wt h hSymh _, (W_vecMulVec_unit hsum2).2, hsum4, hwt]
          have hsub := perfMatching_subset_complete hM
          rw [Finset.inter_eq_left.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hsub]
          have hcc := card_completeEdgesOn K
          have hmc := hM_card M hM
          have hdiff_c : 2 * ((completeEdgesOn K).card - M.card) = k * (k - 2) := by
            have hle : M.card ≤ (completeEdgesOn K).card := Finset.card_le_card hsub
            have hmul : k * (k - 1) = k * (k - 2) + k := by
              have : k - 1 = (k - 2) + 1 := by omega
              rw [this, mul_add, mul_one]
            calc 2 * ((completeEdgesOn K).card - M.card)
                = 2 * (completeEdgesOn K).card - 2 * M.card := Nat.mul_sub_left_distrib 2 _ _
              _ = k * (k - 1) - k := by rw [hcc, hmc]
              _ = k * (k - 2) := by rw [hmul]; omega
          have hr : (((completeEdgesOn K).card - M.card : ℕ) : ℝ) * (2 / (k : ℝ) ^ 2) =
              ((k : ℝ) - 2) / (k : ℝ) := by
            have h2c : (2 : ℝ) * (((completeEdgesOn K).card - M.card : ℕ) : ℝ) =
                (k : ℝ) * ((k : ℝ) - 2) := by
              have : (k * (k - 2) : ℕ) = 2 * ((completeEdgesOn K).card - M.card) := hdiff_c.symm
              have hcast : ((k * (k - 2) : ℕ) : ℝ) =
                  (2 : ℝ) * (((completeEdgesOn K).card - M.card : ℕ) : ℝ) := by exact_mod_cast this
              rw [Nat.cast_mul, Nat.cast_sub hK2] at hcast
              simpa [Nat.cast_ofNat] using hcast.symm
            have hstep : (((completeEdgesOn K).card - M.card : ℕ) : ℝ) * 2 =
                (k : ℝ) * ((k : ℝ) - 2) := by linarith [h2c]
            have hk_ne : (k : ℝ) ≠ 0 := hkpos.ne'
            calc (((completeEdgesOn K).card - M.card : ℕ) : ℝ) * (2 / (k : ℝ) ^ 2)
                = ((((completeEdgesOn K).card - M.card : ℕ) : ℝ) * 2) / (k : ℝ) ^ 2 := by ring
              _ = ((k : ℝ) * ((k : ℝ) - 2)) / (k : ℝ) ^ 2 := by rw [hstep]
              _ = ((k : ℝ) - 2) / (k : ℝ) := by field_simp
          rw [hr]
          have hk_ne : (k : ℝ) ≠ 0 := hkpos.ne'
          have hcalc : (1 - 1 / (k : ℝ)) - ((k : ℝ) - 2) / (k : ℝ) = 1 / (k : ℝ) := by
            field_simp; ring
          rw [hcalc]; ring
        have := hYt_dF_sq
        nlinarith [frob_nonneg (Yt - proj Yt (completeEdgesOn K \ M)), dF_nonneg Yt (Sd p d)]
    have hinj : Set.InjOn (fun M => proj Yt (completeEdgesOn K \ M)) {M | IsPerfMatchingOn K M} := by
      intro M1 hM1 M2 hM2 heq
      have hsub1 := perfMatching_subset_complete hM1
      have hsub2 := perfMatching_subset_complete hM2
      ext e
      by_cases he : e ∈ completeEdgesOn K
      · have ⟨hnd, hall⟩ := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ i j =>
          have hij : i ≠ j := by rwa [Sym2.mk_isDiag_iff] at hnd
          have hiK : i ∈ K := hall i (by simp)
          have hjK : j ∈ K := hall j (by simp)
          have hnz : Yt i j ≠ 0 := by
            simp only [Yt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hS0_diag i j hij,
              zero_add, h, Matrix.vecMulVec_apply]
            have hsq_pos : (0 : ℝ) < 1 / Real.sqrt (k : ℝ) :=
              div_pos one_pos (Real.sqrt_pos.mpr hkpos)
            have hvi : v i ≠ 0 := fun h0 => by
              have := hvK i hiK; rw [h0, abs_zero] at this; linarith
            have hvj : v j ≠ 0 := fun h0 => by
              have := hvK j hjK; rw [h0, abs_zero] at this; linarith
            exact mul_ne_zero (ne_of_gt ht) (mul_ne_zero hvi hvj)
          have hij_eq := congrFun (congrFun heq i) j
          simp only [proj, Matrix.of_apply, hij, false_or, Finset.mem_sdiff, he, true_and] at hij_eq
          by_cases hm1 : s(i, j) ∈ M1 <;> by_cases hm2 : s(i, j) ∈ M2 <;> simp_all
      · exact ⟨fun h => (he (hsub1 h)).elim, fun h => (he (hsub2 h)).elim⟩
    refine ⟨hclosest_eq, ?_⟩
    rw [hclosest_eq, Set.ncard_image_of_injOn hinj]
    obtain ⟨m, hm⟩ := hKeven
    have h2m : k = 2 * m := by omega
    have hcm := card_perfMatchings m K h2m
    rwa [← h2m] at hcm
  · rintro ⟨P, hP, hsuppP⟩
    have hdeg_complete : ∀ i ∈ K, ((completeEdgesOn K).filter (fun e => i ∈ e)).card = k - 1 := by
      intro i hi
      have heq : (completeEdgesOn K).filter (fun e => i ∈ e) =
          (K.erase i).image (fun j => s(i, j)) := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, completeEdgesOn, Finset.mem_univ, true_and,
            Sym2.mk_isDiag_iff, Sym2.mem_iff, Finset.mem_image, Finset.mem_erase, ne_eq,
            Sym2.eq_iff]
          constructor
          · rintro ⟨⟨huv, hall⟩, rfl | rfl⟩
            · exact ⟨v, ⟨Ne.symm huv, hall v (Or.inr rfl)⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨u, ⟨huv, hall u (Or.inl rfl)⟩, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨j, ⟨hji, hjK⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨⟨Ne.symm hji, fun _ h => h.elim (· ▸ hi) (· ▸ hjK)⟩, Or.inl rfl⟩
            · exact ⟨⟨hji, fun _ h => h.elim (· ▸ hjK) (· ▸ hi)⟩, Or.inr rfl⟩
      rw [heq, Finset.card_image_of_injOn]
      · exact Finset.card_erase_of_mem hi
      · intro j1 _ j2 _ heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
    have hPsub := perfMatching_subset_complete hP
    have hdeg_S0_K : ∀ i ∈ K, ((suppEdges S₀).filter (fun e => i ∈ e)).card = d := by
      intro i hi
      have hge : d ≤ ((suppEdges S₀).filter (fun e => i ∈ e)).card := by
        have hsub : (completeEdgesOn K \ P).filter (fun e => i ∈ e) ⊆
            (suppEdges S₀).filter (fun e => i ∈ e) := by
          rw [← hsuppP]
          exact Finset.filter_subset_filter _ Finset.inter_subset_left
        have hf : (completeEdgesOn K \ P).filter (fun e => i ∈ e) =
            (completeEdgesOn K).filter (fun e => i ∈ e) \ P.filter (fun e => i ∈ e) := by
          ext e; simp [Finset.mem_filter, Finset.mem_sdiff]; tauto
        have hc : ((completeEdgesOn K \ P).filter (fun e => i ∈ e)).card = d := by
          rw [hf, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hPsub),
              hdeg_complete i hi, hP.2 i hi]
          omega
        exact hc ▸ Finset.card_le_card hsub
      exact le_antisymm ((suppEdges_mem_B hS₀).2 i) hge
    have hno_slack_K : ∀ E' ∈ slackEdges d (suppEdges S₀), ∀ e ∈ E', ∀ i ∈ e, i ∉ K := by
      intro E' hE' e he i hie hiK
      have hsum : ((suppEdges S₀).filter (fun x => i ∈ x)).card +
          (E'.filter (fun x => i ∈ x)).card ≤ d := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hE'.1.symm),
            ← Finset.filter_union]
        exact hE'.2.2 i
      rw [hdeg_S0_K i hiK] at hsum
      have hpos : 0 < (E'.filter (fun x => i ∈ x)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hie⟩⟩
      omega
    have hproj_const : ∀ (t : ℝ) (E' : Finset (Sym2 (Fin p))), E' ∈ slackEdges d (suppEdges S₀) →
        proj (S₀ + t • h) (suppEdges S₀ ∪ E') = proj (S₀ + t • h) (suppEdges S₀) := by
      intro t E' hE'
      ext i j
      simp only [proj, Matrix.of_apply, Finset.mem_union]
      by_cases hij : i = j
      · simp [hij]
      · by_cases h0 : s(i, j) ∈ suppEdges S₀
        · simp [hij, h0]
        · by_cases h1 : s(i, j) ∈ E'
          · have hiK : i ∉ K := hno_slack_K E' hE' _ h1 i (by simp)
            have hS0ij : S₀ i j = 0 := (mem_Omega_suppEdges hSym0).2 i j hij h0
            simp [hij, h0, h1, hS0ij, h, Matrix.vecMulVec_apply, hvout i hiK]
          · simp [hij, h0, h1]
    have hwt_slack_zero : ∀ E' ∈ slackEdges d (suppEdges S₀), wt h E' = 0 := by
      intro E' hE'
      rw [hwt E']
      have : E' ∩ completeEdgesOn K = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
        have ⟨hnd, hall⟩ := (Finset.mem_filter.mp he2).2
        induction e using Sym2.ind with
        | _ i j => exact hno_slack_K E' hE' _ he1 i (by simp) (hall i (by simp))
      simp [this]
    have hP_card : 2 * P.card = k := by
      calc 2 * P.card = ∑ i ∈ K, (P.filter (fun e => i ∈ e)).card := by
            symm
            calc ∑ i ∈ K, (P.filter (fun e => i ∈ e)).card
                = ∑ i ∈ K, ∑ e ∈ P, if i ∈ e then 1 else 0 :=
                    Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
              _ = ∑ e ∈ P, ∑ i ∈ K, if i ∈ e then 1 else 0 := Finset.sum_comm
              _ = ∑ _e ∈ P, 2 := by
                    refine Finset.sum_congr rfl fun e he => ?_
                    have ⟨hnd, hall⟩ := hP.1 e he
                    induction e using Sym2.ind with
                    | _ u v =>
                      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
                      have hset : K.filter (fun i => i ∈ s(u, v)) = {u, v} := by
                        ext i; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                          Finset.mem_singleton]
                        exact ⟨fun h => h.2, fun h => ⟨hall i (by simpa [Sym2.mem_iff] using h), h⟩⟩
                      rw [← Finset.card_filter, hset, Finset.card_pair huv]
              _ = 2 * P.card := by simp [mul_comm]
        _ = ∑ _i ∈ K, 1 := Finset.sum_congr rfl hP.2
        _ = k := by simp [k]
    have hwt0 : wt h (suppEdges S₀) = 1 - 2 / (k : ℝ) := by
      rw [hwt, hsuppP, Finset.card_sdiff_of_subset hPsub]
      have hcc := card_completeEdgesOn K
      have hdiff_c : 2 * ((completeEdgesOn K).card - P.card) = k * (k - 2) := by
        have hle : P.card ≤ (completeEdgesOn K).card := Finset.card_le_card hPsub
        have hmul : k * (k - 1) = k * (k - 2) + k := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, mul_add, mul_one]
        calc 2 * ((completeEdgesOn K).card - P.card)
            = 2 * (completeEdgesOn K).card - 2 * P.card := Nat.mul_sub_left_distrib 2 _ _
          _ = k * (k - 1) - k := by rw [hcc, hP_card]
          _ = k * (k - 2) := by rw [hmul]; omega
      have h2c : (2 : ℝ) * (((completeEdgesOn K).card - P.card : ℕ) : ℝ) =
          (k : ℝ) * ((k : ℝ) - 2) := by
        have : (k * (k - 2) : ℕ) = 2 * ((completeEdgesOn K).card - P.card) := hdiff_c.symm
        have hcast : ((k * (k - 2) : ℕ) : ℝ) =
            (2 : ℝ) * (((completeEdgesOn K).card - P.card : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_sub hK2] at hcast
        simpa [Nat.cast_ofNat] using hcast.symm
      have hstep : (((completeEdgesOn K).card - P.card : ℕ) : ℝ) * 2 =
          (k : ℝ) * ((k : ℝ) - 2) := by linarith [h2c]
      have hk_ne : (k : ℝ) ≠ 0 := hkpos.ne'
      calc (((completeEdgesOn K).card - P.card : ℕ) : ℝ) * (2 / (k : ℝ) ^ 2)
          = ((((completeEdgesOn K).card - P.card : ℕ) : ℝ) * 2) / (k : ℝ) ^ 2 := by ring
        _ = ((k : ℝ) * ((k : ℝ) - 2)) / (k : ℝ) ^ 2 := by rw [hstep]
        _ = 1 - 2 / (k : ℝ) := by field_simp
    have hangle : dF h (tanSd p d S₀) ^ 2 = 1 / (k : ℝ) := by
      have ⟨_, hG⟩ := part9 p d S₀ v hS₀ hsum2
      rw [hsum4, hwt0] at hG
      have h0 : 0 = 1 - 1 / (k : ℝ) - (1 - 2 / (k : ℝ)) - dF h (tanSd p d S₀) ^ 2 := by
        obtain ⟨E', hE', heq⟩ := hG.1
        rw [hwt_slack_zero E' hE'] at heq
        exact heq.symm
      have hsub : 1 - 1 / (k : ℝ) - (1 - 2 / (k : ℝ)) = 1 / (k : ℝ) := by ring
      linarith
    refine ⟨hangle, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hlin h hSymh, hev_r] with t (ht : 0 < t) hdt htr
    set Yt := S₀ + t • h
    have hSymYt : Yt.IsSymm := hSym0.add (hSymh.smul t)
    have hfrob_h : frob h = 1 := (W_vecMulVec_unit hsum2).1
    refine ⟨proj Yt (suppEdges S₀), ⟨?_, ?_⟩, ?_⟩
    · exact Set.mem_biUnion (suppEdges_mem_B hS₀) (proj_mem_Omega Yt hSymYt _)
    · have hsh : proj Yt (suppEdges S₀) = S₀ + t • proj h (suppEdges S₀) := by
        ext i j
        simp only [proj, Matrix.of_apply, Yt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hc : i = j ∨ s(i, j) ∈ suppEdges S₀
        · simp [hc]
        · push Not at hc
          simp [hc.1, hc.2, (mem_Omega_suppEdges hSym0).2 i j hc.1 hc.2]
      have hsq : frob (Yt - proj Yt (suppEdges S₀)) ^ 2 = dF Yt (Sd p d) ^ 2 := by
        rw [hsh, show Yt - (S₀ + t • proj h (suppEdges S₀)) =
          t • (h - proj h (suppEdges S₀)) by simp [Yt, smul_sub],
          frob_smul, abs_of_pos ht, mul_pow,
          frob_sq_sub_proj_eq_W_sub_wt h hSymh _, (W_vecMulVec_unit hsum2).2, hsum4, hwt0,
          hdt, mul_pow, hangle]
        ring
      nlinarith [frob_nonneg (Yt - proj Yt (suppEdges S₀)), dF_nonneg Yt (Sd p d)]
    · intro Z ⟨hZSd, hZdist⟩
      have hnear : frob (Z - S₀) < δ := by
        have htri := frob_sub_le_add Z Yt S₀
        rw [frob_sub_comm Z Yt] at htri
        have h1 : dF Yt (Sd p d) ≤ t * frob h := by
          have := dF_le_frob Yt S₀ hS₀
          simpa [Yt, frob_smul, abs_of_pos ht] using this
        have h2 : frob (Yt - S₀) = t * frob h := by
          simpa [Yt, frob_smul, abs_of_pos ht] using (rfl : frob (Yt - S₀) = _)
        linarith [hZdist]
      have hmemT := (hloc Z hnear).mp hZSd
      obtain ⟨E', hE', hOE'⟩ := Set.mem_iUnion₂.mp hmemT
      have hle1 : frob (Yt - proj Yt (suppEdges S₀ ∪ E')) ≤ frob (Yt - Z) :=
        frob_sub_proj_le Yt hSymYt _ hOE'
      have hge1 : dF Yt (Sd p d) ≤ frob (Yt - proj Yt (suppEdges S₀ ∪ E')) :=
        dF_le_frob Yt _ (Set.mem_biUnion (suppEdges_union_mem_B hS₀ hE')
          (proj_mem_Omega Yt hSymYt _))
      have heq1 : frob (Yt - Z) = frob (Yt - proj Yt (suppEdges S₀ ∪ E')) := by linarith
      rw [(frob_sub_eq_proj_iff Yt _ hOE').mp heq1, hproj_const t E' hE']

/-! ### Section F: `prop:field` (Part 13) -/

private lemma l2DistSq_proj_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℕ} (Y : α → Matrix (Fin p) (Fin p) ℝ) (hY : ∀ u, (Y u).IsSymm)
    (hInt : ∀ i j, Integrable (fun u => Y u i j ^ 2) μ) (E : Finset (Sym2 (Fin p))) :
    l2DistSq μ Y (fun u => proj (Y u) E) = WBar μ Y - wtBar μ Y E := by
  unfold l2DistSq
  have hpt : ∀ u, frob (Y u - proj (Y u) E) ^ 2 = W (Y u) - wt (Y u) E :=
    fun u => frob_sq_sub_proj_eq_W_sub_wt (Y u) (hY u) E
  simp_rw [hpt]
  have hIntW : Integrable (fun u => W (Y u)) μ := by
    unfold W
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      by_cases h : i < j
      · simpa [h] using (hInt i j).const_mul 2
      · simp [h]
  have hIntWt : Integrable (fun u => wt (Y u) E) μ := by
    unfold wt
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      by_cases h : i < j ∧ s(i, j) ∈ E
      · simpa [h] using (hInt i j).const_mul 2
      · simp [h]
  rw [integral_sub hIntW hIntWt]
  congr 1
  · unfold W WBar
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      by_cases h : i < j
      · simpa [h] using (hInt i j).const_mul 2
      · simp [h]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => by
      by_cases h : i < j
      · simpa [h] using (hInt i j).const_mul 2
      · simp [h]]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [h, ↓reduceIte]; exact integral_const_mul 2 _
    · simp [h]
  · unfold wt wtBar
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      by_cases h : i < j ∧ s(i, j) ∈ E
      · simpa [h] using (hInt i j).const_mul 2
      · simp [h]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => by
      by_cases h : i < j ∧ s(i, j) ∈ E
      · simpa [h] using (hInt i j).const_mul 2
      · simp [h]]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j ∧ s(i, j) ∈ E
    · simp only [h, ↓reduceIte]; exact integral_const_mul 2 _
    · simp [h]

private lemma integrable_frob_sub_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℕ} (Y Z : α → Matrix (Fin p) (Fin p) ℝ)
    (hY : ∀ i j, Integrable (fun u => Y u i j ^ 2) μ)
    (hZ : ∀ i j, Integrable (fun u => Z u i j ^ 2) μ)
    (hMeas : ∀ i j, AEStronglyMeasurable (fun u => (Y u i j - Z u i j) ^ 2) μ) :
    Integrable (fun u => frob (Y u - Z u) ^ 2) μ := by
  simp_rw [frob_sq]
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
  refine ((hY i j).add (hZ i j) |>.const_mul 2).mono' (hMeas i j) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Matrix.sub_apply]
  change (Y u i j - Z u i j) ^ 2 ≤ 2 * (Y u i j ^ 2 + Z u i j ^ 2); nlinarith [sq_nonneg (Y u i j + Z u i j)]

private lemma part13 : ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (p d : ℕ) (Y : α → Matrix (Fin p) (Fin p) ℝ),
    (∀ u, (Y u).IsSymm) →
    (∀ i j, AEStronglyMeasurable (fun u => Y u i j) μ) →
    (∀ i j, Integrable (fun u => Y u i j ^ 2) μ) →
    IsGreatest {m | ∃ E ∈ B p d, m = wtBar μ Y E}
      (WBar μ Y - sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ p d)) ∧
    ∫ u, dF (Y u) (Sd p d) ^ 2 ∂μ ≤
      sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ p d) := by
  intro α _ μ _ p d Y hY hYMeas hInt
  have hproj_mem : ∀ E ∈ B p d, (fun u => proj (Y u) E) ∈ sharedClass μ p d := by
    intro E hEB
    refine Set.mem_biUnion hEB ⟨fun u => (proj_mem_Omega (Y u) (hY u) E).1, ?_, ?_,
      Eventually.of_forall fun u => proj_mem_Omega (Y u) (hY u) E⟩
    · intro i j
      by_cases h : i = j ∨ s(i, j) ∈ E
      · simpa [proj, h] using hYMeas i j
      · simp only [proj, Matrix.of_apply, h, ↓reduceIte]
        exact aestronglyMeasurable_const
    · intro i j
      by_cases h : i = j ∨ s(i, j) ∈ E
      · simpa [proj, h] using hInt i j
      · simp [proj, h]
  have hfin : (B p d).Finite := finite_B p d
  have hne : hfin.toFinset.Nonempty := ⟨∅, hfin.mem_toFinset.mpr (empty_mem_B p d)⟩
  obtain ⟨Eopt, hEopt, hmax⟩ := Finset.exists_max_image hfin.toFinset (wtBar μ Y) hne
  have hEoptB : Eopt ∈ B p d := hfin.mem_toFinset.mp hEopt
  have hbdd : BddBelow ((fun Z => l2DistSq μ Y Z) '' sharedClass μ p d) :=
    ⟨0, by rintro _ ⟨Z, _, rfl⟩; exact integral_nonneg fun u => sq_nonneg _⟩
  have hsInf_eq : sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ p d) =
      WBar μ Y - wtBar μ Y Eopt := by
    refine le_antisymm ?_ ?_
    · rw [← l2DistSq_proj_eq μ Y hY hInt Eopt]
      exact csInf_le hbdd ⟨_, hproj_mem Eopt hEoptB, rfl⟩
    · refine le_csInf ⟨_, _, hproj_mem Eopt hEoptB, rfl⟩ ?_
      rintro _ ⟨Z, hZ, rfl⟩
      obtain ⟨E, hEB, _, hZMeas, hZInt, hZae⟩ := Set.mem_iUnion₂.mp hZ
      have hproj_le : l2DistSq μ Y (fun u => proj (Y u) E) ≤ l2DistSq μ Y Z := by
        unfold l2DistSq
        have hIntP : Integrable (fun u => frob (Y u - proj (Y u) E) ^ 2) μ := by
          simp_rw [frob_sq_sub_proj (Y _) (hY _) E]
          refine (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_).const_mul 2
          by_cases h : i < j ∧ s(i, j) ∉ E
          · simpa [h] using hInt i j
          · simp [h]
        have hIntZ : Integrable (fun u => frob (Y u - Z u) ^ 2) μ :=
          integrable_frob_sub_sq μ Y Z hInt hZInt fun i j =>
            ((hYMeas i j).sub (hZMeas i j)).pow 2
        refine integral_mono_ae hIntP hIntZ ?_
        filter_upwards [hZae] with u hu
        have := frob_sub_proj_le (Y u) (hY u) E hu
        nlinarith [frob_nonneg (Y u - proj (Y u) E), frob_nonneg (Y u - Z u)]
      rw [l2DistSq_proj_eq μ Y hY hInt E] at hproj_le
      have := hmax E (hfin.mem_toFinset.mpr hEB)
      linarith
  refine ⟨⟨⟨Eopt, hEoptB, by rw [hsInf_eq]; ring⟩, ?_⟩, ?_⟩
  · rintro _ ⟨E, hEB, rfl⟩
    rw [hsInf_eq]
    have := hmax E (hfin.mem_toFinset.mpr hEB)
    linarith
  · rw [hsInf_eq, ← l2DistSq_proj_eq μ Y hY hInt Eopt]
    unfold l2DistSq
    have hIntP : Integrable (fun u => frob (Y u - proj (Y u) Eopt) ^ 2) μ := by
      simp_rw [frob_sq_sub_proj (Y _) (hY _) Eopt]
      refine (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_).const_mul 2
      by_cases h : i < j ∧ s(i, j) ∉ Eopt
      · simpa [h] using hInt i j
      · simp [h]
    have hpt : ∀ u, dF (Y u) (Sd p d) ^ 2 ≤ frob (Y u - proj (Y u) Eopt) ^ 2 := fun u => by
      have h1 : dF (Y u) (Sd p d) ≤ frob (Y u - proj (Y u) Eopt) :=
        dF_le_frob (Y u) _ (Set.mem_biUnion hEoptB (proj_mem_Omega (Y u) (hY u) Eopt))
      nlinarith [dF_nonneg (Y u) (Sd p d), frob_nonneg (Y u - proj (Y u) Eopt)]
    have hIntD : Integrable (fun u => dF (Y u) (Sd p d) ^ 2) μ := by
      refine hIntP.mono' ?_ (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt u)
      have heq : (fun u => dF (Y u) (Sd p d) ^ 2) =
          fun u => hfin.toFinset.inf' hne (fun E => frob (Y u - proj (Y u) E) ^ 2) := by
        ext u
        obtain ⟨E, hEB, hdF, hmin⟩ := dF_union_Omega_eq (Y u) (hY u) (B p d) ⟨∅, empty_mem_B p d⟩
        change dF (Y u) (⋃ E' ∈ B p d, Omega E') ^ 2 = _
        rw [hdF]
        refine le_antisymm ?_ ?_
        · exact Finset.le_inf' hne _ fun E' hE' => by
            have := hmin E' (hfin.mem_toFinset.mp hE')
            nlinarith [frob_nonneg (Y u - proj (Y u) E), frob_nonneg (Y u - proj (Y u) E')]
        · exact Finset.inf'_le _ (hfin.mem_toFinset.mpr hEB)
      rw [heq]
      have hmeas_E : ∀ E ∈ hfin.toFinset,
          AEStronglyMeasurable (fun u => frob (Y u - proj (Y u) E) ^ 2) μ := fun E _ => by
        simp_rw [frob_sq_sub_proj (Y _) (hY _) E]
        have hterm : ∀ i j : Fin p,
            AEStronglyMeasurable (fun u => if i < j ∧ s(i, j) ∉ E then Y u i j ^ 2 else 0) μ :=
          fun i j => by
            by_cases h : i < j ∧ s(i, j) ∉ E
            · simp only [if_pos h]; exact (hInt i j).aestronglyMeasurable
            · simp only [if_neg h]; exact aestronglyMeasurable_const
        have hsum : AEStronglyMeasurable
            (fun u => ∑ i : Fin p, ∑ j : Fin p, if i < j ∧ s(i, j) ∉ E then Y u i j ^ 2 else 0) μ :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => hterm i j
        exact hsum.const_mul 2
      have hinf_meas : ∀ (s : Finset (Finset (Sym2 (Fin p)))) (hs : s.Nonempty),
          (∀ E ∈ s, AEStronglyMeasurable (fun u => frob (Y u - proj (Y u) E) ^ 2) μ) →
          AEStronglyMeasurable (fun u => s.inf' hs (fun E => frob (Y u - proj (Y u) E) ^ 2)) μ := by
        intro s
        refine Finset.induction_on s (fun hs _ => (Finset.not_nonempty_empty hs).elim) ?_
        intro a s ha ih _ hms
        by_cases hs' : s.Nonempty
        · have heq' : (fun u => (insert a s).inf' (Finset.insert_nonempty a s)
              (fun E => frob (Y u - proj (Y u) E) ^ 2)) =
              fun u => (frob (Y u - proj (Y u) a) ^ 2) ⊓
                s.inf' hs' (fun E => frob (Y u - proj (Y u) E) ^ 2) := by
            ext u; exact Finset.inf'_insert hs' _
          rw [heq']
          exact (hms a (Finset.mem_insert_self a s)).inf
            (ih hs' fun E hE => hms E (Finset.mem_insert_of_mem hE))
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'
          subst hs'
          simpa using hms a (Finset.mem_insert_self a ∅)
      exact hinf_meas hfin.toFinset hne hmeas_E
    exact integral_mono hIntD hIntP hpt

private lemma part13_witness :
    let μ : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac 0 +
        (1 / 2 : ENNReal) • Measure.dirac 1
    let Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun u =>
      Matrix.of fun i j =>
        if i = j then 2
        else if u = 0 ∧ s(i, j) = s(0, 1) then 1
        else if u = 1 ∧ s(i, j) = s(0, 2) then 1
        else 0
    (∀ u, (Y u).PosDef) ∧
    (∫ u, dF (Y u) (Sd 3 1) ^ 2 ∂μ = 0) ∧
    sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ 3 1) = 1 := by
  dsimp only
  set μ : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac 0 +
      (1 / 2 : ENNReal) • Measure.dirac 1
  set Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun u =>
    Matrix.of fun i j =>
      if i = j then 2
      else if u = 0 ∧ s(i, j) = s(0, 1) then 1
      else if u = 1 ∧ s(i, j) = s(0, 2) then 1
      else 0
  have hYsym : ∀ u, (Y u).IsSymm := by
    intro u; ext i j
    simp only [Matrix.transpose_apply, Y, Matrix.of_apply, Sym2.eq_swap]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hpd : ∀ u, (Y u).PosDef := by
    intro u
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hYsym u,
      fun x hx => ?_⟩
    have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle; push Not at hle
      apply hx; ext i; fin_cases i
      · change x 0 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      · change x 1 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      · change x 2 = 0; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    fin_cases u <;> dsimp only
    · have : star x ⬝ᵥ (Y 0).mulVec x =
          x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Y]
        ring
      change 0 < star x ⬝ᵥ (Y 0).mulVec x
      rw [this]; nlinarith [sq_nonneg (x 0 + x 1)]
    · have : star x ⬝ᵥ (Y 1).mulVec x =
          x 0 ^ 2 + x 2 ^ 2 + (x 0 + x 2) ^ 2 + 2 * x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Y]
        ring
      change 0 < star x ⬝ᵥ (Y 1).mulVec x
      rw [this]; nlinarith [sq_nonneg (x 0 + x 2)]
  haveI : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2)) :=
    ⟨by simp [ENNReal.div_lt_top]⟩
  haveI : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac (1 : Fin 2)) :=
    ⟨by simp [ENNReal.div_lt_top]⟩
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hpt0 : ∀ u, dF (Y u) (Sd 3 1) ^ 2 = 0 := by
    intro u
    have hzero : dF (Y u) (Sd 3 1) = 0 := by
      refine le_antisymm ?_ (dF_nonneg _ _)
      fin_cases u
      · let E0 : Finset (Sym2 (Fin 3)) := {s(0, 1)}
        have hEB : E0 ∈ B 3 1 := ⟨by simp [E0, Sym2.mk_isDiag_iff], fun i =>
          (Finset.card_filter_le _ _).trans (by simp [E0])⟩
        have hmem : Y 0 ∈ Omega E0 := ⟨hYsym 0, fun i j hij hnot => by
          simp only [E0, Finset.mem_singleton] at hnot
          simp only [Y, Matrix.of_apply, hij, ↓reduceIte, hnot, and_false, false_and]
          norm_num⟩
        have h1 : dF (Y 0) (Sd 3 1) ≤ frob (Y 0 - Y 0) :=
          dF_le_frob _ _ (Set.mem_biUnion hEB hmem)
        simpa [frob] using h1
      · let E1 : Finset (Sym2 (Fin 3)) := {s(0, 2)}
        have hEB : E1 ∈ B 3 1 := ⟨by simp [E1, Sym2.mk_isDiag_iff], fun i =>
          (Finset.card_filter_le _ _).trans (by simp [E1])⟩
        have hmem : Y 1 ∈ Omega E1 := ⟨hYsym 1, fun i j hij hnot => by
          simp only [E1, Finset.mem_singleton] at hnot
          simp only [Y, Matrix.of_apply, hij, ↓reduceIte, hnot, and_false, false_and]
          norm_num⟩
        have h1 : dF (Y 1) (Sd 3 1) ≤ frob (Y 1 - Y 1) :=
          dF_le_frob _ _ (Set.mem_biUnion hEB hmem)
        simpa [frob] using h1
    rw [hzero]; norm_num
  have hInt : ∀ i j, Integrable (fun u => Y u i j ^ 2) μ := fun _ _ => Integrable.of_finite
  have hYMeas : ∀ i j, AEStronglyMeasurable (fun u => Y u i j) μ :=
    fun _ _ => (Measurable.of_discrete).aestronglyMeasurable
  have ⟨hG, _⟩ := part13 (Fin 2) μ 3 1 Y hYsym hYMeas hInt
  have hInt_val : ∀ f : Fin 2 → ℝ, ∫ u, f u ∂μ = (f 0 + f 1) / 2 := fun f => by
    simp only [μ]
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
    norm_num [smul_eq_mul]; ring
  have hWBar : WBar μ Y = 2 := by
    unfold WBar
    simp_rw [hInt_val]
    simp [Fin.sum_univ_three, Y, Sym2.eq_iff]
    norm_num
  have hwtBar_le : ∀ E ∈ B 3 1, wtBar μ Y E ≤ 1 := by
    intro E hEB
    have hcard : E.card ≤ 1 := by
      have := card_edges_le_mul_div_two hEB; omega
    unfold wtBar
    simp_rw [hInt_val]
    have h01 : (2 : ℝ) * ((Y 0 0 1 ^ 2 + Y 1 0 1 ^ 2) / 2) = 1 := by simp [Y, Sym2.eq_iff]
    have h02 : (2 : ℝ) * ((Y 0 0 2 ^ 2 + Y 1 0 2 ^ 2) / 2) = 1 := by simp [Y, Sym2.eq_iff]
    have h12 : (2 : ℝ) * ((Y 0 1 2 ^ 2 + Y 1 1 2 ^ 2) / 2) = 0 := by simp [Y, Sym2.eq_iff]
    simp only [Fin.sum_univ_three]
    have hlt01 : (0 : Fin 3) < 1 := by decide
    have hlt02 : (0 : Fin 3) < 2 := by decide
    have hlt12 : (1 : Fin 3) < 2 := by decide
    have hnot : ¬ (s((0 : Fin 3), (1 : Fin 3)) ∈ E ∧ s((0 : Fin 3), (2 : Fin 3)) ∈ E) := by
      rintro ⟨h1, h2⟩
      have hne : s((0 : Fin 3), (1 : Fin 3)) ≠ s((0 : Fin 3), (2 : Fin 3)) := by decide
      have : ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))).card ≤ E.card :=
        Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rw [Finset.card_pair hne] at this; omega
    by_cases h1 : s((0 : Fin 3), (1 : Fin 3)) ∈ E <;> by_cases h2 : s((0 : Fin 3), (2 : Fin 3)) ∈ E
    · exact (hnot ⟨h1, h2⟩).elim
    · simp [hlt01, hlt02, hlt12, h1, h2, h01, h12]
    · simp [hlt01, hlt02, hlt12, h1, h2, h02, h12]
    · simp [hlt01, hlt02, hlt12, h1, h2, h12]
  have hwtBar_eq : wtBar μ Y {s(0, 1)} = 1 := by
    unfold wtBar
    simp_rw [hInt_val]
    simp [Fin.sum_univ_three, Y, Sym2.eq_iff]
  have hE01 : ({s((0 : Fin 3), (1 : Fin 3))} : Finset (Sym2 (Fin 3))) ∈ B 3 1 :=
    ⟨by simp [Sym2.mk_isDiag_iff], fun i => (Finset.card_filter_le _ _).trans (by simp)⟩
  have hsInf : sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ 3 1) = 1 := by
    have hge : 1 ≤ WBar μ Y - sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ 3 1) :=
      hG.2 ⟨{s(0, 1)}, hE01, hwtBar_eq.symm⟩
    obtain ⟨E, hEB, hwt⟩ := hG.1
    have hle : WBar μ Y - sInf ((fun Z => l2DistSq μ Y Z) '' sharedClass μ 3 1) ≤ 1 := by
      rw [hwt]; exact hwtBar_le E hEB
    linarith
  exact ⟨hpd, by rw [show (fun u => dF (Y u) (Sd 3 1) ^ 2) = fun _ => (0 : ℝ) from funext hpt0]; exact integral_zero _ _, hsInf⟩

/-! ### Section G: `prop:psd` (Part 14) -/

private lemma posSemidef_add_ζPos {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.IsSymm) :
    (S + ζPos S • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.add (Matrix.isSymm_one.smul _)
  · by_cases hx : x = 0
    · subst hx; simp
    · have hnorm_pos : 0 < ∑ i, x i ^ 2 := by
        by_contra hle; push Not at hle
        apply hx; ext i
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          (le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)) i (Finset.mem_univ _))
      let s := Real.sqrt (∑ i, x i ^ 2)
      have hspos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
      let y : Fin p → ℝ := s⁻¹ • x
      have hysq : ∑ i, y i ^ 2 = 1 := by
        simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
        rw [Real.sq_sqrt (le_of_lt hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      let R : Set ℝ := {r | ∃ z : Fin p → ℝ, (∑ i, z i ^ 2 = 1) ∧ r = -dotProduct z (S.mulVec z)}
      have hRbdd : BddAbove R := by
        refine ⟨∑ i, ∑ j, |S i j|, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hzb : ∀ i, |z i| ≤ 1 := fun i => by
          have : z i ^ 2 ≤ 1 := hz ▸ Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          rw [← sq_abs] at this
          nlinarith [abs_nonneg (z i)]
        calc -dotProduct z (S.mulVec z)
            ≤ |dotProduct z (S.mulVec z)| := neg_le_abs _
          _ = |∑ i, ∑ j, z i * S i j * z j| := by
                congr 1; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          _ ≤ ∑ i, |∑ j, z i * S i j * z j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |z i * S i j * z j| :=
                Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |S i j| := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_mul]
                calc |z i| * |S i j| * |z j|
                    ≤ 1 * |S i j| * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_right (hzb i) (abs_nonneg _))
                        (hzb j) (abs_nonneg _) (by positivity)
                  _ = |S i j| := by ring
      have hle_ζ : -dotProduct y (S.mulVec y) ≤ ζPos S :=
        (le_csSup hRbdd ⟨y, hysq, rfl⟩).trans (le_max_right 0 _)
      have hy_nonneg : 0 ≤ dotProduct y (S.mulVec y) + ζPos S := by linarith
      have hx_eq : star x ⬝ᵥ (S + ζPos S • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec x =
          s ^ 2 * (dotProduct y (S.mulVec y) + ζPos S) := by
        simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hx_y : x = s • y := by simp [y, smul_inv_smul₀ hspos.ne']
        rw [hx_y]
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hdot_y : dotProduct y y = 1 := by
          simpa [dotProduct, pow_two] using hysq
        rw [hdot_y]; ring
      rw [hx_eq]
      exact mul_nonneg (sq_nonneg s) hy_nonneg

private lemma part14 : ∀ (p d : ℕ) (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
    (∀ E : Finset (Sym2 (Fin p)),
      dF Y (Omega E) ≤ dF Y (Omega E ∩ {S | S.PosSemidef}) ∧
      dF Y (Omega E ∩ {S | S.PosSemidef}) ≤
        Real.sqrt (dF Y (Omega E) ^ 2 + (p : ℝ) * ζPos (proj Y E) ^ 2) ∧
      ∀ Λ : Fin p → ℝ, (proj Y E + Matrix.diagonal Λ).PosSemidef →
        dF Y (Omega E ∩ {S | S.PosSemidef}) ^ 2 ≤ dF Y (Omega E) ^ 2 + ∑ i, Λ i ^ 2) ∧
    dF Y (Sd p d) ≤ dF Y (Sd p d ∩ {S | S.PosSemidef}) ∧
    dF Y (Sd p d ∩ {S | S.PosSemidef}) ≤
      sInf ((fun E => Real.sqrt (dF Y (Omega E) ^ 2 + (p : ℝ) * ζPos (proj Y E) ^ 2)) ''
        B p d) := by
  intro p d Y hY
  have hdiag : ∀ (E : Finset (Sym2 (Fin p))) (Λ : Fin p → ℝ),
      (proj Y E + Matrix.diagonal Λ).PosSemidef →
      dF Y (Omega E ∩ {S | S.PosSemidef}) ^ 2 ≤ dF Y (Omega E) ^ 2 + ∑ i, Λ i ^ 2 := by
    intro E Λ hpsd
    have hmem : proj Y E + Matrix.diagonal Λ ∈ Omega E ∩ {S | S.PosSemidef} := by
      refine ⟨⟨(proj_mem_Omega Y hY E).1.add (Matrix.isSymm_diagonal Λ), fun i j hij hnot => ?_⟩, hpsd⟩
      simp [(proj_mem_Omega Y hY E).2 i j hij hnot, Matrix.diagonal_apply_ne Λ hij]
    have hle := dF_le_frob Y _ hmem
    have hsq : frob (Y - (proj Y E + Matrix.diagonal Λ)) ^ 2 =
        dF Y (Omega E) ^ 2 + ∑ i, Λ i ^ 2 := by
      rw [dF_Omega_eq Y hY E, frob_sq, frob_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∑ j, (Y - (proj Y E + Matrix.diagonal Λ)) i j ^ 2 =
          (∑ j, (Y - proj Y E) i j ^ 2) + Λ i ^ 2 := by
        calc ∑ j, (Y - (proj Y E + Matrix.diagonal Λ)) i j ^ 2
            = ∑ j, ((Y - proj Y E) i j ^ 2 + if i = j then Λ i ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases h : i = j
                · subst h; simp [proj, Matrix.diagonal_apply_eq]
                · simp [Matrix.diagonal_apply_ne Λ h, h]
          _ = (∑ j, (Y - proj Y E) i j ^ 2) + Λ i ^ 2 := by
                rw [Finset.sum_add_distrib]; simp
      exact hterm
    nlinarith [dF_nonneg Y (Omega E ∩ {S | S.PosSemidef}),
      frob_nonneg (Y - (proj Y E + Matrix.diagonal Λ))]
  have hE_all : ∀ E : Finset (Sym2 (Fin p)),
      dF Y (Omega E) ≤ dF Y (Omega E ∩ {S | S.PosSemidef}) ∧
      dF Y (Omega E ∩ {S | S.PosSemidef}) ≤
        Real.sqrt (dF Y (Omega E) ^ 2 + (p : ℝ) * ζPos (proj Y E) ^ 2) ∧
      ∀ Λ : Fin p → ℝ, (proj Y E + Matrix.diagonal Λ).PosSemidef →
        dF Y (Omega E ∩ {S | S.PosSemidef}) ^ 2 ≤ dF Y (Omega E) ^ 2 + ∑ i, Λ i ^ 2 := by
    intro E
    have hpsd_ζ : (proj Y E + Matrix.diagonal (fun _ => ζPos (proj Y E))).PosSemidef := by
      have : Matrix.diagonal (fun _ : Fin p => ζPos (proj Y E)) = ζPos (proj Y E) • 1 := by
        ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]
      rw [this]
      exact posSemidef_add_ζPos (proj Y E) (proj_mem_Omega Y hY E).1
    have hne : (Omega E ∩ {S | S.PosSemidef}).Nonempty :=
      ⟨_, ⟨(proj_mem_Omega Y hY E).1.add (Matrix.isSymm_diagonal _), fun i j hij hnot => by
        simp [(proj_mem_Omega Y hY E).2 i j hij hnot, Matrix.diagonal_apply_ne _ hij]⟩, hpsd_ζ⟩
    refine ⟨dF_mono Y hne Set.inter_subset_left, ?_, hdiag E⟩
    have hsq := hdiag E (fun _ => ζPos (proj Y E)) hpsd_ζ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hne_Sd : (Sd p d ∩ {S | S.PosSemidef}).Nonempty :=
    ⟨0, zero_mem_Sd p d, Matrix.PosSemidef.zero⟩
  refine ⟨hE_all, dF_mono Y hne_Sd Set.inter_subset_left, ?_⟩
  refine le_csInf ⟨_, ∅, empty_mem_B p d, rfl⟩ ?_
  rintro _ ⟨E, hEB, rfl⟩
  have hsub : Omega E ∩ {S | S.PosSemidef} ⊆ Sd p d ∩ {S | S.PosSemidef} :=
    Set.inter_subset_inter_left _ (Set.subset_biUnion_of_mem hEB)
  have hpsd_ζ : (proj Y E + Matrix.diagonal (fun _ => ζPos (proj Y E))).PosSemidef := by
    have : Matrix.diagonal (fun _ : Fin p => ζPos (proj Y E)) = ζPos (proj Y E) • 1 := by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply]
    rw [this]
    exact posSemidef_add_ζPos (proj Y E) (proj_mem_Omega Y hY E).1
  have hneE : (Omega E ∩ {S | S.PosSemidef}).Nonempty :=
    ⟨_, ⟨(proj_mem_Omega Y hY E).1.add (Matrix.isSymm_diagonal _), fun i j hij hnot => by
      simp [(proj_mem_Omega Y hY E).2 i j hij hnot, Matrix.diagonal_apply_ne _ hij]⟩, hpsd_ζ⟩
  exact (dF_mono Y hneE hsub).trans (hE_all E).2.1

/-! ### Section H: Ky Fan / Eckart–Young, `prop:block`, `cor:local` (i), `ex:block` (Part 15) -/

private lemma singValSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (j : ℕ) : 0 ≤ singValSq A j := by
  unfold singValSq
  split_ifs with h
  · have hpsd : (A * Aᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose A
    have hS : (A * Aᵀ).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    let r := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨j, h⟩
    have h0 := hpsd.eigenvalues_nonneg r
    simpa [Matrix.IsHermitian.eigenvalues, r] using h0
  · exact le_rfl

private lemma ky_fan_bound {n : ℕ} (lam c : Fin n → ℝ) (hanti : Antitone lam)
    (hlam0 : ∀ j, 0 ≤ lam j) (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    (k : ℕ) (hcsum : ∑ j, c j ≤ k) :
    ∑ j : Fin n, lam j * c j ≤ ∑ j ∈ Finset.range k, if h : j < n then lam ⟨j, h⟩ else 0 := by
  by_cases hkn : k < n
  · let t := lam ⟨k, hkn⟩
    have ht0 : 0 ≤ t := hlam0 ⟨k, hkn⟩
    have hsum_top : ∑ j ∈ Finset.range k, (if h : j < n then lam ⟨j, h⟩ else 0) =
        ∑ j : Fin n, if j.val < k then lam j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj => ⟨j, lt_trans (Finset.mem_range.mp hj) hkn⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
        (fun a _ b _ h => congrArg Fin.val h)
        (fun j hj => ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
        (fun j hj => by simp [lt_trans (Finset.mem_range.mp hj) hkn])
    rw [hsum_top]
    have hdiff : ∑ j : Fin n, (lam j - t) * c j ≤
        ∑ j : Fin n, if j.val < k then lam j - t else 0 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j.val < k
      · rw [if_pos hj]
        have hge : t ≤ lam j := hanti (Fin.mk_le_mk.mpr (le_of_lt hj))
        exact mul_le_of_le_one_right (by linarith) (hc1 j)
      · rw [if_neg hj]
        have hle : lam j ≤ t := hanti (Fin.mk_le_mk.mpr (by omega))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hc0 j)
    have hLHS : ∑ j : Fin n, (lam j - t) * c j = (∑ j, lam j * c j) - t * ∑ j, c j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hRHS : ∑ j : Fin n, (if j.val < k then lam j - t else 0) =
        (∑ j : Fin n, if j.val < k then lam j else 0) - t * (k : ℝ) := by
      have hsub : ∀ j : Fin n, (if j.val < k then lam j - t else 0) =
          (if j.val < k then lam j else 0) - (if j.val < k then t else 0) := fun j => by
        by_cases hj : j.val < k <;> simp [hj]
      simp_rw [hsub, Finset.sum_sub_distrib]
      congr 1
      have hcard : (Finset.univ.filter (fun j : Fin n => j.val < k)).card = k := by
        rw [← Finset.card_range k]
        refine Finset.card_bij (fun (j : Fin n) _ => j.val)
          (fun j hj => Finset.mem_range.mpr (by simpa using (Finset.mem_filter.mp hj).2))
          (fun a _ b _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hkn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hm⟩, rfl⟩)
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
    linarith [mul_le_mul_of_nonneg_left hcsum ht0]
  · push Not at hkn
    have hsum_all : ∑ j ∈ Finset.range k, (if h : j < n then lam ⟨j, h⟩ else 0) = ∑ j : Fin n, lam j := by
      have : ∑ j ∈ Finset.range k, (if h : j < n then lam ⟨j, h⟩ else 0) =
          ∑ j ∈ (Finset.range k).filter (· < n), if h : j < n then lam ⟨j, h⟩ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j < n <;> simp [h]
      rw [this]
      refine Finset.sum_bij (fun (j : ℕ) hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Fin.val h)
        (fun j _ => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le j.isLt hkn), j.isLt⟩, rfl⟩)
        (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
    rw [hsum_all]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hlam0 j) (hc1 j)

private lemma eckart_young {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) (k : ℕ) (hB : B.rank ≤ k) :
    ∑ j ∈ Finset.range (Fintype.card ι), (if k ≤ j then singValSq A j else 0) ≤
      ∑ i : ι, ∑ j : κ, (A i j - B i j) ^ 2 := by
  set n := Fintype.card ι
  have hS : (A * Aᵀ).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let R : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range B.toEuclideanLin
  have hRrank : Module.finrank ℝ R ≤ k := by
    let eι : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
    let eκ : EuclideanSpace ℝ κ ≃ₗ[ℝ] (κ → ℝ) := EuclideanSpace.equiv κ ℝ
    have hmap : Submodule.map eι.toLinearMap R = LinearMap.range B.mulVecLin := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_range, R]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eκ x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨B.toEuclideanLin (eκ.symm x), ⟨eκ.symm x, rfl⟩, by
          ext i; simp [Matrix.toEuclideanLin_apply, eι, eκ]⟩
    have heq : Module.finrank ℝ R = B.rank := by
      rw [Matrix.rank, ← hmap]
      exact (eι.submoduleMap R).finrank_eq
    omega
  let s := Module.finrank ℝ R
  let wb : OrthonormalBasis (Fin s) ℝ R := stdOrthonormalBasis ℝ R
  let eιfin : Fin n ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let ub : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι) := hS.eigenvectorBasis.reindex eιfin.symm
  let w : Fin s → EuclideanSpace ℝ ι := fun t => (wb t).1
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro t1 t2
    have := (orthonormal_iff_ite.mp wb.orthonormal) t1 t2
    simpa [w, Submodule.coe_inner] using this
  let P : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun v => ∑ t : Fin s, (@inner ℝ _ _ (w t) v) • w t
      map_add' := fun u v => by
        simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [inner_smul_right, smul_smul]; rfl }
  have hP_proj : ∀ v : EuclideanSpace ℝ ι,
      P v = ∑ t : Fin s, (@inner ℝ _ _ (w t) v) • w t := fun _ => rfl
  have hP_mem : ∀ v : EuclideanSpace ℝ ι, P v ∈ R := fun v => by
    change ∑ t : Fin s, (@inner ℝ _ _ (w t) v) • w t ∈ R
    exact Submodule.sum_mem R (fun t _ => Submodule.smul_mem R (@inner ℝ _ _ (w t) v) (wb t).2)
  have hP_orth : ∀ (v y : EuclideanSpace ℝ ι), y ∈ R → @inner ℝ _ _ y (v - P v) = 0 := by
    intro v y hy
    have hrep := congrArg Subtype.val (wb.sum_repr ⟨y, hy⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hrep
    rw [← hrep, sum_inner]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [real_inner_smul_left]
    have h0 : @inner ℝ _ _ (w t) (v - P v) = 0 := by
      rw [inner_sub_right, hP_proj v, inner_sum]
      have hterm : ∑ t' : Fin s, @inner ℝ _ _ (w t) ((@inner ℝ _ _ (w t') v) • w t') =
          @inner ℝ _ _ (w t) v := by
        rw [Finset.sum_eq_single t]
        · rw [inner_smul_right, (orthonormal_iff_ite.mp hw_orth) t t]; simp
        · intro t' _ ht'
          rw [inner_smul_right, (orthonormal_iff_ite.mp hw_orth) t t', if_neg (Ne.symm ht'), mul_zero]
        · intro h; exact (h (Finset.mem_univ t)).elim
      rw [hterm, sub_self]
    simp [w, h0]
  have hP_self : ∀ y : EuclideanSpace ℝ ι, y ∈ R → P y = y := by
    intro y hy
    have hrep := congrArg Subtype.val (wb.sum_repr ⟨y, hy⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hrep
    rw [hP_proj y]
    conv_rhs => rw [← hrep]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; exact (wb.repr_apply_apply ⟨y, hy⟩ t).symm
  have hfrob_eq_rowsum : ∀ M : Matrix ι κ ℝ,
      ∑ i : ι, ∑ j : κ, M i j ^ 2 = ∑ j : κ, ‖WithLp.toLp 2 (fun i : ι => M i j)‖ ^ 2 := by
    intro M
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [EuclideanSpace.norm_sq_eq]
  have hpyth : ∀ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := fun v => by
    have horth : @inner ℝ _ _ (P v) (v - P v) = 0 := hP_orth v (P v) (hP_mem v)
    have hv : v = P v + (v - P v) := by abel
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, horth]; ring
  have hcol_lb : ∀ j : κ,
      ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2 - ‖P (WithLp.toLp 2 (fun i => A i j))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (fun i => A i j - B i j)‖ ^ 2 := by
    intro j
    let aj : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => A i j)
    let bj : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => B i j)
    have hbj_mem : bj ∈ R := by
      refine ⟨WithLp.toLp 2 (Pi.single j 1), ?_⟩
      ext i
      simp [bj, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
    have hPbj : P bj = bj := hP_self bj hbj_mem
    have hsub : aj - bj - P (aj - bj) = aj - P aj := by
      simp [map_sub, hPbj]
    have h1 := hpyth (aj - bj)
    have h2 := hpyth aj
    have h3 : ‖aj - bj‖ ^ 2 = ‖WithLp.toLp 2 (fun i => A i j - B i j)‖ ^ 2 := rfl
    rw [hsub] at h1
    nlinarith [sq_nonneg ‖P (aj - bj)‖]
  have hsum_lb : (∑ i : ι, ∑ j : κ, A i j ^ 2) -
      (∑ j : κ, ‖P (WithLp.toLp 2 (fun i => A i j))‖ ^ 2) ≤
      ∑ i : ι, ∑ j : κ, (A i j - B i j) ^ 2 := by
    rw [hfrob_eq_rowsum A, show (∑ i : ι, ∑ j : κ, (A i j - B i j) ^ 2) =
      ∑ j : κ, ‖WithLp.toLp 2 (fun i : ι => A i j - B i j)‖ ^ 2 from hfrob_eq_rowsum (A - B)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hcol_lb j
  have hPA_eq : ∑ j : κ, ‖P (WithLp.toLp 2 (fun i => A i j))‖ ^ 2 =
      ∑ t : Fin s, @inner ℝ _ _ (w t) ((A * Aᵀ).toEuclideanLin (w t)) := by
    have hnorm_P : ∀ v : EuclideanSpace ℝ ι,
        ‖P v‖ ^ 2 = ∑ t : Fin s, (@inner ℝ _ _ (w t) v) ^ 2 := fun v => by
      rw [hP_proj v]
      have := hw_orth.inner_sum (fun t => @inner ℝ _ _ (w t) v) (fun t => @inner ℝ _ _ (w t) v)
      rw [← real_inner_self_eq_norm_sq, this]
      exact Finset.sum_congr rfl fun t _ => by simp [pow_two]
    simp_rw [hnorm_P]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hinner : ∀ j : κ, @inner ℝ _ _ (w t) (WithLp.toLp 2 (fun i => A i j)) =
        ∑ i : ι, A i j * (w t).ofLp i := fun j => by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp_rw [hinner]
    have hRHS : @inner ℝ _ _ (w t) ((A * Aᵀ).toEuclideanLin (w t)) =
        ∑ j : κ, (∑ i : ι, A i j * (w t).ofLp i) ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ i : ι, (∑ i' : ι, (∑ j : κ, A i j * A i' j) * (w t).ofLp i') * (w t).ofLp i
          = ∑ i : ι, ∑ i' : ι, ∑ j : κ, (A i j * (w t).ofLp i) * (A i' j * (w t).ofLp i') := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : κ, ∑ i : ι, ∑ i' : ι, (A i j * (w t).ofLp i) * (A i' j * (w t).ofLp i') := by
              calc ∑ i : ι, ∑ i' : ι, ∑ j : κ, (A i j * (w t).ofLp i) * (A i' j * (w t).ofLp i')
                  = ∑ i : ι, ∑ j : κ, ∑ i' : ι, (A i j * (w t).ofLp i) * (A i' j * (w t).ofLp i') :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ j : κ, ∑ i : ι, ∑ i' : ι, (A i j * (w t).ofLp i) * (A i' j * (w t).ofLp i') :=
                      Finset.sum_comm
        _ = ∑ j : κ, (∑ i : ι, A i j * (w t).ofLp i) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [pow_two, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    exact hRHS.symm
  let lam : Fin n → ℝ := fun r => singValSq A r.val
  let c : Fin n → ℝ := fun r => ∑ t : Fin s, (@inner ℝ _ _ (w t) (ub r)) ^ 2
  have hlam_eq : ∀ r : Fin n, lam r = hS.eigenvalues₀ r := fun r => by
    unfold lam singValSq
    dsimp only
    rw [dif_pos (show r.val < Fintype.card ι from r.isLt)]
  have htrace : ∑ i : ι, ∑ j : κ, A i j ^ 2 = ∑ r : Fin n, lam r := by
    have ht1 : (A * Aᵀ).trace = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    have ht2 : (A * Aᵀ).trace = ∑ r : Fin n, hS.eigenvalues₀ r := by
      rw [hS.trace_eq_sum_eigenvalues]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      change ∑ i : ι, hS.eigenvalues₀ (e.symm i) = ∑ r : Fin n, hS.eigenvalues₀ r
      exact Equiv.sum_comp e.symm hS.eigenvalues₀
    rw [← ht1, ht2]
    exact Finset.sum_congr rfl fun r _ => (hlam_eq r).symm
  have hinner_eig : ∑ t : Fin s, @inner ℝ _ _ (w t) ((A * Aᵀ).toEuclideanLin (w t)) =
      ∑ r : Fin n, lam r * c r := by
    have hdiag : ∀ v : EuclideanSpace ℝ ι,
        @inner ℝ _ _ v ((A * Aᵀ).toEuclideanLin v) =
          ∑ r : Fin n, lam r * (@inner ℝ _ _ (ub r) v) ^ 2 := fun v => by
      have hv := ub.sum_repr v
      have hAv : (A * Aᵀ).toEuclideanLin v =
          ∑ r : Fin n, (lam r * @inner ℝ _ _ (ub r) v) • ub r := by
        conv_lhs => rw [← hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, ub.repr_apply_apply]
        have hev := hS.mulVec_eigenvectorBasis (eιfin r)
        have heig : (A * Aᵀ).toEuclideanLin (ub r) = lam r • ub r := by
          ext i
          have hval := congrArg (fun x => x i) hev
          have heval : hS.eigenvalues (eιfin r) = lam r := by
            rw [hlam_eq r]
            simp [Matrix.IsHermitian.eigenvalues, eιfin]
          rw [heval] at hval
          simpa [ub, Matrix.toEuclideanLin_apply] using hval
        rw [heig, smul_smul, mul_comm]
      rw [hAv, inner_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_right, real_inner_comm v (ub r)]
      ring
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by
      rw [← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun t _ => by rw [real_inner_comm]
  have hlam0 : ∀ r : Fin n, 0 ≤ lam r := fun r => singValSq_nonneg A r.val
  have hanti : Antitone lam := fun r1 r2 h => by
    rw [hlam_eq r1, hlam_eq r2]
    exact hS.eigenvalues₀_antitone h
  have hc0 : ∀ r : Fin n, 0 ≤ c r := fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc1 : ∀ r : Fin n, c r ≤ 1 := fun r => by
    have hparseval : ∑ t : Fin s, (@inner ℝ _ _ (w t) (ub r)) ^ 2 = ‖P (ub r)‖ ^ 2 := by
      rw [hP_proj (ub r)]
      have := hw_orth.inner_sum (fun t => @inner ℝ _ _ (w t) (ub r)) (fun t => @inner ℝ _ _ (w t) (ub r))
      rw [← real_inner_self_eq_norm_sq, this]
      exact Finset.sum_congr rfl fun t _ => by simp [pow_two]
    have h1 := hpyth (ub r)
    have hu : ‖ub r‖ = 1 := ub.orthonormal.1 r
    rw [hu, one_pow] at h1
    nlinarith [sq_nonneg ‖ub r - P (ub r)‖, hparseval]
  have hcsum : ∑ r : Fin n, c r ≤ k := by
    calc ∑ r : Fin n, c r
        = ∑ t : Fin s, ∑ r : Fin n, (@inner ℝ _ _ (ub r) (w t)) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by
              rw [real_inner_comm]
      _ = ∑ t : Fin s, ‖w t‖ ^ 2 := by
            refine Finset.sum_congr rfl fun t _ => by
              have := ub.sum_sq_inner_left (w t)
              simpa [real_inner_comm] using this
      _ = ∑ _t : Fin s, (1 : ℝ) := Finset.sum_congr rfl fun t _ => by rw [hw_orth.1 t, one_pow]
      _ = (s : ℝ) := by simp
      _ ≤ (k : ℝ) := by exact_mod_cast hRrank
  have hkf := ky_fan_bound lam c hanti hlam0 hc0 hc1 k hcsum
  have hsplit : ∑ r : Fin n, lam r - ∑ j ∈ Finset.range k, (if h : j < n then lam ⟨j, h⟩ else 0) =
      ∑ j ∈ Finset.range n, if k ≤ j then singValSq A j else 0 := by
    have h1 : ∑ r : Fin n, lam r = ∑ j ∈ Finset.range n, singValSq A j := by
      rw [Finset.sum_range]
    have h2 : ∑ j ∈ Finset.range k, (if h : j < n then lam ⟨j, h⟩ else 0) =
        ∑ j ∈ Finset.range n, if j < k then singValSq A j else 0 := by
      have ha : ∑ j ∈ Finset.range k, (if h : j < n then lam ⟨j, h⟩ else 0) =
          ∑ j ∈ (Finset.range k).filter (· < n), singValSq A j := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by by_cases hj : j < n <;> simp [hj, lam]
      have hb : ∑ j ∈ Finset.range n, (if j < k then singValSq A j else 0) =
          ∑ j ∈ (Finset.range n).filter (· < k), singValSq A j := by
        rw [Finset.sum_filter]
      rw [ha, hb]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; tauto
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      by_cases h : k ≤ j
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
  linarith [hsum_lb, hPA_eq, htrace, hinner_eig, hkf, hsplit]

private lemma rank_submatrix_le {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (M : Matrix ι κ ℝ) (r : ι' → ι) (c : κ' → κ) :
    (M.submatrix r c).rank ≤ M.rank := by
  let Rmap : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ) := LinearMap.funLeft ℝ ℝ r
  let Cmap : (κ' → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun v j => ∑ j' : κ', if c j' = j then v j' else 0
      map_add' := fun u v => by
        ext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j' _ => by by_cases h : c j' = j <;> simp [h]
      map_smul' := fun a v => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j' _ => by by_cases h : c j' = j <;> simp [h] }
  have hcomp : (M.submatrix r c).mulVecLin = Rmap.comp (M.mulVecLin.comp Cmap) := by
    apply LinearMap.ext; intro v; ext i'
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply,
      Rmap, LinearMap.funLeft_apply, Cmap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.submatrix_apply]
    calc ∑ j' : κ', M (r i') (c j') * v j'
        = ∑ j' : κ', ∑ j : κ, if c j' = j then M (r i') j * v j' else 0 := by
            refine Finset.sum_congr rfl fun j' _ => by simp
      _ = ∑ j : κ, ∑ j' : κ', if c j' = j then M (r i') j * v j' else 0 := Finset.sum_comm
      _ = ∑ j : κ, M (r i') j * ∑ j' : κ', if c j' = j then v j' else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j' _ => by by_cases h : c j' = j <;> simp [h]
  unfold Matrix.rank
  rw [hcomp]
  have h1 : LinearMap.range (Rmap.comp (M.mulVecLin.comp Cmap)) ≤
      Submodule.map Rmap (LinearMap.range M.mulVecLin) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨M.mulVecLin (Cmap v), ⟨Cmap v, rfl⟩, rfl⟩
  calc Module.finrank ℝ (LinearMap.range (Rmap.comp (M.mulVecLin.comp Cmap)))
      ≤ Module.finrank ℝ (Submodule.map Rmap (LinearMap.range M.mulVecLin)) :=
          Submodule.finrank_mono h1
    _ ≤ Module.finrank ℝ (LinearMap.range M.mulVecLin) := Submodule.finrank_map_le _ _

private lemma rank_sparse_le_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (T : Finset (ι × κ)) (hT : ∀ i j, (i, j) ∉ T → M i j = 0) :
    M.rank ≤ T.card := by
  let gen : Finset (ι → ℝ) := T.image (fun x : ι × κ => Pi.single x.1 (1 : ℝ))
  have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span ℝ (gen : Set (ι → ℝ)) := by
    rintro _ ⟨v, rfl⟩
    have heq : M.mulVecLin v = ∑ x ∈ T, (M x.1 x.2 * v x.2) • (Pi.single x.1 (1 : ℝ) : ι → ℝ) := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      calc ∑ j : κ, M i j * v j
          = ∑ i' : ι, ∑ j : κ, if i' = i then M i' j * v j else 0 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro i' _ hi'; simp [hi']
              · intro h; exact (h (Finset.mem_univ i)).elim
        _ = ∑ x : ι × κ, if x.1 = i then M x.1 x.2 * v x.2 else 0 :=
              (Fintype.sum_prod_type (fun x : ι × κ => if x.1 = i then M x.1 x.2 * v x.2 else 0)).symm
        _ = ∑ x ∈ T, if x.1 = i then M x.1 x.2 * v x.2 else 0 := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
              simp [hT x.1 x.2 hx]
        _ = ∑ x ∈ T, if i = x.1 then M x.1 x.2 * v x.2 else 0 :=
              Finset.sum_congr rfl fun x _ => by simp [eq_comm]
    rw [heq]
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  calc M.rank ≤ Module.finrank ℝ (Submodule.span ℝ (gen : Set (ι → ℝ))) :=
          Submodule.finrank_mono hsub
    _ ≤ gen.card := by simpa using finrank_span_le_card (gen : Set (ι → ℝ))
    _ ≤ T.card := Finset.card_image_le

private lemma rank_add_le_mat {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by
      simp [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [this]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  calc Module.finrank ℝ (LinearMap.range (A + B).mulVecLin)
      ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule ℝ _) :=
          Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) +
          Module.finrank ℝ (LinearMap.range B.mulVecLin) := by
          have := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
          omega

private lemma blockBoundSq_le_frob_sq {p K d r : ℕ} (part : Fin p → Fin K)
    (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm)
    {Z : Matrix (Fin p) (Fin p) ℝ} (hZ : Z ∈ explainSet p d r) :
    blockBoundSq d r part Y ≤ frob (Y - Z) ^ 2 := by
  obtain ⟨L, S, hLsym, hLrank, hSSd, rfl⟩ := hZ
  obtain ⟨E, hEB, hSE⟩ := Set.mem_iUnion₂.mp hSSd
  let T (a b : Fin K) : Finset ({i : Fin p // part i = a} × {j : Fin p // part j = b}) :=
    Finset.univ.filter fun x => s(x.1.1, x.2.1) ∈ E
  let m : Fin K → Fin K → ℕ := fun a b => if a = b then 0 else (T a b).card
  have hT_symm : ∀ a b, (T a b).card = (T b a).card := fun a b => by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [Sym2.eq_swap]
    · intro x _ y _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro y hy; exact ⟨(y.2, y.1), by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rwa [Sym2.eq_swap], rfl⟩
  have hm_alloc : IsAllocation d part m := by
    refine ⟨fun a => by simp [m], fun a b => ?_, fun a => ?_⟩
    · by_cases h : a = b
      · subst h; simp [m]
      · simp [m, h, Ne.symm h, hT_symm a b]
    · have hsum_le : ∑ b : Fin K, m a b ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin p => part i = a),
            (E.filter (fun e => i ∈ e)).card := by
        have h1 : ∀ b : Fin K, m a b ≤
            (Finset.univ.filter fun x : {i : Fin p // part i = a} × Fin p =>
              part x.2 = b ∧ s(x.1.1, x.2) ∈ E).card := fun b => by
          by_cases hab : a = b
          · simp [m, hab]
          · simp only [m, hab, ↓reduceIte]
            refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1)) ?_ ?_
            · intro x hx
              simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact ⟨x.2.2, hx⟩
            · intro x _ y _ h
              exact Prod.ext (congrArg (fun p => p.1) h) (Subtype.ext (congrArg (fun p => p.2) h))
        calc ∑ b : Fin K, m a b
            ≤ ∑ b : Fin K, (Finset.univ.filter fun x : {i : Fin p // part i = a} × Fin p =>
                part x.2 = b ∧ s(x.1.1, x.2) ∈ E).card := Finset.sum_le_sum fun b _ => h1 b
          _ = (Finset.univ.filter fun x : {i : Fin p // part i = a} × Fin p =>
                s(x.1.1, x.2) ∈ E).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext x; simp
                · intro b1 _ b2 _ hne
                  exact Finset.disjoint_left.mpr fun x h1 h2 =>
                    hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
          _ = ∑ i : {i : Fin p // part i = a}, (Finset.univ.filter fun j : Fin p =>
                s(i.1, j) ∈ E).card := by
                calc (Finset.univ.filter fun x : {i : Fin p // part i = a} × Fin p =>
                      s(x.1.1, x.2) ∈ E).card
                    = ∑ x : {i : Fin p // part i = a} × Fin p,
                        if s(x.1.1, x.2) ∈ E then 1 else 0 := Finset.card_filter _ _
                  _ = ∑ i : {i : Fin p // part i = a}, ∑ j : Fin p,
                        if s(i.1, j) ∈ E then 1 else 0 := Fintype.sum_prod_type _
                  _ = ∑ i : {i : Fin p // part i = a},
                        (Finset.univ.filter fun j : Fin p => s(i.1, j) ∈ E).card :=
                          Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
          _ ≤ ∑ i : {i : Fin p // part i = a}, (E.filter (fun e => i.1 ∈ e)).card := by
                refine Finset.sum_le_sum fun i _ => ?_
                refine Finset.card_le_card_of_injOn (fun j => s(i.1, j)) ?_ ?_
                · intro j hj
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  exact ⟨hj, by simp⟩
                · intro j1 _ j2 _ heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩; exact h; rfl
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin p => part i = a),
                (E.filter (fun e => i ∈ e)).card := by
                refine Finset.sum_bij (fun i _ => i.1)
                  (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
      calc ∑ b : Fin K, m a b
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p => part i = a),
              (E.filter (fun e => i ∈ e)).card := hsum_le
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin p => part i = a), d :=
              Finset.sum_le_sum fun i _ => hEB.2 i
        _ = d * (Finset.univ.filter (fun i : Fin p => part i = a)).card := by
              simp [mul_comm]
  have hblock_le : ∀ a b : Fin K, a < b →
      ∑ j ∈ Finset.range (Fintype.card {i : Fin p // part i = a}),
        (if r + m a b ≤ j then singValSq (blockSub Y part a b) j else 0) ≤
      ∑ i : {i : Fin p // part i = a}, ∑ j : {j : Fin p // part j = b},
        (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2 := by
    intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    have hrank_LS : (blockSub (L + S) part a b).rank ≤ r + m a b := by
      have hadd : blockSub (L + S) part a b = blockSub L part a b + blockSub S part a b := rfl
      rw [hadd]
      have hLle : (blockSub L part a b).rank ≤ r := (rank_submatrix_le L Subtype.val Subtype.val).trans hLrank
      have hSle : (blockSub S part a b).rank ≤ (T a b).card := by
        refine rank_sparse_le_card _ (T a b) fun i j hnot => ?_
        have hij : i.1 ≠ j.1 := fun heq => hne (i.2.symm.trans (heq ▸ j.2))
        have hnotE : s(i.1, j.1) ∉ E := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        exact hSE.2 i.1 j.1 hij hnotE
      calc (blockSub L part a b + blockSub S part a b).rank
          ≤ (blockSub L part a b).rank + (blockSub S part a b).rank := rank_add_le_mat _ _
        _ ≤ r + (T a b).card := add_le_add hLle hSle
        _ = r + m a b := by simp [m, hne]
    exact eckart_young (blockSub Y part a b) (blockSub (L + S) part a b) (r + m a b) hrank_LS
  have hsum_blocks : 2 * ∑ a : Fin K, ∑ b : Fin K,
        (if a < b then ∑ i : {i : Fin p // part i = a}, ∑ j : {j : Fin p // part j = b},
          (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2 else 0) ≤ frob (Y - (L + S)) ^ 2 := by
    have hsym_err : ∀ i j : Fin p, (Y - (L + S)) i j ^ 2 = (Y - (L + S)) j i ^ 2 := by
      intro i j
      have h1 : Y j i = Y i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hY i) j
      have h2 : L j i = L i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hLsym i) j
      have h3 : S j i = S i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hSE.1 i) j
      simp [Matrix.sub_apply, Matrix.add_apply, h1, h2, h3]
    have hpart_sum : frob (Y - (L + S)) ^ 2 = ∑ a : Fin K, ∑ b : Fin K,
        ∑ i : {i : Fin p // part i = a}, ∑ j : {j : Fin p // part j = b},
          (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2 := by
      rw [frob_sq]
      have hre : ∀ (f : Fin p → ℝ), ∑ i : Fin p, f i =
          ∑ a : Fin K, ∑ i : {i : Fin p // part i = a}, f i.1 := fun f => by
        rw [← Finset.sum_fiberwise_of_maps_to (g := part) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        symm
        exact Finset.sum_bij (fun i _ => i.1)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hre]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ i : {i : Fin p // part i = a}, ∑ j : Fin p, (Y - (L + S)) i.1 j ^ 2
          = ∑ i : {i : Fin p // part i = a}, ∑ b : Fin K, ∑ j : {j : Fin p // part j = b},
              (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2 :=
              Finset.sum_congr rfl fun i _ => by
                simpa only [Matrix.sub_apply] using hre (fun j => (Y i.1 j - (L + S) i.1 j) ^ 2)
        _ = ∑ b : Fin K, ∑ i : {i : Fin p // part i = a}, ∑ j : {j : Fin p // part j = b},
              (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2 := Finset.sum_comm
    let Bsum (a b : Fin K) : ℝ :=
      ∑ i : {i : Fin p // part i = a}, ∑ j : {j : Fin p // part j = b},
        (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2
    have hBsym : ∀ a b, Bsum a b = Bsum b a := fun a b => by
      simp only [Bsum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        simpa [Matrix.sub_apply] using hsym_err i.1 j.1
    have hBnn : ∀ a b, 0 ≤ Bsum a b := fun a b =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hpart_sum]
    have hsplit : ∑ a : Fin K, ∑ b : Fin K, Bsum a b =
        (∑ a : Fin K, Bsum a a) + 2 * ∑ a : Fin K, ∑ b : Fin K, if a < b then Bsum a b else 0 := by
      have htri : ∀ a b : Fin K, Bsum a b =
          (if a = b then Bsum a b else 0) + (if a < b then Bsum a b else 0) +
          (if b < a then Bsum a b else 0) := fun a b => by
        rcases lt_trichotomy a b with h | rfl | h
        · simp [h, ne_of_lt h, not_lt_of_gt h]
        · simp
        · simp [h, ne_of_gt h, not_lt_of_gt h]
      calc ∑ a : Fin K, ∑ b : Fin K, Bsum a b
          = ∑ a : Fin K, ∑ b : Fin K, ((if a = b then Bsum a b else 0) +
              (if a < b then Bsum a b else 0) + (if b < a then Bsum a b else 0)) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => htri a b
        _ = (∑ a : Fin K, Bsum a a) + (∑ a : Fin K, ∑ b : Fin K, if a < b then Bsum a b else 0) +
            (∑ a : Fin K, ∑ b : Fin K, if b < a then Bsum a b else 0) := by
              simp only [Finset.sum_add_distrib]
              congr 1; congr 1
              exact Finset.sum_congr rfl fun a _ => by simp
        _ = (∑ a : Fin K, Bsum a a) + 2 * ∑ a : Fin K, ∑ b : Fin K, if a < b then Bsum a b else 0 := by
              have hswap : ∑ a : Fin K, ∑ b : Fin K, (if b < a then Bsum a b else 0) =
                  ∑ a : Fin K, ∑ b : Fin K, (if a < b then Bsum a b else 0) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                  by_cases h : a < b <;> simp [h, hBsym b a]
              rw [hswap]; ring
    have hdiag_nn : 0 ≤ ∑ a : Fin K, Bsum a a := Finset.sum_nonneg fun a _ => hBnn a a
    linarith
  have hsInf_le : sInf {v : ℝ | ∃ m' : Fin K → Fin K → ℕ, IsAllocation d part m' ∧
      v = ∑ a : Fin K, ∑ b : Fin K, if a < b then
        ∑ j ∈ Finset.range (Fintype.card {i : Fin p // part i = a}),
          if r + m' a b ≤ j then singValSq (blockSub Y part a b) j else 0
      else 0} ≤ ∑ a : Fin K, ∑ b : Fin K, if a < b then
        ∑ j ∈ Finset.range (Fintype.card {i : Fin p // part i = a}),
          if r + m a b ≤ j then singValSq (blockSub Y part a b) j else 0
      else 0 := by
    refine csInf_le ⟨0, ?_⟩ ⟨m, hm_alloc, rfl⟩
    rintro _ ⟨_, _, rfl⟩
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      by_cases h : a < b
      · simp only [h, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact singValSq_nonneg _ j
          · exact le_rfl
      · simp [h]
  unfold blockBoundSq
  have hsum_step : ∑ a : Fin K, ∑ b : Fin K, (if a < b then
      ∑ j ∈ Finset.range (Fintype.card {i : Fin p // part i = a}),
        if r + m a b ≤ j then singValSq (blockSub Y part a b) j else 0
      else 0) ≤ ∑ a : Fin K, ∑ b : Fin K, (if a < b then
        ∑ i : {i : Fin p // part i = a}, ∑ j : {j : Fin p // part j = b},
          (Y i.1 j.1 - (L + S) i.1 j.1) ^ 2 else 0) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      by_cases h : a < b
      · simp only [h, ↓reduceIte]; exact hblock_le a b h
      · simp [h]
  linarith

private lemma part15_block : ∀ (p K d r : ℕ) (part : Fin p → Fin K)
    (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
    0 ≤ blockBoundSq d r part Y ∧
    blockBoundSq d r part Y ≤ dF Y (explainSet p d r) ^ 2 := by
  intro p K d r part Y hY
  have hnn : 0 ≤ blockBoundSq d r part Y := by
    unfold blockBoundSq
    refine mul_nonneg (by norm_num) (Real.sInf_nonneg ?_)
    rintro _ ⟨_, _, rfl⟩
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      by_cases h : a < b
      · simp only [h, ↓reduceIte]
        exact Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact singValSq_nonneg _ j
          · exact le_rfl
      · simp [h]
  refine ⟨hnn, ?_⟩
  have hrt : Real.sqrt (blockBoundSq d r part Y) ≤ dF Y (explainSet p d r) := by
    refine le_csInf ⟨_, 0, ⟨0, 0, Matrix.isSymm_zero, by simp, zero_mem_Sd p d, by simp⟩, rfl⟩ ?_
    rintro _ ⟨Z, hZ, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨frob_nonneg _, blockBoundSq_le_frob_sq part Y hY hZ⟩
  have := mul_self_le_mul_self (Real.sqrt_nonneg _) hrt
  rwa [← pow_two, ← pow_two, Real.sq_sqrt hnn] at this

private lemma part15_local : ∀ (p d r : ℕ) (V : Finset (Fin p)) (e : Fin V.card ≃ V)
    (Y : Matrix (Fin p) (Fin p) ℝ), Y.IsSymm →
    dF (Y.submatrix (fun i => (e i).1) (fun j => (e j).1)) (explainSet V.card d r) ≤
      dF Y (explainSet p d r) := by
  intro p d r V e Y _
  let f : Fin V.card → Fin p := fun i => (e i).1
  have hfinj : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hfinj
  refine le_csInf ⟨_, 0, ⟨0, 0, Matrix.isSymm_zero, by simp, zero_mem_Sd p d, by simp⟩, rfl⟩ ?_
  rintro _ ⟨Z, ⟨L, S, hLsym, hLrank, hSSd, rfl⟩, rfl⟩
  obtain ⟨E, hEB, hSE⟩ := Set.mem_iUnion₂.mp hSSd
  let E' : Finset (Sym2 (Fin V.card)) := E.preimage (Sym2.map f) hmap_inj.injOn
  have hE'B : E' ∈ B V.card d := by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hm := Finset.mem_preimage.mp hx
      induction x using Sym2.ind with
      | _ u v =>
        have hnd := hEB.1 _ hm
        simp only [Sym2.map_pair_eq, Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun h => hnd (congrArg f h)
    · intro a
      have hsub : (E'.filter (fun x => a ∈ x)).image (Sym2.map f) ⊆
          E.filter (fun y => f a ∈ y) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxE', hax⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hxE', Sym2.mem_map.mpr ⟨_, hax, rfl⟩⟩
      rw [← Finset.card_image_of_injective (E'.filter (fun x => a ∈ x)) hmap_inj]
      exact (Finset.card_le_card hsub).trans (hEB.2 (f a))
  have hmem : (L + S).submatrix f f ∈ explainSet V.card d r := by
    refine ⟨L.submatrix f f, S.submatrix f f, ?_,
      (rank_submatrix_le L f f).trans hLrank,
      Set.mem_biUnion hE'B ⟨?_, ?_⟩, rfl⟩
    · ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hLsym (f i)) (f j)
    · ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hSE.1 (f i)) (f j)
    · intro i j hij hnot
      exact hSE.2 (f i) (f j) (hfinj.ne hij) (fun hm => hnot (Finset.mem_preimage.mpr (by
        simpa [Sym2.map_pair_eq] using hm)))
  have hle_frob : frob (Y.submatrix f f - (L + S).submatrix f f) ≤ frob (Y - (L + S)) := by
    have hsq : frob (Y.submatrix f f - (L + S).submatrix f f) ^ 2 ≤ frob (Y - (L + S)) ^ 2 := by
      rw [frob_sq, frob_sq]
      calc ∑ i : Fin V.card, ∑ j : Fin V.card, ((Y - (L + S)) (f i) (f j)) ^ 2
          ≤ ∑ i : Fin V.card, ∑ j : Fin p, ((Y - (L + S)) (f i) j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := Finset.sum_image (g := f) (f := fun j => ((Y - (L + S)) (f i) j) ^ 2)
                (s := Finset.univ) (fun a _ b _ h => hfinj h)
              rw [← h1]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => sq_nonneg _
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, ((Y - (L + S)) i j) ^ 2 := by
              have h1 := Finset.sum_image (g := f)
                (f := fun i => ∑ j : Fin p, ((Y - (L + S)) i j) ^ 2)
                (s := Finset.univ) (fun a _ b _ h => hfinj h)
              rw [← h1]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [frob_nonneg (Y.submatrix f f - (L + S).submatrix f f), frob_nonneg (Y - (L + S))]
  exact (dF_le_frob _ _ hmem).trans hle_frob

private lemma exBlockU_transpose_mul : exBlockUᵀ * exBlockU = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext j1 j2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, exBlockU, Matrix.of_apply, Matrix.one_apply]
  have hs : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = (8 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  fin_cases j1 <;> fin_cases j2 <;>
    simp [Fin.sum_univ_succ, hs] <;> norm_num

private lemma exBlockL_apply (θ : ℝ) (i j : Fin 24) :
    exBlockL θ i j = if i.val % 3 = j.val % 3 then
      (if i.val % 3 = 0 then (2 : ℝ) / 8 else if i.val % 3 = 1 then 1 / 8 else θ / 8)
    else 0 := by
  simp only [exBlockL, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    exBlockU, Matrix.of_apply]
  have hs : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = (8 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hmod_i : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  have hmod_j : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
  rcases hmod_i with hi | hi | hi <;> rcases hmod_j with hj | hj | hj <;>
    simp [Fin.sum_univ_three, hi, hj] <;>
    (try ring_nf; try simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; try ring)

private lemma part15_exblock : ∀ θ : ℝ, 0 < θ → θ < 1 →
    let Y := (1 : Matrix (Fin 24) (Fin 24) ℝ) + exBlockL θ
    θ / Real.sqrt 2 ≤ dF Y (explainSet 24 1 2) ∧
    dF Y (explainSet 24 1 2) ≤ θ ∧
    (exBlockL θ).PosSemidef ∧
    (exBlockL θ).trace = 3 + θ ∧
    (exBlockL θ).trace < 4 ∧
    ∀ x : Fin 24 → ℝ, dotProduct x ((exBlockL θ).mulVec x) ≤ 2 * dotProduct x x := by
  intro θ hθ0 hθ1
  dsimp only
  set Y := (1 : Matrix (Fin 24) (Fin 24) ℝ) + exBlockL θ
  have hLsym : (exBlockL θ).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, exBlockL_apply]
    by_cases h : i.val % 3 = j.val % 3 <;> simp [h, eq_comm]
  have hYsym : Y.IsSymm := Matrix.isSymm_one.add hLsym
  have hU_mul : ∀ x : Fin 24 → ℝ,
      dotProduct (exBlockUᵀ.mulVec x) (exBlockUᵀ.mulVec x) ≤ dotProduct x x := fun x => by
    have hnorm : ∀ r : Fin 3, (exBlockUᵀ.mulVec x r) ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 24 => i.val % 3 = r.val), x i ^ 2 := fun r => by
      have hcard : (Finset.univ.filter (fun i : Fin 24 => i.val % 3 = r.val)).card = 8 := by
        fin_cases r <;> decide
      have heq : exBlockUᵀ.mulVec x r = (1 / Real.sqrt 8) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin 24 => i.val % 3 = r.val), x i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, exBlockU, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by by_cases h : i.val % 3 = r.val <;> simp [h]
      rw [heq, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter (fun i : Fin 24 => i.val % 3 = r.val)) (fun _ => (1 : ℝ)) x
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
      norm_num at hcs ⊢; linarith
    calc dotProduct (exBlockUᵀ.mulVec x) (exBlockUᵀ.mulVec x)
        = ∑ r : Fin 3, (exBlockUᵀ.mulVec x r) ^ 2 := by simp [dotProduct, pow_two]
      _ ≤ ∑ r : Fin 3, ∑ i ∈ Finset.univ.filter (fun i : Fin 24 => i.val % 3 = r.val), x i ^ 2 :=
            Finset.sum_le_sum fun r _ => hnorm r
      _ = ∑ i : Fin 24, x i ^ 2 := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.mem_filter, iff_true]
              exact ⟨⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩, rfl⟩
            · intro r1 _ r2 _ hne
              exact Finset.disjoint_left.mpr fun i h1 h2 =>
                hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      _ = dotProduct x x := by simp [dotProduct, pow_two]
  have hquad : ∀ x : Fin 24 → ℝ,
      dotProduct x ((exBlockL θ).mulVec x) =
        2 * (exBlockUᵀ.mulVec x 0) ^ 2 + (exBlockUᵀ.mulVec x 1) ^ 2 +
        θ * (exBlockUᵀ.mulVec x 2) ^ 2 := fun x => by
    have h1 : dotProduct x ((exBlockL θ).mulVec x) =
        dotProduct (exBlockUᵀ.mulVec x) ((Matrix.diagonal (![2, 1, θ] : Fin 3 → ℝ)).mulVec (exBlockUᵀ.mulVec x)) := by
      simp only [exBlockL]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1]
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_three]
    ring
  have hpsd : (exBlockL θ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hLsym,
      fun x => ?_⟩
    simp only [star_trivial, hquad x]
    nlinarith [sq_nonneg (exBlockUᵀ.mulVec x 0), sq_nonneg (exBlockUᵀ.mulVec x 1),
      sq_nonneg (exBlockUᵀ.mulVec x 2)]
  have htrace : (exBlockL θ).trace = 3 + θ := by
    unfold Matrix.trace Matrix.diag
    calc ∑ i : Fin 24, exBlockL θ i i
        = ∑ i : Fin 24, (if i.val % 3 = 0 then (2 : ℝ) / 8
            else if i.val % 3 = 1 then 1 / 8 else θ / 8) :=
              Finset.sum_congr rfl fun i _ => by simp [exBlockL_apply]
      _ = 3 + θ := by simp [Fin.sum_univ_succ]; ring
  have hmaxeig : ∀ x : Fin 24 → ℝ, dotProduct x ((exBlockL θ).mulVec x) ≤ 2 * dotProduct x x := by
    intro x
    rw [hquad x]
    have hu := hU_mul x
    have hdot : dotProduct (exBlockUᵀ.mulVec x) (exBlockUᵀ.mulVec x) =
        (exBlockUᵀ.mulVec x 0) ^ 2 + (exBlockUᵀ.mulVec x 1) ^ 2 + (exBlockUᵀ.mulVec x 2) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, pow_two]
    nlinarith [sq_nonneg (exBlockUᵀ.mulVec x 0), sq_nonneg (exBlockUᵀ.mulVec x 1),
      sq_nonneg (exBlockUᵀ.mulVec x 2)]
  have hupper : dF Y (explainSet 24 1 2) ≤ θ := by
    let L2 : Matrix (Fin 24) (Fin 24) ℝ := exBlockU * Matrix.diagonal (![2, 1, 0] : Fin 3 → ℝ) * exBlockUᵀ
    have hL2sym : L2.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, L2]
      change exBlockL 0 j i = exBlockL 0 i j
      rw [exBlockL_apply 0 j i, exBlockL_apply 0 i j]
      by_cases h : i.val % 3 = j.val % 3
      · simp [h]
      · simp [h, Ne.symm h]
    have hL2rank : L2.rank ≤ 2 := by
      have hd_rank : (Matrix.diagonal ![(2 : ℝ), 1, 0]).rank ≤ 2 := by
        let T : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1)}
        have h := rank_sparse_le_card (Matrix.diagonal ![(2 : ℝ), 1, 0]) T (by
          intro i j hnot
          fin_cases i <;> fin_cases j <;> simp [T, Matrix.diagonal_apply] at hnot ⊢)
        exact h.trans (by decide)
      calc L2.rank = (exBlockU * (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℝ) * exBlockUᵀ)).rank := by
            simp [L2, Matrix.mul_assoc]
        _ ≤ (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℝ) * exBlockUᵀ).rank := Matrix.rank_mul_le_right _ _
        _ ≤ (Matrix.diagonal (![2, 1, 0] : Fin 3 → ℝ)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ 2 := hd_rank
    have hmem : L2 + 1 ∈ explainSet 24 1 2 :=
      ⟨L2, 1, hL2sym, hL2rank, Set.mem_biUnion (empty_mem_B 24 1) ⟨Matrix.isSymm_one,
        fun i j hij _ => Matrix.one_apply_ne hij⟩, rfl⟩
    have hfrob_diff : frob (Y - (L2 + 1)) = θ := by
      have hsq : frob (Y - (L2 + 1)) ^ 2 = θ ^ 2 := by
        rw [frob_sq]
        have hdiff : ∀ i j : Fin 24, (Y - (L2 + 1)) i j =
            if i.val % 3 = 2 ∧ j.val % 3 = 2 then θ / 8 else 0 := fun i j => by
          simp only [Y, Matrix.sub_apply, Matrix.add_apply]
          have h1 := exBlockL_apply θ i j
          have h2 : L2 i j = exBlockL 0 i j := rfl
          rw [h2, h1, exBlockL_apply 0 i j]
          have hi : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
          have hj : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
          rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
            (simp only [hi, hj]; norm_num; try ring)
        simp_rw [hdiff]
        have hsum : ∑ i : Fin 24, ∑ j : Fin 24,
              (if i.val % 3 = 2 ∧ j.val % 3 = 2 then θ / 8 else 0) ^ 2 =
            ((Finset.univ.filter fun i : Fin 24 => i.val % 3 = 2).card : ℝ) *
            ((Finset.univ.filter fun j : Fin 24 => j.val % 3 = 2).card : ℝ) * (θ / 8) ^ 2 := by
          have : ∀ i j : Fin 24, (if i.val % 3 = 2 ∧ j.val % 3 = 2 then θ / 8 else 0) ^ 2 =
              (if i.val % 3 = 2 then (1 : ℝ) else 0) * (if j.val % 3 = 2 then (1 : ℝ) else 0) *
                (θ / 8) ^ 2 := fun i j => by
            by_cases hi : i.val % 3 = 2 <;> by_cases hj : j.val % 3 = 2 <;> simp [hi, hj]
          simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
          simp only [Finset.sum_boole, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rw [hsum, show (Finset.univ.filter fun i : Fin 24 => i.val % 3 = 2).card = 8 by decide]
        norm_num; ring
      nlinarith [frob_nonneg (Y - (L2 + 1))]
    rw [← hfrob_diff]
    exact dF_le_frob Y _ hmem
  have hlower : θ / Real.sqrt 2 ≤ dF Y (explainSet 24 1 2) := by
    let part : Fin 24 → Fin 8 := fun i => ⟨i.val / 3, by omega⟩
    have hbb := (part15_block 24 8 1 2 part Y hYsym).2
    have hcard_grp : ∀ a : Fin 8, (Finset.univ.filter fun i : Fin 24 => part i = a).card = 3 := by
      intro a; fin_cases a <;> decide
    have hsv2_ge : ∀ a b : Fin 8, a ≠ b →
        (θ / 8) ^ 2 ≤ singValSq (blockSub Y part a b) 2 := by
      intro a b hab
      set A := blockSub Y part a b
      have hcard_a : Fintype.card {i : Fin 24 // part i = a} = 3 := by
        rw [Fintype.card_subtype]; exact hcard_grp a
      have hlt2 : 2 < Fintype.card {i : Fin 24 // part i = a} := by omega
      have hAA_eq : ∀ i i' : {i : Fin 24 // part i = a},
          (A * Aᵀ) i i' = if i = i' then
            (if i.1.val % 3 = 0 then (2 / 8 : ℝ) ^ 2
             else if i.1.val % 3 = 1 then (1 / 8 : ℝ) ^ 2
             else (θ / 8) ^ 2)
          else 0 := by
        intro i i'
        simp only [Matrix.mul_apply, Matrix.transpose_apply, A, blockSub]
        have hY_ab : ∀ (u : {i : Fin 24 // part i = a}) (v : {j : Fin 24 // part j = b}),
            Y u.1 v.1 = if u.1.val % 3 = v.1.val % 3 then
              (if u.1.val % 3 = 0 then (2 : ℝ) / 8
               else if u.1.val % 3 = 1 then 1 / 8 else θ / 8) else 0 := fun u v => by
          have hne : u.1 ≠ v.1 := fun h => hab (u.2.symm.trans (h ▸ v.2))
          simp [Y, Matrix.one_apply_ne hne, exBlockL_apply]
        simp_rw [hY_ab]
        let jb : {j : Fin 24 // part j = b} :=
          ⟨⟨3 * b.val + i.1.val % 3, by omega⟩, Fin.ext (by simp [part]; omega)⟩
        have hjb_mod : jb.1.val % 3 = i.1.val % 3 := by simp [jb]
        have hsum_single : ∑ v : {j : Fin 24 // part j = b},
            (if i.1.val % 3 = v.1.val % 3 then
              (if i.1.val % 3 = 0 then (2 : ℝ) / 8
               else if i.1.val % 3 = 1 then 1 / 8 else θ / 8) else 0) *
            (if i'.1.val % 3 = v.1.val % 3 then
              (if i'.1.val % 3 = 0 then (2 : ℝ) / 8
               else if i'.1.val % 3 = 1 then 1 / 8 else θ / 8) else 0) =
            (if i.1.val % 3 = i'.1.val % 3 then
              (if i.1.val % 3 = 0 then (2 / 8 : ℝ) ^ 2
               else if i.1.val % 3 = 1 then (1 / 8 : ℝ) ^ 2 else (θ / 8) ^ 2) else 0) := by
          rw [Finset.sum_eq_single jb]
          · rw [hjb_mod]
            by_cases hm : i.1.val % 3 = i'.1.val % 3
            · rw [if_pos rfl, if_pos hm.symm, if_pos hm]
              have hmod : i.1.val % 3 = 0 ∨ i.1.val % 3 = 1 ∨ i.1.val % 3 = 2 := by omega
              rcases hmod with h | h | h <;> simp [h, hm ▸ h] <;> ring
            · simp [hm, Ne.symm hm]
          · intro v _ hv
            have hne_mod : i.1.val % 3 ≠ v.1.val % 3 := by
              intro hmod; apply hv; apply Subtype.ext; apply Fin.ext
              have hpa : v.1.val / 3 = b.val := congrArg Fin.val v.2
              simp [jb]; omega
            simp [hne_mod]
          · intro h; exact (h (Finset.mem_univ jb)).elim
        rw [hsum_single]
        have hiff : i.1.val % 3 = i'.1.val % 3 ↔ i = i' := by
          constructor
          · intro hmod; apply Subtype.ext; apply Fin.ext
            have ha1 : i.1.val / 3 = a.val := congrArg Fin.val i.2
            have ha2 : i'.1.val / 3 = a.val := congrArg Fin.val i'.2
            omega
          · rintro rfl; rfl
        simp [hiff]
      have hS : (A * Aᵀ).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      unfold singValSq
      rw [dif_pos hlt2]
      let r := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card {i : Fin 24 // part i = a})) ⟨2, hlt2⟩
      let u := hS.eigenvectorBasis r
      have heig : dotProduct u.ofLp ((A * Aᵀ).mulVec u.ofLp) = hS.eigenvalues₀ ⟨2, hlt2⟩ := by
        have hmv := hS.mulVec_eigenvectorBasis r
        have hu1 : dotProduct u.ofLp u.ofLp = 1 := by
          have hn : ‖u‖ = 1 := hS.eigenvectorBasis.orthonormal.1 r
          have hsq : @inner ℝ _ _ u u = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hsq
          simpa [dotProduct] using hsq
        have h1 : dotProduct u.ofLp (hS.eigenvalues r • u.ofLp) = hS.eigenvalues r := by
          rw [dotProduct_smul, smul_eq_mul, hu1, mul_one]
        rw [← hmv] at h1
        simpa [Matrix.IsHermitian.eigenvalues, r] using h1
      have hlb_quad : (θ / 8) ^ 2 ≤ dotProduct u.ofLp ((A * Aᵀ).mulVec u.ofLp) := by
        have h1 : dotProduct u.ofLp ((A * Aᵀ).mulVec u.ofLp) =
            ∑ i : {i : Fin 24 // part i = a},
              (if i.1.val % 3 = 0 then (2 / 8 : ℝ) ^ 2
               else if i.1.val % 3 = 1 then (1 / 8 : ℝ) ^ 2 else (θ / 8) ^ 2) * u.ofLp i ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, hAA_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.sum_ite_eq]; ring
        rw [h1]
        have hu1 : ∑ i : {i : Fin 24 // part i = a}, u.ofLp i ^ 2 = 1 := by
          have := hS.eigenvectorBasis.orthonormal.1 r
          have hsq : ‖u‖ ^ 2 = 1 := by rw [this, one_pow]
          simpa [EuclideanSpace.norm_sq_eq] using hsq
        calc (θ / 8) ^ 2 = ∑ i : {i : Fin 24 // part i = a}, (θ / 8) ^ 2 * u.ofLp i ^ 2 := by
              rw [← Finset.mul_sum, hu1, mul_one]
          _ ≤ ∑ i : {i : Fin 24 // part i = a},
                (if i.1.val % 3 = 0 then (2 / 8 : ℝ) ^ 2
                 else if i.1.val % 3 = 1 then (1 / 8 : ℝ) ^ 2 else (θ / 8) ^ 2) * u.ofLp i ^ 2 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              split_ifs <;> nlinarith
      linarith
    have hbb_ge : θ ^ 2 / 2 ≤ blockBoundSq 1 2 part Y := by
      unfold blockBoundSq
      have hne : {v : ℝ | ∃ m : Fin 8 → Fin 8 → ℕ, IsAllocation 1 part m ∧
          v = ∑ a : Fin 8, ∑ b : Fin 8, if a < b then
            ∑ j ∈ Finset.range (Fintype.card {i : Fin 24 // part i = a}),
              if 2 + m a b ≤ j then singValSq (blockSub Y part a b) j else 0
          else 0}.Nonempty :=
        ⟨_, fun _ _ => 0, ⟨fun _ => rfl, fun _ _ => rfl, fun _ => by simp⟩, rfl⟩
      have hsInf_ge : 16 * (θ / 8) ^ 2 ≤ sInf {v : ℝ | ∃ m : Fin 8 → Fin 8 → ℕ,
          IsAllocation 1 part m ∧
          v = ∑ a : Fin 8, ∑ b : Fin 8, if a < b then
            ∑ j ∈ Finset.range (Fintype.card {i : Fin 24 // part i = a}),
              if 2 + m a b ≤ j then singValSq (blockSub Y part a b) j else 0
          else 0} := by
        refine le_csInf hne ?_
        rintro _ ⟨m, hm, rfl⟩
        have hsum_m : 2 * (∑ a : Fin 8, ∑ b : Fin 8, if a < b then m a b else 0) ≤ 24 := by
          have h1 : ∑ a : Fin 8, ∑ b : Fin 8, m a b ≤ 24 := by
            calc ∑ a : Fin 8, ∑ b : Fin 8, m a b
                ≤ ∑ a : Fin 8, 1 * (Finset.univ.filter fun i : Fin 24 => part i = a).card :=
                    Finset.sum_le_sum fun a _ => hm.2.2 a
              _ = ∑ _a : Fin 8, 3 := Finset.sum_congr rfl fun a _ => by rw [one_mul, hcard_grp a]
              _ = 24 := by norm_num
          have h2 : ∑ a : Fin 8, ∑ b : Fin 8, m a b =
              2 * ∑ a : Fin 8, ∑ b : Fin 8, if a < b then m a b else 0 := by
            have htri : ∀ a b : Fin 8, m a b = (if a < b then m a b else 0) +
                (if b < a then m a b else 0) := fun a b => by
              rcases lt_trichotomy a b with h | rfl | h
              · simp [h, not_lt_of_gt h]
              · simp [hm.1 a]
              · simp [h, not_lt_of_gt h]
            calc ∑ a : Fin 8, ∑ b : Fin 8, m a b
                = ∑ a : Fin 8, ∑ b : Fin 8, ((if a < b then m a b else 0) +
                    (if b < a then m a b else 0)) :=
                      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => htri a b
              _ = (∑ a : Fin 8, ∑ b : Fin 8, if a < b then m a b else 0) +
                  (∑ a : Fin 8, ∑ b : Fin 8, if b < a then m a b else 0) := by
                    simp only [Finset.sum_add_distrib]
              _ = 2 * ∑ a : Fin 8, ∑ b : Fin 8, if a < b then m a b else 0 := by
                    have hswap : ∑ a : Fin 8, ∑ b : Fin 8, (if b < a then m a b else 0) =
                        ∑ a : Fin 8, ∑ b : Fin 8, (if a < b then m a b else 0) := by
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                        by_cases h : a < b <;> simp [h, hm.2.1 b a]
                    rw [hswap]; ring
          omega
        let pairs : Finset (Fin 8 × Fin 8) := Finset.univ.filter fun x => x.1 < x.2
        have hpairs_card : pairs.card = 28 := by decide
        have hpos_card : (pairs.filter fun x => 0 < m x.1 x.2).card ≤ 12 := by
          have hle : (pairs.filter fun x => 0 < m x.1 x.2).card ≤
              ∑ x ∈ pairs, m x.1 x.2 := by
            calc (pairs.filter fun x => 0 < m x.1 x.2).card
                = ∑ _x ∈ pairs.filter (fun x => 0 < m x.1 x.2), 1 := by simp
              _ ≤ ∑ x ∈ pairs.filter (fun x => 0 < m x.1 x.2), m x.1 x.2 :=
                    Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
              _ ≤ ∑ x ∈ pairs, m x.1 x.2 :=
                    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have heq_sum : ∑ x ∈ pairs, m x.1 x.2 =
              ∑ a : Fin 8, ∑ b : Fin 8, if a < b then m a b else 0 := by
            rw [Finset.sum_filter, Fintype.sum_prod_type]
          omega
        have hzero_card : 16 ≤ (pairs.filter fun x => m x.1 x.2 = 0).card := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := pairs)
            (p := fun x => m x.1 x.2 = 0)
          have hneg : pairs.filter (fun x => ¬ m x.1 x.2 = 0) =
              pairs.filter (fun x => 0 < m x.1 x.2) := by
            ext x; simp only [Finset.mem_filter, Nat.pos_iff_ne_zero]
          rw [hneg, hpairs_card] at hsplit; omega
        calc 16 * (θ / 8) ^ 2
            ≤ ((pairs.filter fun x => m x.1 x.2 = 0).card : ℝ) * (θ / 8) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hzero_card) (sq_nonneg _)
          _ = ∑ _x ∈ pairs.filter (fun x => m x.1 x.2 = 0), (θ / 8) ^ 2 := by simp
          _ ≤ ∑ x ∈ pairs.filter (fun x => m x.1 x.2 = 0),
                ∑ j ∈ Finset.range (Fintype.card {i : Fin 24 // part i = x.1}),
                  if 2 + m x.1 x.2 ≤ j then singValSq (blockSub Y part x.1 x.2) j else 0 := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hlt : x.1 < x.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                have hm0 : m x.1 x.2 = 0 := (Finset.mem_filter.mp hx).2
                have hc : Fintype.card {i : Fin 24 // part i = x.1} = 3 := by
                  rw [Fintype.card_subtype]; exact hcard_grp x.1
                rw [hc, hm0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                simpa using hsv2_ge x.1 x.2 (ne_of_lt hlt)
          _ ≤ ∑ x ∈ pairs,
                ∑ j ∈ Finset.range (Fintype.card {i : Fin 24 // part i = x.1}),
                  if 2 + m x.1 x.2 ≤ j then singValSq (blockSub Y part x.1 x.2) j else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
                  Finset.sum_nonneg fun j _ => by
                    split_ifs
                    · exact singValSq_nonneg _ j
                    · exact le_rfl
          _ = ∑ a : Fin 8, ∑ b : Fin 8, if a < b then
                ∑ j ∈ Finset.range (Fintype.card {i : Fin 24 // part i = a}),
                  if 2 + m a b ≤ j then singValSq (blockSub Y part a b) j else 0 else 0 := by
                rw [Finset.sum_filter, Fintype.sum_prod_type]
      linarith
    have hsq : (θ / Real.sqrt 2) ^ 2 ≤ dF Y (explainSet 24 1 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    nlinarith [div_nonneg (le_of_lt hθ0) (Real.sqrt_nonneg 2), dF_nonneg Y (explainSet 24 1 2)]
  exact ⟨hlower, hupper, hpsd, htrace, by linarith, hmaxeig⟩

end Proof_2611_19322

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19322_c2.main :=
  ⟨Proof_2611_19322.part1,
   Proof_2611_19322.part2,
   Proof_2611_19322.part3,
   Proof_2611_19322.part4,
   Proof_2611_19322.part5,
   Proof_2611_19322.part6,
   Proof_2611_19322.part7,
   Proof_2611_19322.part8,
   Proof_2611_19322.part9,
   Proof_2611_19322.part10,
   Proof_2611_19322.part11,
   Proof_2611_19322.part12,
   Proof_2611_19322.part13,
   Proof_2611_19322.part13_witness,
   Proof_2611_19322.part14,
   Proof_2611_19322.part15_block,
   Proof_2611_19322.part15_local,
   Proof_2611_19322.part15_exblock⟩
