import OMAStatements.S_arxiv_2611_30506_c2

namespace OMA261130506

open OMA.S_arxiv_2611_30506_c2
open scoped BigOperators

/-! ### Part 1: Every `cSigma σ` lies in `solutionSpace n ell` -/

private noncomputable def cProd {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) : ℂ :=
  ∏ r : Fin n, x (σ r) / ∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), x (σ j)

private lemma cSigma_eq_recurrence :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) (k : ℂ),
      (∀ r : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), x (σ j) ≠ 0) →
      (∀ r : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), x (σ j)) + k ≠ 0) →
      (∑ i : Fin n, x i) * cProd σ x =
        ∑ i : Fin n, x i * cProd σ (fun j => x j + if i = j then k else 0) := by
  intro n
  induction n with
  | zero =>
    intro σ x k _ _
    simp [cProd]
  | succ m ih =>
    intro σ x k hden hdenk
    let p0 : Fin (m + 1) := σ 0
    let x' : Fin m → ℂ := fun t => x (σ t.succ)
    have hsum_0 : ∀ y : Fin (m + 1) → ℂ,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) ≤ j), y (σ j) =
        ∑ j : Fin (m + 1), y j := by
      intro y
      have hfilt : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) ≤ j) = Finset.univ := by
        ext j; simp
      rw [hfilt]
      exact Equiv.sum_comp σ y
    have hsum_succ : ∀ (y : Fin (m + 1) → ℂ) (t : Fin m),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => t.succ ≤ j), y (σ j) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m => t ≤ u), y (σ u.succ) := by
      intro y t
      refine Finset.sum_bij (fun j hj => j.pred (by
          have hle := (Finset.mem_filter.mp hj).2
          intro h0; subst h0; exact absurd hle (not_le_of_gt (Fin.succ_pos t))))
        (fun j hj => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hle := (Finset.mem_filter.mp hj).2
          rw [← Fin.succ_le_succ_iff, Fin.succ_pred]
          exact hle)
        (fun a ha b hb hab => by
          have := congrArg Fin.succ hab
          simpa [Fin.succ_pred] using this)
        (fun u hu => ⟨u.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hu).2⟩, Fin.pred_succ u⟩)
        (fun j hj => by simp [Fin.succ_pred])
    have hf_split : ∀ y : Fin (m + 1) → ℂ,
        cProd σ y = (y p0 / ∑ j : Fin (m + 1), y j) * cProd 1 (fun t => y (σ t.succ)) := by
      intro y
      unfold cProd
      rw [Fin.prod_univ_succ, hsum_0 y]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [hsum_succ y t]
      simp
    have hden' : ∀ t : Fin m, ∑ u ∈ Finset.univ.filter (fun u : Fin m => t ≤ u), x' ((1 : Equiv.Perm (Fin m)) u) ≠ 0 := by
      intro t; simpa [x', ← hsum_succ x t] using hden t.succ
    have hdenk' : ∀ t : Fin m, (∑ u ∈ Finset.univ.filter (fun u : Fin m => t ≤ u), x' ((1 : Equiv.Perm (Fin m)) u)) + k ≠ 0 := by
      intro t; simpa [x', ← hsum_succ x t] using hdenk t.succ
    have hih := ih 1 x' k hden' hdenk'
    have hden0 : ∑ j : Fin (m + 1), x j ≠ 0 := by rw [← hsum_0 x]; exact hden 0
    have hdenk0 : (∑ j : Fin (m + 1), x j) + k ≠ 0 := by rw [← hsum_0 x]; exact hdenk 0
    rw [hf_split x]
    conv_rhs =>
      rw [← Equiv.sum_comp σ (fun i => x i * cProd σ (fun j => x j + if i = j then k else 0)),
        Fin.sum_univ_succ]
    have hsum_shift : ∀ i : Fin (m + 1),
        ∑ j : Fin (m + 1), (x j + if i = j then k else 0) = (∑ j : Fin (m + 1), x j) + k := by
      intro i
      rw [Finset.sum_add_distrib]
      simp
    have hterm0 : x (σ 0) * cProd σ (fun j => x j + if σ 0 = j then k else 0) =
        (x p0 * (x p0 + k) / ((∑ j : Fin (m + 1), x j) + k)) * cProd 1 x' := by
      rw [hf_split, hsum_shift]
      have hrest : (fun t : Fin m => x (σ t.succ) + if σ 0 = σ t.succ then k else 0) = x' := by
        funext t
        rw [if_neg (fun h => Fin.succ_ne_zero t (σ.injective h.symm)), add_zero]
      rw [hrest, show σ 0 = p0 from rfl, if_pos rfl]
      ring
    have hterms : ∀ t : Fin m,
        x (σ t.succ) * cProd σ (fun j => x j + if σ t.succ = j then k else 0) =
        (x p0 / ((∑ j : Fin (m + 1), x j) + k)) *
          (x' t * cProd 1 (fun u => x' u + if t = u then k else 0)) := by
      intro t
      rw [hf_split, hsum_shift]
      have h0 : x p0 + (if σ t.succ = p0 then k else 0) = x p0 := by
        rw [if_neg (fun h => Fin.succ_ne_zero t (σ.injective h)), add_zero]
      have hrest : (fun u : Fin m => x (σ u.succ) + if σ t.succ = σ u.succ then k else 0) =
          fun u => x' u + if t = u then k else 0 := by
        funext u
        by_cases htu : t = u
        · subst htu; simp [x']
        · have hne : σ t.succ ≠ σ u.succ := fun h => htu (Fin.succ_injective m (σ.injective h))
          simp [x', htu, hne]
      rw [h0, hrest]
      ring
    rw [hterm0, Finset.sum_congr rfl (fun t _ => hterms t), ← Finset.mul_sum, ← hih]
    have hsum_tail : ∑ i : Fin (m + 1), x i = x p0 + ∑ t : Fin m, x' t := by
      rw [← Equiv.sum_comp σ x, Fin.sum_univ_succ]
    rw [hsum_tail]
    have hden0' : x p0 + ∑ t : Fin m, x' t ≠ 0 := by rwa [← hsum_tail]
    have hdenk0' : x p0 + ∑ t : Fin m, x' t + k ≠ 0 := by rwa [← hsum_tail]
    field_simp [hden0', hdenk0']
    ring

private lemma cSigma_mem (n ell : ℕ) (σ : Equiv.Perm (Fin n)) :
    cSigma (ell := ell) σ ∈ solutionSpace n ell := by
  intro x k hk y hy
  let xv : Fin n → ℂ := fun i => ((x.val i).val : ℂ)
  have hden : ∀ r : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), xv (σ j) ≠ 0 := by
    intro r
    have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), (x.val (σ j)).val := by
      have hmem : r ∈ Finset.univ.filter (fun j : Fin n => r ≤ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      exact lt_of_lt_of_le (x.property.1 (σ r))
        (Finset.single_le_sum (f := fun j => (x.val (σ j)).val) (fun _ _ => Nat.zero_le _) hmem)
    dsimp only [xv]
    exact_mod_cast hpos.ne'
  have hdenk : ∀ r : Fin n,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), xv (σ j)) + (k : ℂ) ≠ 0 := by
    intro r
    have hpos : 0 < (∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), (x.val (σ j)).val) + k := by
      omega
    dsimp only [xv]
    exact_mod_cast hpos.ne'
  have hrec := cSigma_eq_recurrence n σ xv (k : ℂ) hden hdenk
  have hcx : cSigma σ x = cProd σ xv := rfl
  have hcy : ∀ i : Fin n,
      cSigma σ (y i) = cProd σ (fun j => xv j + if i = j then (k : ℂ) else 0) := by
    intro i
    unfold cSigma cProd
    refine Finset.prod_congr rfl fun r _ => ?_
    have hval : ∀ j : Fin n, ((y i).val j).val = (x.val j).val + if i = j then k else 0 := hy i
    congr 1
    · have := hval (σ r); simp only [xv]; exact_mod_cast this
    · refine Finset.sum_congr rfl fun j _ => ?_
      have := hval (σ j); simp only [xv]; exact_mod_cast this
  change (∑ i, xv i) * cSigma σ x = ∑ i, xv i * cSigma σ (y i)
  rw [hcx]
  simp_rw [hcy]
  exact hrec

/-! ### Restriction map monotonicity -/

private def restrictSol (n ell : ℕ) : solutionSpace n (ell + 1) →ₗ[ℂ] solutionSpace n ell where
  toFun c :=
    ⟨fun x => c.val ⟨fun i => ⟨(x.val i).val, by have := (x.val i).isLt; omega⟩,
        ⟨fun i => x.property.1 i, by have := x.property.2; dsimp only; omega⟩⟩, by
      intro x k hk y hy
      let lift (z : Index n ell) : Index n (ell + 1) :=
        ⟨fun i => ⟨(z.val i).val, by have := (z.val i).isLt; omega⟩,
          ⟨fun i => z.property.1 i, by have := z.property.2; dsimp only; omega⟩⟩
      exact c.property (lift x) k hk (fun i => lift (y i)) (fun i j => hy i j)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_le_of_restrict_injective {n ell : ℕ}
    (hinj : Function.Injective (restrictSol n ell)) :
    Module.finrank ℂ (solutionSpace n (ell + 1)) ≤ Module.finrank ℂ (solutionSpace n ell) :=
  LinearMap.finrank_le_finrank_of_injective hinj

/-! ### Helper for building `Index n ell` -/

private def mkIdx2 {ell : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ ell) :
    Index 2 ell :=
  ⟨![⟨a, by omega⟩, ⟨b, by omega⟩],
    ⟨fun i => by fin_cases i <;> assumption, by simp [Fin.sum_univ_two]; omega⟩⟩

private def mkIdx3 {ell : ℕ} (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c ≤ ell) : Index 3 ell :=
  ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩],
    ⟨fun i => by fin_cases i <;> assumption, by simp [Fin.sum_univ_three]; omega⟩⟩

/-! ### Part 2: Proposition `prop:n2` (`n = 2, ell ≥ 3`) -/

private lemma cSigma_two (ell : ℕ) (σ : Equiv.Perm (Fin 2)) (x : Index 2 ell) :
    cSigma σ x = ((x.val (σ 0)).val : ℂ) / (((x.val 0).val : ℂ) + ((x.val 1).val : ℂ)) := by
  unfold cSigma
  rw [Fin.prod_univ_two]
  have h0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) ≤ j) = Finset.univ := by
    ext j; simp
  have h1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) ≤ j) = {1} := by
    ext j; fin_cases j <;> simp
  rw [h0, h1, Finset.sum_singleton]
  have hpos : ((x.val (σ 1)).val : ℂ) ≠ 0 := by exact_mod_cast (x.property.1 (σ 1)).ne'
  rw [div_self hpos, mul_one,
    show (∑ j : Fin 2, ((x.val (σ j)).val : ℂ)) = ∑ i : Fin 2, ((x.val i).val : ℂ) from
      Equiv.sum_comp σ (fun i : Fin 2 => ((x.val i).val : ℂ)),
    Fin.sum_univ_two]

private lemma finrank_sol2_ge (ell : ℕ) (hell : 3 ≤ ell) :
    2 ≤ Module.finrank ℂ (solutionSpace 2 ell) := by
  let v : Fin 2 → solutionSpace 2 ell := fun
    | 0 => ⟨cSigma 1, cSigma_mem 2 ell 1⟩
    | 1 => ⟨cSigma (Equiv.swap 0 1), cSigma_mem 2 ell (Equiv.swap 0 1)⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum : a 0 • (v 0).val + a 1 • (v 1).val = 0 := by
      have := congrArg Subtype.val ha
      simpa [Fin.sum_univ_two] using this
    let p1 := mkIdx2 (ell := ell) 2 1 (by omega) (by omega) (by omega)
    let p2 := mkIdx2 (ell := ell) 1 2 (by omega) (by omega) (by omega)
    have h1 : (2 : ℂ) / 3 * a 0 + (1 : ℂ) / 3 * a 1 = 0 := by
      have h := congrFun hsum p1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, cSigma_two, p1, mkIdx2,
        Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      norm_num at h
      linear_combination h
    have h2 : (1 : ℂ) / 3 * a 0 + (2 : ℂ) / 3 * a 1 = 0 := by
      have h := congrFun hsum p2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, cSigma_two, p2, mkIdx2,
        Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      norm_num at h
      linear_combination h
    intro i; fin_cases i
    · change a 0 = 0; linear_combination (2 : ℂ) * h1 - h2
    · change a 1 = 0; linear_combination (2 : ℂ) * h2 - h1
  have := hli.fintype_card_le_finrank
  simpa using this

private lemma finrank_sol2_3 : Module.finrank ℂ (solutionSpace 2 3) ≤ 2 := by
  let p1 := mkIdx2 (ell := 3) 2 1 (by omega) (by omega) (by omega)
  let p2 := mkIdx2 (ell := 3) 1 2 (by omega) (by omega) (by omega)
  let φ : solutionSpace 2 3 →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun c => ![c.val p1, c.val p2]
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by funext i; fin_cases i <;> rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : c.val p1 = 0 := congrFun hc 0
    have h2 : c.val p2 = 0 := congrFun hc 1
    apply Subtype.ext; funext x
    have hx0 := x.property.1 0
    have hx1 := x.property.1 1
    have hsum : (x.val 0).val + (x.val 1).val ≤ 3 := by simpa [Fin.sum_univ_two] using x.property.2
    have hcases : ((x.val 0).val = 1 ∧ (x.val 1).val = 1) ∨
        ((x.val 0).val = 2 ∧ (x.val 1).val = 1) ∨
        ((x.val 0).val = 1 ∧ (x.val 1).val = 2) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · let p0 := mkIdx2 (ell := 3) 1 1 (by omega) (by omega) (by omega)
      have hx_eq : x = p0 := Subtype.ext (funext fun i => by
        fin_cases i
        · exact Fin.ext (by change (x.val 0).val = 1; exact ha)
        · exact Fin.ext (by change (x.val 1).val = 1; exact hb))
      rw [hx_eq]
      let y : Fin 2 → Index 2 3 := ![p1, p2]
      have hrec := c.property p0 1 (by omega) y (fun i j => by fin_cases i <;> fin_cases j <;> simp [y, p0, p1, p2, mkIdx2])
      simp only [Fin.sum_univ_two, y, h1, h2, p0, mkIdx2, Matrix.cons_val_zero, Matrix.cons_val_one] at hrec
      norm_num at hrec
      exact hrec
    · have hx_eq : x = p1 := Subtype.ext (funext fun i => by
        fin_cases i
        · exact Fin.ext (by change (x.val 0).val = 2; exact ha)
        · exact Fin.ext (by change (x.val 1).val = 1; exact hb))
      rw [hx_eq, h1]; rfl
    · have hx_eq : x = p2 := Subtype.ext (funext fun i => by
        fin_cases i
        · exact Fin.ext (by change (x.val 0).val = 1; exact ha)
        · exact Fin.ext (by change (x.val 1).val = 2; exact hb))
      rw [hx_eq, h2]; rfl
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

private lemma restrictSol2_injective (ell : ℕ) (hell : 3 ≤ ell) :
    Function.Injective (restrictSol 2 ell) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hzero_le : ∀ x : Index 2 (ell + 1), (x.val 0).val + (x.val 1).val ≤ ell → c.val x = 0 := by
    intro x hle
    exact congrFun (congrArg Subtype.val hc)
      ⟨fun i => ⟨(x.val i).val, by fin_cases i <;> dsimp <;> omega⟩,
       ⟨fun i => x.property.1 i, by simpa [Fin.sum_univ_two] using hle⟩⟩
  have hstep : ∀ (i0 j0 : ℕ) (hi0 : 0 < i0) (hj0 : 0 < j0) (hsum : i0 + j0 = ell - 1),
      c.val (mkIdx2 (ell := ell + 1) (i0 + 2) j0 (by omega) hj0 (by omega)) = 0 ∧
      c.val (mkIdx2 (ell := ell + 1) (i0 + 1) (j0 + 1) (by omega) (by omega) (by omega)) = 0 ∧
      c.val (mkIdx2 (ell := ell + 1) i0 (j0 + 2) hi0 (by omega) (by omega)) = 0 := by
    intro i0 j0 hi0 hj0 hsum
    let vA := c.val (mkIdx2 (ell := ell + 1) i0 (j0 + 2) hi0 (by omega) (by omega))
    let vB := c.val (mkIdx2 (ell := ell + 1) (i0 + 1) (j0 + 1) (by omega) (by omega) (by omega))
    let vC := c.val (mkIdx2 (ell := ell + 1) (i0 + 2) j0 (by omega) hj0 (by omega))
    let i0c : ℂ := (i0 : ℂ)
    let j0c : ℂ := (j0 : ℂ)
    have h_e1 : i0c * vC + j0c * vA = 0 := by
      let x := mkIdx2 (ell := ell + 1) i0 j0 hi0 hj0 (by omega)
      let y : Fin 2 → Index 2 (ell + 1) :=
        ![mkIdx2 (ell := ell + 1) (i0 + 2) j0 (by omega) hj0 (by omega),
          mkIdx2 (ell := ell + 1) i0 (j0 + 2) hi0 (by omega) (by omega)]
      have hrec := c.property x 2 (by omega) y (fun i j => by fin_cases i <;> fin_cases j <;> simp [x, y, mkIdx2])
      rw [hzero_le x (by simp [x, mkIdx2]; omega), mul_zero] at hrec
      simp only [Fin.sum_univ_two, x, y, mkIdx2, Matrix.cons_val_zero, Matrix.cons_val_one] at hrec
      exact hrec.symm
    have h_e2 : (i0c + 1) * vC + j0c * vB = 0 := by
      let x := mkIdx2 (ell := ell + 1) (i0 + 1) j0 (by omega) hj0 (by omega)
      let y : Fin 2 → Index 2 (ell + 1) :=
        ![mkIdx2 (ell := ell + 1) (i0 + 2) j0 (by omega) hj0 (by omega),
          mkIdx2 (ell := ell + 1) (i0 + 1) (j0 + 1) (by omega) (by omega) (by omega)]
      have hrec := c.property x 1 (by omega) y (fun i j => by fin_cases i <;> fin_cases j <;> simp [x, y, mkIdx2])
      rw [hzero_le x (by simp [x, mkIdx2]; omega), mul_zero] at hrec
      simp only [Fin.sum_univ_two, x, y, mkIdx2, Nat.cast_add, Nat.cast_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hrec
      exact hrec.symm
    have h_e3 : i0c * vB + (j0c + 1) * vA = 0 := by
      let x := mkIdx2 (ell := ell + 1) i0 (j0 + 1) hi0 (by omega) (by omega)
      let y : Fin 2 → Index 2 (ell + 1) :=
        ![mkIdx2 (ell := ell + 1) (i0 + 1) (j0 + 1) (by omega) (by omega) (by omega),
          mkIdx2 (ell := ell + 1) i0 (j0 + 2) hi0 (by omega) (by omega)]
      have hrec := c.property x 1 (by omega) y (fun i j => by fin_cases i <;> fin_cases j <;> simp [x, y, mkIdx2])
      rw [hzero_le x (by simp [x, mkIdx2]; omega), mul_zero] at hrec
      simp only [Fin.sum_univ_two, x, y, mkIdx2, Nat.cast_add, Nat.cast_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hrec
      exact hrec.symm
    have hi : i0c ≠ 0 := by dsimp only [i0c]; exact_mod_cast hi0.ne'
    have hj : j0c ≠ 0 := by dsimp only [j0c]; exact_mod_cast hj0.ne'
    have hs : i0c + j0c + 2 ≠ 0 := by
      dsimp only [i0c, j0c]
      exact_mod_cast (show i0 + j0 + 2 ≠ 0 by omega)
    have hdet : i0c * j0c * (i0c + j0c + 2) ≠ 0 := mul_ne_zero (mul_ne_zero hi hj) hs
    have hvA : vA = 0 := (mul_eq_zero.mp (by
      have : (i0c * j0c * (i0c + j0c + 2)) * vA = 0 := by
        linear_combination (i0c * j0c) * h_e3 - (i0c * i0c) * h_e2 + (i0c * (i0c + 1)) * h_e1
      exact this)).resolve_left hdet
    have hvC : vC = 0 := by
      have : i0c * vC = 0 := by rw [hvA] at h_e1; simpa using h_e1
      exact (mul_eq_zero.mp this).resolve_left hi
    have hvB : vB = 0 := by
      have : j0c * vB = 0 := by rw [hvC] at h_e2; simpa using h_e2
      exact (mul_eq_zero.mp this).resolve_left hj
    exact ⟨hvC, hvB, hvA⟩
  apply Subtype.ext; funext x
  have hsum : (x.val 0).val + (x.val 1).val ≤ ell + 1 := by simpa [Fin.sum_univ_two] using x.property.2
  by_cases hle : (x.val 0).val + (x.val 1).val ≤ ell
  · exact hzero_le x hle
  · have heq_sum : (x.val 0).val + (x.val 1).val = ell + 1 := by omega
    have hx0 := x.property.1 0
    have hx1 := x.property.1 1
    by_cases h0 : 3 ≤ (x.val 0).val
    · have hres := (hstep ((x.val 0).val - 2) (x.val 1).val (by omega) hx1 (by omega)).1
      refine Eq.trans (congrArg c.val (Subtype.ext (funext fun i => ?_))) hres
      fin_cases i
      · exact Fin.ext (by change (x.val 0).val = (x.val 0).val - 2 + 2; omega)
      · rfl
    · by_cases h1 : 3 ≤ (x.val 1).val
      · have hres := (hstep (x.val 0).val ((x.val 1).val - 2) hx0 (by omega) (by omega)).2.2
        refine Eq.trans (congrArg c.val (Subtype.ext (funext fun i => ?_))) hres
        fin_cases i
        · rfl
        · exact Fin.ext (by change (x.val 1).val = (x.val 1).val - 2 + 2; omega)
      · have hres := (hstep 1 1 (by omega) (by omega) (by omega)).2.1
        refine Eq.trans (congrArg c.val (Subtype.ext (funext fun i => ?_))) hres
        fin_cases i
        · exact Fin.ext (by change (x.val 0).val = 1 + 1; omega)
        · exact Fin.ext (by change (x.val 1).val = 1 + 1; omega)

private lemma finrank_sol2 (ell : ℕ) (hell : 3 ≤ ell) :
    Module.finrank ℂ (solutionSpace 2 ell) = (2 : ℕ).factorial := by
  have hle_all : ∀ d : ℕ, Module.finrank ℂ (solutionSpace 2 (3 + d)) ≤ 2 := by
    intro d
    induction d with
    | zero => exact finrank_sol2_3
    | succ m ih =>
      exact (finrank_le_of_restrict_injective (restrictSol2_injective (3 + m) (by omega))).trans ih
  have hle : Module.finrank ℂ (solutionSpace 2 ell) ≤ 2 := by
    have := hle_all (ell - 3)
    rwa [show 3 + (ell - 3) = ell by omega] at this
  have hge := finrank_sol2_ge ell hell
  have : (2 : ℕ).factorial = 2 := by norm_num
  omega

/-! ### Part 3: Proposition `prop:n3` (`n = 3, ell ≥ 6`) -/

private lemma perm3_cases (s : Equiv.Perm (Fin 3)) :
    s = 1 ∨ s = Equiv.swap 0 2 ∨ s = Equiv.swap 0 1 ∨
    s = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ s = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
    s = Equiv.swap 1 2 := by
  generalize eq0 : s 0 = h0
  generalize eq1 : s 1 = h1
  generalize eq2 : s 2 = h2
  fin_cases h0 <;> fin_cases h1 <;> fin_cases h2
  all_goals
    first
    | (exfalso; have h := s.injective (eq0.trans eq1.symm); simp at h; done)
    | (exfalso; have h := s.injective (eq0.trans eq2.symm); simp at h; done)
    | (exfalso; have h := s.injective (eq1.trans eq2.symm); simp at h; done)
    | (left; ext i; fin_cases i <;> simp [eq0, eq1, eq2]; done)
    | (right; right; left; ext i; fin_cases i <;> simp [eq0, eq1, eq2, Equiv.swap_apply_def]; done)
    | (right; right; right; right; right; ext i; fin_cases i <;> simp [eq0, eq1, eq2, Equiv.swap_apply_def]; done)
    | (right; left; ext i; fin_cases i <;> simp [eq0, eq1, eq2, Equiv.swap_apply_def]; done)
    | (right; right; right; left; ext i; fin_cases i <;> simp [eq0, eq1, eq2, Equiv.Perm.coe_mul, Equiv.swap_apply_def]; done)
    | (right; right; right; right; left; ext i; fin_cases i <;> simp [eq0, eq1, eq2, Equiv.Perm.coe_mul, Equiv.swap_apply_def]; done)

private lemma perm3_sum (f : Equiv.Perm (Fin 3) → ℂ) :
    ∑ s : Equiv.Perm (Fin 3), f s =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 1 2) + f (Equiv.swap 0 2) +
      f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  let S : Finset (Equiv.Perm (Fin 3)) :=
    {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1}
  have hS : S = Finset.univ := by
    ext s
    simp only [Finset.mem_univ, iff_true, S, Finset.mem_insert, Finset.mem_singleton]
    rcases perm3_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [← hS]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma cSigma_three (ell : ℕ) (σ : Equiv.Perm (Fin 3)) (x : Index 3 ell) :
    cSigma σ x =
      (((x.val (σ 0)).val : ℂ) / (((x.val (σ 0)).val : ℂ) + ((x.val (σ 1)).val : ℂ) + ((x.val (σ 2)).val : ℂ))) *
      (((x.val (σ 1)).val : ℂ) / (((x.val (σ 1)).val : ℂ) + ((x.val (σ 2)).val : ℂ))) := by
  unfold cSigma
  rw [Fin.prod_univ_three]
  have h0 : Finset.univ.filter (fun j : Fin 3 => (0 : Fin 3) ≤ j) = Finset.univ := by
    ext j; simp
  have h1 : Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) ≤ j) = {1, 2} := by
    ext j; fin_cases j <;> simp
  have h2 : Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) ≤ j) = {2} := by
    ext j; fin_cases j <;> simp
  rw [h0, h1, h2, Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_singleton]
  have hpos : ((x.val (σ 2)).val : ℂ) ≠ 0 := by exact_mod_cast (x.property.1 (σ 2)).ne'
  rw [div_self hpos, mul_one]

private lemma finrank_sol3_ge (ell : ℕ) (hell : 6 ≤ ell) :
    6 ≤ Module.finrank ℂ (solutionSpace 3 ell) := by
  let v : Equiv.Perm (Fin 3) → solutionSpace 3 ell := fun σ => ⟨cSigma σ, cSigma_mem 3 ell σ⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum : ∑ s : Equiv.Perm (Fin 3), a s • (v s).val = 0 := by
      have := congrArg Subtype.val ha
      simpa using this
    have hpt0 : ((1 : ℂ) / (20 : ℂ)) * a (1) + ((1 : ℂ) / (20 : ℂ)) * a (Equiv.swap 0 1) + ((3 : ℂ) / (20 : ℂ)) * a (Equiv.swap 1 2) + ((3 : ℂ) / (10 : ℂ)) * a (Equiv.swap 0 2) + ((3 : ℂ) / (20 : ℂ)) * a (Equiv.swap 0 1 * Equiv.swap 1 2) + ((3 : ℂ) / (10 : ℂ)) * a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      have h := congrFun hsum (mkIdx3 (ell := ell) 1 1 3 (by omega) (by omega) (by omega) (by omega))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [perm3_sum] at h
      simp only [v, cSigma_three, mkIdx3, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, if_true, if_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
      norm_num at h
      linear_combination h
    have hpt1 : ((1 : ℂ) / (3 : ℂ)) * a (1) + ((1 : ℂ) / (4 : ℂ)) * a (Equiv.swap 0 1) + ((1 : ℂ) / (6 : ℂ)) * a (Equiv.swap 1 2) + ((1 : ℂ) / (15 : ℂ)) * a (Equiv.swap 0 2) + ((1 : ℂ) / (12 : ℂ)) * a (Equiv.swap 0 1 * Equiv.swap 1 2) + ((1 : ℂ) / (10 : ℂ)) * a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      have h := congrFun hsum (mkIdx3 (ell := ell) 3 2 1 (by omega) (by omega) (by omega) (by omega))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [perm3_sum] at h
      simp only [v, cSigma_three, mkIdx3, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, if_true, if_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
      norm_num at h
      linear_combination h
    have hpt2 : ((1 : ℂ) / (6 : ℂ)) * a (1) + ((1 : ℂ) / (4 : ℂ)) * a (Equiv.swap 0 1) + ((1 : ℂ) / (12 : ℂ)) * a (Equiv.swap 1 2) + ((1 : ℂ) / (6 : ℂ)) * a (Equiv.swap 0 2) + ((1 : ℂ) / (4 : ℂ)) * a (Equiv.swap 0 1 * Equiv.swap 1 2) + ((1 : ℂ) / (12 : ℂ)) * a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      have h := congrFun hsum (mkIdx3 (ell := ell) 1 2 1 (by omega) (by omega) (by omega) (by omega))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [perm3_sum] at h
      simp only [v, cSigma_three, mkIdx3, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, if_true, if_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
      norm_num at h
      linear_combination h
    have hpt3 : ((4 : ℂ) / (15 : ℂ)) * a (1) + ((4 : ℂ) / (15 : ℂ)) * a (Equiv.swap 0 1) + ((2 : ℂ) / (15 : ℂ)) * a (Equiv.swap 1 2) + ((1 : ℂ) / (10 : ℂ)) * a (Equiv.swap 0 2) + ((2 : ℂ) / (15 : ℂ)) * a (Equiv.swap 0 1 * Equiv.swap 1 2) + ((1 : ℂ) / (10 : ℂ)) * a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      have h := congrFun hsum (mkIdx3 (ell := ell) 2 2 1 (by omega) (by omega) (by omega) (by omega))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [perm3_sum] at h
      simp only [v, cSigma_three, mkIdx3, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, if_true, if_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
      norm_num at h
      linear_combination h
    have hpt4 : ((1 : ℂ) / (4 : ℂ)) * a (1) + ((1 : ℂ) / (6 : ℂ)) * a (Equiv.swap 0 1) + ((1 : ℂ) / (4 : ℂ)) * a (Equiv.swap 1 2) + ((1 : ℂ) / (12 : ℂ)) * a (Equiv.swap 0 2) + ((1 : ℂ) / (12 : ℂ)) * a (Equiv.swap 0 1 * Equiv.swap 1 2) + ((1 : ℂ) / (6 : ℂ)) * a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      have h := congrFun hsum (mkIdx3 (ell := ell) 2 1 1 (by omega) (by omega) (by omega) (by omega))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [perm3_sum] at h
      simp only [v, cSigma_three, mkIdx3, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, if_true, if_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
      norm_num at h
      linear_combination h
    have hpt5 : ((2 : ℂ) / (15 : ℂ)) * a (1) + ((1 : ℂ) / (10 : ℂ)) * a (Equiv.swap 0 1) + ((4 : ℂ) / (15 : ℂ)) * a (Equiv.swap 1 2) + ((2 : ℂ) / (15 : ℂ)) * a (Equiv.swap 0 2) + ((1 : ℂ) / (10 : ℂ)) * a (Equiv.swap 0 1 * Equiv.swap 1 2) + ((4 : ℂ) / (15 : ℂ)) * a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      have h := congrFun hsum (mkIdx3 (ell := ell) 2 1 2 (by omega) (by omega) (by omega) (by omega))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [perm3_sum] at h
      simp only [v, cSigma_three, mkIdx3, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, if_true, if_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
      norm_num at h
      linear_combination h
    have ha_0 : a (1) = 0 := by
      linear_combination (30 : ℂ) * hpt1 + (8 : ℂ) * hpt2 + (-30 : ℂ) * hpt3 + (-12 : ℂ) * hpt4 + (5 : ℂ) * hpt5
    have ha_1 : a (Equiv.swap 1 2) = 0 := by
      linear_combination ((4 : ℂ) / (3 : ℂ)) * hpt0 + (-30 : ℂ) * hpt1 + ((-16 : ℂ) / (3 : ℂ)) * hpt2 + ((58 : ℂ) / (3 : ℂ)) * hpt3 + ((92 : ℂ) / (3 : ℂ)) * hpt4 + (-15 : ℂ) * hpt5
    have ha_2 : a (Equiv.swap 0 1) = 0 := by
      linear_combination (-30 : ℂ) * hpt1 + (-12 : ℂ) * hpt2 + (40 : ℂ) * hpt3 + (8 : ℂ) * hpt4 + (-5 : ℂ) * hpt5
    have ha_3 : a (Equiv.swap 0 1 * Equiv.swap 1 2) = 0 := by
      linear_combination ((-16 : ℂ) / (3 : ℂ)) * hpt0 + (30 : ℂ) * hpt1 + ((52 : ℂ) / (3 : ℂ)) * hpt2 + ((-112 : ℂ) / (3 : ℂ)) * hpt3 + ((-56 : ℂ) / (3 : ℂ)) * hpt4 + (15 : ℂ) * hpt5
    have ha_4 : a (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
      linear_combination (-4 : ℂ) * hpt0 + (30 : ℂ) * hpt1 + (4 : ℂ) * hpt2 + (-18 : ℂ) * hpt3 + (-36 : ℂ) * hpt4 + (25 : ℂ) * hpt5
    have ha_5 : a (Equiv.swap 0 2) = 0 := by
      linear_combination ((28 : ℂ) / (3 : ℂ)) * hpt0 + (-30 : ℂ) * hpt1 + ((-28 : ℂ) / (3 : ℂ)) * hpt2 + ((76 : ℂ) / (3 : ℂ)) * hpt3 + ((92 : ℂ) / (3 : ℂ)) * hpt4 + (-25 : ℂ) * hpt5
    intro s
    rcases perm3_cases s with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha_0
    · exact ha_5
    · exact ha_2
    · exact ha_3
    · exact ha_4
    · exact ha_1
  have := hli.fintype_card_le_finrank
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  omega

private lemma finrank_sol3_6 : Module.finrank ℂ (solutionSpace 3 6) ≤ 6 := by
  let freePts : Fin 6 → Index 3 6 :=
    ![mkIdx3 1 4 1 (by omega) (by omega) (by omega) (by omega),
      mkIdx3 2 2 2 (by omega) (by omega) (by omega) (by omega),
      mkIdx3 2 3 1 (by omega) (by omega) (by omega) (by omega),
      mkIdx3 3 1 2 (by omega) (by omega) (by omega) (by omega),
      mkIdx3 3 2 1 (by omega) (by omega) (by omega) (by omega),
      mkIdx3 4 1 1 (by omega) (by omega) (by omega) (by omega)]
  let φ : solutionSpace 3 6 →ₗ[ℂ] (Fin 6 → ℂ) :=
    { toFun := fun c j => c.val (freePts j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let cv (a b d : ℕ) : ℂ :=
      if h : 0 < a ∧ 0 < b ∧ 0 < d ∧ a + b + d ≤ 6 then c.val (mkIdx3 a b d h.1 h.2.1 h.2.2.1 h.2.2.2) else 0
    have heq : ∀ (a b d : ℕ) (h0 : 0 < a) (h1 : 0 < b) (h2 : 0 < d)
        (hs : a + b + d ≤ 6) (k : ℕ) (hk : 0 < k) (hsk : a + b + d + k ≤ 6),
        ((a + b + d : ℕ) : ℂ) * cv a b d =
          (a : ℂ) * cv (a + k) b d +
          (b : ℂ) * cv a (b + k) d +
          (d : ℂ) * cv a b (d + k) := by
      intro a b d h0 h1 h2 hs k hk hsk
      let ix := mkIdx3 (ell := 6) a b d h0 h1 h2 hs
      let y : Fin 3 → Index 3 6 :=
        ![mkIdx3 (a + k) b d (by omega) h1 h2 (by omega),
          mkIdx3 a (b + k) d h0 (by omega) h2 (by omega),
          mkIdx3 a b (d + k) h0 h1 (by omega) (by omega)]
      have hrec := c.property ix k hk y (fun i j => by fin_cases i <;> fin_cases j <;> simp [ix, y, mkIdx3])
      simp only [Fin.sum_univ_three, ix, y, mkIdx3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at hrec
      have hcx : cv a b d = c.val (mkIdx3 a b d h0 h1 h2 hs) := by
        simp [cv, h0, h1, h2, hs]
      have hcy0 : cv (a + k) b d = c.val (mkIdx3 (a + k) b d (by omega) h1 h2 (by omega)) := by
        simp [cv, h1, h2, show 0 < a + k by omega, show a + k + b + d ≤ 6 by omega]
      have hcy1 : cv a (b + k) d = c.val (mkIdx3 a (b + k) d h0 (by omega) h2 (by omega)) := by
        simp [cv, h0, h2, show 0 < b + k by omega, show a + (b + k) + d ≤ 6 by omega]
      have hcy2 : cv a b (d + k) = c.val (mkIdx3 a b (d + k) h0 h1 (by omega) (by omega)) := by
        simp [cv, h0, h1, show 0 < d + k by omega, show a + b + (d + k) ≤ 6 by omega]
      rw [hcx, hcy0, hcy1, hcy2]
      push_cast at hrec ⊢
      exact hrec
    have hf0 : cv 1 4 1 = 0 := by have := congrFun hc 0; simpa [cv, φ, freePts] using this
    have hf1 : cv 2 2 2 = 0 := by have := congrFun hc 1; simpa [cv, φ, freePts] using this
    have hf2 : cv 2 3 1 = 0 := by have := congrFun hc 2; simpa [cv, φ, freePts] using this
    have hf3 : cv 3 1 2 = 0 := by have := congrFun hc 3; simpa [cv, φ, freePts] using this
    have hf4 : cv 3 2 1 = 0 := by have := congrFun hc 4; simpa [cv, φ, freePts] using this
    have hf5 : cv 4 1 1 = 0 := by have := congrFun hc 5; simpa [cv, φ, freePts] using this
    have he0 : (3 : ℂ) * cv 1 1 1 = (1 : ℂ) * cv 2 1 1 + (1 : ℂ) * cv 1 2 1 + (1 : ℂ) * cv 1 1 2 := by
      have := heq 1 1 1 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he1 : (3 : ℂ) * cv 1 1 1 = (1 : ℂ) * cv 3 1 1 + (1 : ℂ) * cv 1 3 1 + (1 : ℂ) * cv 1 1 3 := by
      have := heq 1 1 1 (by omega) (by omega) (by omega) (by omega) 2 (by omega) (by omega)
      simpa [cv] using this
    have he2 : (4 : ℂ) * cv 1 1 2 = (1 : ℂ) * cv 2 1 2 + (1 : ℂ) * cv 1 2 2 + (2 : ℂ) * cv 1 1 3 := by
      have := heq 1 1 2 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he3 : (4 : ℂ) * cv 1 1 2 = (1 : ℂ) * cv 3 1 2 + (1 : ℂ) * cv 1 3 2 + (2 : ℂ) * cv 1 1 4 := by
      have := heq 1 1 2 (by omega) (by omega) (by omega) (by omega) 2 (by omega) (by omega)
      simpa [cv] using this
    have he4 : (4 : ℂ) * cv 1 2 1 = (1 : ℂ) * cv 2 2 1 + (2 : ℂ) * cv 1 3 1 + (1 : ℂ) * cv 1 2 2 := by
      have := heq 1 2 1 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he5 : (4 : ℂ) * cv 1 2 1 = (1 : ℂ) * cv 3 2 1 + (2 : ℂ) * cv 1 4 1 + (1 : ℂ) * cv 1 2 3 := by
      have := heq 1 2 1 (by omega) (by omega) (by omega) (by omega) 2 (by omega) (by omega)
      simpa [cv] using this
    have he6 : (4 : ℂ) * cv 2 1 1 = (2 : ℂ) * cv 3 1 1 + (1 : ℂ) * cv 2 2 1 + (1 : ℂ) * cv 2 1 2 := by
      have := heq 2 1 1 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he7 : (4 : ℂ) * cv 2 1 1 = (2 : ℂ) * cv 4 1 1 + (1 : ℂ) * cv 2 3 1 + (1 : ℂ) * cv 2 1 3 := by
      have := heq 2 1 1 (by omega) (by omega) (by omega) (by omega) 2 (by omega) (by omega)
      simpa [cv] using this
    have he8 : (5 : ℂ) * cv 1 1 3 = (1 : ℂ) * cv 2 1 3 + (1 : ℂ) * cv 1 2 3 + (3 : ℂ) * cv 1 1 4 := by
      have := heq 1 1 3 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he9 : (5 : ℂ) * cv 1 2 2 = (1 : ℂ) * cv 2 2 2 + (2 : ℂ) * cv 1 3 2 + (2 : ℂ) * cv 1 2 3 := by
      have := heq 1 2 2 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he10 : (5 : ℂ) * cv 1 3 1 = (1 : ℂ) * cv 2 3 1 + (3 : ℂ) * cv 1 4 1 + (1 : ℂ) * cv 1 3 2 := by
      have := heq 1 3 1 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he11 : (5 : ℂ) * cv 2 1 2 = (2 : ℂ) * cv 3 1 2 + (1 : ℂ) * cv 2 2 2 + (2 : ℂ) * cv 2 1 3 := by
      have := heq 2 1 2 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he12 : (5 : ℂ) * cv 2 2 1 = (2 : ℂ) * cv 3 2 1 + (2 : ℂ) * cv 2 3 1 + (1 : ℂ) * cv 2 2 2 := by
      have := heq 2 2 1 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have he13 : (5 : ℂ) * cv 3 1 1 = (3 : ℂ) * cv 4 1 1 + (1 : ℂ) * cv 3 2 1 + (1 : ℂ) * cv 3 1 2 := by
      have := heq 3 1 1 (by omega) (by omega) (by omega) (by omega) 1 (by omega) (by omega)
      simpa [cv] using this
    have hp_1_1_1 : cv 1 1 1 = (1 : ℂ) * cv 2 2 2 := by
      linear_combination ((-14 : ℂ) / (3 : ℂ)) * he0 + (5 : ℂ) * he1 + ((5 : ℂ) / (6 : ℂ)) * he2 + (-2 : ℂ) * he3 + ((5 : ℂ) / (6 : ℂ)) * he4 + (-2 : ℂ) * he5 + ((5 : ℂ) / (6 : ℂ)) * he6 + (-2 : ℂ) * he7 + ((4 : ℂ) / (3 : ℂ)) * he8 + ((1 : ℂ) / (3 : ℂ)) * he9 + ((4 : ℂ) / (3 : ℂ)) * he10 + ((1 : ℂ) / (3 : ℂ)) * he11 + ((1 : ℂ) / (3 : ℂ)) * he12 + ((4 : ℂ) / (3 : ℂ)) * he13
    have hp_1_1_2 : cv 1 1 2 = ((-5 : ℂ) / (14 : ℂ)) * cv 1 4 1 + (2 : ℂ) * cv 2 2 2 + ((-1 : ℂ) / (7 : ℂ)) * cv 2 3 1 + ((-1 : ℂ) / (7 : ℂ)) * cv 3 2 1 + ((-5 : ℂ) / (14 : ℂ)) * cv 4 1 1 := by
      linear_combination ((-65 : ℂ) / (7 : ℂ)) * he0 + ((65 : ℂ) / (7 : ℂ)) * he1 + ((25 : ℂ) / (14 : ℂ)) * he2 + ((-27 : ℂ) / (7 : ℂ)) * he3 + ((45 : ℂ) / (28 : ℂ)) * he4 + ((-55 : ℂ) / (14 : ℂ)) * he5 + ((45 : ℂ) / (28 : ℂ)) * he6 + ((-55 : ℂ) / (14 : ℂ)) * he7 + ((18 : ℂ) / (7 : ℂ)) * he8 + ((19 : ℂ) / (28 : ℂ)) * he9 + ((5 : ℂ) / (2 : ℂ)) * he10 + ((19 : ℂ) / (28 : ℂ)) * he11 + ((9 : ℂ) / (14 : ℂ)) * he12 + ((5 : ℂ) / (2 : ℂ)) * he13
    have hp_1_2_1 : cv 1 2 1 = ((5 : ℂ) / (14 : ℂ)) * cv 1 4 1 + ((5 : ℂ) / (6 : ℂ)) * cv 2 2 2 + ((1 : ℂ) / (7 : ℂ)) * cv 2 3 1 + ((-1 : ℂ) / (3 : ℂ)) * cv 3 1 2 + ((-4 : ℂ) / (21 : ℂ)) * cv 3 2 1 + ((4 : ℂ) / (21 : ℂ)) * cv 4 1 1 := by
      linear_combination ((-40 : ℂ) / (7 : ℂ)) * he0 + ((40 : ℂ) / (7 : ℂ)) * he1 + ((5 : ℂ) / (7 : ℂ)) * he2 + ((-15 : ℂ) / (7 : ℂ)) * he3 + ((25 : ℂ) / (28 : ℂ)) * he4 + ((-29 : ℂ) / (14 : ℂ)) * he5 + ((10 : ℂ) / (21 : ℂ)) * he6 + ((-40 : ℂ) / (21 : ℂ)) * he7 + ((10 : ℂ) / (7 : ℂ)) * he8 + ((9 : ℂ) / (28 : ℂ)) * he9 + ((3 : ℂ) / (2 : ℂ)) * he10 + ((5 : ℂ) / (21 : ℂ)) * he11 + ((23 : ℂ) / (84 : ℂ)) * he12 + ((4 : ℂ) / (3 : ℂ)) * he13
    have hp_2_1_1 : cv 2 1 1 = ((1 : ℂ) / (6 : ℂ)) * cv 2 2 2 + ((1 : ℂ) / (3 : ℂ)) * cv 3 1 2 + ((1 : ℂ) / (3 : ℂ)) * cv 3 2 1 + ((1 : ℂ) / (6 : ℂ)) * cv 4 1 1 := by
      linear_combination ((5 : ℂ) / (12 : ℂ)) * he6 + ((-1 : ℂ) / (6 : ℂ)) * he7 + ((1 : ℂ) / (12 : ℂ)) * he11 + ((1 : ℂ) / (12 : ℂ)) * he12 + ((1 : ℂ) / (6 : ℂ)) * he13
    have hp_1_1_3 : cv 1 1 3 = ((-5 : ℂ) / (7 : ℂ)) * cv 1 4 1 + ((13 : ℂ) / (5 : ℂ)) * cv 2 2 2 + ((-3 : ℂ) / (35 : ℂ)) * cv 2 3 1 + ((-3 : ℂ) / (35 : ℂ)) * cv 3 2 1 + ((-5 : ℂ) / (7 : ℂ)) * cv 4 1 1 := by
      linear_combination ((-74 : ℂ) / (7 : ℂ)) * he0 + ((74 : ℂ) / (7 : ℂ)) * he1 + ((29 : ℂ) / (14 : ℂ)) * he2 + ((-33 : ℂ) / (7 : ℂ)) * he3 + ((31 : ℂ) / (14 : ℂ)) * he4 + ((-34 : ℂ) / (7 : ℂ)) * he5 + ((31 : ℂ) / (14 : ℂ)) * he6 + ((-34 : ℂ) / (7 : ℂ)) * he7 + ((22 : ℂ) / (7 : ℂ)) * he8 + ((6 : ℂ) / (7 : ℂ)) * he9 + (3 : ℂ) * he10 + ((6 : ℂ) / (7 : ℂ)) * he11 + ((31 : ℂ) / (35 : ℂ)) * he12 + (3 : ℂ) * he13
    have hp_1_2_2 : cv 1 2 2 = ((7 : ℂ) / (3 : ℂ)) * cv 2 2 2 + ((-14 : ℂ) / (15 : ℂ)) * cv 3 1 2 + ((-14 : ℂ) / (15 : ℂ)) * cv 3 2 1 + ((8 : ℂ) / (15 : ℂ)) * cv 4 1 1 := by
      linear_combination (-16 : ℂ) * he0 + (16 : ℂ) * he1 + (2 : ℂ) * he2 + (-6 : ℂ) * he3 + (2 : ℂ) * he4 + (-6 : ℂ) * he5 + ((4 : ℂ) / (3 : ℂ)) * he6 + ((-16 : ℂ) / (3 : ℂ)) * he7 + (4 : ℂ) * he8 + (1 : ℂ) * he9 + (4 : ℂ) * he10 + ((2 : ℂ) / (3 : ℂ)) * he11 + ((2 : ℂ) / (3 : ℂ)) * he12 + ((56 : ℂ) / (15 : ℂ)) * he13
    have hp_1_3_1 : cv 1 3 1 = ((5 : ℂ) / (7 : ℂ)) * cv 1 4 1 + ((2 : ℂ) / (5 : ℂ)) * cv 2 2 2 + ((3 : ℂ) / (35 : ℂ)) * cv 2 3 1 + ((-1 : ℂ) / (5 : ℂ)) * cv 3 1 2 + ((-4 : ℂ) / (35 : ℂ)) * cv 3 2 1 + ((4 : ℂ) / (35 : ℂ)) * cv 4 1 1 := by
      linear_combination ((-24 : ℂ) / (7 : ℂ)) * he0 + ((24 : ℂ) / (7 : ℂ)) * he1 + ((3 : ℂ) / (7 : ℂ)) * he2 + ((-9 : ℂ) / (7 : ℂ)) * he3 + ((2 : ℂ) / (7 : ℂ)) * he4 + ((-8 : ℂ) / (7 : ℂ)) * he5 + ((2 : ℂ) / (7 : ℂ)) * he6 + ((-8 : ℂ) / (7 : ℂ)) * he7 + ((6 : ℂ) / (7 : ℂ)) * he8 + ((1 : ℂ) / (7 : ℂ)) * he9 + (1 : ℂ) * he10 + ((1 : ℂ) / (7 : ℂ)) * he11 + ((4 : ℂ) / (35 : ℂ)) * he12 + ((4 : ℂ) / (5 : ℂ)) * he13
    have hp_2_1_2 : cv 2 1 2 = ((7 : ℂ) / (15 : ℂ)) * cv 2 2 2 + ((-2 : ℂ) / (5 : ℂ)) * cv 2 3 1 + ((14 : ℂ) / (15 : ℂ)) * cv 3 1 2 + ((8 : ℂ) / (15 : ℂ)) * cv 3 2 1 + ((-8 : ℂ) / (15 : ℂ)) * cv 4 1 1 := by
      linear_combination ((2 : ℂ) / (3 : ℂ)) * he6 + ((-2 : ℂ) / (3 : ℂ)) * he7 + ((1 : ℂ) / (3 : ℂ)) * he11 + ((2 : ℂ) / (15 : ℂ)) * he12 + ((4 : ℂ) / (15 : ℂ)) * he13
    have hp_2_2_1 : cv 2 2 1 = ((1 : ℂ) / (5 : ℂ)) * cv 2 2 2 + ((2 : ℂ) / (5 : ℂ)) * cv 2 3 1 + ((2 : ℂ) / (5 : ℂ)) * cv 3 2 1 := by
      linear_combination ((1 : ℂ) / (5 : ℂ)) * he12
    have hp_3_1_1 : cv 3 1 1 = ((1 : ℂ) / (5 : ℂ)) * cv 3 1 2 + ((1 : ℂ) / (5 : ℂ)) * cv 3 2 1 + ((3 : ℂ) / (5 : ℂ)) * cv 4 1 1 := by
      linear_combination ((1 : ℂ) / (5 : ℂ)) * he13
    have hp_1_1_4 : cv 1 1 4 = (-1 : ℂ) * cv 1 4 1 + (3 : ℂ) * cv 2 2 2 + (-1 : ℂ) * cv 4 1 1 := by
      linear_combination (-10 : ℂ) * he0 + (10 : ℂ) * he1 + ((5 : ℂ) / (2 : ℂ)) * he2 + (-5 : ℂ) * he3 + ((5 : ℂ) / (2 : ℂ)) * he4 + (-5 : ℂ) * he5 + ((5 : ℂ) / (2 : ℂ)) * he6 + (-5 : ℂ) * he7 + (3 : ℂ) * he8 + (1 : ℂ) * he9 + (3 : ℂ) * he10 + (1 : ℂ) * he11 + (1 : ℂ) * he12 + (3 : ℂ) * he13
    have hp_1_2_3 : cv 1 2 3 = ((-4 : ℂ) / (7 : ℂ)) * cv 1 4 1 + ((10 : ℂ) / (3 : ℂ)) * cv 2 2 2 + ((4 : ℂ) / (7 : ℂ)) * cv 2 3 1 + ((-4 : ℂ) / (3 : ℂ)) * cv 3 1 2 + ((-37 : ℂ) / (21 : ℂ)) * cv 3 2 1 + ((16 : ℂ) / (21 : ℂ)) * cv 4 1 1 := by
      linear_combination ((-160 : ℂ) / (7 : ℂ)) * he0 + ((160 : ℂ) / (7 : ℂ)) * he1 + ((20 : ℂ) / (7 : ℂ)) * he2 + ((-60 : ℂ) / (7 : ℂ)) * he3 + ((25 : ℂ) / (7 : ℂ)) * he4 + ((-65 : ℂ) / (7 : ℂ)) * he5 + ((40 : ℂ) / (21 : ℂ)) * he6 + ((-160 : ℂ) / (21 : ℂ)) * he7 + ((40 : ℂ) / (7 : ℂ)) * he8 + ((9 : ℂ) / (7 : ℂ)) * he9 + (6 : ℂ) * he10 + ((20 : ℂ) / (21 : ℂ)) * he11 + ((23 : ℂ) / (21 : ℂ)) * he12 + ((16 : ℂ) / (3 : ℂ)) * he13
    have hp_1_3_2 : cv 1 3 2 = ((4 : ℂ) / (7 : ℂ)) * cv 1 4 1 + (2 : ℂ) * cv 2 2 2 + ((-4 : ℂ) / (7 : ℂ)) * cv 2 3 1 + (-1 : ℂ) * cv 3 1 2 + ((-4 : ℂ) / (7 : ℂ)) * cv 3 2 1 + ((4 : ℂ) / (7 : ℂ)) * cv 4 1 1 := by
      linear_combination ((-120 : ℂ) / (7 : ℂ)) * he0 + ((120 : ℂ) / (7 : ℂ)) * he1 + ((15 : ℂ) / (7 : ℂ)) * he2 + ((-45 : ℂ) / (7 : ℂ)) * he3 + ((10 : ℂ) / (7 : ℂ)) * he4 + ((-40 : ℂ) / (7 : ℂ)) * he5 + ((10 : ℂ) / (7 : ℂ)) * he6 + ((-40 : ℂ) / (7 : ℂ)) * he7 + ((30 : ℂ) / (7 : ℂ)) * he8 + ((5 : ℂ) / (7 : ℂ)) * he9 + (4 : ℂ) * he10 + ((5 : ℂ) / (7 : ℂ)) * he11 + ((4 : ℂ) / (7 : ℂ)) * he12 + (4 : ℂ) * he13
    have hp_2_1_3 : cv 2 1 3 = ((2 : ℂ) / (3 : ℂ)) * cv 2 2 2 + (-1 : ℂ) * cv 2 3 1 + ((4 : ℂ) / (3 : ℂ)) * cv 3 1 2 + ((4 : ℂ) / (3 : ℂ)) * cv 3 2 1 + ((-4 : ℂ) / (3 : ℂ)) * cv 4 1 1 := by
      linear_combination ((5 : ℂ) / (3 : ℂ)) * he6 + ((-5 : ℂ) / (3 : ℂ)) * he7 + ((1 : ℂ) / (3 : ℂ)) * he11 + ((1 : ℂ) / (3 : ℂ)) * he12 + ((2 : ℂ) / (3 : ℂ)) * he13
    apply Subtype.ext; funext x
    have hx0 := x.property.1 0; have hx1 := x.property.1 1; have hx2 := x.property.1 2
    have hsum : (x.val 0).val + (x.val 1).val + (x.val 2).val ≤ 6 := by
      simpa [Fin.sum_univ_three] using x.property.2
    have hcv_eq : c.val x = cv (x.val 0).val (x.val 1).val (x.val 2).val := by
      simp only [cv, hx0, hx1, hx2, hsum, and_self, dite_true]
      exact congrArg c.val (Subtype.ext (funext fun i => by fin_cases i <;> exact Fin.ext (by simp [mkIdx3])))
    rw [hcv_eq]
    have hx0_le : (x.val 0).val ≤ 4 := by omega
    have hx1_le : (x.val 1).val ≤ 4 := by omega
    have hx2_le : (x.val 2).val ≤ 4 := by omega
    interval_cases (x.val 0).val <;> interval_cases (x.val 1).val <;> interval_cases (x.val 2).val <;>
      first
      | omega
      | (simp only [hf0, hf1, hf2, hf3, hf4, hf5, hp_1_1_1, hp_1_1_2, hp_1_2_1, hp_2_1_1,
          hp_1_1_3, hp_1_2_2, hp_1_3_1, hp_2_1_2, hp_2_2_1, hp_3_1_1, hp_1_1_4, hp_1_2_3,
          hp_1_3_2, hp_2_1_3]; norm_num)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

private lemma m5_kernel_zero (i1 i2 i3 : ℂ) (hi1 : ∃ n : ℕ, 0 < n ∧ i1 = n)
    (hi2 : ∃ n : ℕ, 0 < n ∧ i2 = n) (hi3 : ∃ n : ℕ, 0 < n ∧ i3 = n)
    (v : Fin 5 → ℂ)
    (h0 : (8 + 2*i3 + 6*i2 + i2*i3 + i2^2) * v 0 + (4*i1 + 2*i1*i2) * v 1 + (2*i1 + i1*i3 + i1^2) * v 2 = 0)
    (h1 : (-12 - 15*i3 - 3*i3^2 - 19*i2 - 23*i2*i3 - 4*i2*i3^2 - 8*i2^2 - 9*i2^2*i3 - i2^2*i3^2 - i2^3 - i2^3*i3) * v 0 + (-5*i1 - 5*i1*i3 - 7*i1*i2 - 7*i1*i2*i3 - 2*i1*i2^2 - 2*i1*i2^2*i3) * v 1 + (-3*i1 - 4*i1*i3 - i1*i3^2 - 3*i1*i2 - 4*i1*i2*i3 - i1*i2*i3^2 - i1^2 - i1^2*i3 - i1^2*i2 - i1^2*i2*i3) * v 2 + (-3*i1 - 4*i1*i3 - i1*i3^2 - i1^2 - i1^2*i3) * v 3 = 0)
    (h2 : (-3*i2 - 4*i2*i3 - i2*i3^2 - i2^2 - i2^2*i3) * v 1 + (-3*i2 - 4*i2*i3 - i2*i3^2 - i2^2 - i2^2*i3 - 3*i1*i2 - 4*i1*i2*i3 - i1*i2*i3^2 - i1*i2^2 - i1*i2^2*i3) * v 2 + (-5*i2 - 5*i2*i3 - 7*i1*i2 - 7*i1*i2*i3 - 2*i1^2*i2 - 2*i1^2*i2*i3) * v 3 + (-12 - 15*i3 - 3*i3^2 - 19*i1 - 23*i1*i3 - 4*i1*i3^2 - 8*i1^2 - 9*i1^2*i3 - i1^2*i3^2 - i1^3 - i1^3*i3) * v 4 = 0)
    (h3 : (2*i2 + i2*i3 + i2^2) * v 2 + (4*i2 + 2*i1*i2) * v 3 + (8 + 2*i3 + 6*i1 + i1*i3 + i1^2) * v 4 = 0)
    (h4 : (48*i2 + 36*i2*i3 + 6*i2*i3^2 + 52*i2^2 + 36*i2^2*i3 + 5*i2^2*i3^2 + 18*i2^3 + 11*i2^3*i3 + i2^3*i3^2 + 2*i2^4 + i2^4*i3) * v 0 + (28*i1*i2 + 18*i1*i2*i3 + 2*i1*i2*i3^2 + 20*i1*i2^2 + 10*i1*i2^2*i3 + 4*i1*i2^3 + 2*i1*i2^3*i3) * v 1 + (16*i1*i2 + 12*i1*i2*i3 + 2*i1*i2*i3^2 + 10*i1*i2^2 + 7*i1*i2^2*i3 + i1*i2^2*i3^2 + 10*i1^2*i2 + 7*i1^2*i2*i3 + i1^2*i2*i3^2 + 4*i1^2*i2^2 + 2*i1^2*i2^2*i3) * v 2 + (28*i1*i2 + 18*i1*i2*i3 + 2*i1*i2*i3^2 + 20*i1^2*i2 + 10*i1^2*i2*i3 + 4*i1^3*i2 + 2*i1^3*i2*i3) * v 3 + (48*i1 + 36*i1*i3 + 6*i1*i3^2 + 52*i1^2 + 36*i1^2*i3 + 5*i1^2*i3^2 + 18*i1^3 + 11*i1^3*i3 + i1^3*i3^2 + 2*i1^4 + i1^4*i3) * v 4 = 0) :
    v = 0 := by
  obtain ⟨n1, hn1, rfl⟩ := hi1
  obtain ⟨n2, hn2, rfl⟩ := hi2
  obtain ⟨n3, hn3, rfl⟩ := hi3
  set a : ℂ := (n1 : ℂ)
  set b : ℂ := (n2 : ℂ)
  set c : ℂ := (n3 : ℂ)
  have ha : a ≠ 0 := by dsimp only [a]; exact_mod_cast hn1.ne'
  have hb : b ≠ 0 := by dsimp only [b]; exact_mod_cast hn2.ne'
  have hc1 : c + 1 ≠ 0 := by dsimp only [c]; exact_mod_cast (show n3 + 1 ≠ 0 by omega)
  have hc2 : c + 2 ≠ 0 := by dsimp only [c]; exact_mod_cast (show n3 + 2 ≠ 0 by omega)
  have ha2 : a + 2 ≠ 0 := by dsimp only [a]; exact_mod_cast (show n1 + 2 ≠ 0 by omega)
  have hb2 : b + 2 ≠ 0 := by dsimp only [b]; exact_mod_cast (show n2 + 2 ≠ 0 by omega)
  have hac4 : a + c + 4 ≠ 0 := by dsimp only [a, c]; exact_mod_cast (show n1 + n3 + 4 ≠ 0 by omega)
  have hbc4 : b + c + 4 ≠ 0 := by dsimp only [b, c]; exact_mod_cast (show n2 + n3 + 4 ≠ 0 by omega)
  have hab4 : a + b + 4 ≠ 0 := by dsimp only [a, b]; exact_mod_cast (show n1 + n2 + 4 ≠ 0 by omega)
  have habc4 : a + b + c + 4 ≠ 0 := by dsimp only [a, b, c]; exact_mod_cast (show n1 + n2 + n3 + 4 ≠ 0 by omega)
  have hr1 : (12 + 3*c + 19*b + 4*b*c + 8*b^2 + b^2*c + b^3) * v 0 +
      (5*a + 7*a*b + 2*a*b^2) * v 1 +
      (3*a + a*c + 3*a*b + a*b*c + a^2 + a^2*b) * v 2 +
      (3*a + a*c + a^2) * v 3 = 0 := by
    have hmul : (-(c + 1)) * ((12 + 3*c + 19*b + 4*b*c + 8*b^2 + b^2*c + b^3) * v 0 +
      (5*a + 7*a*b + 2*a*b^2) * v 1 +
      (3*a + a*c + 3*a*b + a*b*c + a^2 + a^2*b) * v 2 +
      (3*a + a*c + a^2) * v 3) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc1)
  have hr2 : (3*b + b*c + b^2) * v 1 +
      (3*b + b*c + b^2 + 3*a*b + a*b*c + a*b^2) * v 2 +
      (5*b + 7*a*b + 2*a^2*b) * v 3 +
      (12 + 3*c + 19*a + 4*a*c + 8*a^2 + a^2*c + a^3) * v 4 = 0 := by
    have hmul : (-(c + 1)) * ((3*b + b*c + b^2) * v 1 +
      (3*b + b*c + b^2 + 3*a*b + a*b*c + a*b^2) * v 2 +
      (5*b + 7*a*b + 2*a^2*b) * v 3 +
      (12 + 3*c + 19*a + 4*a*c + 8*a^2 + a^2*c + a^3) * v 4) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc1)
  have hr4 : (24*b + 6*b*c + 26*b^2 + 5*b^2*c + 9*b^3 + b^3*c + b^4) * v 0 +
      (14*a*b + 2*a*b*c + 10*a*b^2 + 2*a*b^3) * v 1 +
      (8*a*b + 2*a*b*c + 5*a*b^2 + a*b^2*c + 5*a^2*b + a^2*b*c + 2*a^2*b^2) * v 2 +
      (14*a*b + 2*a*b*c + 10*a^2*b + 2*a^3*b) * v 3 +
      (24*a + 6*a*c + 26*a^2 + 5*a^2*c + 9*a^3 + a^3*c + a^4) * v 4 = 0 := by
    have hmul : (c + 2) * ((24*b + 6*b*c + 26*b^2 + 5*b^2*c + 9*b^3 + b^3*c + b^4) * v 0 +
      (14*a*b + 2*a*b*c + 10*a*b^2 + 2*a*b^3) * v 1 +
      (8*a*b + 2*a*b*c + 5*a*b^2 + a*b^2*c + 5*a^2*b + a^2*b*c + 2*a^2*b^2) * v 2 +
      (14*a*b + 2*a*b*c + 10*a^2*b + 2*a^3*b) * v 3 +
      (24*a + 6*a*c + 26*a^2 + 5*a^2*c + 9*a^3 + a^3*c + a^4) * v 4) = 0 := by
      linear_combination h4
    exact (mul_eq_zero.mp hmul).resolve_left hc2
  have hs3 : v 1 - 2 * v 2 + v 3 = 0 := by
    have hmul : (2 * a * b * (c + 1)) * (v 1 - 2 * v 2 + v 3) = 0 := by
      linear_combination hr4 - (3*b + b^2) * h0 - (3*a + a^2) * h3
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) hc1)
  have hs1 : (-2 - 3*b - b^2) * v 1 + (-c + b - b*c + b^2 - a - a*b) * v 2 +
      (6 + 2*c + 3*b + b*c + 2*a + a*b) * v 3 = 0 := by
    have hmul : a * ((-2 - 3*b - b^2) * v 1 + (-c + b - b*c + b^2 - a - a*b) * v 2 +
      (6 + 2*c + 3*b + b*c + 2*a + a*b) * v 3) = 0 := by
      linear_combination (b + 2) * hr1 - (3 + 4*b + b^2) * h0
    exact (mul_eq_zero.mp hmul).resolve_left ha
  have hs2 : (6 + 2*c + 2*b + 3*a + a*c + a*b) * v 1 + (-c - b + a - a*c - a*b + a^2) * v 2 +
      (-2 - 3*a - a^2) * v 3 = 0 := by
    have hmul : b * ((6 + 2*c + 2*b + 3*a + a*c + a*b) * v 1 + (-c - b + a - a*c - a*b + a^2) * v 2 +
      (-2 - 3*a - a^2) * v 3) = 0 := by
      linear_combination (a + 2) * hr2 - (3 + 4*a + a^2) * h3
    exact (mul_eq_zero.mp hmul).resolve_left hb
  have he1 : (-4 - c - 5*b - b*c - b^2 - a - a*b) * v 1 +
      (12 + 3*c + 7*b + b*c + b^2 + 3*a + a*b) * v 3 = 0 := by
    linear_combination 2 * hs1 + (-c + b - b*c + b^2 - a - a*b) * hs3
  have he2 : (12 + 3*c + 3*b + 7*a + a*c + a*b + a^2) * v 1 +
      (-4 - c - b - 5*a - a*c - a*b - a^2) * v 3 = 0 := by
    linear_combination 2 * hs2 + (-c - b + a - a*c - a*b + a^2) * hs3
  have hv13 : v 1 = v 3 := by
    have hmul : ((a + b + 4) * (a + b + c + 4)) * (v 1 - v 3) = 0 := by
      linear_combination -he1 + he2
    have hsub := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hab4 habc4)
    linear_combination hsub
  have hv3 : v 3 = 0 := by
    have hmul : (2 * (a + b + c + 4)) * v 3 = 0 := by
      rw [hv13] at he1; linear_combination he1
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) habc4)
  have hv1 : v 1 = 0 := by rw [hv13, hv3]
  have hv2 : v 2 = 0 := by rw [hv1, hv3] at hs3; linear_combination (-1 / 2 : ℂ) * hs3
  have hv0 : v 0 = 0 := by
    have hmul : ((b + 2) * (b + c + 4)) * v 0 = 0 := by
      rw [hv1, hv2] at h0; linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hb2 hbc4)
  have hv4 : v 4 = 0 := by
    have hmul : ((a + 2) * (a + c + 4)) * v 4 = 0 := by
      rw [hv2, hv3] at h3; linear_combination h3
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha2 hac4)
  funext r; fin_cases r <;> assumption

private lemma restrictSol3_injective (ell : ℕ) (hell : 6 ≤ ell) :
    Function.Injective (restrictSol 3 ell) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hzero_le : ∀ x : Index 3 (ell + 1),
      (x.val 0).val + (x.val 1).val + (x.val 2).val ≤ ell → c.val x = 0 := by
    intro x hle
    exact congrFun (congrArg Subtype.val hc)
      ⟨fun i => ⟨(x.val i).val, by fin_cases i <;> dsimp <;> omega⟩,
       ⟨fun i => x.property.1 i, by simpa [Fin.sum_univ_three] using hle⟩⟩
  have hblock : ∀ (p1 p2 p3 : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
      (hp_sum : p1 + p2 + p3 = ell - 3)
      (a b d : ℕ) (habd : a + b + d = 4),
        c.val (mkIdx3 (ell := ell + 1) (p1 + a) (p2 + b) (p3 + d) (by omega) (by omega) (by omega) (by omega)) = 0 := by
    intro p1 p2 p3 hp1 hp2 hp3 hp_sum
    let i1 : ℂ := (p1 : ℂ)
    let i2 : ℂ := (p2 : ℂ)
    let i3 : ℂ := (p3 : ℂ)
    have hd0 : i3 ≠ 0 := by dsimp only [i3]; exact_mod_cast hp3.ne'
    have hd1 : i3 + 1 ≠ 0 := by dsimp only [i3]; exact_mod_cast (show p3 + 1 ≠ 0 by omega)
    have hd2 : i3 + 2 ≠ 0 := by dsimp only [i3]; exact_mod_cast (show p3 + 2 ≠ 0 by omega)
    have hd3 : i3 + 3 ≠ 0 := by dsimp only [i3]; exact_mod_cast (show p3 + 3 ≠ 0 by omega)
    let mkIdx (a b d : ℕ) (h : a + b + d = 4) : Index 3 (ell + 1) :=
      mkIdx3 (ell := ell + 1) (p1 + a) (p2 + b) (p3 + d) (by omega) (by omega) (by omega) (by omega)
    have heq : ∀ (a b d k : ℕ) (hk : 0 < k) (hs : a + b + d + k = 4),
        (i1 + a) * c.val (mkIdx (a + k) b d (by omega)) +
        (i2 + b) * c.val (mkIdx a (b + k) d (by omega)) +
        (i3 + d) * c.val (mkIdx a b (d + k) (by omega)) = 0 := by
      intro a b d k hk hs
      let x := mkIdx3 (ell := ell + 1) (p1 + a) (p2 + b) (p3 + d) (by omega) (by omega) (by omega) (by omega)
      let y : Fin 3 → Index 3 (ell + 1) :=
        ![mkIdx (a + k) b d (by omega), mkIdx a (b + k) d (by omega), mkIdx a b (d + k) (by omega)]
      have hrec := c.property x k hk y (fun i j => by fin_cases i <;> fin_cases j <;> simp [x, y, mkIdx, mkIdx3] <;> omega)
      rw [hzero_le x (by simp [x, mkIdx3]; omega), mul_zero] at hrec
      simp only [Fin.sum_univ_three, x, y, mkIdx, mkIdx3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_add] at hrec
      exact hrec.symm
    let v_0_3_1 : ℂ := c.val (mkIdx 0 3 1 (by omega))
    let v_1_2_1 : ℂ := c.val (mkIdx 1 2 1 (by omega))
    let v_2_1_1 : ℂ := c.val (mkIdx 2 1 1 (by omega))
    let v_3_0_1 : ℂ := c.val (mkIdx 3 0 1 (by omega))
    let v_0_2_2 : ℂ := c.val (mkIdx 0 2 2 (by omega))
    let v_2_0_2 : ℂ := c.val (mkIdx 2 0 2 (by omega))
    let v_1_1_2 : ℂ := c.val (mkIdx 1 1 2 (by omega))
    let v_0_1_3 : ℂ := c.val (mkIdx 0 1 3 (by omega))
    let v_1_0_3 : ℂ := c.val (mkIdx 1 0 3 (by omega))
    let v_0_0_4 : ℂ := c.val (mkIdx 0 0 4 (by omega))
    let v0 : ℂ := c.val (mkIdx 0 4 0 (by omega))
    let v1 : ℂ := c.val (mkIdx 1 3 0 (by omega))
    let v2 : ℂ := c.val (mkIdx 2 2 0 (by omega))
    let v3 : ℂ := c.val (mkIdx 3 1 0 (by omega))
    let v4 : ℂ := c.val (mkIdx 4 0 0 (by omega))
    have hv_0_3_1 : v_0_3_1 = -(((i1 + 0) * v1 + (i2 + 3) * v0) / i3) := by
      have h := heq 0 3 0 1 (by omega) (by omega)
      field_simp [hd0]; linear_combination h
    have hv_1_2_1 : v_1_2_1 = -(((i1 + 1) * v2 + (i2 + 2) * v1) / i3) := by
      have h := heq 1 2 0 1 (by omega) (by omega)
      field_simp [hd0]; linear_combination h
    have hv_2_1_1 : v_2_1_1 = -(((i1 + 2) * v3 + (i2 + 1) * v2) / i3) := by
      have h := heq 2 1 0 1 (by omega) (by omega)
      field_simp [hd0]; linear_combination h
    have hv_3_0_1 : v_3_0_1 = -(((i1 + 3) * v4 + (i2 + 0) * v3) / i3) := by
      have h := heq 3 0 0 1 (by omega) (by omega)
      field_simp [hd0]; linear_combination h
    have hv_0_2_2 : v_0_2_2 = -(((i1 + 0) * v_1_2_1 + (i2 + 2) * v_0_3_1) / (i3 + 1)) := by
      have h := heq 0 2 1 1 (by omega) (by omega)
      field_simp [hd1]; linear_combination h
    have hv_2_0_2 : v_2_0_2 = -(((i1 + 2) * v_3_0_1 + (i2 + 0) * v_2_1_1) / (i3 + 1)) := by
      have h := heq 2 0 1 1 (by omega) (by omega)
      field_simp [hd1]; linear_combination h
    have hv_1_1_2 : v_1_1_2 = -(((i1 + 1) * v3 + (i2 + 1) * v1) / i3) := by
      have h := heq 1 1 0 2 (by omega) (by omega)
      field_simp [hd0]; linear_combination h
    have hv_0_1_3 : v_0_1_3 = -(((i1 + 0) * v_1_1_2 + (i2 + 1) * v_0_2_2) / (i3 + 2)) := by
      have h := heq 0 1 2 1 (by omega) (by omega)
      field_simp [hd2]; linear_combination h
    have hv_1_0_3 : v_1_0_3 = -(((i1 + 1) * v_2_0_2 + (i2 + 0) * v_1_1_2) / (i3 + 2)) := by
      have h := heq 1 0 2 1 (by omega) (by omega)
      field_simp [hd2]; linear_combination h
    have hv_0_0_4 : v_0_0_4 = -(((i1 + 0) * v_1_0_3 + (i2 + 0) * v_0_1_3) / (i3 + 3)) := by
      have h := heq 0 0 3 1 (by omega) (by omega)
      field_simp [hd3]; linear_combination h
    have hrow0 : (8 + 2*i3 + 6*i2 + i2*i3 + i2^2) * v0 + (4*i1 + 2*i1*i2) * v1 + (2*i1 + i1*i3 + i1^2) * v2 = 0 := by
      have hbase : (i1 + 0) * v2 + (i2 + 2) * v0 + (i3 + 0) * v_0_2_2 = 0 := by
        have h := heq 0 2 0 2 (by omega) (by omega); push_cast at h; exact h
      have hmul : (i3 * (i3 + 1)) * ((i1 + 0) * v2 + (i2 + 2) * v0 + (i3 + 0) * v_0_2_2) = 0 := by
        rw [hbase, mul_zero]
      simp only [hv_0_0_4, hv_0_1_3, hv_1_0_3, hv_0_2_2, hv_1_1_2, hv_2_0_2, hv_0_3_1, hv_1_2_1, hv_2_1_1, hv_3_0_1] at hmul
      have hred : i3 * ((8 + 2*i3 + 6*i2 + i2*i3 + i2^2) * v0 + (4*i1 + 2*i1*i2) * v1 + (2*i1 + i1*i3 + i1^2) * v2) = 0 := by
        field_simp [hd0, hd1, hd2, hd3] at hmul
        linear_combination hmul
      exact (mul_eq_zero.mp hred).resolve_left hd0
    have hrow1 : (-12 - 15*i3 - 3*i3^2 - 19*i2 - 23*i2*i3 - 4*i2*i3^2 - 8*i2^2 - 9*i2^2*i3 - i2^2*i3^2 - i2^3 - i2^3*i3) * v0 + (-5*i1 - 5*i1*i3 - 7*i1*i2 - 7*i1*i2*i3 - 2*i1*i2^2 - 2*i1*i2^2*i3) * v1 + (-3*i1 - 4*i1*i3 - i1*i3^2 - 3*i1*i2 - 4*i1*i2*i3 - i1*i2*i3^2 - i1^2 - i1^2*i3 - i1^2*i2 - i1^2*i2*i3) * v2 + (-3*i1 - 4*i1*i3 - i1*i3^2 - i1^2 - i1^2*i3) * v3 = 0 := by
      have hbase : (i1 + 0) * v_2_1_1 + (i2 + 1) * v_0_3_1 + (i3 + 1) * v_0_1_3 = 0 := by
        have h := heq 0 1 1 2 (by omega) (by omega); push_cast at h; exact h
      have hmul : (i3 * (i3 + 1) * (i3 + 2)) * ((i1 + 0) * v_2_1_1 + (i2 + 1) * v_0_3_1 + (i3 + 1) * v_0_1_3) = 0 := by
        rw [hbase, mul_zero]
      simp only [hv_0_0_4, hv_0_1_3, hv_1_0_3, hv_0_2_2, hv_1_1_2, hv_2_0_2, hv_0_3_1, hv_1_2_1, hv_2_1_1, hv_3_0_1] at hmul
      field_simp [hd0, hd1, hd2, hd3] at hmul
      linear_combination hmul
    have hrow2 : (-3*i2 - 4*i2*i3 - i2*i3^2 - i2^2 - i2^2*i3) * v1 + (-3*i2 - 4*i2*i3 - i2*i3^2 - i2^2 - i2^2*i3 - 3*i1*i2 - 4*i1*i2*i3 - i1*i2*i3^2 - i1*i2^2 - i1*i2^2*i3) * v2 + (-5*i2 - 5*i2*i3 - 7*i1*i2 - 7*i1*i2*i3 - 2*i1^2*i2 - 2*i1^2*i2*i3) * v3 + (-12 - 15*i3 - 3*i3^2 - 19*i1 - 23*i1*i3 - 4*i1*i3^2 - 8*i1^2 - 9*i1^2*i3 - i1^2*i3^2 - i1^3 - i1^3*i3) * v4 = 0 := by
      have hbase : (i1 + 1) * v_3_0_1 + (i2 + 0) * v_1_2_1 + (i3 + 1) * v_1_0_3 = 0 := by
        have h := heq 1 0 1 2 (by omega) (by omega); push_cast at h; exact h
      have hmul : (i3 * (i3 + 1) * (i3 + 2)) * ((i1 + 1) * v_3_0_1 + (i2 + 0) * v_1_2_1 + (i3 + 1) * v_1_0_3) = 0 := by
        rw [hbase, mul_zero]
      simp only [hv_0_0_4, hv_0_1_3, hv_1_0_3, hv_0_2_2, hv_1_1_2, hv_2_0_2, hv_0_3_1, hv_1_2_1, hv_2_1_1, hv_3_0_1] at hmul
      field_simp [hd0, hd1, hd2, hd3] at hmul
      linear_combination hmul
    have hrow3 : (2*i2 + i2*i3 + i2^2) * v2 + (4*i2 + 2*i1*i2) * v3 + (8 + 2*i3 + 6*i1 + i1*i3 + i1^2) * v4 = 0 := by
      have hbase : (i1 + 2) * v4 + (i2 + 0) * v2 + (i3 + 0) * v_2_0_2 = 0 := by
        have h := heq 2 0 0 2 (by omega) (by omega); push_cast at h; exact h
      have hmul : (i3 * (i3 + 1)) * ((i1 + 2) * v4 + (i2 + 0) * v2 + (i3 + 0) * v_2_0_2) = 0 := by
        rw [hbase, mul_zero]
      simp only [hv_0_0_4, hv_0_1_3, hv_1_0_3, hv_0_2_2, hv_1_1_2, hv_2_0_2, hv_0_3_1, hv_1_2_1, hv_2_1_1, hv_3_0_1] at hmul
      have hred : i3 * ((2*i2 + i2*i3 + i2^2) * v2 + (4*i2 + 2*i1*i2) * v3 + (8 + 2*i3 + 6*i1 + i1*i3 + i1^2) * v4) = 0 := by
        field_simp [hd0, hd1, hd2, hd3] at hmul
        linear_combination hmul
      exact (mul_eq_zero.mp hred).resolve_left hd0
    have hrow4 : (48*i2 + 36*i2*i3 + 6*i2*i3^2 + 52*i2^2 + 36*i2^2*i3 + 5*i2^2*i3^2 + 18*i2^3 + 11*i2^3*i3 + i2^3*i3^2 + 2*i2^4 + i2^4*i3) * v0 + (28*i1*i2 + 18*i1*i2*i3 + 2*i1*i2*i3^2 + 20*i1*i2^2 + 10*i1*i2^2*i3 + 4*i1*i2^3 + 2*i1*i2^3*i3) * v1 + (16*i1*i2 + 12*i1*i2*i3 + 2*i1*i2*i3^2 + 10*i1*i2^2 + 7*i1*i2^2*i3 + i1*i2^2*i3^2 + 10*i1^2*i2 + 7*i1^2*i2*i3 + i1^2*i2*i3^2 + 4*i1^2*i2^2 + 2*i1^2*i2^2*i3) * v2 + (28*i1*i2 + 18*i1*i2*i3 + 2*i1*i2*i3^2 + 20*i1^2*i2 + 10*i1^2*i2*i3 + 4*i1^3*i2 + 2*i1^3*i2*i3) * v3 + (48*i1 + 36*i1*i3 + 6*i1*i3^2 + 52*i1^2 + 36*i1^2*i3 + 5*i1^2*i3^2 + 18*i1^3 + 11*i1^3*i3 + i1^3*i3^2 + 2*i1^4 + i1^4*i3) * v4 = 0 := by
      have hbase : (i1 + 0) * v_2_0_2 + (i2 + 0) * v_0_2_2 + (i3 + 2) * v_0_0_4 = 0 := by
        have h := heq 0 0 2 2 (by omega) (by omega); push_cast at h; exact h
      have hmul : (i3 * (i3 + 1) * (i3 + 2) * (i3 + 3)) * ((i1 + 0) * v_2_0_2 + (i2 + 0) * v_0_2_2 + (i3 + 2) * v_0_0_4) = 0 := by
        rw [hbase, mul_zero]
      simp only [hv_0_0_4, hv_0_1_3, hv_1_0_3, hv_0_2_2, hv_1_1_2, hv_2_0_2, hv_0_3_1, hv_1_2_1, hv_2_1_1, hv_3_0_1] at hmul
      field_simp [hd0, hd1, hd2, hd3] at hmul
      linear_combination hmul
    have hv_vec : (![v0, v1, v2, v3, v4] : Fin 5 → ℂ) = 0 :=
      m5_kernel_zero i1 i2 i3 ⟨p1, hp1, rfl⟩ ⟨p2, hp2, rfl⟩ ⟨p3, hp3, rfl⟩ ![v0, v1, v2, v3, v4]
        (by simpa using hrow0) (by simpa using hrow1) (by simpa using hrow2)
        (by simpa using hrow3) (by simpa using hrow4)
    have hv0z : v0 = 0 := congrFun hv_vec 0
    have hv1z : v1 = 0 := congrFun hv_vec 1
    have hv2z : v2 = 0 := congrFun hv_vec 2
    have hv3z : v3 = 0 := congrFun hv_vec 3
    have hv4z : v4 = 0 := congrFun hv_vec 4
    have hv_031 : v_0_3_1 = 0 := by simp [hv_0_3_1, hv0z, hv1z]
    have hv_121 : v_1_2_1 = 0 := by simp [hv_1_2_1, hv1z, hv2z]
    have hv_211 : v_2_1_1 = 0 := by simp [hv_2_1_1, hv2z, hv3z]
    have hv_301 : v_3_0_1 = 0 := by simp [hv_3_0_1, hv3z, hv4z]
    have hv_022 : v_0_2_2 = 0 := by simp [hv_0_2_2, hv_031, hv_121]
    have hv_202 : v_2_0_2 = 0 := by simp [hv_2_0_2, hv_211, hv_301]
    have hv_112 : v_1_1_2 = 0 := by simp [hv_1_1_2, hv1z, hv3z]
    have hv_013 : v_0_1_3 = 0 := by simp [hv_0_1_3, hv_022, hv_112]
    have hv_103 : v_1_0_3 = 0 := by simp [hv_1_0_3, hv_112, hv_202]
    have hv_004 : v_0_0_4 = 0 := by simp [hv_0_0_4, hv_013, hv_103]
    intro a b d habd
    have ha_le : a ≤ 4 := by omega
    have hb_le : b ≤ 4 := by omega
    have hd_le : d ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases d <;> first
      | omega
      | exact hv0z | exact hv1z | exact hv2z | exact hv3z | exact hv4z
      | exact hv_031 | exact hv_121 | exact hv_211 | exact hv_301
      | exact hv_022 | exact hv_202 | exact hv_112
      | exact hv_013 | exact hv_103 | exact hv_004
  apply Subtype.ext; funext x
  have hx0 := x.property.1 0; have hx1 := x.property.1 1; have hx2 := x.property.1 2
  have hsum : (x.val 0).val + (x.val 1).val + (x.val 2).val ≤ ell + 1 := by
    simpa [Fin.sum_univ_three] using x.property.2
  by_cases hle : (x.val 0).val + (x.val 1).val + (x.val 2).val ≤ ell
  · exact hzero_le x hle
  · have hdeg : (x.val 0).val + (x.val 1).val + (x.val 2).val = ell + 1 := by omega
    let a := min 4 ((x.val 0).val - 1)
    let b := min (4 - a) ((x.val 1).val - 1)
    let d := 4 - a - b
    have hbd : a + b + d = 4 := by omega
    have hda : d ≤ (x.val 2).val - 1 := by omega
    have hres := hblock ((x.val 0).val - a) ((x.val 1).val - b) ((x.val 2).val - d)
      (by omega) (by omega) (by omega) (by omega) a b d hbd
    refine Eq.trans (congrArg c.val (Subtype.ext (funext fun i => ?_))) hres
    fin_cases i
    · exact Fin.ext (by change (x.val 0).val = (x.val 0).val - a + a; omega)
    · exact Fin.ext (by change (x.val 1).val = (x.val 1).val - b + b; omega)
    · exact Fin.ext (by change (x.val 2).val = (x.val 2).val - d + d; omega)

private lemma finrank_sol3 (ell : ℕ) (hell : 6 ≤ ell) :
    Module.finrank ℂ (solutionSpace 3 ell) = (3 : ℕ).factorial := by
  have hle_all : ∀ d : ℕ, Module.finrank ℂ (solutionSpace 3 (6 + d)) ≤ 6 := by
    intro d
    induction d with
    | zero => exact finrank_sol3_6
    | succ m ih =>
      exact (finrank_le_of_restrict_injective (restrictSol3_injective (6 + m) (by omega))).trans ih
  have hle : Module.finrank ℂ (solutionSpace 3 ell) ≤ 6 := by
    have := hle_all (ell - 6)
    rwa [show 6 + (ell - 6) = ell by omega] at this
  have hge := finrank_sol3_ge ell hell
  have : (3 : ℕ).factorial = 6 := by norm_num
  omega

/-! ### Part 4: Sanity check on strict bound `solutionSpaceStrict 2 3` -/

private lemma finrank_strict2_3 :
    Module.finrank ℂ (solutionSpaceStrict 2 3) = 1 ∧
      Module.finrank ℂ (solutionSpaceStrict 2 3) ≠ (2 : ℕ).factorial := by
  have hcard : Fintype.card (IndexStrict 2 3) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨![⟨1, by omega⟩, ⟨1, by omega⟩],
      ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩⟩, ?_⟩
    rintro ⟨x, hpos, hlt⟩
    have h0 := hpos 0; have h1 := hpos 1
    have hs : (x 0).val + (x 1).val < 3 := by simpa [Fin.sum_univ_two] using hlt
    apply Subtype.ext; funext i
    fin_cases i <;> exact Fin.ext (by simp; omega)
  have htop : solutionSpaceStrict 2 3 = ⊤ := by
    ext c; simp only [Submodule.mem_top, iff_true]
    intro x k hk y hy
    have h0 := (y 0).property.1 0; have h1 := (y 0).property.1 1
    have hs := (y 0).property.2
    simp only [Fin.sum_univ_two] at hs
    have hy0 := hy 0 0; have hy1 := hy 0 1
    have hx0 := x.property.1 0; have hx1 := x.property.1 1
    simp at hy0 hy1; omega
  have hdim : Module.finrank ℂ (solutionSpaceStrict 2 3) = 1 := by
    rw [htop, finrank_top, Module.finrank_pi, hcard]
  exact ⟨hdim, by rw [hdim]; norm_num⟩

end OMA261130506

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30506_c2.main := by
  open OMA.S_arxiv_2611_30506_c2 OMA261130506 in
  exact ⟨cSigma_mem, finrank_sol2, finrank_sol3, finrank_strict2_3⟩
