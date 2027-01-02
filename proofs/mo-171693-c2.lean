import OMAStatements.S_mo_171693_c2

namespace OMA.P_mo_171693_c2

open OMA.S_mo_171693_c2
open scoped Matrix

/-! ### Part 1: Dimension 1, order 0, order 1, dimension 0, order 2 -/

private lemma hasCube_zero (n : ℕ) : HasCube n 0 := by
  refine ⟨id, Function.bijective_id, ?_⟩
  intro i x y hxy
  exact Fin.elim0 (x i)

private lemma hasCube_one (n : ℕ) : HasCube n 1 := by
  refine ⟨id, Function.bijective_id, ?_⟩
  intro i x y hxy
  exact (hxy (Subsingleton.elim (x i) (y i))).elim

private lemma hasCube_dim_zero (k : ℕ) : HasCube 0 k := by
  refine ⟨id, Function.bijective_id, ?_⟩
  intro i
  exact Fin.elim0 i

lemma hasCube_dim_one (k : ℕ) : HasCube 1 k := by
  refine ⟨id, Function.bijective_id, ?_⟩
  intro i x y hxy _ c
  have hi : i = 0 := Subsingleton.elim i 0
  have hc : c = 0 := Subsingleton.elim c 0
  subst hi; subst hc
  exact hxy

lemma not_hasCube_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : ¬ HasCube n 2 := by
  rintro ⟨f, hf, hL⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let x0 : Fin n → Fin 2 := fun _ => 0
  let e0 : Fin n → Fin 2 := Function.update x0 i0 1
  let e1 : Fin n → Fin 2 := Function.update x0 i1 1
  have he0_eq : ∀ c : Fin n, f e0 c ≠ f x0 c := by
    apply hL i0 e0 x0
    · simp [e0, x0]
    · intro j hj; simp [e0, hj]
  have he1_eq : ∀ c : Fin n, f e1 c ≠ f x0 c := by
    apply hL i1 e1 x0
    · simp [e1, x0]
    · intro j hj; simp [e1, hj]
  have hfe : f e0 = f e1 := by
    funext c
    have h0 := he0_eq c
    have h1 := he1_eq c
    omega
  have he : e0 = e1 := hf.1 hfe
  have hval := congrFun he i0
  simp [e0, e1, x0, h01] at hval

lemma hasCube_order_two_iff (n : ℕ) : HasCube n 2 ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    exact not_hasCube_two_of_two_le (by omega) h
  · intro hn
    match n with
    | 0 => exact hasCube_dim_zero 2
    | 1 => exact hasCube_dim_one 2

/-! ### Part 2: MacNeish product closure -/

lemma hasCube_mul (n k₁ k₂ : ℕ) (h₁ : HasCube n k₁) (h₂ : HasCube n k₂) :
    HasCube n (k₁ * k₂) := by
  rcases h₁ with ⟨f₁, hf₁, hL₁⟩
  rcases h₂ with ⟨f₂, hf₂, hL₂⟩
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  let split : (Fin n → Fin (k₁ * k₂)) ≃ (Fin n → Fin k₁) × (Fin n → Fin k₂) :=
    { toFun := fun x => (fun i => (e.symm (x i)).1, fun i => (e.symm (x i)).2)
      invFun := fun p i => e (p.1 i, p.2 i)
      left_inv := fun x => by funext i; exact e.apply_symm_apply (x i)
      right_inv := fun p => by
        ext i <;> simp }
  refine ⟨fun x => split.symm (f₁ (split x).1, f₂ (split x).2), ?_, ?_⟩
  · exact split.symm.bijective.comp ((hf₁.prodMap hf₂).comp split.bijective)
  · intro i x y hxy hsame c hc
    have hne : e.symm (x i) ≠ e.symm (y i) := fun h => hxy (e.symm.injective h)
    have hcases : (split x).1 i ≠ (split y).1 i ∨ (split x).2 i ≠ (split y).2 i := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext hall.1 hall.2)
    have hpair := e.injective hc
    rcases hcases with h1 | h2
    · have hne1 := hL₁ i (split x).1 (split y).1 h1 (fun j hj => by simp [split, hsame j hj]) c
      exact hne1 (congrArg Prod.fst hpair)
    · have hne2 := hL₂ i (split x).2 (split y).2 h2 (fun j hj => by simp [split, hsame j hj]) c
      exact hne2 (congrArg Prod.snd hpair)

/-! ### Part 3: Prime-power construction and all k % 4 ≠ 2 -/

private lemma hasCube_field {n : ℕ} (K : Type*) [Field K] [Fintype K]
    (hK : 3 ≤ Fintype.card K) : HasCube n (Fintype.card K) := by
  cases n with
  | zero => exact hasCube_dim_zero _
  | succ m =>
    classical
    have hcard : 2 < (Finset.univ : Finset K).card := by
      rw [Finset.card_univ]; omega
    have hne : (((Finset.univ : Finset K).erase 0).erase (-1)).Nonempty := by
      have h1 : 1 < ((Finset.univ : Finset K).erase 0).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K))]
        omega
      have h2 : 0 < (((Finset.univ : Finset K).erase 0).erase (-1)).card := by
        by_cases hm : (-1 : K) ∈ (Finset.univ : Finset K).erase 0
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      exact Finset.card_pos.mp h2
    rcases hne with ⟨α, hα⟩
    have hα_neg1 : α ≠ -1 := (Finset.mem_erase.mp hα).1
    have hα_zero : α ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hα).2).1
    have h1α : (1 : K) + α ≠ 0 := by
      intro h
      apply hα_neg1
      exact eq_neg_of_add_eq_zero_right h
    let T : (Fin (m + 1) → K) → (Fin (m + 1) → K) :=
      fun x => Fin.cases (∑ j : Fin (m + 1), x j) (fun i => (∑ j : Fin (m + 1), x j) + α * x i.succ)
    let S : (Fin (m + 1) → K) → (Fin (m + 1) → K) :=
      fun y => Fin.cases (y 0 - ∑ i : Fin m, α⁻¹ * (y i.succ - y 0))
        (fun i => α⁻¹ * (y i.succ - y 0))
    have hST : Function.LeftInverse S T := by
      intro x
      funext r
      refine Fin.cases ?_ ?_ r
      · simp only [S, T, Fin.cases_zero, Fin.cases_succ, add_sub_cancel_left]
        have hsum : (∑ i : Fin m, α⁻¹ * (α * x i.succ)) = ∑ i : Fin m, x i.succ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, inv_mul_cancel₀ hα_zero, one_mul]
        rw [hsum, Fin.sum_univ_succ]
        ring
      · intro i
        simp only [S, T, Fin.cases_zero, Fin.cases_succ, add_sub_cancel_left]
        rw [← mul_assoc, inv_mul_cancel₀ hα_zero, one_mul]
    have hTS : Function.RightInverse S T := by
      intro y
      have hsumS : ∑ j : Fin (m + 1), S y j = y 0 := by
        rw [Fin.sum_univ_succ]
        simp only [S, Fin.cases_zero, Fin.cases_succ]
        ring
      funext r
      refine Fin.cases ?_ ?_ r
      · simp only [T, Fin.cases_zero, hsumS]
      · intro i
        simp only [T, S, Fin.cases_succ, hsumS]
        rw [← mul_assoc, mul_inv_cancel₀ hα_zero, one_mul]
        ring
    let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
    let liftE : (Fin (m + 1) → Fin (Fintype.card K)) ≃ (Fin (m + 1) → K) :=
      Equiv.arrowCongr (Equiv.refl _) e.symm
    refine ⟨fun x => liftE.symm (T (liftE x)), ?_, ?_⟩
    · exact liftE.symm.bijective.comp ((Function.bijective_iff_has_inverse.mpr ⟨S, hST, hTS⟩).comp
        liftE.bijective)
    · intro i x y hxy hsame c hc
      have hTc : T (liftE x) c = T (liftE y) c := e.injective hc
      have hdiff : liftE x i ≠ liftE y i := fun h => hxy (e.symm.injective h)
      have hsum_eq : (∑ j : Fin (m + 1), liftE x j) - ∑ j : Fin (m + 1), liftE y j =
          liftE x i - liftE y i := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          have : liftE x j = liftE y j := by simp [liftE, hsame j hji]
          simp [this]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      refine Fin.cases ?_ ?_ c hTc
      · intro h0
        simp only [T, Fin.cases_zero] at h0
        have : liftE x i - liftE y i = 0 := by rw [← hsum_eq, h0, sub_self]
        exact hdiff (sub_eq_zero.mp this)
      · intro r hr
        simp only [T, Fin.cases_succ] at hr
        by_cases hri : r.succ = i
        · subst hri
          have : ((∑ j, liftE x j) - ∑ j, liftE y j) + α * (liftE x r.succ - liftE y r.succ) = 0 := by
            linear_combination hr
          rw [hsum_eq] at this
          have : (1 + α) * (liftE x r.succ - liftE y r.succ) = 0 := by linear_combination this
          exact hdiff (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1α))
        · have hsame_r : liftE x r.succ = liftE y r.succ := by simp [liftE, hsame r.succ hri]
          rw [hsame_r] at hr
          have : (∑ j, liftE x j) - ∑ j, liftE y j = 0 := by linear_combination hr
          rw [hsum_eq] at this
          exact hdiff (sub_eq_zero.mp this)

lemma hasCube_primePow (n q : ℕ) (hq : IsPrimePow q) (h3 : 3 ≤ q) : HasCube n q := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, e, hp, he, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero e := ⟨Nat.pos_iff_ne_zero.mp he⟩
  let : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  have hcard : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p e he.ne'
  rw [← hcard]
  exact hasCube_field (GaloisField p e) (by omega)

lemma hasCube_not_two_mod_four (n k : ℕ) (hk : k % 4 ≠ 2) : HasCube n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact hasCube_zero n
    | 1 => exact hasCube_one n
    | k' + 2 =>
      let kk := k' + 2
      have hkk_ge : 2 ≤ kk := by omega
      have hkk_ne : kk ≠ 0 := by omega
      let p := kk.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let e := kk.factorization p
      have he_pos : 0 < e := hp.factorization_pos_of_dvd hkk_ne (Nat.minFac_dvd kk)
      let q := p ^ e
      let m := kk / q
      have hq_dvd : q ∣ kk := Nat.ordProj_dvd kk p
      have hqm : q * m = kk := Nat.mul_div_cancel' hq_dvd
      have hq_pp : IsPrimePow q := hp.isPrimePow.pow he_pos.ne'
      have hq_ge2 : 2 ≤ q := by
        have hp2 : 2 ≤ p := hp.two_le
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
      have hkk_eq : kk = k' + 2 := rfl
      have hm_lt : m < kk := by
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [this, mul_zero] at hqm
          have h2 : 2 ≤ 0 := by rw [← hqm] at hkk_ge; exact hkk_ge
          exact Nat.not_succ_le_zero 1 h2
        nlinarith
      have hq_ge3_and_m : 3 ≤ q ∧ m % 4 ≠ 2 := by
        by_cases hp2 : p = 2
        · have he_ge2 : 2 ≤ e := by
            by_contra he1
            have he_eq : e = 1 := by omega
            have hnot2 : ¬ 2 ∣ m := by
              intro h2m
              have h4 : p ^ 2 ∣ kk := by
                rw [hp2, ← hqm, show q = 2 ^ 1 by simp [q, hp2, he_eq]]
                rcases h2m with ⟨t, ht⟩
                exact ⟨t, by rw [ht]; ring⟩
              have := (hp.pow_dvd_iff_le_factorization hkk_ne).mp h4
              omega
            have hmod : kk % 4 = 2 := by
              have hq2 : q = 2 := by simp [q, hp2, he_eq]
              rw [← hqm, hq2]; omega
            exact hk (by rwa [← hkk_eq])
          refine ⟨?_, ?_⟩
          · calc 3 ≤ 4 := by omega
              _ = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he_ge2
              _ = q := by simp [q, hp2]
          · have hnot2 : ¬ 2 ∣ m := by
              intro h2m
              have hdiv : p ^ (e + 1) ∣ kk := by
                rw [← hqm, show q = p ^ e from rfl, pow_succ, hp2]
                exact Nat.mul_dvd_mul_left _ h2m
              have := (hp.pow_dvd_iff_le_factorization hkk_ne).mp hdiv
              omega
            omega
        · have hp3 : 3 ≤ p := by
            have := hp.two_le; omega
          refine ⟨?_, ?_⟩
          · calc 3 ≤ p := hp3
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
          · have hq_odd : q % 2 = 1 := by
              have hp_odd : p % 2 = 1 := by
                have := hp.eq_two_or_odd; omega
              rw [show q = p ^ e from rfl]
              clear he_pos hq_dvd hqm hq_pp hq_ge2 hm_lt
              induction e with
              | zero => simp
              | succ r ihr => rw [pow_succ, Nat.mul_mod, ihr, hp_odd]
            intro hm2
            apply hk
            rw [← hkk_eq, ← hqm]
            have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
            rcases hq4 with h1 | h3
            · have : (q * m) % 4 = 2 := by rw [Nat.mul_mod, h1, hm2]
              omega
            · have : (q * m) % 4 = 2 := by rw [Nat.mul_mod, h3, hm2]
              omega
      rw [← hkk_eq, ← hqm]
      exact hasCube_mul n q m (hasCube_primePow n q hq_pp hq_ge3_and_m.1)
        (ih m hm_lt hq_ge3_and_m.2)

/-! ### Part 4: Parker's Graeco-Latin square of order 10 -/

private def p1Rows : List (List Nat) :=
  [[0, 2, 1, 5, 7, 8, 9, 3, 4, 6],
   [9, 1, 3, 2, 6, 7, 8, 4, 5, 0],
   [8, 9, 2, 4, 3, 0, 7, 5, 6, 1],
   [7, 8, 9, 3, 5, 4, 1, 6, 0, 2],
   [2, 7, 8, 9, 4, 6, 5, 0, 1, 3],
   [6, 3, 7, 8, 9, 5, 0, 1, 2, 4],
   [1, 0, 4, 7, 8, 9, 6, 2, 3, 5],
   [3, 4, 5, 6, 0, 1, 2, 7, 8, 9],
   [4, 5, 6, 0, 1, 2, 3, 8, 9, 7],
   [5, 6, 0, 1, 2, 3, 4, 9, 7, 8]]

private def p2Rows : List (List Nat) :=
  [[0, 7, 8, 9, 1, 3, 5, 4, 6, 2],
   [6, 1, 7, 8, 9, 2, 4, 5, 0, 3],
   [5, 0, 2, 7, 8, 9, 3, 6, 1, 4],
   [4, 6, 1, 3, 7, 8, 9, 0, 2, 5],
   [9, 5, 0, 2, 4, 7, 8, 1, 3, 6],
   [8, 9, 6, 1, 3, 5, 7, 2, 4, 0],
   [7, 8, 9, 0, 2, 4, 6, 3, 5, 1],
   [1, 2, 3, 4, 5, 6, 0, 7, 9, 8],
   [3, 4, 5, 6, 0, 1, 2, 8, 7, 9],
   [2, 3, 4, 5, 6, 0, 1, 9, 8, 7]]

private def p1 (r c : Fin 10) : Fin 10 :=
  ⟨((p1Rows.getD r.val []).getD c.val 0) % 10, Nat.mod_lt _ (by omega)⟩

private def p2 (r c : Fin 10) : Fin 10 :=
  ⟨((p2Rows.getD r.val []).getD c.val 0) % 10, Nat.mod_lt _ (by omega)⟩

private def allDistinctAux (f : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, mask =>
    let v := f k
    if mask.testBit v then false else allDistinctAux f k (mask ||| (1 <<< v))

private lemma allDistinctAux_not_mem (f : Nat → Nat) :
    ∀ k mask, allDistinctAux f k mask = true →
      ∀ i, i < k → mask.testBit (f i) = false
  | 0, _, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | k + 1, mask, h, i, hi => by
    unfold allDistinctAux at h
    dsimp only at h
    split at h
    · cases h
    rename_i hbit
    by_cases hik : i = k
    · subst hik
      cases ht : mask.testBit (f i)
      · rfl
      · exact (hbit ht).elim
    · have hm := allDistinctAux_not_mem f k (mask ||| (1 <<< f k)) h i (by omega)
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at hm
      exact hm.1

private lemma allDistinctAux_inj (f : Nat → Nat) :
    ∀ k mask, allDistinctAux f k mask = true →
      ∀ a b, a < k → b < k → f a = f b → a = b
  | 0, _, _, _, _, ha, _, _ => (Nat.not_lt_zero _ ha).elim
  | k + 1, mask, h, a, b, ha, hb, hab => by
    unfold allDistinctAux at h
    dsimp only at h
    split at h
    · cases h
    by_cases hak : a = k
    · by_cases hbk : b = k
      · exact hak.trans hbk.symm
      · exfalso
        have hm := allDistinctAux_not_mem f k (mask ||| (1 <<< f k)) h b (by omega)
        rw [← hab, hak, Nat.testBit_or, Bool.or_eq_false_iff] at hm
        have h1 : (1 <<< f k).testBit (f k) = true := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
        rw [h1] at hm
        cases hm.2
    · by_cases hbk : b = k
      · exfalso
        have hm := allDistinctAux_not_mem f k (mask ||| (1 <<< f k)) h a (by omega)
        rw [hab, hbk, Nat.testBit_or, Bool.or_eq_false_iff] at hm
        have h1 : (1 <<< f k).testBit (f k) = true := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]
        rw [h1] at hm
        cases hm.2
      · exact allDistinctAux_inj f k (mask ||| (1 <<< f k)) h a b (by omega) (by omega) hab

private def parker1Nat (r c : Nat) : Nat := ((p1Rows.getD r []).getD c 0) % 10
private def parker2Nat (r c : Nat) : Nat := ((p2Rows.getD r []).getD c 0) % 10

private def checkParker : Bool :=
  allDistinctAux (fun k => parker1Nat (k / 10) (k % 10) * 10 + parker2Nat (k / 10) (k % 10)) 100 0 &&
  (List.range 10).all (fun r => allDistinctAux (fun c => parker1Nat r c) 10 0) &&
  (List.range 10).all (fun c => allDistinctAux (fun r => parker1Nat r c) 10 0) &&
  (List.range 10).all (fun r => allDistinctAux (fun c => parker2Nat r c) 10 0) &&
  (List.range 10).all (fun c => allDistinctAux (fun r => parker2Nat r c) 10 0)

private lemma checkParker_eq : checkParker = true := by decide

lemma hasCube_two_ten : HasCube 2 10 := by
  have hcp := checkParker_eq
  unfold checkParker at hcp
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcp
  rcases hcp with ⟨⟨⟨⟨hpair, hr1⟩, hc1⟩, hr2⟩, hc2⟩
  let f : (Fin 2 → Fin 10) → (Fin 2 → Fin 10) :=
    fun x => ![p1 (x 0) (x 1), p2 (x 0) (x 1)]
  refine ⟨f, ?_, ?_⟩
  · refine (Finite.injective_iff_bijective).mp ?_
    intro x y hxy
    have h0 : parker1Nat (x 0).val (x 1).val = parker1Nat (y 0).val (y 1).val := by
      exact congrArg Fin.val (congrFun hxy 0)
    have h1 : parker2Nat (x 0).val (x 1).val = parker2Nat (y 0).val (y 1).val := by
      exact congrArg Fin.val (congrFun hxy 1)
    have hx0lt := (x 0).isLt; have hx1lt := (x 1).isLt
    have hy0lt := (y 0).isLt; have hy1lt := (y 1).isLt
    let kx := (x 0).val * 10 + (x 1).val
    let ky := (y 0).val * 10 + (y 1).val
    have hkx : kx < 100 := by omega
    have hky : ky < 100 := by omega
    have heq : parker1Nat (kx / 10) (kx % 10) * 10 + parker2Nat (kx / 10) (kx % 10) =
        parker1Nat (ky / 10) (ky % 10) * 10 + parker2Nat (ky / 10) (ky % 10) := by
      have hx0 : kx / 10 = (x 0).val := by omega
      have hx1 : kx % 10 = (x 1).val := by omega
      have hy0 : ky / 10 = (y 0).val := by omega
      have hy1 : ky % 10 = (y 1).val := by omega
      rw [hx0, hx1, hy0, hy1, h0, h1]
    have hkeq := allDistinctAux_inj _ 100 0 hpair kx ky hkx hky heq
    funext i
    have h0eq : (x 0).val = (y 0).val := by omega
    have h1eq : (x 1).val = (y 1).val := by omega
    fin_cases i
    · exact Fin.ext h0eq
    · exact Fin.ext h1eq
  · intro i x y hxy hsame c hc
    fin_cases i
    · have hs : x 1 = y 1 := hsame 1 (by decide)
      fin_cases c
      · have hval : parker1Nat (x 0).val (x 1).val = parker1Nat (y 0).val (x 1).val := by
          simpa [f, p1, hs, parker1Nat] using congrArg Fin.val hc
        have := allDistinctAux_inj _ 10 0 (hc1 (x 1).val (x 1).isLt) (x 0).val (y 0).val
          (x 0).isLt (y 0).isLt hval
        exact hxy (Fin.ext this)
      · have hval : parker2Nat (x 0).val (x 1).val = parker2Nat (y 0).val (x 1).val := by
          simpa [f, p2, hs, parker2Nat] using congrArg Fin.val hc
        have := allDistinctAux_inj _ 10 0 (hc2 (x 1).val (x 1).isLt) (x 0).val (y 0).val
          (x 0).isLt (y 0).isLt hval
        exact hxy (Fin.ext this)
    · have hs : x 0 = y 0 := hsame 0 (by decide)
      fin_cases c
      · have hval : parker1Nat (x 0).val (x 1).val = parker1Nat (x 0).val (y 1).val := by
          simpa [f, p1, hs, parker1Nat] using congrArg Fin.val hc
        have := allDistinctAux_inj _ 10 0 (hr1 (x 0).val (x 0).isLt) (x 1).val (y 1).val
          (x 1).isLt (y 1).isLt hval
        exact hxy (Fin.ext this)
      · have hval : parker2Nat (x 0).val (x 1).val = parker2Nat (x 0).val (y 1).val := by
          simpa [f, p2, hs, parker2Nat] using congrArg Fin.val hc
        have := allDistinctAux_inj _ 10 0 (hr2 (x 0).val (x 0).isLt) (x 1).val (y 1).val
          (x 1).isLt (y 1).isLt hval
        exact hxy (Fin.ext this)

/-! ### Part 5: Euler's 36 officers theorem ¬ HasCube 2 6 via Stinson (1984) -/

private def cellR : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 1 | 4 => 1 | 5 => 1
  | 6 => 2 | 7 => 2 | 8 => 2
  | _ => 3

private def cellC : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3
  | 3 => 0 | 4 => 2 | 5 => 3
  | 6 => 0 | 7 => 1 | 8 => 3
  | 9 => 0 | 10 => 1 | _ => 2

private lemma cell_spec : ∀ k < 12, cellR k < 4 ∧ cellC k < 4 ∧ cellR k ≠ cellC k := by decide

private lemma cell_inj : ∀ i < 12, ∀ j < 12,
    cellR i = cellR j → cellC i = cellC j → i = j := by decide

private lemma cell_surj : ∀ r < 4, ∀ c < 4, r ≠ c →
    ∃ k < 12, cellR k = r ∧ cellC k = c := by decide

private def getB (m idx : Nat) : Bool := (m / (2 ^ idx)) % 2 == 1
private def setB (m idx : Nat) : Nat := m ||| (2 ^ idx)

private lemma getB_eq_testBit (m idx : Nat) : getB m idx = m.testBit idx := by
  rw [getB, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (m / 2 ^ idx % 2 == 1) <;> simp_all

private lemma getB_setB (m idx j : Nat) :
    getB (setB m idx) j = (getB m j || decide (j = idx)) := by
  rw [getB_eq_testBit, getB_eq_testBit, setB, Nat.testBit_or, Nat.testBit_two_pow]
  simp [eq_comm]

private def dfs2 : Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, k, row2, col2, pairs, l1 =>
    let r := cellR k
    let c := cellC k
    let a := l1 k
    let tryV (v : Nat) : Bool :=
      if v == r || getB row2 (4 * r + v) || getB col2 (4 * c + v) ||
         getB pairs (4 * a + v) then true
      else dfs2 fuel (k + 1) (setB row2 (4 * r + v))
            (setB col2 (4 * c + v)) (setB pairs (4 * a + v)) l1
    tryV 0 && tryV 1 && tryV 2 && tryV 3

private def dfs1 (m12 : Nat → Nat) : Nat → Nat → Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _, _, l1 => dfs2 12 0 0 0 0 l1
  | fuel + 1, k, row1, col1, l1 =>
    let r := cellR k
    let c := cellC k
    let tryV (v : Nat) : Bool :=
      if v == r || v == m12 c || getB row1 (4 * r + v) || getB col1 (4 * c + v) then true
      else dfs1 m12 fuel (k + 1) (setB row1 (4 * r + v))
            (setB col1 (4 * c + v)) (fun i => if i == k then v else l1 i)
    tryV 0 && tryV 1 && tryV 2 && tryV 3

private lemma dfs2_sound (L1 L2 : Fin 4 → Fin 4 → Fin 4)
    (hL2_diag : ∀ r c : Fin 4, r ≠ c → L2 r c ≠ r)
    (hL2_row : ∀ r c₁ c₂ : Fin 4, r ≠ c₁ → r ≠ c₂ → L2 r c₁ = L2 r c₂ → c₁ = c₂)
    (hL2_col : ∀ r₁ r₂ c : Fin 4, r₁ ≠ c → r₂ ≠ c → L2 r₁ c = L2 r₂ c → r₁ = r₂)
    (hpair : ∀ r₁ c₁ r₂ c₂ : Fin 4, r₁ ≠ c₁ → r₂ ≠ c₂ →
      L1 r₁ c₁ = L1 r₂ c₂ → L2 r₁ c₁ = L2 r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) :
    ∀ fuel k row2 col2 pairs (l1 : Nat → Nat), k + fuel = 12 →
      (∀ i (hi : i < 12), l1 i = (L1 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val) →
      (∀ j, getB row2 j = true → ∃ (i : Nat) (_ : i < k) (hi : i < 12), 4 * cellR i +
        (L2 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val = j) →
      (∀ j, getB col2 j = true → ∃ (i : Nat) (_ : i < k) (hi : i < 12), 4 * cellC i +
        (L2 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val = j) →
      (∀ j, getB pairs j = true → ∃ (i : Nat) (_ : i < k) (hi : i < 12),
        4 * (L1 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val +
            (L2 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val = j) →
      dfs2 fuel k row2 col2 pairs l1 = false
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, k, row2, col2, pairs, l1, hkf, hl1, hrow, hcol, hpairs => by
    have hk : k < 12 := by omega
    have hsp := cell_spec k hk
    let rk : Fin 4 := ⟨cellR k, hsp.1⟩
    let ck : Fin 4 := ⟨cellC k, hsp.2.1⟩
    let vk : Fin 4 := L2 rk ck
    let ak : Fin 4 := L1 rk ck
    have hne_rk : rk ≠ ck := fun h => hsp.2.2 (congrArg Fin.val h)
    have hdiag_f : (vk.val == cellR k) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hL2_diag rk ck hne_rk (Fin.ext h)
    have hrow_f : getB row2 (4 * cellR k + vk.val) = false := by
      cases ht : getB row2 (4 * cellR k + vk.val)
      · rfl
      · rcases hrow _ ht with ⟨i, hik, hi12, hi⟩
        have hisp := cell_spec i hi12
        let ri : Fin 4 := ⟨cellR i, hisp.1⟩
        let ci : Fin 4 := ⟨cellC i, hisp.2.1⟩
        have hli := (L2 ri ci).isLt; have hvk := vk.isLt
        change 4 * cellR i + (L2 ri ci).val = 4 * cellR k + vk.val at hi
        have hreq : cellR i = cellR k := by omega
        have hveq : L2 ri ci = vk := Fin.ext (by omega)
        have hri_eq : ri = rk := Fin.ext hreq
        rw [hri_eq] at hveq
        have hci_eq : ci = ck := hL2_row rk ci ck
          (by rw [← hri_eq]; exact fun h => hisp.2.2 (congrArg Fin.val h)) hne_rk hveq
        have := cell_inj i hi12 k hk hreq (congrArg Fin.val hci_eq)
        omega
    have hcol_f : getB col2 (4 * cellC k + vk.val) = false := by
      cases ht : getB col2 (4 * cellC k + vk.val)
      · rfl
      · rcases hcol _ ht with ⟨i, hik, hi12, hi⟩
        have hisp := cell_spec i hi12
        let ri : Fin 4 := ⟨cellR i, hisp.1⟩
        let ci : Fin 4 := ⟨cellC i, hisp.2.1⟩
        have hli := (L2 ri ci).isLt; have hvk := vk.isLt
        change 4 * cellC i + (L2 ri ci).val = 4 * cellC k + vk.val at hi
        have hceq : cellC i = cellC k := by omega
        have hveq : L2 ri ci = vk := Fin.ext (by omega)
        have hci_eq : ci = ck := Fin.ext hceq
        rw [hci_eq] at hveq
        have hri_eq : ri = rk := hL2_col ri rk ck
          (by rw [← hci_eq]; exact fun h => hisp.2.2 (congrArg Fin.val h)) hne_rk hveq
        have := cell_inj i hi12 k hk (congrArg Fin.val hri_eq) hceq
        omega
    have hpairs_f : getB pairs (4 * ak.val + vk.val) = false := by
      cases ht : getB pairs (4 * ak.val + vk.val)
      · rfl
      · rcases hpairs _ ht with ⟨i, hik, hi12, hi⟩
        have hisp := cell_spec i hi12
        let ri : Fin 4 := ⟨cellR i, hisp.1⟩
        let ci : Fin 4 := ⟨cellC i, hisp.2.1⟩
        have hli := (L2 ri ci).isLt; have hvk := vk.isLt
        change 4 * (L1 ri ci).val + (L2 ri ci).val = 4 * ak.val + vk.val at hi
        have haeq : L1 ri ci = ak := Fin.ext (by omega)
        have hveq : L2 ri ci = vk := Fin.ext (by omega)
        have hrc := hpair ri ci rk ck (fun h => hisp.2.2 (congrArg Fin.val h)) hne_rk haeq hveq
        have := cell_inj i hi12 k hk (congrArg Fin.val hrc.1) (congrArg Fin.val hrc.2)
        omega
    have hrec : dfs2 fuel (k + 1) (setB row2 (4 * cellR k + vk.val))
        (setB col2 (4 * cellC k + vk.val)) (setB pairs (4 * ak.val + vk.val)) l1 = false := by
      apply dfs2_sound L1 L2 hL2_diag hL2_row hL2_col hpair fuel (k + 1) _ _ _ l1 (by omega) hl1
      · intro j hj; rw [getB_setB, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · rcases hrow j hj with ⟨i, hik, hi12, hi⟩; exact ⟨i, by omega, hi12, hi⟩
        · exact ⟨k, by omega, hk, (decide_eq_true_eq.mp hj).symm⟩
      · intro j hj; rw [getB_setB, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · rcases hcol j hj with ⟨i, hik, hi12, hi⟩; exact ⟨i, by omega, hi12, hi⟩
        · exact ⟨k, by omega, hk, (decide_eq_true_eq.mp hj).symm⟩
      · intro j hj; rw [getB_setB, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · rcases hpairs j hj with ⟨i, hik, hi12, hi⟩; exact ⟨i, by omega, hi12, hi⟩
        · exact ⟨k, by omega, hk, (decide_eq_true_eq.mp hj).symm⟩
    have htry : (if (vk.val == cellR k) || getB row2 (4 * cellR k + vk.val) ||
        getB col2 (4 * cellC k + vk.val) || getB pairs (4 * l1 k + vk.val) then true
        else dfs2 fuel (k + 1) (setB row2 (4 * cellR k + vk.val))
          (setB col2 (4 * cellC k + vk.val)) (setB pairs (4 * l1 k + vk.val)) l1) = false := by
      rw [hl1 k hk, hdiag_f, hrow_f, hcol_f, hpairs_f]; exact hrec
    unfold dfs2
    have hvk := vk.isLt
    interval_cases hvv : vk.val <;>
    · simp only [Bool.and_eq_false_iff]
      first
      | (left; left; left; simpa [hvv] using htry)
      | (left; left; right; simpa [hvv] using htry)
      | (left; right; simpa [hvv] using htry)
      | (right; simpa [hvv] using htry)

private lemma dfs1_sound (m12 : Nat → Nat) (L1 L2 : Fin 4 → Fin 4 → Fin 4)
    (hL1_d1 : ∀ r c : Fin 4, r ≠ c → L1 r c ≠ r)
    (hL1_d2 : ∀ r c : Fin 4, r ≠ c → (L1 r c).val ≠ m12 c.val)
    (hL1_row : ∀ r c₁ c₂ : Fin 4, r ≠ c₁ → r ≠ c₂ → L1 r c₁ = L1 r c₂ → c₁ = c₂)
    (hL1_col : ∀ r₁ r₂ c : Fin 4, r₁ ≠ c → r₂ ≠ c → L1 r₁ c = L1 r₂ c → r₁ = r₂)
    (hL2_diag : ∀ r c : Fin 4, r ≠ c → L2 r c ≠ r)
    (hL2_row : ∀ r c₁ c₂ : Fin 4, r ≠ c₁ → r ≠ c₂ → L2 r c₁ = L2 r c₂ → c₁ = c₂)
    (hL2_col : ∀ r₁ r₂ c : Fin 4, r₁ ≠ c → r₂ ≠ c → L2 r₁ c = L2 r₂ c → r₁ = r₂)
    (hpair : ∀ r₁ c₁ r₂ c₂ : Fin 4, r₁ ≠ c₁ → r₂ ≠ c₂ →
      L1 r₁ c₁ = L1 r₂ c₂ → L2 r₁ c₁ = L2 r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) :
    ∀ fuel k row1 col1 (l1 : Nat → Nat), k + fuel = 12 →
      (∀ i (_ : i < k) (hi : i < 12), l1 i = (L1 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val) →
      (∀ j, getB row1 j = true → ∃ (i : Nat) (_ : i < k) (hi : i < 12), 4 * cellR i +
        (L1 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val = j) →
      (∀ j, getB col1 j = true → ∃ (i : Nat) (_ : i < k) (hi : i < 12), 4 * cellC i +
        (L1 ⟨cellR i, (cell_spec i hi).1⟩ ⟨cellC i, (cell_spec i hi).2.1⟩).val = j) →
      dfs1 m12 fuel k row1 col1 l1 = false
  | 0, _, _, _, l1, hkf, hl1, _, _ => by
    unfold dfs1
    exact dfs2_sound L1 L2 hL2_diag hL2_row hL2_col hpair 12 0 0 0 0 l1 rfl
      (fun i hi => hl1 i (by omega) hi)
      (fun _ hj => by simp [getB] at hj) (fun _ hj => by simp [getB] at hj) (fun _ hj => by simp [getB] at hj)
  | fuel + 1, k, row1, col1, l1, hkf, hl1, hrow, hcol => by
    have hk : k < 12 := by omega
    have hsp := cell_spec k hk
    let rk : Fin 4 := ⟨cellR k, hsp.1⟩
    let ck : Fin 4 := ⟨cellC k, hsp.2.1⟩
    let vk : Fin 4 := L1 rk ck
    have hne_rk : rk ≠ ck := fun h => hsp.2.2 (congrArg Fin.val h)
    have hd1 : (vk.val == cellR k) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hL1_d1 rk ck hne_rk (Fin.ext h)
    have hd2 : (vk.val == m12 (cellC k)) = false := by
      rw [beq_eq_false_iff_ne]; exact hL1_d2 rk ck hne_rk
    have hrow_f : getB row1 (4 * cellR k + vk.val) = false := by
      cases ht : getB row1 (4 * cellR k + vk.val)
      · rfl
      · rcases hrow _ ht with ⟨i, hik, hi12, hi⟩
        have hisp := cell_spec i hi12
        let ri : Fin 4 := ⟨cellR i, hisp.1⟩
        let ci : Fin 4 := ⟨cellC i, hisp.2.1⟩
        have hli := (L1 ri ci).isLt; have hvk := vk.isLt
        change 4 * cellR i + (L1 ri ci).val = 4 * cellR k + vk.val at hi
        have hreq : cellR i = cellR k := by omega
        have hveq : L1 ri ci = vk := Fin.ext (by omega)
        have hri_eq : ri = rk := Fin.ext hreq
        rw [hri_eq] at hveq
        have hci_eq : ci = ck := hL1_row rk ci ck
          (by rw [← hri_eq]; exact fun h => hisp.2.2 (congrArg Fin.val h)) hne_rk hveq
        have := cell_inj i hi12 k hk hreq (congrArg Fin.val hci_eq)
        omega
    have hcol_f : getB col1 (4 * cellC k + vk.val) = false := by
      cases ht : getB col1 (4 * cellC k + vk.val)
      · rfl
      · rcases hcol _ ht with ⟨i, hik, hi12, hi⟩
        have hisp := cell_spec i hi12
        let ri : Fin 4 := ⟨cellR i, hisp.1⟩
        let ci : Fin 4 := ⟨cellC i, hisp.2.1⟩
        have hli := (L1 ri ci).isLt; have hvk := vk.isLt
        change 4 * cellC i + (L1 ri ci).val = 4 * cellC k + vk.val at hi
        have hceq : cellC i = cellC k := by omega
        have hveq : L1 ri ci = vk := Fin.ext (by omega)
        have hci_eq : ci = ck := Fin.ext hceq
        rw [hci_eq] at hveq
        have hri_eq : ri = rk := hL1_col ri rk ck
          (by rw [← hci_eq]; exact fun h => hisp.2.2 (congrArg Fin.val h)) hne_rk hveq
        have := cell_inj i hi12 k hk (congrArg Fin.val hri_eq) hceq
        omega
    let l1' : Nat → Nat := fun i => if i == k then vk.val else l1 i
    have hrec : dfs1 m12 fuel (k + 1) (setB row1 (4 * cellR k + vk.val))
        (setB col1 (4 * cellC k + vk.val)) l1' = false := by
      apply dfs1_sound m12 L1 L2 hL1_d1 hL1_d2 hL1_row hL1_col hL2_diag hL2_row hL2_col hpair
        fuel (k + 1) _ _ l1' (by omega)
      · intro i hi hi12
        by_cases hik : i = k
        · subst hik; simp [l1', vk, rk, ck]
        · simp [l1', hik, hl1 i (by omega) hi12]
      · intro j hj; rw [getB_setB, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · rcases hrow j hj with ⟨i, hik, hi12, hi⟩; exact ⟨i, by omega, hi12, hi⟩
        · exact ⟨k, by omega, hk, (decide_eq_true_eq.mp hj).symm⟩
      · intro j hj; rw [getB_setB, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · rcases hcol j hj with ⟨i, hik, hi12, hi⟩; exact ⟨i, by omega, hi12, hi⟩
        · exact ⟨k, by omega, hk, (decide_eq_true_eq.mp hj).symm⟩
    have htry : (if (vk.val == cellR k) || (vk.val == m12 (cellC k)) ||
        getB row1 (4 * cellR k + vk.val) || getB col1 (4 * cellC k + vk.val) then true
        else dfs1 m12 fuel (k + 1) (setB row1 (4 * cellR k + vk.val))
          (setB col1 (4 * cellC k + vk.val)) (fun i => if i == k then vk.val else l1 i)) = false := by
      rw [hd1, hd2, hrow_f, hcol_f]; exact hrec
    unfold dfs1
    have hvk := vk.isLt
    interval_cases hvv : vk.val <;>
    · simp only [Bool.and_eq_false_iff]
      first
      | (left; left; left; simpa [hvv] using htry)
      | (left; left; right; simpa [hvv] using htry)
      | (left; right; simpa [hvv] using htry)
      | (right; simpa [hvv] using htry)

private def m12A : Nat → Nat | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 0
private def m12B : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 0

private lemma dfs1_m12A_eq : dfs1 m12A 12 0 0 0 (fun _ => 0) = true := by decide
private lemma dfs1_m12B_eq : dfs1 m12B 12 0 0 0 (fun _ => 0) = true := by decide

private lemma no_partial_td44 (m12 : Nat → Nat)
    (hm : m12 = m12A ∨ m12 = m12B)
    (L1 L2 : Fin 4 → Fin 4 → Fin 4)
    (hL1_d1 : ∀ r c : Fin 4, r ≠ c → L1 r c ≠ r)
    (hL1_d2 : ∀ r c : Fin 4, r ≠ c → (L1 r c).val ≠ m12 c.val)
    (hL1_row : ∀ r c₁ c₂ : Fin 4, r ≠ c₁ → r ≠ c₂ → L1 r c₁ = L1 r c₂ → c₁ = c₂)
    (hL1_col : ∀ r₁ r₂ c : Fin 4, r₁ ≠ c → r₂ ≠ c → L1 r₁ c = L1 r₂ c → r₁ = r₂)
    (hL2_diag : ∀ r c : Fin 4, r ≠ c → L2 r c ≠ r)
    (hL2_row : ∀ r c₁ c₂ : Fin 4, r ≠ c₁ → r ≠ c₂ → L2 r c₁ = L2 r c₂ → c₁ = c₂)
    (hL2_col : ∀ r₁ r₂ c : Fin 4, r₁ ≠ c → r₂ ≠ c → L2 r₁ c = L2 r₂ c → r₁ = r₂)
    (hpair : ∀ r₁ c₁ r₂ c₂ : Fin 4, r₁ ≠ c₁ → r₂ ≠ c₂ →
      L1 r₁ c₁ = L1 r₂ c₂ → L2 r₁ c₁ = L2 r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) : False := by
  have hf := dfs1_sound m12 L1 L2 hL1_d1 hL1_d2 hL1_row hL1_col hL2_diag hL2_row hL2_col hpair
    12 0 0 0 (fun _ => 0) rfl (fun _ hi => by omega)
    (fun _ hj => by simp [getB] at hj) (fun _ hj => by simp [getB] at hj)
  rcases hm with rfl | rfl
  · rw [dfs1_m12A_eq] at hf; cases hf
  · rw [dfs1_m12B_eq] at hf; cases hf

private lemma fin4_cover (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∀ z : Fin 4, z = a ∨ z = b ∨ z = c ∨ z = d := by
  intro z
  by_contra hnone
  have hle := Finset.card_le_card (s := {a, b, c, d}) (t := Finset.univ.erase z) (by
    intro w hw; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hnone (by tauto))
  have h4 : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma perm_fin4_conj (p : Equiv.Perm (Fin 4))
    (hfix : ∀ x, p x ≠ x) (h3 : ∀ x, p (p (p x)) ≠ x) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ x : Fin 4, (σ (p (σ.symm x))).val = m12A x.val) ∨
      (∀ x : Fin 4, (σ (p (σ.symm x))).val = m12B x.val) := by
  let a : Fin 4 := 0
  let b : Fin 4 := p a
  have hab : b ≠ a := hfix a
  by_cases hba : p b = a
  · have hrem : (Finset.univ.erase a |>.erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a)]
      decide
    rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase a |>.erase b).card) with ⟨c, hc⟩
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    let d : Fin 4 := p c
    have hdc : d ≠ c := hfix c
    have hda : d ≠ a := fun h => hcb (p.injective (by simpa [d, hba] using h))
    have hdb : d ≠ b := fun h => hca (p.injective (by simpa [d, b] using h))
    have hpd : p d = c := by
      have h1 : p d ≠ a := fun h => hdb (p.injective (by simpa [hba] using h))
      have h2 : p d ≠ b := fun h => hda (p.injective (by simpa [b] using h))
      have h3' : p d ≠ d := hfix d
      rcases fin4_cover a b c d hab.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm (p d)
        with h | h | h | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact h
      · exact (h3' h).elim
    let τ : Fin 4 → Fin 4 := ![a, b, c, d]
    have hτ_inj : Function.Injective τ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢ <;>
        first | rfl | exact (hab hij.symm).elim | exact (hca hij.symm).elim | exact (hda hij.symm).elim
              | exact (hab hij).elim | exact (hcb hij.symm).elim | exact (hdb hij.symm).elim
              | exact (hca hij).elim | exact (hcb hij).elim | exact (hdc hij.symm).elim
              | exact (hda hij).elim | exact (hdb hij).elim | exact (hdc hij).elim
    let eτ : Equiv.Perm (Fin 4) := Equiv.ofBijective τ ((Finite.injective_iff_bijective).mp hτ_inj)
    have hval_eq : ∀ i j : Fin 4, p (eτ i) = eτ j → (eτ.symm (p (eτ i))).val = j.val := by
      intro i j h; rw [h, eτ.symm_apply_apply]
    refine ⟨eτ.symm, Or.inl ?_⟩
    intro x
    fin_cases x
    · exact hval_eq 0 1 rfl
    · exact hval_eq 1 0 hba
    · exact hval_eq 2 3 rfl
    · exact hval_eq 3 2 hpd
  · let c : Fin 4 := p b
    let d : Fin 4 := p c
    have hcb : c ≠ b := hfix b
    have hca : c ≠ a := hba
    have hdc : d ≠ c := hfix c
    have hdb : d ≠ b := fun h => hca (p.injective (by simpa [b, d] using h))
    have hda : d ≠ a := fun h => h3 a (by simpa [b, c, d] using h)
    have hpd : p d = a := by
      have h1 : p d ≠ b := fun h => hda (p.injective (by simpa [b] using h))
      have h2 : p d ≠ c := fun h => hdb (p.injective (by simpa [c] using h))
      have h3' : p d ≠ d := hfix d
      rcases fin4_cover a b c d hab.symm hca.symm hda.symm hcb.symm hdb.symm hdc.symm (p d)
        with h | h | h | h
      · exact h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3' h).elim
    let τ : Fin 4 → Fin 4 := ![a, b, c, d]
    have hτ_inj : Function.Injective τ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢ <;>
        first | rfl | exact (hab hij.symm).elim | exact (hca hij.symm).elim | exact (hda hij.symm).elim
              | exact (hab hij).elim | exact (hcb hij.symm).elim | exact (hdb hij.symm).elim
              | exact (hca hij).elim | exact (hcb hij).elim | exact (hdc hij.symm).elim
              | exact (hda hij).elim | exact (hdb hij).elim | exact (hdc hij).elim
    let eτ : Equiv.Perm (Fin 4) := Equiv.ofBijective τ ((Finite.injective_iff_bijective).mp hτ_inj)
    have hval_eq : ∀ i j : Fin 4, p (eτ i) = eτ j → (eτ.symm (p (eτ i))).val = j.val := by
      intro i j h; rw [h, eτ.symm_apply_apply]
    refine ⟨eτ.symm, Or.inr ?_⟩
    intro x
    fin_cases x
    · exact hval_eq 0 1 rfl
    · exact hval_eq 1 2 rfl
    · exact hval_eq 2 3 rfl
    · exact hval_eq 3 0 hpd

private def molsCoord (A B : Fin 6 → Fin 6 → Fin 6) (g : Fin 4) (t : Fin 6 × Fin 6) : Fin 6 :=
  match g with
  | 0 => t.1
  | 1 => t.2
  | 2 => A t.1 t.2
  | 3 => B t.1 t.2

private def molsInc (A B : Fin 6 → Fin 6 → Fin 6) (p : Fin 4 × Fin 6) (b : (Fin 6 × Fin 6) ⊕ Fin 4) : Bool :=
  match b with
  | Sum.inl t => molsCoord A B p.1 t == p.2
  | Sum.inr g => p.1 == g

private lemma stinson_exists_2222 (A B : Fin 6 → Fin 6 → Fin 6)
    (hA_row : ∀ r c₁ c₂, A r c₁ = A r c₂ → c₁ = c₂)
    (hA_col : ∀ r₁ r₂ c, A r₁ c = A r₂ c → r₁ = r₂)
    (hB_row : ∀ r c₁ c₂, B r c₁ = B r c₂ → c₁ = c₂)
    (hB_col : ∀ r₁ r₂ c, B r₁ c = B r₂ c → r₁ = r₂)
    (hAB_inj : ∀ r₁ c₁ r₂ c₂, A r₁ c₁ = A r₂ c₂ → B r₁ c₁ = B r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) :
    ∃ Y : Finset (Fin 4 × Fin 6),
      (∀ i : Fin 4, (Y.filter fun p => p.1 = i).card = 2) ∧
      (∀ b : (Fin 6 × Fin 6) ⊕ Fin 4,
        (Y.filter fun p => molsInc A B p b = true).card = 0 ∨
        (Y.filter fun p => molsInc A B p b = true).card = 2) := by
  classical
  have hA_row_bij : ∀ r, Function.Bijective (A r) := fun r =>
    (Finite.injective_iff_bijective).mp (hA_row r)
  have hA_col_bij : ∀ c, Function.Bijective (fun r => A r c) := fun c =>
    (Finite.injective_iff_bijective).mp (fun r₁ r₂ h => hA_col r₁ r₂ c h)
  have hB_row_bij : ∀ r, Function.Bijective (B r) := fun r =>
    (Finite.injective_iff_bijective).mp (hB_row r)
  have hB_col_bij : ∀ c, Function.Bijective (fun r => B r c) := fun c =>
    (Finite.injective_iff_bijective).mp (fun r₁ r₂ h => hB_col r₁ r₂ c h)
  have hAB_bij : Function.Bijective (fun p : Fin 6 × Fin 6 => (A p.1 p.2, B p.1 p.2)) :=
    (Finite.injective_iff_bijective).mp fun p q hpq =>
      Prod.ext (hAB_inj p.1 p.2 q.1 q.2 (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)).1
               (hAB_inj p.1 p.2 q.1 q.2 (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)).2
  -- Define 24-point, 40-block PBD
  let coord (g : Fin 4) (t : Fin 6 × Fin 6) : Fin 6 := molsCoord A B g t
  have hcoord_uniq : ∀ g₁ g₂ : Fin 4, g₁ ≠ g₂ → ∀ a₁ a₂ : Fin 6,
      ∃! t : Fin 6 × Fin 6, coord g₁ t = a₁ ∧ coord g₂ t = a₂ := by
    intro g₁ g₂ hne a₁ a₂
    fin_cases g₁ <;> fin_cases g₂ <;> simp only [coord, molsCoord] at * <;> try exact (hne rfl).elim
    · exact ⟨(a₁, a₂), ⟨rfl, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h1 h2⟩
    · rcases (hA_row_bij a₁).2 a₂ with ⟨c, hc⟩
      exact ⟨(a₁, c), ⟨rfl, hc⟩, fun t ⟨h1, h2⟩ => Prod.ext h1 (hA_row a₁ t.2 c (by rw [hc, ← h2, h1]))⟩
    · rcases (hB_row_bij a₁).2 a₂ with ⟨c, hc⟩
      exact ⟨(a₁, c), ⟨rfl, hc⟩, fun t ⟨h1, h2⟩ => Prod.ext h1 (hB_row a₁ t.2 c (by rw [hc, ← h2, h1]))⟩
    · exact ⟨(a₂, a₁), ⟨rfl, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h2 h1⟩
    · rcases (hA_col_bij a₁).2 a₂ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₁), ⟨rfl, hr⟩, fun t ⟨h1, h2⟩ => Prod.ext (hA_col t.1 r a₁ (by rw [hr, ← h2, ← h1])) h1⟩
    · rcases (hB_col_bij a₁).2 a₂ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₁), ⟨rfl, hr⟩, fun t ⟨h1, h2⟩ => Prod.ext (hB_col t.1 r a₁ (by rw [hr, ← h2, ← h1])) h1⟩
    · rcases (hA_row_bij a₂).2 a₁ with ⟨c, hc⟩
      exact ⟨(a₂, c), ⟨hc, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h2 (hA_row a₂ t.2 c (by rw [hc, ← h1, h2]))⟩
    · rcases (hA_col_bij a₂).2 a₁ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₂), ⟨hr, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext (hA_col t.1 r a₂ (by rw [hr, ← h1, ← h2])) h2⟩
    · rcases hAB_bij.2 (a₁, a₂) with ⟨t₀, ht₀⟩
      exact ⟨t₀, ⟨congrArg Prod.fst ht₀, congrArg Prod.snd ht₀⟩,
        fun t ⟨h1, h2⟩ => Prod.ext
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h1.trans (congrArg Prod.fst ht₀).symm)
            (h2.trans (congrArg Prod.snd ht₀).symm)).1
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h1.trans (congrArg Prod.fst ht₀).symm)
            (h2.trans (congrArg Prod.snd ht₀).symm)).2⟩
    · rcases (hB_row_bij a₂).2 a₁ with ⟨c, hc⟩
      exact ⟨(a₂, c), ⟨hc, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h2 (hB_row a₂ t.2 c (by rw [hc, ← h1, h2]))⟩
    · rcases (hB_col_bij a₂).2 a₁ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₂), ⟨hr, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext (hB_col t.1 r a₂ (by rw [hr, ← h1, ← h2])) h2⟩
    · rcases hAB_bij.2 (a₂, a₁) with ⟨t₀, ht₀⟩
      exact ⟨t₀, ⟨congrArg Prod.snd ht₀, congrArg Prod.fst ht₀⟩,
        fun t ⟨h1, h2⟩ => Prod.ext
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h2.trans (congrArg Prod.fst ht₀).symm)
            (h1.trans (congrArg Prod.snd ht₀).symm)).1
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h2.trans (congrArg Prod.fst ht₀).symm)
            (h1.trans (congrArg Prod.snd ht₀).symm)).2⟩
  let Pt := Fin 4 × Fin 6
  let Blk := (Fin 6 × Fin 6) ⊕ Fin 4
  let inc := molsInc A B
  have hpair_blk : ∀ p q : Pt, p ≠ q → ∃! b : Blk, inc p b = true ∧ inc q b = true := by
    intro p q hpq
    by_cases hg : p.1 = q.1
    · refine ⟨Sum.inr p.1, ?_, ?_⟩
      · simp [inc, molsInc, hg]
      · rintro (t | g) ⟨hp, hq⟩
        · simp only [inc, molsInc, beq_iff_eq] at hp hq
          rw [← hg, hp] at hq
          exact (hpq (Prod.ext hg hq)).elim
        · simp only [inc, molsInc, beq_iff_eq] at hp; rw [hp]
    · rcases hcoord_uniq p.1 q.1 hg p.2 q.2 with ⟨t, ⟨ht1, ht2⟩, htu⟩
      refine ⟨Sum.inl t, ?_, ?_⟩
      · simp [inc, molsInc]; exact ⟨ht1, ht2⟩
      · rintro (t' | g) ⟨hp, hq⟩
        · simp only [inc, molsInc, beq_iff_eq] at hp hq
          rw [htu t' ⟨hp, hq⟩]
        · simp only [inc, molsInc, beq_iff_eq] at hp hq
          exact (hg (hp.trans hq.symm)).elim
  have hdeg : ∀ p : Pt, (Finset.univ.filter fun b : Blk => inc p b = true).card = 7 := by
    intro ⟨g, a⟩
    let g' : Fin 4 := if g = 0 then 1 else 0
    have hg' : g ≠ g' := by fin_cases g <;> decide
    have htrans_card : (Finset.univ.filter fun t : Fin 6 × Fin 6 => coord g t = a).card = 6 := by
      have hbi : (Finset.univ.filter fun t : Fin 6 × Fin 6 => coord g t = a).card =
          (Finset.univ : Finset (Fin 6)).card := by
        refine Finset.card_bij (fun t _ => coord g' t) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          rcases hcoord_uniq g g' hg' a (coord g' t₁) with ⟨t₀, _, htu⟩
          rw [htu t₁ ⟨ht₁, rfl⟩, htu t₂ ⟨ht₂, heq.symm⟩]
        · intro a' _
          rcases hcoord_uniq g g' hg' a a' with ⟨t₀, ⟨h1, h2⟩, _⟩
          exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩
      simpa using hbi
    have hsum : (Finset.univ.filter fun b : Blk => inc (g, a) b = true).card =
        (Finset.univ.filter fun t : Fin 6 × Fin 6 => coord g t = a).card +
        (Finset.univ.filter fun g'' : Fin 4 => g = g'').card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype]
      let e : {b : Blk // inc (g, a) b = true} ≃
          {t : Fin 6 × Fin 6 // coord g t = a} ⊕ {g'' : Fin 4 // g = g''} :=
        { toFun := fun ⟨b, hb⟩ => match b with
            | Sum.inl t => Sum.inl ⟨t, by simpa [inc, molsInc, coord, molsInc] using hb⟩
            | Sum.inr g'' => Sum.inr ⟨g'', by simpa [inc, molsInc, coord, molsInc] using hb⟩
          invFun := fun s => match s with
            | Sum.inl ⟨t, ht⟩ => ⟨Sum.inl t, by simpa [inc, molsInc, coord, molsInc] using ht⟩
            | Sum.inr ⟨g'', hg''⟩ => ⟨Sum.inr g'', by simpa [inc, molsInc, coord, molsInc] using hg''⟩
          left_inv := fun ⟨b, _⟩ => by cases b <;> rfl
          right_inv := fun s => by cases s <;> rfl }
      simpa using Fintype.card_congr e
    have hgrp : (Finset.univ.filter fun g'' : Fin 4 => g = g'').card = 1 := by
      rw [Finset.filter_eq Finset.univ g]; simp
    rw [hsum, htrans_card, hgrp]
  -- Stinson Lemma 1: ker(M^T) has dimension >= 4 over ZMod 2
  let M : Matrix Pt Blk (ZMod 2) := fun p b => if inc p b = true then 1 else 0
  have hMMt : ∀ p q : Pt, ∑ b : Blk, M p b * M q b = 1 := by
    intro p q
    have hsum : ∑ b : Blk, M p b * M q b =
        ((Finset.univ.filter fun b : Blk => inc p b = true ∧ inc q b = true).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [M]
      by_cases hp : inc p b = true <;> by_cases hq : inc q b = true <;> simp [hp, hq]
    rw [hsum]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, hdeg p]
      decide
    · rcases hpair_blk p q hpq with ⟨b₀, hb₀, hbu⟩
      have hcard1 : (Finset.univ.filter fun b : Blk => inc p b = true ∧ inc q b = true).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨b₀, Finset.ext fun b => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hbu b h, fun h => h ▸ hb₀⟩⟩
      rw [hcard1]; simp
  let φ : (Pt → ZMod 2) →ₗ[ZMod 2] (Blk → ZMod 2) := Matrix.mulVecLin Mᵀ
  let α : (Blk → ZMod 2) →ₗ[ZMod 2] (Pt → ZMod 2) := Matrix.mulVecLin M
  let sumMap : (Pt → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ p : Pt, v p
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let K₀ := LinearMap.ker sumMap
  let C₀ := Submodule.map φ K₀
  have hC0_le : C₀ ≤ LinearMap.ker α := by
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker]
    funext q
    simp only [α, φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply]
    have : ∑ b : Blk, M q b * (∑ p : Pt, M p b * v p) =
        ∑ p : Pt, v p * (∑ b : Blk, M p b * M q b) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this]
    simp_rw [hMMt _ q, mul_one]
    exact hv
  have hdim_range_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤
      Module.finrank (ZMod 2) C₀ + 1 := by
    let p₀ : Pt := (0, 0)
    let e₀ : Pt → ZMod 2 := Pi.single p₀ 1
    have hle : LinearMap.range φ ≤ C₀ ⊔ Submodule.span (ZMod 2) {φ e₀} := by
      rintro _ ⟨v, rfl⟩
      let s : ZMod 2 := sumMap v
      have hv0 : v - s • e₀ ∈ K₀ := by
        rw [LinearMap.mem_ker, map_sub, map_smul]
        have he0 : sumMap e₀ = 1 := by simp [sumMap, e₀]
        simp [he0, s]
      have hdecomp : φ v = φ (v - s • e₀) + s • φ e₀ := by
        rw [map_sub, map_smul, sub_add_cancel]
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨v - s • e₀, hv0, rfl⟩
        (Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton _)))
    calc Module.finrank (ZMod 2) (LinearMap.range φ)
        ≤ Module.finrank (ZMod 2) (C₀ ⊔ Submodule.span (ZMod 2) {φ e₀} : Submodule (ZMod 2) _) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank (ZMod 2) C₀ +
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {φ e₀}) := by
          have := Submodule.finrank_sup_add_finrank_inf_eq C₀ (Submodule.span (ZMod 2) {φ e₀})
          omega
      _ ≤ Module.finrank (ZMod 2) C₀ + 1 := by
          have : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {φ e₀}) ≤ 1 := by
            simpa using finrank_span_le_card (R := ZMod 2) ({φ e₀} : Set (Blk → ZMod 2))
          omega
  have hrank_eq : Module.finrank (ZMod 2) (LinearMap.range φ) =
      Module.finrank (ZMod 2) (LinearMap.range α) := by
    change Mᵀ.rank = M.rank
    exact Matrix.rank_transpose M
  have hrn_α := LinearMap.finrank_range_add_finrank_ker α
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hcard_blk : Module.finrank (ZMod 2) (Blk → ZMod 2) = 40 := by
    simp [Blk]
  have hcard_pt : Module.finrank (ZMod 2) (Pt → ZMod 2) = 24 := by
    simp [Pt]
  have hC0_dim : Module.finrank (ZMod 2) C₀ ≤ Module.finrank (ZMod 2) (LinearMap.ker α) :=
    Submodule.finrank_mono hC0_le
  have hker_dim : 4 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by omega
  have hker_card : 16 ≤ Fintype.card (LinearMap.ker φ) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ)
    rw [ZMod.card 2] at h
    rw [h]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) := Nat.pow_le_pow_right (by omega) hker_dim
  -- Stinson Lemma 2: construct Y in ker(φ) \ W of size 8 with |Y ∩ G_i| = 2
  let W0 : Finset (Fin 4 → ZMod 2) := Finset.univ.filter fun c : Fin 4 → ZMod 2 => ∑ i : Fin 4, c i = 0
  let W : Finset (Pt → ZMod 2) := W0.image (fun c p => c p.1)
  have hmem_W : ∀ w : Pt → ZMod 2, w ∈ W ↔
      (∀ (i : Fin 4) (a b : Fin 6), w (i, a) = w (i, b)) ∧ (∑ i : Fin 4, w (i, 0)) = 0 := by
    intro w
    constructor
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
      exact ⟨fun _ _ _ => rfl, (Finset.mem_filter.mp hc).2⟩
    · rintro ⟨hconst, hsum0⟩
      refine Finset.mem_image.mpr ⟨fun i => w (i, 0),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum0⟩, ?_⟩
      funext ⟨i, a⟩; exact hconst i 0 a
  have hW_card : W.card = 8 := by
    rw [Finset.card_image_of_injective]
    · decide
    · intro c₁ c₂ h; funext i; exact congrFun h (i, 0)
  have hW_ker : ∀ w ∈ W, w ∈ LinearMap.ker φ := by
    intro w hw
    rcases (hmem_W w).mp hw with ⟨hconst, hsum0⟩
    rw [LinearMap.mem_ker]
    funext b
    simp only [φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have hswap : ∑ p : Pt, M p b * w p = ∑ p : Pt, w p * M p b := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hswap]
    cases b with
    | inl t =>
      have : ∑ p : Pt, w p * M p (Sum.inl t) = ∑ i : Fin 4, ∑ a : Fin 6, w (i, a) * M (i, a) (Sum.inl t) :=
        Fintype.sum_prod_type _
      rw [this]
      have heach : ∀ i : Fin 4, ∑ a : Fin 6, w (i, a) * M (i, a) (Sum.inl t) = w (i, 0) := by
        intro i
        rw [Finset.sum_eq_single (coord i t)]
        · simp [M, inc, molsInc, coord, hconst i (coord i t) 0]
        · intro a _ ha; simp [M, inc, molsInc, coord, ha.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [heach]; exact hsum0
    | inr g =>
      have : ∑ p : Pt, w p * M p (Sum.inr g) = ∑ i : Fin 4, ∑ a : Fin 6, w (i, a) * M (i, a) (Sum.inr g) :=
        Fintype.sum_prod_type _
      rw [this, Finset.sum_eq_single g]
      · simp_rw [show ∀ a : Fin 6, M (g, a) (Sum.inr g) = 1 from fun _ => by simp [M, inc, molsInc],
          mul_one, hconst g _ 0]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (6 : ZMod 2) * w (g, 0) = 0
        rw [show (6 : ZMod 2) = 0 by decide, zero_mul]
      · intro i _ hi; simp [M, inc, molsInc, hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hker_not_sub : ∃ y₀ : Pt → ZMod 2, y₀ ∈ LinearMap.ker φ ∧ y₀ ∉ W := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card (LinearMap.ker φ) ≤ Fintype.card W :=
      Fintype.card_le_of_injective (fun v : LinearMap.ker φ => (⟨v.1, hall v.1 v.2⟩ : W)) (fun _ _ h => Subtype.ext (by simpa using congrArg (fun x : W => x.1) h))
    rw [Fintype.card_coe] at hle
    omega
  rcases hker_not_sub with ⟨y₀, hy₀_ker, hy₀_notW⟩
  let wt (v : Pt → ZMod 2) : ℕ := (Finset.univ.filter fun p : Pt => v p = 1).card
  let coset : Finset (Pt → ZMod 2) := W.image (fun w => y₀ + w)
  have hcoset_ne : coset.Nonempty := by
    refine ⟨y₀ + 0, Finset.mem_image.mpr ⟨0, (hmem_W 0).mpr ⟨fun _ _ _ => rfl, by simp⟩, rfl⟩⟩
  rcases Finset.exists_min_image coset wt hcoset_ne with ⟨y, hy_mem, hy_min⟩
  rcases Finset.mem_image.mp hy_mem with ⟨w₀, hw₀, rfl⟩
  let yv := y₀ + w₀
  have hyv_ker : yv ∈ LinearMap.ker φ := Submodule.add_mem _ hy₀_ker (hW_ker w₀ hw₀)
  have hyv_notW : yv ∉ W := by
    intro hmem
    rcases (hmem_W yv).mp hmem with ⟨hc1, hs1⟩
    rcases (hmem_W w₀).mp hw₀ with ⟨hc0, hs0⟩
    apply hy₀_notW
    refine (hmem_W y₀).mpr ⟨?_, ?_⟩
    · intro i a b
      have hsub := congrArg₂ (· - ·) (hc1 i a b) (hc0 i a b)
      change (y₀ (i, a) + w₀ (i, a)) - w₀ (i, a) = (y₀ (i, b) + w₀ (i, b)) - w₀ (i, b) at hsub
      simpa only [add_sub_cancel_right] using hsub
    · have hsub := congrArg₂ (· - ·) hs1 hs0
      change (∑ i : Fin 4, (y₀ (i, 0) + w₀ (i, 0))) - ∑ i : Fin 4, w₀ (i, 0) = 0 - 0 at hsub
      rw [Finset.sum_add_distrib, add_sub_cancel_right, sub_zero] at hsub
      exact hsub
  have hcoset_min : ∀ w ∈ W, wt yv ≤ wt (yv + w) := by
    intro w hw
    have hw_add : w₀ + w ∈ W := by
      rcases (hmem_W w₀).mp hw₀ with ⟨hc0, hs0⟩
      rcases (hmem_W w).mp hw with ⟨hc, hs⟩
      exact (hmem_W (w₀ + w)).mpr
        ⟨fun i a b => by simp [hc0 i a b, hc i a b],
         by simp [Finset.sum_add_distrib, hs0, hs]⟩
    have hmem : yv + w ∈ coset := Finset.mem_image.mpr ⟨w₀ + w, hw_add, by simp [yv, add_assoc]⟩
    exact hy_min (yv + w) hmem
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let Y : Finset Pt := Finset.univ.filter fun p => yv p = 1
  let m : ℕ := Y.card
  have hY_even : ∀ b : Blk, (Y.filter fun p => inc p b = true).card % 2 = 0 := by
    intro b
    have h0 : ∑ p : Pt, yv p * M p b = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp hyv_ker) b
      simp only [φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h
      rw [← h]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hcast : ((Y.filter fun p => inc p b = true).card : ZMod 2) = 0 := by
      have hfilt : Y.filter (fun p => inc p b = true) =
          Finset.univ.filter (fun p : Pt => yv p = 1 ∧ inc p b = true) := by
        ext p; simp [Y]
      rw [hfilt, Finset.card_filter, Nat.cast_sum, ← h0]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [M]
      rcases hz2 (yv p) with hz | ho
      · by_cases hinc : inc p b = true <;> simp [hz, hinc]
      · by_cases hinc : inc p b = true <;> simp [ho, hinc]
    have hval := congrArg ZMod.val hcast
    simpa [ZMod.val_natCast] using hval
  let s (i : Fin 4) : ℕ := (Y.filter fun p => p.1 = i).card
  have hs_even : ∀ i : Fin 4, s i % 2 = 0 := by
    intro i; simpa [s, inc, molsInc, coord] using hY_even (Sum.inr i)
  have hs_sum : ∑ i : Fin 4, s i = m := by
    calc ∑ i : Fin 4, s i
        = ∑ i : Fin 4, ∑ p ∈ Y, if p.1 = i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
      _ = ∑ p ∈ Y, ∑ i : Fin 4, if p.1 = i then 1 else 0 := Finset.sum_comm
      _ = ∑ _p ∈ Y, 1 := Finset.sum_congr rfl fun p _ => by simp
      _ = m := by simp [m]
  have hm_even : m % 2 = 0 := by
    rw [← hs_sum, Fin.sum_univ_four]
    have := hs_even 0; have := hs_even 1; have := hs_even 2; have := hs_even 3; omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    have hyv0 : yv = 0 := by
      funext p
      have hpY : p ∉ Y := by rw [hY0]; exact Finset.notMem_empty p
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hpY
      exact (hz2 (yv p)).resolve_right hpY
    apply hyv_notW
    rw [hyv0]
    exact (hmem_W 0).mpr ⟨fun _ _ _ => rfl, by simp⟩
  have hwt_one : wt (yv + (fun _ : Pt => (1 : ZMod 2))) = 24 - m := by
    have hcomp : (Finset.univ.filter fun p : Pt => (yv + (fun _ : Pt => (1 : ZMod 2))) p = 1) = Yᶜ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Y, Pi.add_apply]
      rcases hz2 (yv p) with hp | hp <;> rw [hp] <;> decide
    change (Finset.univ.filter fun p : Pt => (yv + (fun _ : Pt => (1 : ZMod 2))) p = 1).card = 24 - m
    rw [hcomp, Finset.card_compl]
    simp [Pt, m]
  have hone_W : (fun _ : Pt => (1 : ZMod 2)) ∈ W :=
    (hmem_W _).mpr ⟨fun _ _ _ => rfl, by decide⟩
  have hm_le : m ≤ 12 := by
    have := hcoset_min (fun _ => 1) hone_W
    rw [hwt_one] at this
    change m ≤ 24 - m at this
    omega
  -- Double count ∑ k_b (k_b - 2) = m (m - 8)
  let kb (b : Blk) : ℕ := (Y.filter fun p => inc p b = true).card
  have hsum1 : ∑ b : Blk, kb b = 7 * m := by
    calc ∑ b : Blk, kb b
        = ∑ b : Blk, ∑ p ∈ Y, if inc p b = true then 1 else 0 :=
          Finset.sum_congr rfl fun b _ => Finset.card_filter _ _
      _ = ∑ p ∈ Y, ∑ b : Blk, if inc p b = true then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ Y, (Finset.univ.filter fun b : Blk => inc p b = true).card :=
          Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
      _ = ∑ _p ∈ Y, 7 := Finset.sum_congr rfl fun p _ => hdeg p
      _ = 7 * m := by simp [m, mul_comm]
  have hsum2 : ∑ b : Blk, kb b * (kb b - 1) = m * (m - 1) := by
    have hlhs : ∀ b : Blk, kb b * (kb b - 1) =
        ((Y.filter fun p => inc p b = true).offDiag).card := by
      intro b; rw [Finset.offDiag_card]; simp [kb, Nat.mul_sub_left_distrib, mul_one]
    have hrhs : m * (m - 1) = Y.offDiag.card := by
      rw [Finset.offDiag_card]; simp [m, Nat.mul_sub_left_distrib, mul_one]
    rw [hrhs]
    calc ∑ b : Blk, kb b * (kb b - 1)
        = ∑ b : Blk, ∑ pq ∈ Y.offDiag, if inc pq.1 b = true ∧ inc pq.2 b = true then 1 else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hlhs b, ← Finset.card_filter]
          refine congrArg Finset.card (Finset.ext fun ⟨p, q⟩ => ?_)
          simp only [Finset.mem_offDiag, Finset.mem_filter]
          exact ⟨fun ⟨⟨hp, h1⟩, ⟨hq, h2⟩, hne⟩ => ⟨⟨hp, hq, hne⟩, h1, h2⟩,
                 fun ⟨⟨hp, hq, hne⟩, h1, h2⟩ => ⟨⟨hp, h1⟩, ⟨hq, h2⟩, hne⟩⟩
      _ = ∑ pq ∈ Y.offDiag, ∑ b : Blk, if inc pq.1 b = true ∧ inc pq.2 b = true then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ pq ∈ Y.offDiag, (Finset.univ.filter fun b : Blk => inc pq.1 b = true ∧ inc pq.2 b = true).card :=
          Finset.sum_congr rfl fun pq _ => (Finset.card_filter _ _).symm
      _ = ∑ _pq ∈ Y.offDiag, 1 := by
          refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
          rcases hpair_blk p q (Finset.mem_offDiag.mp hpq).2.2 with ⟨b₀, hb₀, hbu⟩
          rw [Finset.card_eq_one]
          exact ⟨b₀, Finset.ext fun b => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hbu b h, fun h => h ▸ hb₀⟩⟩
      _ = Y.offDiag.card := by simp
  have hstinson : ∑ b : Blk, (kb b : ℤ) * ((kb b : ℤ) - 2) = (m : ℤ) * ((m : ℤ) - 8) := by
    have hterm : ∀ b : Blk, (kb b : ℤ) * ((kb b : ℤ) - 2) =
        ((kb b * (kb b - 1) : ℕ) : ℤ) - (kb b : ℤ) := by
      intro b
      cases hb : kb b with
      | zero => simp
      | succ k => push_cast; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Nat.cast_sum, hsum2, hsum1]
    cases m with
    | zero => simp
    | succ k => push_cast; ring
  have hterm_nonneg : ∀ b : Blk, 0 ≤ (kb b : ℤ) * ((kb b : ℤ) - 2) := by
    intro b
    have he : kb b % 2 = 0 := hY_even b
    have h02 : kb b = 0 ∨ 2 ≤ kb b := by omega
    rcases h02 with h0 | h2
    · simp [h0]
    · nlinarith
  have hterm_dvd : ∀ b : Blk, (8 : ℤ) ∣ (kb b : ℤ) * ((kb b : ℤ) - 2) := by
    intro b
    obtain ⟨t, ht⟩ : 2 ∣ kb b := Nat.dvd_of_mod_eq_zero (hY_even b)
    have h2dvd : (2 : ℤ) ∣ (t : ℤ) * ((t : ℤ) - 1) := by
      rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨(r : ℤ) * ((t : ℤ) - 1), by push_cast [hr]; ring⟩
      · exact ⟨(t : ℤ) * (r : ℤ), by push_cast [hr]; ring⟩
    rcases h2dvd with ⟨q, hq⟩
    exact ⟨q, by
      have hmul : (kb b : ℤ) * ((kb b : ℤ) - 2) = 4 * ((t : ℤ) * ((t : ℤ) - 1)) := by
        push_cast [ht]; ring
      rw [hmul, hq]; ring⟩
  have hm_nonneg : 0 ≤ (m : ℤ) * ((m : ℤ) - 8) := by
    rw [← hstinson]
    exact Finset.sum_nonneg fun b _ => hterm_nonneg b
  have hm_dvd : (8 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 8) := by
    rw [← hstinson]
    exact Finset.dvd_sum fun b _ => hterm_dvd b
  have hm_cases : m = 8 ∨ m = 12 := by
    have : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by omega
    rcases this with hm2 | hm4 | hm6 | hm8 | hm10 | hm12
    · rw [hm2] at hm_nonneg; norm_num at hm_nonneg
    · rw [hm4] at hm_nonneg; norm_num at hm_nonneg
    · rw [hm6] at hm_nonneg; norm_num at hm_nonneg
    · exact Or.inl hm8
    · rw [hm10] at hm_dvd; norm_num at hm_dvd
    · exact Or.inr hm12
  have hm_eq8 : m = 8 := by
    rcases hm_cases with h8 | h12
    · exact h8
    · exfalso
      have hflip : ∀ i j : Fin 4, i ≠ j → s i + s j ≤ 6 := by
        intro i j hij
        let w : Pt → ZMod 2 := fun p => if p.1 = i ∨ p.1 = j then 1 else 0
        have hw_W : w ∈ W := by
          refine (hmem_W w).mpr ⟨?_, ?_⟩
          · intro g a b; rfl
          · have hsum_w : (Finset.univ.filter fun g : Fin 4 => g = i ∨ g = j).card = 2 := by
              rw [show (Finset.univ.filter fun g : Fin 4 => g = i ∨ g = j) = {i, j} by
                ext g; simp]
              exact Finset.card_pair hij
            have : ∑ g : Fin 4, w (g, 0) =
                ((Finset.univ.filter fun g : Fin 4 => g = i ∨ g = j).card : ZMod 2) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun g _ => by simp [w]
            rw [this, hsum_w]; decide
        have hmin := hcoset_min w hw_W
        change m ≤ wt (yv + w) at hmin
        have hcalc : wt (yv + w) + s i + s j = m + (6 - s i) + (6 - s j) := by
          let Yi := Y.filter fun p => p.1 = i
          let Yj := Y.filter fun p => p.1 = j
          let Gi : Finset Pt := Finset.univ.filter fun p => p.1 = i
          let Gj : Finset Pt := Finset.univ.filter fun p => p.1 = j
          have hGi_card : Gi.card = 6 := by
            rw [← Fintype.card_subtype]
            let e : {p : Pt // p.1 = i} ≃ Fin 6 :=
              { toFun := fun p => p.1.2
                invFun := fun a => ⟨(i, a), rfl⟩
                left_inv := fun ⟨⟨g, a⟩, hg⟩ => Subtype.ext (Prod.ext hg.symm rfl)
                right_inv := fun _ => rfl }
            simpa using Fintype.card_congr e
          have hGj_card : Gj.card = 6 := by
            rw [← Fintype.card_subtype]
            let e : {p : Pt // p.1 = j} ≃ Fin 6 :=
              { toFun := fun p => p.1.2
                invFun := fun a => ⟨(j, a), rfl⟩
                left_inv := fun ⟨⟨g, a⟩, hg⟩ => Subtype.ext (Prod.ext hg.symm rfl)
                right_inv := fun _ => rfl }
            simpa using Fintype.card_congr e
          have hdisjG : Disjoint Gi Gj := Finset.disjoint_left.mpr fun p h1 h2 =>
            hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hS_eq : (Finset.univ.filter fun p : Pt => (yv + w) p = 1) =
              (Y \ (Gi ∪ Gj)) ∪ ((Gi \ Yi) ∪ (Gj \ Yj)) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_sdiff, Y, Gi, Gj, Yi, Yj, Pi.add_apply, w]
            by_cases hpi : p.1 = i <;> by_cases hpj : p.1 = j
            · exact (hij (hpi.symm.trans hpj)).elim
            · rcases hz2 (yv p) with hp | hp <;> simp [hp, hpi]
            · rcases hz2 (yv p) with hp | hp <;> simp [hp, hpi]
            · rcases hz2 (yv p) with hp | hp <;> simp [hp, hpi, hpj]
          have hd1 : Disjoint (Y \ (Gi ∪ Gj)) ((Gi \ Yi) ∪ (Gj \ Yj)) :=
            Finset.disjoint_left.mpr fun p hp1 hp2 => by
              have := (Finset.mem_sdiff.mp hp1).2
              rcases Finset.mem_union.mp hp2 with h | h
              · exact this (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
              · exact this (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
          have hd2 : Disjoint (Gi \ Yi) (Gj \ Yj) :=
            hdisjG.mono Finset.sdiff_subset Finset.sdiff_subset
          have hYi_sub : Yi ⊆ Gi := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
          have hYj_sub : Yj ⊆ Gj := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
          have hY_inter : Y ∩ (Gi ∪ Gj) = Yi ∪ Yj := by
            refine Finset.ext fun p => ?_
            simp only [Finset.mem_inter, Finset.mem_union, Yi, Yj, Gi, Gj, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨hY, h⟩ => h.elim (fun hi => Or.inl ⟨hY, hi⟩) (fun hj => Or.inr ⟨hY, hj⟩),
                   fun h => h.elim (fun ⟨hY, hi⟩ => ⟨hY, Or.inl hi⟩) (fun ⟨hY, hj⟩ => ⟨hY, Or.inr hj⟩)⟩
          have hdisjY : Disjoint Yi Yj := hdisjG.mono hYi_sub hYj_sub
          have hsd : (Y \ (Gi ∪ Gj)).card + s i + s j = m := by
            have := Finset.card_sdiff_add_card_inter Y (Gi ∪ Gj)
            rw [hY_inter, Finset.card_union_of_disjoint hdisjY] at this
            simpa [Yi, Yj, s, m, add_assoc] using this
          have hw_card : wt (yv + w) = (Y \ (Gi ∪ Gj)).card + (6 - s i) + (6 - s j) := by
            change (Finset.univ.filter fun p : Pt => (yv + w) p = 1).card = _
            have hci : (Gi \ Yi).card = 6 - s i := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYi_sub, hGi_card]
            have hcj : (Gj \ Yj).card = 6 - s j := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYj_sub, hGj_card]
            rw [hS_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hci, hcj]
            omega
          omega
        omega
      have h01 := hflip 0 1 (by decide)
      have h23 := hflip 2 3 (by decide)
      have h02 := hflip 0 2 (by decide)
      have h13 := hflip 1 3 (by decide)
      have h03 := hflip 0 3 (by decide)
      have h12 := hflip 1 2 (by decide)
      rw [Fin.sum_univ_four] at hs_sum
      have := hs_even 0
      omega
  -- Hence every block meets Y in 0 or 2 points, and every |Y ∩ G_i| = 2
  have hsum_zero : ∑ b : Blk, (kb b : ℤ) * ((kb b : ℤ) - 2) = 0 := by
    rw [hstinson, hm_eq8]; norm_num
  have hkb_02 : ∀ b : Blk, kb b = 0 ∨ kb b = 2 := by
    intro b
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hterm_nonneg b')).mp hsum_zero b
      (Finset.mem_univ b)
    rcases mul_eq_zero.mp hz with h0 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hs_eq2 : ∀ i : Fin 4, s i = 2 := by
    have h02 : ∀ i : Fin 4, s i = 0 ∨ s i = 2 := fun i => by simpa only [s, kb, inc, molsInc, beq_iff_eq] using hkb_02 (Sum.inr i)
    rw [Fin.sum_univ_four, hm_eq8] at hs_sum
    have h0 := h02 0; have h1 := h02 1; have h2 := h02 2; have h3 := h02 3
    have hall : s 0 = 2 ∧ s 1 = 2 ∧ s 2 = 2 ∧ s 3 = 2 := by omega
    intro i; fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2.1
    · exact hall.2.2.2
  exact ⟨Y, hs_eq2, hkb_02⟩

lemma not_hasCube_two_six : ¬ HasCube 2 6 := by
  classical
  rintro ⟨f, hf, hL⟩
  let A : Fin 6 → Fin 6 → Fin 6 := fun r c => f ![r, c] 0
  let B : Fin 6 → Fin 6 → Fin 6 := fun r c => f ![r, c] 1
  have hA_row : ∀ r c₁ c₂, A r c₁ = A r c₂ → c₁ = c₂ := by
    intro r c₁ c₂ h; by_contra hne
    exact hL 1 ![r, c₁] ![r, c₂] hne (fun j hj => by fin_cases j; rfl; exact (hj rfl).elim) 0 h
  have hA_col : ∀ r₁ r₂ c, A r₁ c = A r₂ c → r₁ = r₂ := by
    intro r₁ r₂ c h; by_contra hne
    exact hL 0 ![r₁, c] ![r₂, c] hne (fun j hj => by fin_cases j; exact (hj rfl).elim; rfl) 0 h
  have hB_row : ∀ r c₁ c₂, B r c₁ = B r c₂ → c₁ = c₂ := by
    intro r c₁ c₂ h; by_contra hne
    exact hL 1 ![r, c₁] ![r, c₂] hne (fun j hj => by fin_cases j; rfl; exact (hj rfl).elim) 1 h
  have hB_col : ∀ r₁ r₂ c, B r₁ c = B r₂ c → r₁ = r₂ := by
    intro r₁ r₂ c h; by_contra hne
    exact hL 0 ![r₁, c] ![r₂, c] hne (fun j hj => by fin_cases j; exact (hj rfl).elim; rfl) 1 h
  have hAB_inj : ∀ r₁ c₁ r₂ c₂, A r₁ c₁ = A r₂ c₂ → B r₁ c₁ = B r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂ := by
    intro r₁ c₁ r₂ c₂ hA hB
    have heq : f ![r₁, c₁] = f ![r₂, c₂] := by funext i; fin_cases i <;> assumption
    have hxy := hf.1 heq
    exact ⟨congrFun hxy 0, congrFun hxy 1⟩
  have hA_row_bij : ∀ r, Function.Bijective (A r) := fun r =>
    (Finite.injective_iff_bijective).mp (hA_row r)
  have hA_col_bij : ∀ c, Function.Bijective (fun r => A r c) := fun c =>
    (Finite.injective_iff_bijective).mp (fun r₁ r₂ h => hA_col r₁ r₂ c h)
  have hB_row_bij : ∀ r, Function.Bijective (B r) := fun r =>
    (Finite.injective_iff_bijective).mp (hB_row r)
  have hB_col_bij : ∀ c, Function.Bijective (fun r => B r c) := fun c =>
    (Finite.injective_iff_bijective).mp (fun r₁ r₂ h => hB_col r₁ r₂ c h)
  have hAB_bij : Function.Bijective (fun p : Fin 6 × Fin 6 => (A p.1 p.2, B p.1 p.2)) :=
    (Finite.injective_iff_bijective).mp fun p q hpq =>
      Prod.ext (hAB_inj p.1 p.2 q.1 q.2 (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)).1
               (hAB_inj p.1 p.2 q.1 q.2 (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)).2
  -- Define 24-point, 40-block PBD
  let coord (g : Fin 4) (t : Fin 6 × Fin 6) : Fin 6 := molsCoord A B g t
  have hcoord_uniq : ∀ g₁ g₂ : Fin 4, g₁ ≠ g₂ → ∀ a₁ a₂ : Fin 6,
      ∃! t : Fin 6 × Fin 6, coord g₁ t = a₁ ∧ coord g₂ t = a₂ := by
    intro g₁ g₂ hne a₁ a₂
    fin_cases g₁ <;> fin_cases g₂ <;> simp only [coord, molsCoord] at * <;> try exact (hne rfl).elim
    · exact ⟨(a₁, a₂), ⟨rfl, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h1 h2⟩
    · rcases (hA_row_bij a₁).2 a₂ with ⟨c, hc⟩
      exact ⟨(a₁, c), ⟨rfl, hc⟩, fun t ⟨h1, h2⟩ => Prod.ext h1 (hA_row a₁ t.2 c (by rw [hc, ← h2, h1]))⟩
    · rcases (hB_row_bij a₁).2 a₂ with ⟨c, hc⟩
      exact ⟨(a₁, c), ⟨rfl, hc⟩, fun t ⟨h1, h2⟩ => Prod.ext h1 (hB_row a₁ t.2 c (by rw [hc, ← h2, h1]))⟩
    · exact ⟨(a₂, a₁), ⟨rfl, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h2 h1⟩
    · rcases (hA_col_bij a₁).2 a₂ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₁), ⟨rfl, hr⟩, fun t ⟨h1, h2⟩ => Prod.ext (hA_col t.1 r a₁ (by rw [hr, ← h2, ← h1])) h1⟩
    · rcases (hB_col_bij a₁).2 a₂ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₁), ⟨rfl, hr⟩, fun t ⟨h1, h2⟩ => Prod.ext (hB_col t.1 r a₁ (by rw [hr, ← h2, ← h1])) h1⟩
    · rcases (hA_row_bij a₂).2 a₁ with ⟨c, hc⟩
      exact ⟨(a₂, c), ⟨hc, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h2 (hA_row a₂ t.2 c (by rw [hc, ← h1, h2]))⟩
    · rcases (hA_col_bij a₂).2 a₁ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₂), ⟨hr, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext (hA_col t.1 r a₂ (by rw [hr, ← h1, ← h2])) h2⟩
    · rcases hAB_bij.2 (a₁, a₂) with ⟨t₀, ht₀⟩
      exact ⟨t₀, ⟨congrArg Prod.fst ht₀, congrArg Prod.snd ht₀⟩,
        fun t ⟨h1, h2⟩ => Prod.ext
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h1.trans (congrArg Prod.fst ht₀).symm)
            (h2.trans (congrArg Prod.snd ht₀).symm)).1
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h1.trans (congrArg Prod.fst ht₀).symm)
            (h2.trans (congrArg Prod.snd ht₀).symm)).2⟩
    · rcases (hB_row_bij a₂).2 a₁ with ⟨c, hc⟩
      exact ⟨(a₂, c), ⟨hc, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext h2 (hB_row a₂ t.2 c (by rw [hc, ← h1, h2]))⟩
    · rcases (hB_col_bij a₂).2 a₁ with ⟨r, hr⟩
      dsimp only at hr
      exact ⟨(r, a₂), ⟨hr, rfl⟩, fun t ⟨h1, h2⟩ => Prod.ext (hB_col t.1 r a₂ (by rw [hr, ← h1, ← h2])) h2⟩
    · rcases hAB_bij.2 (a₂, a₁) with ⟨t₀, ht₀⟩
      exact ⟨t₀, ⟨congrArg Prod.snd ht₀, congrArg Prod.fst ht₀⟩,
        fun t ⟨h1, h2⟩ => Prod.ext
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h2.trans (congrArg Prod.fst ht₀).symm)
            (h1.trans (congrArg Prod.snd ht₀).symm)).1
          (hAB_inj t.1 t.2 t₀.1 t₀.2 (h2.trans (congrArg Prod.fst ht₀).symm)
            (h1.trans (congrArg Prod.snd ht₀).symm)).2⟩
  let inc := molsInc A B
  rcases stinson_exists_2222 A B hA_row hA_col hB_row hB_col hAB_inj with ⟨Y, hs_eq2', hkb_02'⟩
  have hs_eq2 : ∀ i : Fin 4, (Y.filter fun p => p.1 = i).card = 2 := hs_eq2'
  have hkb_02 : ∀ b : (Fin 6 × Fin 6) ⊕ Fin 4,
      (Y.filter fun p => inc p b = true).card = 0 ∨
      (Y.filter fun p => inc p b = true).card = 2 := hkb_02'
  -- Now work on Z = X \ Y (4 points per group)
  let Z (i : Fin 4) := {a : Fin 6 // (i, a) ∉ Y}
  have hZ_card : ∀ i : Fin 4, Fintype.card (Z i) = 4 := by
    intro i
    have h1 : (Finset.univ.filter fun a : Fin 6 => (i, a) ∈ Y).card = 2 := by
      have : (Finset.univ.filter fun a : Fin 6 => (i, a) ∈ Y).card = (Y.filter fun p => p.1 = i).card := by
        refine Finset.card_bij (fun a _ => (i, a)) ?_ ?_ ?_
        · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.snd h
        · rintro ⟨g, a⟩ hg
          simp only [Finset.mem_filter] at hg
          rcases hg with ⟨hg1, rfl⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩, rfl⟩
      rw [this, hs_eq2 i]
    have h2 : Fintype.card (Z i) = (Finset.univ.filter fun a : Fin 6 => (i, a) ∉ Y).card :=
      Fintype.card_subtype _
    rw [h2]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun a => (i, a) ∈ Y)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  -- Unique block P_{ij}(a) through (i, a) (with a in Z_i) meeting Y in the other two groups
  let hitsGroup (t : Fin 6 × Fin 6) (g : Fin 4) : Prop := (g, coord g t) ∈ Y
  have hmatch_exists : ∀ (i j : Fin 4), i ≠ j → ∀ (a : Z i),
      ∃! b : Z j, ∃ t : Fin 6 × Fin 6,
        coord i t = a.1 ∧ coord j t = b.1 ∧ (∃ p ∈ Y, inc p (Sum.inl t) = true) := by
    intro i j hij a
    -- Pick the two other groups u, v
    have hrem_card : ((Finset.univ.erase i).erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i)]
      decide
    rcases Finset.card_eq_two.mp hrem_card with ⟨u, v, huv, hrem_eq⟩
    have hmem_rem : ∀ g : Fin 4, g = u ∨ g = v ↔ g ≠ i ∧ g ≠ j := by
      intro g
      have := Finset.ext_iff.mp hrem_eq g
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton] at this
      exact ⟨fun h => by have ⟨h1, h2⟩ := this.mpr h; exact ⟨h2, h1⟩,
             fun ⟨h1, h2⟩ => this.mp ⟨h2, h1⟩⟩
    have hu := (hmem_rem u).mp (Or.inl rfl)
    have hv := (hmem_rem v).mp (Or.inr rfl)
    let T : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun t => coord i t = a.1
    let N (g₁ g₂ : Fin 4) : ℕ := (T.filter fun t => hitsGroup t g₁ ∧ hitsGroup t g₂).card
    have hhit_card : ∀ g : Fin 4, g ≠ i → (T.filter fun t => hitsGroup t g).card = 2 := by
      intro g hgi
      have : (T.filter fun t => hitsGroup t g).card = (Y.filter fun p => p.1 = g).card := by
        refine Finset.card_bij (fun t _ => (g, coord g t)) ?_ ?_ ?_
        · intro t ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
          rcases hcoord_uniq i g hgi.symm a.1 (coord g t₁) with ⟨t₀, _, htu⟩
          rw [htu t₁ ⟨h1, rfl⟩, htu t₂ ⟨h2, (congrArg Prod.snd heq).symm⟩]
        · rintro ⟨g', c⟩ hc
          simp only [Finset.mem_filter] at hc
          rcases hc with ⟨hc1, hg'eq⟩
          rw [hg'eq] at hc1
          rcases hcoord_uniq i g hgi.symm a.1 c with ⟨t₀, ⟨ht1, ht2⟩, _⟩
          exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩,
            by show (g, coord g t₀) ∈ Y; rwa [ht2]⟩, Prod.ext hg'eq.symm ht2⟩
      rw [this, hs_eq2 g]
    have hhit_pair : ∀ t ∈ T, ∀ g : Fin 4, hitsGroup t g →
        ∃! g' : Fin 4, g' ≠ g ∧ hitsGroup t g' := by
      intro t ht g hg
      have hgi : g ≠ i := fun h => by
        rw [h] at hg; exact a.2 ((Finset.mem_filter.mp ht).2 ▸ hg)
      have hk : (Y.filter fun p => inc p (Sum.inl t) = true).card = 0 ∨
          (Y.filter fun p => inc p (Sum.inl t) = true).card = 2 := hkb_02 (Sum.inl t)
      have hbij : (Y.filter fun p => inc p (Sum.inl t) = true).card =
          (Finset.univ.filter fun g' : Fin 4 => hitsGroup t g').card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨g', c⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hY, hinc⟩
          simp only [inc, molsInc, beq_iff_eq] at hinc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show (g', coord g' t) ∈ Y; rw [show coord g' t = molsCoord A B g' t from rfl, hinc]; exact hY⟩
        · intro ⟨g₁, c₁⟩ h₁ ⟨g₂, c₂⟩ h₂ heq
          simp only [Finset.mem_filter, inc, molsInc, beq_iff_eq] at h₁ h₂
          subst heq; exact Prod.ext rfl (h₁.2.symm.trans h₂.2)
        · intro g' hg'
          exact ⟨(g', coord g' t), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg').2,
            by simp [inc, molsInc, coord]⟩, rfl⟩
      have hmemg : g ∈ Finset.univ.filter fun g' : Fin 4 => hitsGroup t g' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
      have hcard2 : (Finset.univ.filter fun g' : Fin 4 => hitsGroup t g').card = 2 := by
        rcases hk with h0 | h2
        · have hpos : 0 < (Finset.univ.filter fun g' : Fin 4 => hitsGroup t g').card :=
            Finset.card_pos.mpr ⟨g, hmemg⟩
          rw [hbij] at h0; rw [h0] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
        · rw [← hbij]; exact h2
      rcases Finset.card_eq_two.mp hcard2 with ⟨g₁, g₂, h12, hset⟩
      have hg_in := Finset.ext_iff.mp hset g
      simp only [hmemg, Finset.mem_insert, Finset.mem_singleton, true_iff] at hg_in
      rcases hg_in with rfl | rfl
      · refine ⟨g₂, ⟨h12.symm, (Finset.mem_filter.mp (by rw [hset]; simp)).2⟩, ?_⟩
        rintro g' ⟨hng, hhg'⟩
        have := Finset.ext_iff.mp hset g'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhg', Finset.mem_insert,
          Finset.mem_singleton, true_iff] at this
        exact this.resolve_left hng
      · refine ⟨g₁, ⟨h12, (Finset.mem_filter.mp (by rw [hset]; simp)).2⟩, ?_⟩
        rintro g' ⟨hng, hhg'⟩
        have := Finset.ext_iff.mp hset g'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhg', Finset.mem_insert,
          Finset.mem_singleton, true_iff] at this
        exact this.resolve_right hng
    have hsplit_sum : ∀ (x y z : Fin 4), x ≠ i → y ≠ i → z ≠ i →
        x ≠ y → x ≠ z → y ≠ z →
        (∀ g : Fin 4, g = i ∨ g = x ∨ g = y ∨ g = z) →
        N x y + N x z = 2 := by
      intro x y z hxi hyi hzi hxy hxz hyz hcov
      rw [← hhit_card x hxi]
      have hdisj : Disjoint (T.filter fun t => hitsGroup t x ∧ hitsGroup t y)
          (T.filter fun t => hitsGroup t x ∧ hitsGroup t z) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 => by
          rcases hhit_pair t (Finset.mem_filter.mp ht1).1 x (Finset.mem_filter.mp ht1).2.1
            with ⟨g', _, hgu⟩
          exact hyz ((hgu y ⟨hxy.symm, (Finset.mem_filter.mp ht1).2.2⟩).trans
            (hgu z ⟨hxz.symm, (Finset.mem_filter.mp ht2).2.2⟩).symm)
      rw [← Finset.card_union_of_disjoint hdisj]
      refine congrArg Finset.card (Finset.ext fun t => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ht, hx, _⟩ | ⟨ht, hx, _⟩) <;> exact ⟨ht, hx⟩
      · rintro ⟨ht, hx⟩
        rcases hhit_pair t ht x hx with ⟨g', ⟨hg'x, hg'⟩, _⟩
        rcases hcov g' with rfl | rfl | rfl | rfl
        · exact ((Finset.mem_filter.mp ht).2 ▸ hg' |> a.2).elim
        · exact (hg'x rfl).elim
        · exact Or.inl ⟨ht, hx, hg'⟩
        · exact Or.inr ⟨ht, hx, hg'⟩
    have hcov_all : ∀ g : Fin 4, g = i ∨ g = j ∨ g = u ∨ g = v := by
      intro g
      by_cases hgi : g = i; · exact Or.inl hgi
      by_cases hgj : g = j; · exact Or.inr (Or.inl hgj)
      exact Or.inr (Or.inr ((hmem_rem g).mpr ⟨hgi, hgj⟩))
    have h1 := hsplit_sum j u v hij.symm hu.1 hv.1 hu.2.symm hv.2.symm huv
      (fun g => hcov_all g)
    have h2 := hsplit_sum u j v hu.1 hij.symm hv.1 hu.2 huv hv.2.symm
      (fun g => by
        rcases hcov_all g with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
    have h3 := hsplit_sum v j u hv.1 hij.symm hu.1 hv.2 huv.symm hu.2.symm
      (fun g => by
        rcases hcov_all g with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h))
    have hsym : ∀ x y, N x y = N y x := fun x y => congrArg Finset.card (Finset.ext fun t => by simp only [Finset.mem_filter]; exact ⟨fun ⟨ht, h1, h2⟩ => ⟨ht, h2, h1⟩, fun ⟨ht, h1, h2⟩ => ⟨ht, h2, h1⟩⟩)
    have hNuv : N u v = 1 := by
      rw [hsym u j] at h2; rw [hsym v j, hsym v u] at h3; omega
    rcases Finset.card_eq_one.mp hNuv with ⟨t₀, ht₀_eq⟩
    have ht₀_mem : t₀ ∈ T.filter fun t => hitsGroup t u ∧ hitsGroup t v := by
      rw [ht₀_eq]; simp
    rcases Finset.mem_filter.mp ht₀_mem with ⟨ht₀_T, ht₀_u, ht₀_v⟩
    have ht₀_i : coord i t₀ = a.1 := (Finset.mem_filter.mp ht₀_T).2
    have hb_notY : (j, coord j t₀) ∉ Y := by
      intro hbY
      rcases hhit_pair t₀ ht₀_T j hbY with ⟨g', _, hgu⟩
      exact huv ((hgu u ⟨hu.2, ht₀_u⟩).trans (hgu v ⟨hv.2, ht₀_v⟩).symm)
    refine ⟨⟨coord j t₀, hb_notY⟩, ⟨t₀, ht₀_i, rfl, ⟨(u, coord u t₀), ht₀_u, by simp [inc, molsInc, coord]⟩⟩, ?_⟩
    rintro ⟨b', hb'⟩ ⟨t', ht'_i, ht'_j, ⟨⟨g, c⟩, hgcY, hinc⟩⟩
    simp only [inc, molsInc, beq_iff_eq] at hinc
    subst hinc
    have ht'_T : t' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'_i⟩
    have hg_ne_i : g ≠ i := fun h => by rw [h] at hgcY; exact a.2 (ht'_i ▸ hgcY)
    have hg_ne_j : g ≠ j := fun h => by rw [h] at hgcY; dsimp only at ht'_j; exact hb' (by rwa [← ht'_j])
    have hguv : g = u ∨ g = v := (hmem_rem g).mpr ⟨hg_ne_i, hg_ne_j⟩
    rcases hhit_pair t' ht'_T g hgcY with ⟨g', ⟨hg'g, hg'Y⟩, _⟩
    have hg'_ne_i : g' ≠ i := fun h => by rw [h] at hg'Y; exact a.2 (ht'_i ▸ hg'Y)
    have hg'_ne_j : g' ≠ j := fun h => by rw [h] at hg'Y; dsimp only at ht'_j; exact hb' (by rwa [← ht'_j])
    have hg'uv : g' = u ∨ g' = v := (hmem_rem g').mpr ⟨hg'_ne_i, hg'_ne_j⟩
    have ht'_both : hitsGroup t' u ∧ hitsGroup t' v := by
      rcases hguv with rfl | rfl <;> rcases hg'uv with rfl | rfl
      · exact (hg'g rfl).elim
      · exact ⟨hgcY, hg'Y⟩
      · exact ⟨hg'Y, hgcY⟩
      · exact (hg'g rfl).elim
    have ht'_eq : t' = t₀ := by
      have hm : t' ∈ T.filter fun t => hitsGroup t u ∧ hitsGroup t v :=
        Finset.mem_filter.mpr ⟨ht'_T, ht'_both⟩
      rw [ht₀_eq, Finset.mem_singleton] at hm
      exact hm
    exact Subtype.ext (by rw [← ht'_j, ht'_eq])
  -- Define matching bijections m_{ij} : Z i ≃ Z j
  let mFun (i j : Fin 4) (hij : i ≠ j) (a : Z i) : Z j :=
    Classical.choose (hmatch_exists i j hij a)
  have mSpec : ∀ (i j : Fin 4) (hij : i ≠ j) (a : Z i),
      ∃ t : Fin 6 × Fin 6, coord i t = a.1 ∧ coord j t = (mFun i j hij a).1 ∧
        (∃ p ∈ Y, inc p (Sum.inl t) = true) :=
    fun i j hij a => (Classical.choose_spec (hmatch_exists i j hij a)).1
  have mUniq : ∀ (i j : Fin 4) (hij : i ≠ j) (a : Z i) (b : Z j),
      (∃ t : Fin 6 × Fin 6, coord i t = a.1 ∧ coord j t = b.1 ∧
        (∃ p ∈ Y, inc p (Sum.inl t) = true)) → b = mFun i j hij a :=
    fun i j hij a b hb => (Classical.choose_spec (hmatch_exists i j hij a)).2 b hb
  have mInv : ∀ (i j : Fin 4) (hij : i ≠ j) (a : Z i),
      mFun j i hij.symm (mFun i j hij a) = a := by
    intro i j hij a
    rcases mSpec i j hij a with ⟨t, h1, h2, hy⟩
    exact (mUniq j i hij.symm (mFun i j hij a) a ⟨t, h2, h1, hy⟩).symm
  let mEquiv (i j : Fin 4) (hij : i ≠ j) : Z i ≃ Z j :=
    { toFun := mFun i j hij
      invFun := mFun j i hij.symm
      left_inv := mInv i j hij
      right_inv := mInv j i hij.symm }
  let e0 : Fin 4 ≃ Z 0 := (Fintype.equivFinOfCardEq (hZ_card 0)).symm
  let e : (i : Fin 4) → Fin 4 ≃ Z i := fun i =>
    match i with
    | 0 => e0
    | 1 => e0.trans (mEquiv 0 1 (by decide))
    | 2 => e0.trans (mEquiv 0 2 (by decide))
    | 3 => e0.trans (mEquiv 0 3 (by decide))
  let m12 : Equiv.Perm (Fin 4) := (e 1).trans ((mEquiv 1 2 (by decide)).trans (e 2).symm)
  -- Helper: unique block P_{ij}(a) hits Y in the other two groups
  have hP_hits : ∀ (i j : Fin 4) (hij : i ≠ j) (a : Z i) (t : Fin 6 × Fin 6),
      coord i t = a.1 → coord j t = (mFun i j hij a).1 →
      (∃ p ∈ Y, inc p (Sum.inl t) = true) →
      ∀ g : Fin 4, g ≠ i → g ≠ j → hitsGroup t g := by
    intro i j hij a t hti htj ⟨⟨g₀, c₀⟩, hg₀Y, hinc⟩ g hgi hgj
    simp only [inc, molsInc, beq_iff_eq] at hinc; subst hinc
    have hcard_eq : (Finset.univ.filter fun g' : Fin 4 => hitsGroup t g').card =
        (Y.filter fun p => inc p (Sum.inl t) = true).card := by
      refine Finset.card_bij (fun g' _ => (g', coord g' t)) ?_ ?_ ?_
      · intro g' hg'; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg').2, by simp [inc, molsInc, coord]⟩
      · intro _ _ _ _ h; exact congrArg Prod.fst h
      · intro ⟨g', c'⟩ hp
        simp only [Finset.mem_filter, inc, molsInc, beq_iff_eq] at hp
        exact ⟨g', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show (g', coord g' t) ∈ Y; rw [show coord g' t = molsCoord A B g' t from rfl, hp.2]; exact hp.1⟩,
          Prod.ext rfl hp.2⟩
    have hpos : 0 < (Y.filter fun p => inc p (Sum.inl t) = true).card :=
      Finset.card_pos.mpr ⟨(g₀, coord g₀ t), Finset.mem_filter.mpr ⟨hg₀Y, by simp [inc, molsInc, coord]⟩⟩
    have h2 : (Finset.univ.filter fun g' : Fin 4 => hitsGroup t g').card = 2 := by
      rw [hcard_eq]
      rcases hkb_02 (Sum.inl t) with h0 | h2
      · exact (Nat.lt_irrefl 0 (h0 ▸ hpos)).elim
      · exact h2
    have hsub : (Finset.univ.filter fun g' : Fin 4 => hitsGroup t g') ⊆
        (Finset.univ.erase i).erase j := by
      intro g' hg'
      have hh := (Finset.mem_filter.mp hg').2
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩⟩
      · rw [h] at hh; exact (mFun i j hij a).2 (htj ▸ hh)
      · rw [h] at hh; exact a.2 (hti ▸ hh)
    have hrc : ((Finset.univ.erase i).erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i)]
      decide
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hg_in : g ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hgj, Finset.mem_erase.mpr ⟨hgi, Finset.mem_univ _⟩⟩
    rw [← heq] at hg_in
    exact (Finset.mem_filter.mp hg_in).2
  -- Show m12 has no fixed points and no 3-cycles via 2-coloring in Y_3
  have hy3_card : (Finset.univ.filter fun a : Fin 6 => (3, a) ∈ Y).card = 2 := by
    have : (Finset.univ.filter fun a : Fin 6 => (3, a) ∈ Y).card = (Y.filter fun p => p.1 = 3).card := by
      refine Finset.card_bij (fun a _ => (3, a)) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, rfl⟩
      · intro _ _ _ _ h; exact congrArg Prod.snd h
      · rintro ⟨g, a⟩ hg
        simp only [Finset.mem_filter] at hg; rcases hg with ⟨hg1, rfl⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩, rfl⟩
    rw [this, hs_eq2 3]
  have hm12_bip : ∀ x : Fin 4, ∃ y1 y2 : Fin 6,
      (3, y1) ∈ Y ∧ (3, y2) ∈ Y ∧
      ∀ a b c : Fin 6, (3, a) ∈ Y → (3, b) ∈ Y → (3, c) ∈ Y →
        a ≠ b → b ≠ c → a = c := by
    rcases Finset.card_eq_two.mp hy3_card with ⟨y1, y2, _, hset⟩
    intro _
    refine ⟨y1, y2,
      (Finset.mem_filter.mp (show y1 ∈ Finset.univ.filter (fun a : Fin 6 => (3, a) ∈ Y) by rw [hset]; simp)).2,
      (Finset.mem_filter.mp (show y2 ∈ Finset.univ.filter (fun a : Fin 6 => (3, a) ∈ Y) by rw [hset]; simp)).2, ?_⟩
    intro a b c ha hb hc hab hbc
    have hma := Finset.ext_iff.mp hset a
    have hmb := Finset.ext_iff.mp hset b
    have hmc := Finset.ext_iff.mp hset c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha, hb, hc, Finset.mem_insert,
      Finset.mem_singleton, true_iff] at hma hmb hmc
    rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl <;> rcases hmc with rfl | rfl <;>
      first | rfl | exact (hab rfl).elim | exact (hbc rfl).elim
  have hne01 : (0 : Fin 4) ≠ 1 := by decide
  have hne02 : (0 : Fin 4) ≠ 2 := by decide
  have hne12 : (1 : Fin 4) ≠ 2 := by decide
  have hne03 : (0 : Fin 4) ≠ 3 := by decide
  have hne13 : (1 : Fin 4) ≠ 3 := by decide
  have hne23 : (2 : Fin 4) ≠ 3 := by decide
  let P01 (x : Fin 4) : Fin 6 × Fin 6 := Classical.choose (mSpec 0 1 hne01 (e 0 x))
  let P02 (x : Fin 4) : Fin 6 × Fin 6 := Classical.choose (mSpec 0 2 hne02 (e 0 x))
  let P12 (x : Fin 4) : Fin 6 × Fin 6 := Classical.choose (mSpec 1 2 hne12 (e 1 x))
  have hP01 : ∀ x, coord 0 (P01 x) = (e 0 x).1 ∧ coord 1 (P01 x) = (e 1 x).1 ∧
      hitsGroup (P01 x) 2 ∧ hitsGroup (P01 x) 3 := by
    intro x
    have h := Classical.choose_spec (mSpec 0 1 hne01 (e 0 x))
    exact ⟨h.1, h.2.1,
      hP_hits 0 1 hne01 (e 0 x) (P01 x) h.1 h.2.1 h.2.2 2 hne02.symm hne12.symm,
      hP_hits 0 1 hne01 (e 0 x) (P01 x) h.1 h.2.1 h.2.2 3 hne03.symm hne13.symm⟩
  have hP02 : ∀ x, coord 0 (P02 x) = (e 0 x).1 ∧ coord 2 (P02 x) = (e 2 x).1 ∧
      hitsGroup (P02 x) 1 ∧ hitsGroup (P02 x) 3 := by
    intro x
    have h := Classical.choose_spec (mSpec 0 2 hne02 (e 0 x))
    exact ⟨h.1, h.2.1,
      hP_hits 0 2 hne02 (e 0 x) (P02 x) h.1 h.2.1 h.2.2 1 hne01.symm hne12,
      hP_hits 0 2 hne02 (e 0 x) (P02 x) h.1 h.2.1 h.2.2 3 hne03.symm hne23.symm⟩
  have hP12 : ∀ x, coord 1 (P12 x) = (e 1 x).1 ∧ coord 2 (P12 x) = (e 2 (m12 x)).1 ∧
      hitsGroup (P12 x) 0 ∧ hitsGroup (P12 x) 3 := by
    intro x
    have h := Classical.choose_spec (mSpec 1 2 hne12 (e 1 x))
    have h2 : (mFun 1 2 hne12 (e 1 x)).1 = (e 2 (m12 x)).1 :=
      congrArg Subtype.val ((e 2).apply_symm_apply (mFun 1 2 hne12 (e 1 x))).symm
    exact ⟨h.1, h.2.1.trans h2,
      hP_hits 1 2 hne12 (e 1 x) (P12 x) h.1 h.2.1 h.2.2 0 hne01 hne02,
      hP_hits 1 2 hne12 (e 1 x) (P12 x) h.1 h.2.1 h.2.2 3 hne13.symm hne23.symm⟩
  have hcol_step : ∀ x : Fin 4, coord 3 (P01 (m12 x)) ≠ coord 3 (P01 x) := by
    intro x
    rcases hm12_bip x with ⟨_, _, _, _, hbip⟩
    have hne1 : coord 3 (P01 (m12 x)) ≠ coord 3 (P02 (m12 x)) := by
      intro heq
      rcases hcoord_uniq 0 3 hne03 (e 0 (m12 x)).1 (coord 3 (P01 (m12 x))) with ⟨_, _, htu⟩
      have hpeq : P01 (m12 x) = P02 (m12 x) :=
        (htu _ ⟨(hP01 (m12 x)).1, rfl⟩).trans (htu _ ⟨(hP02 (m12 x)).1, heq.symm⟩).symm
      have hh := (hP02 (m12 x)).2.2.1; change (1, coord 1 (P02 (m12 x))) ∈ Y at hh; rw [← hpeq, (hP01 (m12 x)).2.1] at hh; exact (e 1 (m12 x)).2 hh
    have hne2 : coord 3 (P02 (m12 x)) ≠ coord 3 (P12 x) := by
      intro heq
      rcases hcoord_uniq 2 3 hne23 (e 2 (m12 x)).1 (coord 3 (P02 (m12 x))) with ⟨_, _, htu⟩
      have hpeq : P02 (m12 x) = P12 x :=
        (htu _ ⟨(hP02 (m12 x)).2.1, rfl⟩).trans (htu _ ⟨(hP12 x).2.1, heq.symm⟩).symm
      have hh := (hP12 x).2.2.1; change (0, coord 0 (P12 x)) ∈ Y at hh; rw [← hpeq, (hP02 (m12 x)).1] at hh; exact (e 0 (m12 x)).2 hh
    have hne3 : coord 3 (P01 x) ≠ coord 3 (P12 x) := by
      intro heq
      rcases hcoord_uniq 1 3 hne13 (e 1 x).1 (coord 3 (P01 x)) with ⟨_, _, htu⟩
      have hpeq : P01 x = P12 x :=
        (htu _ ⟨(hP01 x).2.1, rfl⟩).trans (htu _ ⟨(hP12 x).1, heq.symm⟩).symm
      have hh := (hP12 x).2.2.1; change (0, coord 0 (P12 x)) ∈ Y at hh; rw [← hpeq, (hP01 x).1] at hh; exact (e 0 x).2 hh
    have heq12 : coord 3 (P01 (m12 x)) = coord 3 (P12 x) :=
      hbip _ _ _ (hP01 (m12 x)).2.2.2 (hP02 (m12 x)).2.2.2 (hP12 x).2.2.2 hne1 hne2
    rw [heq12]; exact hne3.symm
  have hm12_fix : ∀ x, m12 x ≠ x := fun x hx => hcol_step x (by rw [hx])
  have hm12_3 : ∀ x, m12 (m12 (m12 x)) ≠ x := by
    intro x h3
    rcases hm12_bip x with ⟨_, _, _, _, hbip⟩
    have h1 := hcol_step x
    have h2 := hcol_step (m12 x)
    have h3c := hcol_step (m12 (m12 x))
    rw [h3] at h3c
    have heq := hbip _ _ _ (hP01 x).2.2.2 (hP01 (m12 x)).2.2.2 (hP01 (m12 (m12 x))).2.2.2
      h1.symm h2.symm
    exact h3c heq
  rcases perm_fin4_conj m12 hm12_fix hm12_3 with ⟨σ, hσ⟩
  let e' (i : Fin 4) : Fin 4 ≃ Z i := σ.symm.trans (e i)
  let m12' : Nat → Nat := fun c =>
    if hc : c < 4 then (σ (m12 (σ.symm ⟨c, hc⟩))).val else 0
  have hm12'_eq : m12' = m12A ∨ m12' = m12B := by
    rcases hσ with hA | hB
    · left; funext c
      by_cases hc : c < 4
      · simp only [m12', hc, dite_true]; exact hA ⟨c, hc⟩
      · have h4 : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 := by omega
        match c with | 0 => exact (h4.1 rfl).elim | 1 => exact (h4.2.1 rfl).elim | 2 => exact (h4.2.2.1 rfl).elim | 3 => exact (h4.2.2.2 rfl).elim | _ + 4 => simp [m12', hc, m12A]
    · right; funext c
      by_cases hc : c < 4
      · simp only [m12', hc, dite_true]; exact hB ⟨c, hc⟩
      · have h4 : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 := by omega
        match c with | 0 => exact (h4.1 rfl).elim | 1 => exact (h4.2.1 rfl).elim | 2 => exact (h4.2.2.1 rfl).elim | 3 => exact (h4.2.2.2 rfl).elim | _ + 4 => simp [m12', hc, m12B]
  -- Construct L1, L2 on {(r, c) : Fin 4 × Fin 4 | r ≠ c}
  let tRC (r c : Fin 4) : Fin 6 × Fin 6 :=
    Classical.choose (hcoord_uniq 0 1 hne01 (e' 0 r).1 (e' 1 c).1)
  have htRC : ∀ r c, coord 0 (tRC r c) = (e' 0 r).1 ∧ coord 1 (tRC r c) = (e' 1 c).1 :=
    fun r c => (Classical.choose_spec (hcoord_uniq 0 1 hne01 (e' 0 r).1 (e' 1 c).1)).1
  have htRC_noY : ∀ r c : Fin 4, r ≠ c → ∀ g : Fin 4, (g, coord g (tRC r c)) ∉ Y := by
    intro r c hrc g hgY
    have hce : (e' 1 c) = mFun 0 1 (by decide) (e' 0 r) :=
      mUniq 0 1 hne01 (e' 0 r) (e' 1 c)
        ⟨tRC r c, (htRC r c).1, (htRC r c).2, ⟨(g, coord g (tRC r c)), hgY, by simp [inc, molsInc, coord]⟩⟩
    have hcr : e 1 (σ.symm c) = e 1 (σ.symm r) := hce
    exact hrc (σ.symm.injective ((e 1).injective hcr)).symm
  let L1 (r c : Fin 4) : Fin 4 :=
    if h : r ≠ c then (e' 2).symm ⟨coord 2 (tRC r c), htRC_noY r c h 2⟩ else 0
  let L2 (r c : Fin 4) : Fin 4 :=
    if h : r ≠ c then (e' 3).symm ⟨coord 3 (tRC r c), htRC_noY r c h 3⟩ else 0
  have hL1_coord : ∀ r c (h : r ≠ c), coord 2 (tRC r c) = (e' 2 (L1 r c)).1 := by
    intro r c h; dsimp only [L1]; rw [dif_pos h, Equiv.apply_symm_apply]
  have hL2_coord : ∀ r c (h : r ≠ c), coord 3 (tRC r c) = (e' 3 (L2 r c)).1 := by
    intro r c h; dsimp only [L2]; rw [dif_pos h, Equiv.apply_symm_apply]
  refine no_partial_td44 m12' hm12'_eq L1 L2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r c hrc heq
    have hc2 : coord 2 (tRC r c) = (e' 2 r).1 := by rw [hL1_coord r c hrc, heq]
    rcases mSpec 0 2 hne02 (e' 0 r) with ⟨tP, hP1, hP2, ⟨⟨g, a⟩, hgY, hinc⟩⟩
    rcases hcoord_uniq 0 2 hne02 (e' 0 r).1 (e' 2 r).1 with ⟨_, _, htu⟩
    have hteq : tRC r c = tP := (htu _ ⟨(htRC r c).1, hc2⟩).trans (htu _ ⟨hP1, hP2⟩).symm
    simp only [inc, molsInc, beq_iff_eq] at hinc; subst hinc
    exact htRC_noY r c hrc g (by rw [hteq]; exact hgY)
  · intro r c hrc heq
    have hmc : L1 r c = σ (m12 (σ.symm c)) := Fin.ext (by
      have hc := c.isLt; simp only [m12', hc, dite_true] at heq; exact heq)
    have hc2 : coord 2 (tRC r c) = (e 2 (m12 (σ.symm c))).1 := by
      rw [hL1_coord r c hrc, hmc]; dsimp only [e', Equiv.trans_apply]; rw [σ.symm_apply_apply]
    rcases mSpec 1 2 hne12 (e' 1 c) with ⟨tP, hP1, hP2, ⟨⟨g, a⟩, hgY, hinc⟩⟩
    have hP2' : (mFun 1 2 hne12 (e' 1 c)).1 = (e 2 (m12 (σ.symm c))).1 :=
      congrArg Subtype.val ((e 2).apply_symm_apply (mFun 1 2 hne12 (e 1 (σ.symm c)))).symm
    rcases hcoord_uniq 1 2 hne12 (e' 1 c).1 (e 2 (m12 (σ.symm c))).1 with ⟨_, _, htu⟩
    have hteq : tRC r c = tP :=
      (htu _ ⟨(htRC r c).2, hc2⟩).trans (htu _ ⟨hP1, hP2.trans hP2'⟩).symm
    simp only [inc, molsInc, beq_iff_eq] at hinc; subst hinc
    exact htRC_noY r c hrc g (by rw [hteq]; exact hgY)
  · intro r c₁ c₂ h1 h2 heq
    have hc2 : A (tRC r c₁).1 (tRC r c₁).2 = A (tRC r c₂).1 (tRC r c₂).2 := by
      change coord 2 (tRC r c₁) = coord 2 (tRC r c₂)
      rw [hL1_coord r c₁ h1, hL1_coord r c₂ h2, heq]
    have hr1 : (tRC r c₁).1 = (e' 0 r).1 := (htRC r c₁).1
    have hr2 : (tRC r c₂).1 = (e' 0 r).1 := (htRC r c₂).1
    rw [hr1, hr2] at hc2
    have hce := hA_row (e' 0 r).1 (tRC r c₁).2 (tRC r c₂).2 hc2
    exact (e' 1).injective (Subtype.ext ((htRC r c₁).2.symm.trans (hce.trans (htRC r c₂).2)))
  · intro r₁ r₂ c h1 h2 heq
    have hc2 : A (tRC r₁ c).1 (tRC r₁ c).2 = A (tRC r₂ c).1 (tRC r₂ c).2 := by
      change coord 2 (tRC r₁ c) = coord 2 (tRC r₂ c)
      rw [hL1_coord r₁ c h1, hL1_coord r₂ c h2, heq]
    have h1c : (tRC r₁ c).2 = (e' 1 c).1 := (htRC r₁ c).2
    have h2c : (tRC r₂ c).2 = (e' 1 c).1 := (htRC r₂ c).2
    rw [h1c, h2c] at hc2
    have hre := hA_col (tRC r₁ c).1 (tRC r₂ c).1 (e' 1 c).1 hc2
    exact (e' 0).injective (Subtype.ext ((htRC r₁ c).1.symm.trans (hre.trans (htRC r₂ c).1)))
  · intro r c hrc heq
    have hc3 : coord 3 (tRC r c) = (e' 3 r).1 := by rw [hL2_coord r c hrc, heq]
    rcases mSpec 0 3 hne03 (e' 0 r) with ⟨tP, hP1, hP2, ⟨⟨g, a⟩, hgY, hinc⟩⟩
    have h1 : (tRC r c).1 = tP.1 := (htRC r c).1.trans hP1.symm
    have hB_eq : B (tRC r c).1 (tRC r c).2 = B tP.1 tP.2 := hc3.trans hP2.symm
    rw [h1] at hB_eq
    have hteq : tRC r c = tP := Prod.ext h1 (hB_row tP.1 (tRC r c).2 tP.2 hB_eq)
    simp only [inc, molsInc, beq_iff_eq] at hinc; subst hinc
    exact htRC_noY r c hrc g (by rw [hteq]; exact hgY)
  · intro r c₁ c₂ h1 h2 heq
    have hc3 : B (tRC r c₁).1 (tRC r c₁).2 = B (tRC r c₂).1 (tRC r c₂).2 := by
      change coord 3 (tRC r c₁) = coord 3 (tRC r c₂)
      rw [hL2_coord r c₁ h1, hL2_coord r c₂ h2, heq]
    have hr1 : (tRC r c₁).1 = (e' 0 r).1 := (htRC r c₁).1
    have hr2 : (tRC r c₂).1 = (e' 0 r).1 := (htRC r c₂).1
    rw [hr1, hr2] at hc3
    have hce := hB_row (e' 0 r).1 (tRC r c₁).2 (tRC r c₂).2 hc3
    exact (e' 1).injective (Subtype.ext ((htRC r c₁).2.symm.trans (hce.trans (htRC r c₂).2)))
  · intro r₁ r₂ c h1 h2 heq
    have hc3 : B (tRC r₁ c).1 (tRC r₁ c).2 = B (tRC r₂ c).1 (tRC r₂ c).2 := by
      change coord 3 (tRC r₁ c) = coord 3 (tRC r₂ c)
      rw [hL2_coord r₁ c h1, hL2_coord r₂ c h2, heq]
    have h1c : (tRC r₁ c).2 = (e' 1 c).1 := (htRC r₁ c).2
    have h2c : (tRC r₂ c).2 = (e' 1 c).1 := (htRC r₂ c).2
    rw [h1c, h2c] at hc3
    have hre := hB_col (tRC r₁ c).1 (tRC r₂ c).1 (e' 1 c).1 hc3
    exact (e' 0).injective (Subtype.ext ((htRC r₁ c).1.symm.trans (hre.trans (htRC r₂ c).1)))
  · intro r₁ c₁ r₂ c₂ h1 h2 hA' hB'
    have hc2 : A (tRC r₁ c₁).1 (tRC r₁ c₁).2 = A (tRC r₂ c₂).1 (tRC r₂ c₂).2 := by
      change coord 2 (tRC r₁ c₁) = coord 2 (tRC r₂ c₂)
      rw [hL1_coord r₁ c₁ h1, hL1_coord r₂ c₂ h2, hA']
    have hc3 : B (tRC r₁ c₁).1 (tRC r₁ c₁).2 = B (tRC r₂ c₂).1 (tRC r₂ c₂).2 := by
      change coord 3 (tRC r₁ c₁) = coord 3 (tRC r₂ c₂)
      rw [hL2_coord r₁ c₁ h1, hL2_coord r₂ c₂ h2, hB']
    obtain ⟨hr, hc⟩ := hAB_inj _ _ _ _ hc2 hc3
    exact ⟨(e' 0).injective (Subtype.ext ((htRC r₁ c₁).1.symm.trans (hr.trans (htRC r₂ c₂).1))),
           (e' 1).injective (Subtype.ext ((htRC r₁ c₁).2.symm.trans (hc.trans (htRC r₂ c₂).2)))⟩

end OMA.P_mo_171693_c2

theorem OMA.solution : type_of% @OMA.S_mo_171693_c2.main :=
  ⟨⟨2, 2, by omega, by omega, by decide, OMA.P_mo_171693_c2.not_hasCube_two_of_two_le (by omega)⟩,
   OMA.P_mo_171693_c2.hasCube_dim_one,
   OMA.P_mo_171693_c2.hasCube_order_two_iff,
   OMA.P_mo_171693_c2.hasCube_mul,
   OMA.P_mo_171693_c2.hasCube_primePow,
   OMA.P_mo_171693_c2.hasCube_not_two_mod_four,
   OMA.P_mo_171693_c2.hasCube_two_ten,
   OMA.P_mo_171693_c2.not_hasCube_two_six⟩
