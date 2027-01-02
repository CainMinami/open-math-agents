-- Credit: @CainMinami
import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2
import Mathlib

namespace OMA.P_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2_H1

open Finset

section BinomialCongruence

private lemma prod_Ico_sub_eq_descFactorial (n k : ℕ) (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Ico 1 k, (n - i) = (n - 1).descFactorial (k - 1) := by
  rw [Nat.descFactorial_eq_prod_range]
  refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    omega

private lemma prod_Ico_id_eq_factorial (k : ℕ) (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Ico 1 k, i = (k - 1).factorial := by
  have h : ∏ i ∈ Finset.range (k - 1), (i + 1) = (k - 1).factorial := by
    rw [Finset.prod_range_add_one_eq_factorial]
  rw [← h]
  refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h'
    simp only [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    omega

private lemma choose_prime_pow_congr {p r M : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hM_pos : 1 ≤ M) (hM_dvd : p ^ (r - 1) ∣ M) :
    (((p * M - 1).choose (p ^ r - 1) : ℤ) - ((M - 1).choose (p ^ (r - 1) - 1) : ℤ)) ≡ 0 [ZMOD (p ^ r : ℤ)] := by
  have hp_pos : 0 < p := hp.pos
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp_pos
  have hpr1_pos : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp_pos
  have hpr_eq : p ^ r = p * p ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hM_ge : p ^ (r - 1) ≤ M := Nat.le_of_dvd (by omega) hM_dvd
  have hpM_ge : p ^ r ≤ p * M := by
    rw [hpr_eq]
    exact Nat.mul_le_mul_left p hM_ge
  let S := Finset.Ico 1 (p ^ r)
  let I := S.filter (fun k => ¬ p ∣ k)
  let J := S.filter (fun k => p ∣ k)
  have hsplit_id : ∏ k ∈ S, k = (∏ k ∈ I, k) * (∏ k ∈ J, k) := by
    rw [← Finset.prod_filter_not_mul_prod_filter S (fun k => p ∣ k)]
  have hsplit_sub : ∏ k ∈ S, (p * M - k) = (∏ k ∈ I, (p * M - k)) * (∏ k ∈ J, (p * M - k)) := by
    rw [← Finset.prod_filter_not_mul_prod_filter S (fun k => p ∣ k)]
  have hJ_bij : ∀ f : ℕ → ℕ, ∏ k ∈ J, f k = ∏ j ∈ Finset.Ico 1 (p ^ (r - 1)), f (p * j) := by
    intro f
    refine Finset.prod_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [J, S, Finset.mem_filter, Finset.mem_Ico] at hk
      obtain ⟨⟨hk1, hk2⟩, hpk⟩ := hk
      simp only [Finset.mem_Ico]
      rcases hpk with ⟨j, rfl⟩
      have hj1 : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        subst this
        omega
      have hj2 : j < p ^ (r - 1) := by
        rw [hpr_eq] at hk2
        exact Nat.lt_of_mul_lt_mul_left hk2
      rw [Nat.mul_div_cancel_left j hp_pos]
      exact ⟨hj1, hj2⟩
    · intro k₁ hk₁ k₂ hk₂ hdiv
      simp only [J, Finset.mem_filter] at hk₁ hk₂
      rcases hk₁.2 with ⟨j₁, rfl⟩
      rcases hk₂.2 with ⟨j₂, rfl⟩
      rw [Nat.mul_div_cancel_left j₁ hp_pos, Nat.mul_div_cancel_left j₂ hp_pos] at hdiv
      rw [hdiv]
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp_pos⟩
      simp only [J, S, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
      · exact Nat.mul_pos hp_pos hj.1
      · rw [hpr_eq]
        exact Nat.mul_lt_mul_of_pos_left hj.2 hp_pos
    · intro k hk
      simp only [J, Finset.mem_filter] at hk
      rw [Nat.mul_div_cancel' hk.2]
  have hJ_id : ∏ k ∈ J, k = p ^ (p ^ (r - 1) - 1) * (p ^ (r - 1) - 1).factorial := by
    rw [hJ_bij (fun k => k), Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
      prod_Ico_id_eq_factorial _ hpr1_pos]
  have hJ_sub : ∏ k ∈ J, (p * M - k) =
      p ^ (p ^ (r - 1) - 1) * ((p ^ (r - 1) - 1).factorial * (M - 1).choose (p ^ (r - 1) - 1)) := by
    rw [hJ_bij (fun k => p * M - k)]
    have hrewrite : ∀ j ∈ Finset.Ico 1 (p ^ (r - 1)), p * M - p * j = p * (M - j) := by
      intro j _; rw [← Nat.mul_sub_left_distrib]
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
      prod_Ico_sub_eq_descFactorial M _ hpr1_pos, Nat.descFactorial_eq_factorial_mul_choose]
  have hS_id : ∏ k ∈ S, k = (p ^ r - 1).factorial := prod_Ico_id_eq_factorial _ hpr_pos
  have hS_sub : ∏ k ∈ S, (p * M - k) = (p ^ r - 1).factorial * (p * M - 1).choose (p ^ r - 1) := by
    rw [prod_Ico_sub_eq_descFactorial (p * M) _ hpr_pos, Nat.descFactorial_eq_factorial_mul_choose]
  let A := ∏ k ∈ I, k
  let B := ∏ k ∈ I, (p * M - k)
  let C := p ^ (p ^ (r - 1) - 1) * (p ^ (r - 1) - 1).factorial
  have hC_pos : 0 < C := Nat.mul_pos (pow_pos hp_pos _) (Nat.factorial_pos _)
  have hnat_eq : A * (p * M - 1).choose (p ^ r - 1) = B * (M - 1).choose (p ^ (r - 1) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hC_pos
    calc
      C * (A * (p * M - 1).choose (p ^ r - 1))
          = (A * C) * (p * M - 1).choose (p ^ r - 1) := by ring
      _ = (p ^ r - 1).factorial * (p * M - 1).choose (p ^ r - 1) := by
          rw [← hS_id, hsplit_id, hJ_id]
      _ = ∏ k ∈ S, (p * M - k) := hS_sub.symm
      _ = B * (∏ k ∈ J, (p * M - k)) := hsplit_sub
      _ = C * (B * (M - 1).choose (p ^ (r - 1) - 1)) := by
          rw [hJ_sub]; dsimp [C]; ring
  have hz_eq : ((A : ZMod (p ^ r)) * ((p * M - 1).choose (p ^ r - 1) : ZMod (p ^ r))) =
      ((B : ZMod (p ^ r)) * ((M - 1).choose (p ^ (r - 1) - 1) : ZMod (p ^ r))) := by
    have h := congrArg (Nat.cast (R := ZMod (p ^ r))) hnat_eq
    simpa [Nat.cast_mul] using h
  have hI_card : I.card = p ^ (r - 1) * (p - 1) := by
    have hJ_card : J.card = p ^ (r - 1) - 1 := by
      have : J.card = (Finset.Ico 1 (p ^ (r - 1))).card := by
        refine Finset.card_bij (fun k _ => k / p) ?_ ?_ ?_
        · intro k hk
          simp only [J, S, Finset.mem_filter, Finset.mem_Ico] at hk
          obtain ⟨⟨hk1, hk2⟩, ⟨j, rfl⟩⟩ := hk
          simp only [Finset.mem_Ico]
          rw [Nat.mul_div_cancel_left j hp_pos]
          rw [hpr_eq] at hk2
          refine ⟨?_, Nat.lt_of_mul_lt_mul_left hk2⟩
          by_contra h0
          have : j = 0 := by omega
          subst this
          omega
        · intro k₁ hk₁ k₂ hk₂ hdiv
          simp only [J, Finset.mem_filter] at hk₁ hk₂
          rcases hk₁.2 with ⟨j₁, rfl⟩
          rcases hk₂.2 with ⟨j₂, rfl⟩
          rw [Nat.mul_div_cancel_left j₁ hp_pos, Nat.mul_div_cancel_left j₂ hp_pos] at hdiv
          rw [hdiv]
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp_pos⟩
          simp only [J, S, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨Nat.mul_pos hp_pos hj.1, by rw [hpr_eq]; exact Nat.mul_lt_mul_of_pos_left hj.2 hp_pos⟩,
            dvd_mul_right p j⟩
      rw [this, Nat.card_Ico]
    have hsum : I.card + J.card = S.card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (s := S) (fun k => p ∣ k)
    have hS_card : S.card = p ^ r - 1 := Nat.card_Ico 1 (p ^ r)
    have hmul : p ^ (r - 1) * (p - 1) = p ^ r - p ^ (r - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm, ← hpr_eq]
    omega
  have hneg1_pow : ((-1 : ZMod (p ^ r)) ^ I.card) = 1 := by
    by_cases hp2 : p = 2 ∧ r = 1
    · rcases hp2 with ⟨rfl, rfl⟩
      rw [hI_card]
      decide
    · have heven : Even I.card := by
        rw [hI_card]
        by_cases hp_eq2 : p = 2
        · have hr2 : 2 ≤ r := by omega
          have h2dvd : 2 ∣ p ^ (r - 1) := by
            rw [hp_eq2]
            exact dvd_pow_self 2 (by omega)
          rcases h2dvd with ⟨t, ht⟩
          exact ⟨t * (p - 1), by rw [ht]; ring⟩
        · have hodd : Odd p := hp.odd_of_ne_two hp_eq2
          rcases hodd with ⟨t, ht⟩
          exact ⟨p ^ (r - 1) * t, by
            have hsub : p - 1 = 2 * t := by omega
            rw [hsub]; ring⟩
      exact heven.neg_one_pow
  have hB_eq_A : (B : ZMod (p ^ r)) = (A : ZMod (p ^ r)) := by
    have hpM_dvd : p ^ r ∣ p * M := by
      rw [hpr_eq]
      exact Nat.mul_dvd_mul_left p hM_dvd
    have hpM_zero : ((p * M : ℕ) : ZMod (p ^ r)) = 0 :=
      (ZMod.natCast_eq_zero_iff (p * M) (p ^ r)).mpr hpM_dvd
    have hB_cast : (B : ZMod (p ^ r)) = ∏ k ∈ I, ((p * M - k : ℕ) : ZMod (p ^ r)) := by
      dsimp [B]; push_cast; rfl
    have hA_cast : (A : ZMod (p ^ r)) = ∏ k ∈ I, (k : ZMod (p ^ r)) := by
      dsimp [A]; push_cast; rfl
    rw [hB_cast, hA_cast]
    have hterm : ∀ k ∈ I, ((p * M - k : ℕ) : ZMod (p ^ r)) = -(k : ZMod (p ^ r)) := by
      intro k hk
      simp only [I, S, Finset.mem_filter, Finset.mem_Ico] at hk
      have hk_le : k ≤ p * M := le_trans (le_of_lt hk.1.2) hpM_ge
      rw [Nat.cast_sub hk_le, hpM_zero, zero_sub]
    rw [Finset.prod_congr rfl hterm, Finset.prod_neg, hneg1_pow, one_mul]
  have hA_cop : Nat.Coprime A (p ^ r) := by
    apply Nat.Coprime.pow_right r
    dsimp [A]
    apply Nat.Coprime.prod_left
    intro k hk
    simp only [I, Finset.mem_filter] at hk
    exact (hp.coprime_iff_not_dvd.mpr hk.2).symm
  have hA_unit : IsUnit (A : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime A (p ^ r)).mpr hA_cop
  rw [hB_eq_A] at hz_eq
  have hchoose_eq : (((p * M - 1).choose (p ^ r - 1) : ℕ) : ZMod (p ^ r)) =
      (((M - 1).choose (p ^ (r - 1) - 1) : ℕ) : ZMod (p ^ r)) :=
    hA_unit.mul_left_cancel hz_eq
  rw [Int.ModEq, Int.zero_emod]
  apply Int.emod_eq_zero_of_dvd
  rw [show (p ^ r : ℤ) = ((p ^ r : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr hchoose_eq

end BinomialCongruence

section BurnsideAction

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

private abbrev SubsetCard (G : Type*) (n : ℕ) := {A : Finset G // A.card = n}

private instance instMulActionSubsetCard (n : ℕ) : MulAction G (SubsetCard G n) where
  smul g A := ⟨A.1.image (· * g⁻¹), by
    rw [Finset.card_image_of_injective _ (mul_left_injective g⁻¹), A.2]⟩
  one_smul A := by
    apply Subtype.ext
    change A.1.image (· * (1 : G)⁻¹) = A.1
    ext x
    simp
  mul_smul g h A := by
    apply Subtype.ext
    change A.1.image (· * (g * h)⁻¹) = (A.1.image (· * h⁻¹)).image (· * g⁻¹)
    ext x
    simp only [Finset.mem_image, mul_inv_rev]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * h⁻¹, ⟨a, ha, rfl⟩, by group⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by group⟩

omit [Fintype G] in
private lemma mem_fixedBy_iff_coset_closed {n : ℕ} (x : G) (A : SubsetCard G n) :
    A ∈ MulAction.fixedBy (SubsetCard G n) x ↔
      ∀ y ∈ A.1, ∀ z : G, (QuotientGroup.mk (s := Subgroup.zpowers x) z =
        QuotientGroup.mk (s := Subgroup.zpowers x) y) → z ∈ A.1 := by
  constructor
  · intro hfix y hy z hq
    have hsmul : A.1.image (· * x⁻¹) = A.1 := congrArg Subtype.val hfix
    have hstep_inv : ∀ a : G, a ∈ A.1 → a * x⁻¹ ∈ A.1 := by
      intro a ha
      rw [← hsmul]
      exact Finset.mem_image_of_mem _ ha
    have hstep_mul : ∀ a : G, a ∈ A.1 → a * x ∈ A.1 := by
      intro a ha
      have : a ∈ A.1.image (· * x⁻¹) := hsmul.symm ▸ ha
      rcases Finset.mem_image.mp this with ⟨b, hb, hba⟩
      have : b = a * x := by
        calc b = b * x⁻¹ * x := by group
        _ = a * x := by rw [hba]
      rwa [← this]
    have hstep_zpow : ∀ (m : ℤ) (a : G), a ∈ A.1 → a * x ^ m ∈ A.1 := by
      intro m
      induction m using Int.induction_on with
      | zero => intro a ha; simpa using ha
      | succ k ih =>
        intro a ha
        have h1 := ih a ha
        have h2 := hstep_mul (a * x ^ (k : ℤ)) h1
        simpa [zpow_add, mul_assoc] using h2
      | pred k ih =>
        intro a ha
        have h1 := ih a ha
        have h2 := hstep_inv (a * x ^ (-(k : ℤ))) h1
        simpa [zpow_sub, mul_assoc] using h2
    have hrel : y⁻¹ * z ∈ Subgroup.zpowers x := QuotientGroup.eq.mp hq.symm
    rcases Subgroup.mem_zpowers_iff.mp hrel with ⟨m, hm⟩
    have hz : z = y * x ^ m := by
      rw [hm]; group
    rw [hz]
    exact hstep_zpow m y hy
  · intro hclosed
    apply Subtype.ext
    change A.1.image (· * x⁻¹) = A.1
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
      apply hclosed y hy (y * x⁻¹)
      rw [QuotientGroup.eq]
      have : (y * x⁻¹)⁻¹ * y = x := by group
      rw [this]
      exact Subgroup.mem_zpowers x
    · rw [Finset.card_image_of_injective _ (mul_left_injective x⁻¹)]

omit [DecidableEq G] in
private lemma card_fiber_quotient_zpowers (x : G) (c : G ⧸ Subgroup.zpowers x) :
    (Finset.univ.filter (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y = c)).card =
      orderOf x := by
  classical
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have hcard_H : Fintype.card (Subgroup.zpowers x) = orderOf x := Fintype.card_zpowers
  rw [← hcard_H]
  refine Finset.card_bij
    (fun y hy => (⟨g⁻¹ * y, QuotientGroup.eq.mp (Finset.mem_filter.mp hy).2.symm⟩ : Subgroup.zpowers x))
    ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro y₁ _ y₂ _ h
    exact mul_left_cancel (congrArg Subtype.val h)
  · intro h _
    refine ⟨g * h.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [QuotientGroup.eq]
      have : (g * h.1)⁻¹ * g = h.1⁻¹ := by group
      rw [this]
      exact (Subgroup.zpowers x).inv_mem h.2
    · apply Subtype.ext
      group

omit [DecidableEq G] in
private lemma card_preimage_quotient_zpowers (x : G)
    (B : Finset (G ⧸ Subgroup.zpowers x)) :
    (Finset.univ.filter (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y ∈ B)).card =
      B.card * orderOf x := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := QuotientGroup.mk (s := Subgroup.zpowers x))
    (s := Finset.univ.filter (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y ∈ B))
    (t := B) (fun y hy => (Finset.mem_filter.mp hy).2)
  rw [hfib]
  have hterm : ∀ c ∈ B,
      ((Finset.univ.filter (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y ∈ B)).filter
        (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y = c)).card = orderOf x := by
    intro c hc
    have hfilt : (Finset.univ.filter (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y ∈ B)).filter
        (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y = c) =
        Finset.univ.filter (fun y : G => QuotientGroup.mk (s := Subgroup.zpowers x) y = c) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hc, h⟩⟩
    rw [hfilt]
    exact card_fiber_quotient_zpowers x c
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma card_fixedBy_subsetCard (n : ℕ) (x : G) :
    Nat.card (MulAction.fixedBy (SubsetCard G n) x) =
      if orderOf x ∣ n then (Fintype.card G / orderOf x).choose (n / orderOf x) else 0 := by
  classical
  let H := Subgroup.zpowers x
  let q : G → G ⧸ H := QuotientGroup.mk
  have hk_pos : 0 < orderOf x := orderOf_pos x
  have hcard_H : Fintype.card H = orderOf x := Fintype.card_zpowers
  have hcard_Q : Fintype.card (G ⧸ H) = Fintype.card G / orderOf x := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_H] at hmul
    exact (Nat.div_eq_of_eq_mul_left hk_pos hmul).symm
  split_ifs with hdvd
  · let e : MulAction.fixedBy (SubsetCard G n) x ≃ SubsetCard (G ⧸ H) (n / orderOf x) :=
      { toFun := fun A =>
          ⟨A.1.1.image q, by
            have hclosed := (mem_fixedBy_iff_coset_closed x A.1).mp A.2
            have heq : A.1.1 = Finset.univ.filter (fun y : G => q y ∈ A.1.1.image q) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hy; exact ⟨y, hy, rfl⟩
              · rintro ⟨a, ha, hqa⟩; exact hclosed a ha y hqa.symm
            have hcard := card_preimage_quotient_zpowers x (A.1.1.image q)
            rw [← heq, A.1.2] at hcard
            exact (Nat.div_eq_of_eq_mul_left hk_pos hcard).symm⟩
        invFun := fun B =>
          ⟨⟨Finset.univ.filter (fun y : G => q y ∈ B.1), by
            rw [card_preimage_quotient_zpowers x B.1, B.2, Nat.div_mul_cancel hdvd]⟩,
           (mem_fixedBy_iff_coset_closed x _).mpr (by
            intro y hy z hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            change q z = q y at hq
            rwa [hq])⟩
        left_inv := fun A => by
          apply Subtype.ext
          apply Subtype.ext
          have hclosed := (mem_fixedBy_iff_coset_closed x A.1).mp A.2
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, hqa⟩; exact hclosed a ha y hqa.symm
          · intro hy; exact ⟨y, hy, rfl⟩
        right_inv := fun B => by
          apply Subtype.ext
          ext c
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hc
            obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
            exact ⟨y, hc, rfl⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    have hcard_sub : Fintype.card (SubsetCard (G ⧸ H) (n / orderOf x)) =
        (Fintype.card (G ⧸ H)).choose (n / orderOf x) := by
      have h1 : Fintype.card (SubsetCard (G ⧸ H) (n / orderOf x)) =
          ((Finset.univ : Finset (G ⧸ H)).powersetCard (n / orderOf x)).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩
            invFun := fun B => ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, Finset.card_powersetCard, Finset.card_univ]
    rw [hcard_sub, hcard_Q]
  · have hempty : IsEmpty (MulAction.fixedBy (SubsetCard G n) x) := by
      refine ⟨fun A => ?_⟩
      have hclosed := (mem_fixedBy_iff_coset_closed x A.1).mp A.2
      have heq : A.1.1 = Finset.univ.filter (fun y : G => q y ∈ A.1.1.image q) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hy; exact ⟨y, hy, rfl⟩
        · rintro ⟨a, ha, hqa⟩; exact hclosed a ha y hqa.symm
      have hcard := card_preimage_quotient_zpowers x (A.1.1.image q)
      rw [← heq, A.1.2] at hcard
      exact hdvd ⟨(A.1.1.image q).card, by rw [mul_comm]; exact hcard⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero

private lemma frobenius_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, p ^ a ∣ Fintype.card G → p ^ a ∣ (Finset.univ.filter (fun x : G => x ^ (p ^ a) = 1)).card := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro hdvd
    rcases a with _ | a'
    · simp
    · let a := a' + 1
      have hp_pos : 0 < p := hp.pos
      have hpa_pos : 0 < p ^ a := pow_pos hp_pos a
      rcases hdvd with ⟨q, hcardG⟩
      have hq_pos : 0 < q := by
        have hG_pos : 0 < Fintype.card G := Fintype.card_pos
        by_contra h0
        have : q = 0 := by omega
        subst this
        omega
      classical
      have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (SubsetCard G (p ^ a))
      have hsum_fixed :
          ∑ x : G, Fintype.card (MulAction.fixedBy (SubsetCard G (p ^ a)) x) =
            ∑ j ∈ Finset.range (a + 1),
              (Finset.univ.filter (fun x : G => orderOf x = p ^ j)).card *
                ((p ^ (a - j) * q).choose (p ^ (a - j))) := by
        have hterm : ∀ x : G,
            Fintype.card (MulAction.fixedBy (SubsetCard G (p ^ a)) x) =
              if orderOf x ∣ p ^ a then (Fintype.card G / orderOf x).choose (p ^ a / orderOf x) else 0 := by
          intro x
          rw [← Nat.card_eq_fintype_card]
          exact card_fixedBy_subsetCard (p ^ a) x
        simp_rw [hterm]
        rw [← Finset.sum_filter]
        have hpart : (Finset.univ.filter (fun x : G => orderOf x ∣ p ^ a)) =
            (Finset.range (a + 1)).biUnion (fun j => Finset.univ.filter (fun x : G => orderOf x = p ^ j)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · intro h
            obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hp).mp h
            exact ⟨j, by omega, hjeq⟩
          · rintro ⟨j, hjlt, hjeq⟩
            rw [hjeq]
            exact pow_dvd_pow p (by omega)
        rw [hpart, Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro j hj
          have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : ∀ x ∈ Finset.univ.filter (fun x : G => orderOf x = p ^ j),
              (Fintype.card G / orderOf x).choose (p ^ a / orderOf x) =
                (p ^ (a - j) * q).choose (p ^ (a - j)) := by
            intro x hx
            rw [(Finset.mem_filter.mp hx).2, hcardG]
            have hpow : p ^ a = p ^ j * p ^ (a - j) := by
              rw [← pow_add, Nat.add_sub_of_le hjle]
            have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
            rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ hpj_pos, Nat.mul_div_cancel_left _ hpj_pos]
          rw [Finset.sum_congr rfl hsub, Finset.sum_const, smul_eq_mul]
        · intro j₁ _ j₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hpoweq : p ^ j₁ = p ^ j₂ := h1.symm.trans h2
          exact hne (Nat.pow_right_injective hp.two_le hpoweq)
      let N : ℕ → ℕ := fun j => (Finset.univ.filter (fun x : G => orderOf x = p ^ j)).card
      let S : ℕ → ℕ := fun j => (Finset.univ.filter (fun x : G => x ^ (p ^ j) = 1)).card
      let c : ℕ → ℕ := fun j => (p ^ (a - j) * q - 1).choose (p ^ (a - j) - 1)
      have hchoose_factor : ∀ j ∈ Finset.range (a + 1),
          (p ^ (a - j) * q).choose (p ^ (a - j)) = q * c j := by
        intro j _
        have hpos : 1 ≤ p ^ (a - j) := Nat.one_le_pow _ _ hp_pos
        have hpos2 : 1 ≤ p ^ (a - j) * q := Nat.mul_pos hpos hq_pos
        have habs := Nat.add_one_mul_choose_eq (p ^ (a - j) * q - 1) (p ^ (a - j) - 1)
        rw [Nat.sub_add_cancel hpos2, Nat.sub_add_cancel hpos] at habs
        have hmul : p ^ (a - j) * (p ^ (a - j) * q).choose (p ^ (a - j)) =
            p ^ (a - j) * (q * c j) := by
          dsimp [c]
          calc
            p ^ (a - j) * (p ^ (a - j) * q).choose (p ^ (a - j))
                = (p ^ (a - j) * q).choose (p ^ (a - j)) * p ^ (a - j) := mul_comm _ _
            _ = (p ^ (a - j) * q) * (p ^ (a - j) * q - 1).choose (p ^ (a - j) - 1) := habs.symm
            _ = p ^ (a - j) * (q * (p ^ (a - j) * q - 1).choose (p ^ (a - j) - 1)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hsum_q :
          q * (∑ j ∈ Finset.range (a + 1), N j * c j) =
            q * (Fintype.card (MulAction.orbitRel.Quotient G (SubsetCard G (p ^ a))) * p ^ a) := by
        rw [Finset.mul_sum]
        calc
          ∑ j ∈ Finset.range (a + 1), q * (N j * c j)
              = ∑ j ∈ Finset.range (a + 1), N j * (q * c j) := by
                apply Finset.sum_congr rfl; intro j _; ring
          _ = ∑ j ∈ Finset.range (a + 1), N j * ((p ^ (a - j) * q).choose (p ^ (a - j))) := by
                apply Finset.sum_congr rfl; intro j hj; rw [hchoose_factor j hj]
          _ = ∑ x : G, Fintype.card (MulAction.fixedBy (SubsetCard G (p ^ a)) x) := hsum_fixed.symm
          _ = Fintype.card (MulAction.orbitRel.Quotient G (SubsetCard G (p ^ a))) * Fintype.card G := hburn
          _ = q * (Fintype.card (MulAction.orbitRel.Quotient G (SubsetCard G (p ^ a))) * p ^ a) := by
                rw [hcardG]; ring
      have hsum_eq : ∑ j ∈ Finset.range (a + 1), N j * c j =
          Fintype.card (MulAction.orbitRel.Quotient G (SubsetCard G (p ^ a))) * p ^ a :=
        Nat.eq_of_mul_eq_mul_left hq_pos hsum_q
      have hS0 : S 0 = N 0 := by
        dsimp [S, N]
        congr 1
        ext x
        simp [orderOf_eq_one_iff]
      have hS_step : ∀ j : ℕ, S (j + 1) = S j + N (j + 1) := by
        intro j
        dsimp [S, N]
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            ← orderOf_dvd_iff_pow_eq_one]
          constructor
          · intro h
            obtain ⟨t, htle, hteq⟩ := (Nat.dvd_prime_pow hp).mp h
            by_cases ht : t = j + 1
            · right; rw [hteq, ht]
            · left; rw [hteq]; exact pow_dvd_pow p (by omega)
          · rintro (h | h)
            · exact dvd_trans h (pow_dvd_pow p (Nat.le_succ j))
            · rw [h]
        · rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 : orderOf x ∣ p ^ j := orderOf_dvd_of_pow_eq_one (Finset.mem_filter.mp hx₁).2
          have h2 : orderOf x = p ^ (j + 1) := (Finset.mem_filter.mp hx₂).2
          rw [h2] at h1
          have hle := Nat.le_of_dvd (pow_pos hp_pos j) h1
          have hlt : p ^ j < p ^ (j + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)
          omega
      have hparts : ∀ k : ℕ,
          ∑ j ∈ Finset.range (k + 1), (N j : ZMod (p ^ a)) * (c j : ZMod (p ^ a)) =
            (S k : ZMod (p ^ a)) * (c k : ZMod (p ^ a)) +
              ∑ j ∈ Finset.range k, (S j : ZMod (p ^ a)) *
                ((c j : ZMod (p ^ a)) - (c (j + 1) : ZMod (p ^ a))) := by
        intro k
        induction k with
        | zero => simp [hS0]
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk, Finset.sum_range_succ]
          have hNk : (N (k + 1) : ZMod (p ^ a)) = (S (k + 1) : ZMod (p ^ a)) - (S k : ZMod (p ^ a)) := by
            have hcast := congrArg (Nat.cast (R := ZMod (p ^ a))) (hS_step k)
            push_cast at hcast
            linear_combination -hcast
          rw [hNk]
          ring
      have hzero : ∑ j ∈ Finset.range (a + 1), (N j : ZMod (p ^ a)) * (c j : ZMod (p ^ a)) = 0 := by
        have hcast := congrArg (Nat.cast (R := ZMod (p ^ a))) hsum_eq
        simp only [Nat.cast_sum, Nat.cast_mul] at hcast
        rw [hcast, ZMod.natCast_self, mul_zero]
      rw [hparts a] at hzero
      have hsum_zero : ∑ j ∈ Finset.range a, (S j : ZMod (p ^ a)) *
          ((c j : ZMod (p ^ a)) - (c (j + 1) : ZMod (p ^ a))) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < a := Finset.mem_range.mp hj
        have hpj_dvd_G : p ^ j ∣ Fintype.card G := by
          rw [hcardG]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p (le_of_lt hjlt)) q
        have hSj_dvd : p ^ j ∣ S j := ih j hjlt hpj_dvd_G
        have hcong : (((c j : ℤ) - (c (j + 1) : ℤ)) : ℤ) ≡ 0 [ZMOD (p ^ (a - j) : ℤ)] := by
          have hr : 1 ≤ a - j := by omega
          have hM_pos : 1 ≤ p ^ (a - j - 1) * q := Nat.mul_pos (Nat.one_le_pow _ _ hp_pos) hq_pos
          have hM_dvd : p ^ (a - j - 1) ∣ p ^ (a - j - 1) * q := dvd_mul_right _ _
          have h1 := choose_prime_pow_congr hp hr hM_pos hM_dvd
          have hpM : p * (p ^ (a - j - 1) * q) = p ^ (a - j) * q := by
            rw [← mul_assoc, ← pow_succ', show a - j - 1 + 1 = a - j by omega]
          have hsub : a - (j + 1) = a - j - 1 := by omega
          dsimp [c]
          rwa [hpM, ← hsub] at h1
        have hc_dvd : (p ^ (a - j) : ℤ) ∣ ((c j : ℤ) - (c (j + 1) : ℤ)) :=
          Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq] using hcong)
        have hSj_dvd_int : (p ^ j : ℤ) ∣ (S j : ℤ) := by exact_mod_cast hSj_dvd
        have hmul_dvd : (p ^ a : ℤ) ∣ (S j : ℤ) * ((c j : ℤ) - (c (j + 1) : ℤ)) := by
          have hpa_eq : (p ^ a : ℤ) = (p ^ j : ℤ) * (p ^ (a - j) : ℤ) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjlt)]
          rw [hpa_eq]
          exact mul_dvd_mul hSj_dvd_int hc_dvd
        have hmod : (((S j : ℤ) * ((c j : ℤ) - (c (j + 1) : ℤ)) : ℤ) : ZMod (p ^ a)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hmul_dvd)
        simpa using hmod
      have hca : c a = 1 := by
        dsimp [c]
        simp
      rw [hsum_zero, add_zero, hca, Nat.cast_one, mul_one] at hzero
      exact (ZMod.natCast_eq_zero_iff (S a) (p ^ a)).mp hzero

end BurnsideAction

section FullFrobenius

private lemma dvd_mul_gcd_of_dvd_mul {d A B : ℕ} (h : d ∣ A * B) : d ∣ A * d.gcd B := by
  by_cases hd0 : d = 0
  · subst hd0; simp at h ⊢; rcases h with rfl | rfl <;> simp
  · have hg_pos : 0 < d.gcd B := Nat.gcd_pos_of_pos_left B (Nat.pos_of_ne_zero hd0)
    have hcop : Nat.Coprime (d / d.gcd B) (B / d.gcd B) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdiv : d / d.gcd B ∣ A * (B / d.gcd B) := by
      apply Nat.dvd_of_mul_dvd_mul_right hg_pos
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d B), mul_assoc,
        Nat.div_mul_cancel (Nat.gcd_dvd_right d B)]
      exact h
    have hA : d / d.gcd B ∣ A := hcop.dvd_of_dvd_mul_right hdiv
    have hmul := Nat.mul_dvd_mul_right hA (d.gcd B)
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left d B)] at hmul

private lemma frobenius_prime_pow_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p e m : ℕ} (hp : p.Prime) (hcop : Nat.Coprime (p ^ e) m) (hdvd : p ^ e ∣ Fintype.card G) :
    p ^ e ∣ (Finset.univ.filter (fun x : G => x ^ (p ^ e * m) = 1)).card := by
  classical
  let X := {v : G // v ^ m = 1}
  let r : ℤ := Nat.gcdA (p ^ e) m
  let s : ℤ := Nat.gcdB (p ^ e) m
  have hbez : ((p ^ e : ℕ) : ℤ) * r + (m : ℤ) * s = 1 := by
    have h := Nat.gcd_eq_gcd_ab (p ^ e) m
    rw [hcop.gcd_eq_one] at h
    simpa [r, s] using h.symm
  let e_decomp : {x : G // x ^ (p ^ e * m) = 1} ≃
      Σ v : X, {u : Subgroup.centralizer ({v.1} : Set G) // u ^ (p ^ e) = 1} :=
    { toFun := fun x =>
        let v : G := x.1 ^ (((p ^ e : ℕ) : ℤ) * r)
        let u : G := x.1 ^ ((m : ℤ) * s)
        have hv : v ^ m = 1 := by
          dsimp [v]
          rw [← zpow_natCast, ← zpow_mul,
            show ((p : ℤ) ^ e * r * (m : ℤ)) = ((p ^ e * m : ℕ) : ℤ) * r by push_cast; ring,
            zpow_mul, zpow_natCast, x.2, one_zpow]
        have hu_mem : u ∈ Subgroup.centralizer ({v} : Set G) := by
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          dsimp [v, u]
          rw [← zpow_add, ← zpow_add, add_comm]
        have hu_pow : (⟨u, hu_mem⟩ : Subgroup.centralizer ({v} : Set G)) ^ (p ^ e) = 1 := by
          apply Subtype.ext
          change u ^ (p ^ e) = 1
          dsimp [u]
          rw [← zpow_natCast, ← zpow_mul,
            show (m : ℤ) * s * ((p ^ e : ℕ) : ℤ) = ((p ^ e * m : ℕ) : ℤ) * s by push_cast; ring,
            zpow_mul, zpow_natCast, x.2, one_zpow]
        ⟨⟨v, hv⟩, ⟨⟨u, hu_mem⟩, hu_pow⟩⟩
      invFun := fun pvu =>
        let v := pvu.1.1
        let u := pvu.2.1.1
        have hcomm : Commute v u :=
          Subgroup.mem_centralizer_iff.mp pvu.2.1.2 v (Set.mem_singleton v)
        ⟨v * u, by
          rw [hcomm.mul_pow]
          have hv : v ^ (p ^ e * m) = 1 := by
            rw [mul_comm, pow_mul, pvu.1.2, one_pow]
          have hu : u ^ (p ^ e * m) = 1 := by
            have hu1 : u ^ (p ^ e) = 1 := congrArg Subtype.val pvu.2.2
            rw [pow_mul, hu1, one_pow]
          rw [hv, hu, mul_one]⟩
      left_inv := fun x => by
        apply Subtype.ext
        change x.1 ^ (((p ^ e : ℕ) : ℤ) * r) * x.1 ^ ((m : ℤ) * s) = x.1
        rw [← zpow_add, hbez, zpow_one]
      right_inv := fun pvu => by
        rcases pvu with ⟨⟨v, hv⟩, ⟨⟨u, hu_mem⟩, hu_pow⟩⟩
        have hcomm : Commute v u := Subgroup.mem_centralizer_iff.mp hu_mem v (Set.mem_singleton v)
        have hu1 : u ^ (p ^ e) = 1 := congrArg Subtype.val hu_pow
        have hu_r : u ^ (((p ^ e : ℕ) : ℤ) * r) = 1 := by
          rw [zpow_mul, zpow_natCast, hu1, one_zpow]
        have hv_s : v ^ ((m : ℤ) * s) = 1 := by
          rw [zpow_mul, zpow_natCast, hv, one_zpow]
        have hv_eq : (v * u) ^ (((p ^ e : ℕ) : ℤ) * r) = v := by
          rw [hcomm.mul_zpow, hu_r, mul_one]
          have h1 : ((p ^ e : ℕ) : ℤ) * r = 1 - (m : ℤ) * s := by linarith
          rw [h1, zpow_sub, zpow_one, hv_s, inv_one, mul_one]
        have hu_eq : (v * u) ^ ((m : ℤ) * s) = u := by
          rw [hcomm.mul_zpow, hv_s, one_mul]
          have h1 : (m : ℤ) * s = 1 - ((p ^ e : ℕ) : ℤ) * r := by linarith
          rw [h1, zpow_sub, zpow_one, hu_r, inv_one, mul_one]
        have hheq : ∀ (v₁ v₂ : X) (u₁ : Subgroup.centralizer ({v₁.1} : Set G))
            (u₂ : Subgroup.centralizer ({v₂.1} : Set G))
            (h₁ : u₁ ^ (p ^ e) = 1) (h₂ : u₂ ^ (p ^ e) = 1),
            v₁ = v₂ → u₁.1 = u₂.1 →
              (⟨u₁, h₁⟩ : {u : Subgroup.centralizer ({v₁.1} : Set G) // u ^ (p ^ e) = 1}) ≍
                (⟨u₂, h₂⟩ : {u : Subgroup.centralizer ({v₂.1} : Set G) // u ^ (p ^ e) = 1}) := by
          rintro v₁ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h₁ h₂ rfl rfl
          rfl
        exact Sigma.ext (Subtype.ext hv_eq) (hheq _ _ _ _ _ _ (Subtype.ext hv_eq) hu_eq) }
  have hcard_decomp :
      (Finset.univ.filter (fun x : G => x ^ (p ^ e * m) = 1)).card =
        ∑ v : X, Fintype.card {u : Subgroup.centralizer ({v.1} : Set G) // u ^ (p ^ e) = 1} := by
    rw [← Fintype.card_subtype, Fintype.card_congr e_decomp, Fintype.card_sigma]
  rw [hcard_decomp]
  let _instAct : MulAction (ConjAct G) X :=
    { smul := fun g v => ⟨g • v.1, by
        rw [ConjAct.smul_def, conj_pow, v.2, mul_one, mul_inv_cancel]⟩
      one_smul := fun v => Subtype.ext (one_smul _ _)
      mul_smul := fun g h v => Subtype.ext (mul_smul _ _ _) }
  let orb : X → MulAction.orbitRel.Quotient (ConjAct G) X := Quotient.mk''
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.dvd_sum
  intro q _
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  have hconst : ∀ v' ∈ Finset.univ.filter (fun x : X => orb x = orb v),
      Fintype.card {u : Subgroup.centralizer ({v'.1} : Set G) // u ^ (p ^ e) = 1} =
        Fintype.card {u : Subgroup.centralizer ({v.1} : Set G) // u ^ (p ^ e) = 1} := by
    intro v' hv'
    have hrel : MulAction.orbitRel (ConjAct G) X v' v :=
      Quotient.exact' (Finset.mem_filter.mp hv').2
    rcases hrel with ⟨g, hgv⟩
    have hv'eq : v'.1 = g • v.1 := (congrArg Subtype.val hgv).symm
    let a : G := ConjAct.ofConjAct g
    have hv'conj : v'.1 = a * v.1 * a⁻¹ := by
      rw [hv'eq, ConjAct.smul_def]
    refine Fintype.card_congr
      { toFun := fun u =>
          ⟨⟨a⁻¹ * u.1.1 * a, by
            rw [Subgroup.mem_centralizer_iff]
            intro y hy
            rw [Set.mem_singleton_iff] at hy
            subst hy
            let x := u.1.1
            have hu : v'.1 * x = x * v'.1 :=
              Subgroup.mem_centralizer_iff.mp u.1.2 v'.1 (Set.mem_singleton _)
            rw [hv'conj] at hu
            calc
              v.1 * (a⁻¹ * x * a) = a⁻¹ * (a * v.1 * a⁻¹ * x) * a := by group
              _ = a⁻¹ * (x * (a * v.1 * a⁻¹)) * a := by rw [hu]
              _ = a⁻¹ * x * a * v.1 := by group⟩, by
            apply Subtype.ext
            change (a⁻¹ * u.1.1 * a) ^ (p ^ e) = 1
            have hu1 : u.1.1 ^ (p ^ e) = 1 := congrArg Subtype.val u.2
            have hconj : (a⁻¹ * u.1.1 * a) ^ (p ^ e) = a⁻¹ * u.1.1 ^ (p ^ e) * a := by
              rw [show a⁻¹ * u.1.1 * a = a⁻¹ * u.1.1 * (a⁻¹)⁻¹ by simp, conj_pow, inv_inv]
            rw [hconj, hu1]; group⟩
        invFun := fun u =>
          ⟨⟨a * u.1.1 * a⁻¹, by
            rw [Subgroup.mem_centralizer_iff]
            intro y hy
            rw [Set.mem_singleton_iff] at hy
            subst hy
            let x := u.1.1
            have hu : v.1 * x = x * v.1 :=
              Subgroup.mem_centralizer_iff.mp u.1.2 v.1 (Set.mem_singleton _)
            rw [hv'conj]
            calc
              a * v.1 * a⁻¹ * (a * x * a⁻¹) = a * (v.1 * x) * a⁻¹ := by group
              _ = a * (x * v.1) * a⁻¹ := by rw [hu]
              _ = a * x * a⁻¹ * (a * v.1 * a⁻¹) := by group⟩, by
            apply Subtype.ext
            change (a * u.1.1 * a⁻¹) ^ (p ^ e) = 1
            have hu1 : u.1.1 ^ (p ^ e) = 1 := congrArg Subtype.val u.2
            rw [conj_pow, hu1]; group⟩
        left_inv := fun u => by
          apply Subtype.ext; apply Subtype.ext
          change a * (a⁻¹ * u.1.1 * a) * a⁻¹ = u.1.1; group
        right_inv := fun u => by
          apply Subtype.ext; apply Subtype.ext
          change a⁻¹ * (a * u.1.1 * a⁻¹) * a = u.1.1; group }
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  let H := Subgroup.centralizer ({v.1} : Set G)
  have hcard_orb : (Finset.univ.filter (fun x : X => orb x = orb v)).card * Fintype.card H = Fintype.card G := by
    have h1 : (Finset.univ.filter (fun x : X => orb x = orb v)).card =
        Fintype.card (MulAction.orbit (ConjAct G) v) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Quotient.exact' x.2⟩
          invFun := fun x => ⟨x.1, Quotient.sound' x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h2 : Fintype.card (MulAction.stabilizer (ConjAct G) v) = Fintype.card H := by
      refine Fintype.card_congr
        { toFun := fun g => ⟨ConjAct.ofConjAct g.1, by
            rw [Subgroup.mem_centralizer_iff]
            intro y hy
            rw [Set.mem_singleton_iff] at hy
            subst hy
            have hg : ConjAct.ofConjAct g.1 * v.1 * (ConjAct.ofConjAct g.1)⁻¹ = v.1 := by
              have hval : (g.1 • v).1 = v.1 := congrArg Subtype.val g.2
              change g.1 • v.1 = v.1 at hval
              rwa [ConjAct.smul_def] at hval
            calc
              v.1 * ConjAct.ofConjAct g.1
                  = (ConjAct.ofConjAct g.1 * v.1 * (ConjAct.ofConjAct g.1)⁻¹) * ConjAct.ofConjAct g.1 := by rw [hg]
              _ = ConjAct.ofConjAct g.1 * v.1 := by group⟩
          invFun := fun h => ⟨ConjAct.toConjAct h.1, by
            apply Subtype.ext
            change ConjAct.toConjAct h.1 • v.1 = v.1
            rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
            have hh : v.1 * h.1 = h.1 * v.1 :=
              Subgroup.mem_centralizer_iff.mp h.2 v.1 (Set.mem_singleton _)
            calc
              h.1 * v.1 * h.1⁻¹ = v.1 * h.1 * h.1⁻¹ := by rw [hh]
              _ = v.1 := by group⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) v
    rw [h1, ← h2, horb]
    exact Fintype.card_congr ConjAct.ofConjAct.toEquiv
  let d := (p ^ e).gcd (Fintype.card H)
  obtain ⟨b, hble, hd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ e) (Fintype.card H))
  have hpb_dvd_H : p ^ b ∣ Fintype.card H := by
    rw [← hd_eq]; exact Nat.gcd_dvd_right _ _
  have hpb_dvd_count : p ^ b ∣ Fintype.card {u : H // u ^ (p ^ e) = 1} := by
    have heq_set : Fintype.card {u : H // u ^ (p ^ e) = 1} =
        (Finset.univ.filter (fun u : H => u ^ (p ^ b) = 1)).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun u => ⟨u.1, by
            rw [← orderOf_dvd_iff_pow_eq_one, ← hd_eq]
            exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one u.2) (orderOf_dvd_card (x := u.1))⟩
          invFun := fun u => ⟨u.1, by
            rw [← orderOf_dvd_iff_pow_eq_one]
            exact dvd_trans (orderOf_dvd_of_pow_eq_one u.2) (pow_dvd_pow p hble)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq_set]
    exact frobenius_prime_pow hp b hpb_dvd_H
  have hpe_dvd_mul : p ^ e ∣ (Finset.univ.filter (fun x : X => orb x = orb v)).card * p ^ b := by
    rw [← hd_eq]
    apply dvd_mul_gcd_of_dvd_mul
    rw [hcard_orb]
    exact hdvd
  exact dvd_trans hpe_dvd_mul (Nat.mul_dvd_mul_left _ hpb_dvd_count)

private lemma frobenius_le {G : Type*} [Group G] [Finite G] (n : ℕ) (hn : 0 < n)
    (hdvd : n ∣ Nat.card G) : n ≤ {x : G | x ^ n = 1}.ncard := by
  classical
  let _instFG : Fintype G := Fintype.ofFinite G
  have hdvd_fin : n ∣ Fintype.card G := by rwa [Nat.card_eq_fintype_card] at hdvd
  have hncard : {x : G | x ^ n = 1}.ncard = (Finset.univ.filter (fun x : G => x ^ n = 1)).card := by
    rw [Set.ncard_eq_toFinset_card' {x : G | x ^ n = 1}]
    congr 1
    ext x
    simp
  rw [hncard]
  have hdiv : n ∣ (Finset.univ.filter (fun x : G => x ^ n = 1)).card := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    let e := n.factorization p
    have hpe_dvd_n : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hk_le_e : k ≤ e := by
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn
      exact (hp.pow_dvd_iff_le_factorization hn0).mp hpk
    let m := n / p ^ e
    have hn_eq : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd_n
    have hcop : Nat.Coprime (p ^ e) m := by
      apply Nat.Coprime.pow_left e
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ n := by
        rw [← hn_eq, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ e) hpm
      have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp hpe1
      omega
    have hpe_dvd_G : p ^ e ∣ Fintype.card G := dvd_trans hpe_dvd_n hdvd_fin
    have hpe_dvd_cnt := frobenius_prime_pow_mul (G := G) hp hcop hpe_dvd_G
    rw [hn_eq] at hpe_dvd_cnt
    exact dvd_trans (pow_dvd_pow p hk_le_e) hpe_dvd_cnt
  have hpos : 0 < (Finset.univ.filter (fun x : G => x ^ n = 1)).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, by simp⟩
  exact Nat.le_of_dvd hpos hdiv

end FullFrobenius

section SolvableDescent

private def HasFrobEq (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ n : ℕ, 0 < n → n ∣ Nat.card G → {x : G | x ^ n = 1}.ncard = n →
    ∃ H : Subgroup G, Nat.card H = n

private lemma hasFrobEq_of_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) (hH : HasFrobEq H) : HasFrobEq G := by
  intro n hn hdvd hcnt
  have hcard : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  have hset : {x : H | x ^ n = 1} = e '' {x : G | x ^ n = 1} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change (e.symm y) ^ n = 1
      rw [← map_pow, hy, map_one]
    · rintro ⟨x, hx, rfl⟩
      change (e x) ^ n = 1
      rw [← map_pow, hx, map_one]
  have hcntH : {x : H | x ^ n = 1}.ncard = n := by
    rw [hset, Set.ncard_image_of_injective _ e.injective, hcnt]
  obtain ⟨K, hK⟩ := hH n hn (hcard ▸ hdvd) hcntH
  refine ⟨K.comap e.toMonoidHom, ?_⟩
  have heq : Nat.card (K.comap e.toMonoidHom) = Nat.card K := by
    refine Nat.card_congr
      { toFun := fun x => ⟨e x.1, x.2⟩
        invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  rw [heq, hK]

private lemma card_preimage_quotient {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (S : Set (G ⧸ A)) :
    (QuotientGroup.mk' A ⁻¹' S).ncard = Nat.card A * S.ncard := by
  classical
  let _instFG : Fintype G := Fintype.ofFinite G
  let _instFA : Fintype A := Fintype.ofFinite A
  let _instFQ : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  rw [Set.ncard_eq_toFinset_card' (QuotientGroup.mk' A ⁻¹' S),
    Set.ncard_eq_toFinset_card' S, Nat.card_eq_fintype_card]
  have hpre : (QuotientGroup.mk' A ⁻¹' S).toFinset =
      Finset.univ.filter (fun x : G => QuotientGroup.mk' A x ∈ S.toFinset) := by
    ext x
    simp only [Set.mem_toFinset, Set.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hpre]
  have hfib_sum := Finset.card_eq_sum_card_fiberwise
    (f := QuotientGroup.mk' A)
    (s := Finset.univ.filter (fun x : G => QuotientGroup.mk' A x ∈ S.toFinset))
    (t := S.toFinset) (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [hfib_sum]
  have hfib : ∀ c ∈ S.toFinset,
      ((Finset.univ.filter (fun x : G => QuotientGroup.mk' A x ∈ S.toFinset)).filter
        (fun x : G => QuotientGroup.mk' A x = c)).card = Fintype.card A := by
    intro c hc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A c
    refine Finset.card_bij
      (fun x hx => (⟨g⁻¹ * x, QuotientGroup.eq.mp (Finset.mem_filter.mp hx).2.symm⟩ : A))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel (congrArg Subtype.val h)
    · intro a _
      refine ⟨g * a.1, ?_, by apply Subtype.ext; group⟩
      have hmk : QuotientGroup.mk' A (g * a.1) = QuotientGroup.mk' A g := by
        rw [map_mul]
        have ha1 : QuotientGroup.mk' A a.1 = 1 := (QuotientGroup.eq_one_iff a.1).mpr a.2
        rw [ha1, mul_one]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmk.symm ▸ hc, hmk⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_comap_mk' {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (H : Subgroup (G ⧸ A)) :
    Nat.card (H.comap (QuotientGroup.mk' A)) = Nat.card A * Nat.card H := by
  have h1 : Nat.card (H.comap (QuotientGroup.mk' A)) =
      ((H.comap (QuotientGroup.mk' A) : Subgroup G) : Set G).ncard :=
    (Nat.card_coe_set_eq ((H.comap (QuotientGroup.mk' A) : Subgroup G) : Set G)).symm
  have h2 : Nat.card H = (H : Set (G ⧸ A)).ncard := (Nat.card_coe_set_eq (H : Set (G ⧸ A))).symm
  rw [h1, h2]
  exact card_preimage_quotient A (H : Set (G ⧸ A))

private lemma lift_root_coprime {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {n : ℕ} (hcop : (Nat.card A).Coprime n)
    (z : G ⧸ A) (hz : z ^ n = 1) :
    ∃ x : G, x ^ n = 1 ∧ QuotientGroup.mk' A x = z := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A z
  have hmem : x ^ n ∈ A := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' A (x ^ n) = 1
    rw [map_pow]; exact hz)
  have hpow : x ^ (n * Nat.card A) = 1 := by
    have h1 : (x ^ n) ^ Nat.card A = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x ^ n, hmem⟩ : A)))
    rwa [pow_mul]
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime (x := QuotientGroup.mk' A x)
    (hcop.of_dvd_right (orderOf_dvd_of_pow_eq_one hz))
  refine ⟨(x ^ Nat.card A) ^ a, ?_, by simpa [map_pow] using ha⟩
  calc
    ((x ^ Nat.card A) ^ a) ^ n = (x ^ (n * Nat.card A)) ^ a := by
      simp only [← pow_mul]; congr 1; ring
    _ = 1 := by rw [hpow, one_pow]

private lemma lift_subgroup_coprime {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (H : Subgroup (G ⧸ A))
    (hcop : (Nat.card A).Coprime (Nat.card H)) :
    ∃ K : Subgroup G, Nat.card K = Nat.card H := by
  let L := H.comap (QuotientGroup.mk' A)
  let A' := A.subgroupOf L
  have hAL : A ≤ L := by
    intro x hx
    change QuotientGroup.mk' A x ∈ H
    have h1 : QuotientGroup.mk' A x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [h1]
    exact H.one_mem
  have hcardL : Nat.card L = Nat.card A * Nat.card H := card_comap_mk' A H
  have hcardA' : Nat.card A' = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAL).toEquiv
  have hindex : A'.index = Nat.card H := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A))
    rw [← hcardA', A'.card_mul_index, hcardL, hcardA']
  have hcop' : (Nat.card A').Coprime A'.index := by rwa [hcardA', hindex]
  obtain ⟨K, hK⟩ := Subgroup.exists_left_complement'_of_coprime hcop'
  refine ⟨K.map L.subtype, ?_⟩
  rw [Subgroup.card_map_of_injective L.subtype_injective, ← hK.index_eq_card, hindex]

private lemma lift_prime_exp {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] {p : ℕ} (hp : p.Prime) (hexp : ∀ a : A, a ^ p = 1)
    (hq : HasFrobEq (G ⧸ A)) : HasFrobEq G := by
  intro n hn hdvd hcnt
  by_cases hpn : p ∣ n
  · have hexp_n : ∀ a : A, a ^ n = 1 := by
      intro a
      rcases hpn with ⟨t, rfl⟩
      rw [pow_mul, hexp a, one_pow]
    let d := n.gcd (Nat.card A)
    let m := n / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hn
    have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hd_pos
    have hm_dvd : m ∣ Nat.card (G ⧸ A) := by
      apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_div_gcd_div_gcd hd_pos)
      apply Nat.dvd_of_mul_dvd_mul_right hd_pos
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
        Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        ← A.card_eq_card_quotient_mul_card_subgroup]
      exact hdvd
    have hpre_sub : QuotientGroup.mk' A ⁻¹' {z : G ⧸ A | z ^ m = 1} ⊆ {x : G | x ^ n = 1} := by
      intro x hx
      have hxm : x ^ m ∈ A := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' A (x ^ m) = 1
        rw [map_pow]; exact hx)
      let y : A := ⟨x ^ m, hxm⟩
      have hyd : y ^ d = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hexp_n y)) (orderOf_dvd_natCard y)
      change x ^ n = 1
      rw [← hmd, pow_mul]
      exact congrArg Subtype.val hyd
    have hcard_le : Nat.card A * {z : G ⧸ A | z ^ m = 1}.ncard ≤ n := by
      rw [← card_preimage_quotient, ← hcnt]
      exact Set.ncard_le_ncard hpre_sub (Set.toFinite _)
    have hfrob : m ≤ {z : G ⧸ A | z ^ m = 1}.ncard := frobenius_le m hm_pos hm_dvd
    have hA_le_d : Nat.card A ≤ d := by
      have h1 : Nat.card A * m ≤ d * m := by
        calc
          Nat.card A * m ≤ Nat.card A * {z : G ⧸ A | z ^ m = 1}.ncard :=
            Nat.mul_le_mul_left _ hfrob
          _ ≤ n := hcard_le
          _ = d * m := by rw [mul_comm, hmd]
      exact Nat.le_of_mul_le_mul_right h1 hm_pos
    have hd_eq : d = Nat.card A := le_antisymm (Nat.gcd_dvd_right _ _ |> Nat.le_of_dvd Nat.card_pos) hA_le_d
    have hcnt_q : {z : G ⧸ A | z ^ m = 1}.ncard = m := by
      apply le_antisymm _ hfrob
      have h1 : Nat.card A * {z : G ⧸ A | z ^ m = 1}.ncard ≤ Nat.card A * m := by
        calc
          Nat.card A * {z : G ⧸ A | z ^ m = 1}.ncard ≤ n := hcard_le
          _ = d * m := by rw [mul_comm, hmd]
          _ = Nat.card A * m := by rw [hd_eq]
      exact Nat.le_of_mul_le_mul_left h1 Nat.card_pos
    obtain ⟨Hbar, hHbar⟩ := hq m hm_pos hm_dvd hcnt_q
    refine ⟨Hbar.comap (QuotientGroup.mk' A), ?_⟩
    rw [card_comap_mk', hHbar, ← hd_eq, mul_comm, hmd]
  · have hcop : (Nat.card A).Coprime n := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hqA : q ∣ Nat.card A := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
      have hqn : q ∣ n := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
      let _instFA : Fintype A := Fintype.ofFinite A
      have : Fact q.Prime := ⟨hq_prime⟩
      have hqA' : q ∣ Fintype.card A := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card q hqA'
      have hq_dvd_p : q ∣ p := by
        rw [← ha]
        exact orderOf_dvd_of_pow_eq_one (hexp a)
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hq_dvd_p
      exact hpn (hqp ▸ hqn)
    have hn_dvd_q : n ∣ Nat.card (G ⧸ A) := by
      apply hcop.symm.dvd_of_dvd_mul_right
      rw [← A.card_eq_card_quotient_mul_card_subgroup]
      exact hdvd
    have hq_le : {z : G ⧸ A | z ^ n = 1}.ncard ≤ n := by
      have hsub : {z : G ⧸ A | z ^ n = 1} ⊆ QuotientGroup.mk' A '' {x : G | x ^ n = 1} := by
        intro z hz
        exact lift_root_coprime A hcop z hz
      calc
        {z : G ⧸ A | z ^ n = 1}.ncard
            ≤ (QuotientGroup.mk' A '' {x : G | x ^ n = 1}).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ {x : G | x ^ n = 1}.ncard := Set.ncard_image_le (Set.toFinite _)
        _ = n := hcnt
    have hcnt_q : {z : G ⧸ A | z ^ n = 1}.ncard = n :=
      le_antisymm hq_le (frobenius_le n hn hn_dvd_q)
    obtain ⟨Hbar, hHbar⟩ := hq n hn hn_dvd_q hcnt_q
    obtain ⟨K, hK⟩ := lift_subgroup_coprime A Hbar (hHbar.symm ▸ hcop)
    exact ⟨K, hK.trans hHbar⟩

private lemma exists_normal_prime_exp_quot {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (hne : N ≠ ⊥) :
    ∃ (K : Subgroup G) (_ : K.Normal) (p : ℕ),
      p.Prime ∧ K ≤ N ∧ Nat.card K < Nat.card N ∧
        ∀ y : N.map (QuotientGroup.mk' K), y ^ p = 1 := by
  have hcomm_ne : commutator N ≠ ⊤ := by
    intro htop
    have hder : ∀ k : ℕ, derivedSeries N k = ⊤ := by
      intro k
      induction k with
      | zero => exact derivedSeries_zero N
      | succ k ih =>
        rw [derivedSeries_succ, ih]
        exact htop
    obtain ⟨k, hk⟩ := Group.IsSolvable.solvable (G := N)
    rw [hder k] at hk
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hx⟩ : N) ∈ (⊥ : Subgroup N) := hk ▸ Subgroup.mem_top _
    rw [Subgroup.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hAb_nontriv : Nontrivial (Abelianization N) := by
    by_contra hnot
    have hsub : Subsingleton (Abelianization N) := not_nontrivial_iff_subsingleton.mp hnot
    apply hcomm_ne
    rw [eq_top_iff]
    intro x _
    have h1 : Abelianization.of x = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff x).mp h1
  have hcard_gt : 1 < Nat.card (Abelianization N) := Finite.one_lt_card
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcard_gt)
  let powHom : Abelianization N →* Abelianization N := powMonoidHom p
  let P0 : Subgroup (Abelianization N) := powHom.range
  have hP0_ne : P0 ≠ ⊤ := by
    intro htop
    have hsurj : Function.Surjective powHom := by
      intro y
      have hy : y ∈ P0 := htop.symm ▸ Subgroup.mem_top y
      exact hy
    have hinj : Function.Injective powHom := (Finite.injective_iff_surjective).mpr hsurj
    let _instFAb : Fintype (Abelianization N) := Fintype.ofFinite _
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd' : p ∣ Fintype.card (Abelianization N) := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hp_dvd'
    have ha_pow : powHom a = 1 := by
      change a ^ p = 1
      rw [← ha, pow_orderOf_eq_one]
    have ha_eq : a = 1 := hinj (ha_pow.trans (map_one powHom).symm)
    rw [ha_eq, orderOf_one] at ha
    exact hp.ne_one ha.symm
  let K0 : Subgroup N := P0.comap (Abelianization.of (G := N))
  let K : Subgroup G := K0.map N.subtype
  have hKN : K ≤ N := Subgroup.map_subtype_le K0
  have hK_normal : K.Normal := by
    constructor
    intro x hx g
    rcases hx with ⟨⟨y, hyN⟩, hyK0, rfl⟩
    have hyP0 : Abelianization.of (⟨y, hyN⟩ : N) ∈ P0 := hyK0
    rcases hyP0 with ⟨q, hq⟩
    let conjN : N →* N :=
      { toFun := fun z => ⟨g * z.1 * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› z.1 z.2 g⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun a b => by apply Subtype.ext; simp [mul_assoc] }
    refine ⟨conjN ⟨y, hyN⟩, ?_, rfl⟩
    change Abelianization.of (conjN ⟨y, hyN⟩) ∈ P0
    refine ⟨Abelianization.map conjN q, ?_⟩
    change (Abelianization.map conjN q) ^ p = Abelianization.of (conjN ⟨y, hyN⟩)
    rw [← map_pow]
    change Abelianization.map conjN (powHom q) = _
    rw [hq]
    rfl
  have hK0_ne : K0 ≠ ⊤ := by
    intro htop
    apply hP0_ne
    rw [eq_top_iff]
    intro q _
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hy : y ∈ K0 := htop.symm ▸ Subgroup.mem_top y
    exact hy
  have hK_lt : Nat.card K < Nat.card N := by
    have hK_eq : Nat.card K = Nat.card K0 := Subgroup.card_map_of_injective N.subtype_injective
    rw [hK_eq]
    have hne1 : K0.index ≠ 1 := fun h1 => hK0_ne (Subgroup.index_eq_one.mp h1)
    have hpos_idx : 0 < K0.index := Nat.pos_of_ne_zero fun h0 => by
      have hm := K0.card_mul_index
      rw [h0, mul_zero] at hm
      exact (Nat.card_pos (α := N)).ne hm
    have h1 : 1 < K0.index := by omega
    have hmul := K0.card_mul_index
    have hpos : 0 < Nat.card K0 := Nat.card_pos
    nlinarith
  refine ⟨K, hK_normal, p, hp, hKN, hK_lt, ?_⟩
  intro y
  apply Subtype.ext
  rcases y.2 with ⟨x, hxN, hx_eq⟩
  rw [Subgroup.coe_pow, OneMemClass.coe_one, ← hx_eq]
  change (QuotientGroup.mk' K x) ^ p = 1
  rw [← map_pow]
  change (QuotientGroup.mk (s := K) (x ^ p)) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨(⟨x, hxN⟩ : N) ^ p, ?_, by simp⟩
  change Abelianization.of ((⟨x, hxN⟩ : N) ^ p) ∈ P0
  exact ⟨Abelianization.of (⟨x, hxN⟩ : N), by change (Abelianization.of (⟨x, hxN⟩ : N)) ^ p = _; rw [← map_pow]⟩

private lemma solvable_descent_aux :
    ∀ k : ℕ, ∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
      Nat.card N = k → HasFrobEq (G ⧸ N) → HasFrobEq G := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ N _ _ hk hq
    by_cases hbot : N = ⊥
    · subst hbot
      exact hasFrobEq_of_mulEquiv (QuotientGroup.quotientBot.symm) hq
    · obtain ⟨K, hK_norm, p, hp, hKN, hK_lt, hexp⟩ := exists_normal_prime_exp_quot N hbot
      have : K.Normal := hK_norm
      have : Group.IsSolvable K := by
        let K' : Subgroup N := K.subgroupOf N
        have e : K ≃* K' := (Subgroup.subgroupOfEquivOfLe hKN).symm
        exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
      let A : Subgroup (G ⧸ K) := N.map (QuotientGroup.mk' K)
      have hq_quot : HasFrobEq ((G ⧸ K) ⧸ A) :=
        hasFrobEq_of_mulEquiv (QuotientGroup.quotientQuotientEquivQuotient K N hKN) hq
      have hqK : HasFrobEq (G ⧸ K) := lift_prime_exp A hp hexp hq_quot
      exact ih (Nat.card K) (hk ▸ hK_lt) G K rfl hqK

end SolvableDescent

end OMA.P_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2_H1

theorem OMA.solution :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2.H1 := by
  intro G _ _ N _ _ hq
  exact OMA.P_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2_H1.solvable_descent_aux
    (Nat.card N) G N rfl hq
