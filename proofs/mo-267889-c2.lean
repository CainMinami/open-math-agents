import OMAStatements.S_mo_267889_c2

namespace OMA.S_mo_267889_c2_proof

open Finset BigOperators OMA.S_mo_267889_c2

lemma card_disjoint_sample (n k : ℕ) (T : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin k → Fin n => Disjoint T (sample f)).card =
      (n - T.card) ^ k := by
  have hbij :
      (Finset.univ.filter fun f : Fin k → Fin n => Disjoint T (sample f)).card =
        Fintype.card (Fin k → {x : Fin n // x ∉ T}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ i =>
          ⟨f i, by
            have hdisj := (Finset.mem_filter.mp hf).2
            intro hi
            exact Finset.disjoint_left.mp hdisj hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
        invFun := fun g =>
          ⟨fun i => (g i).1, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hxT hxs => ?_⟩
            rcases Finset.mem_image.mp hxs with ⟨i, _, rfl⟩
            exact (g i).2 hxT⟩
        left_inv := fun ⟨f, _⟩ => by ext i; rfl
        right_inv := fun g => by ext i; rfl }
  rw [hbij, Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card {x : Fin n // x ∉ T} = n - T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hcard]

lemma mean_card_sdiff (n k : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n)) :
    mean (fun g : Fin k → Fin n => (((sample g) \ A).card : ℚ)) =
      ((n - A.card : ℕ) : ℚ) * (1 - ((n - 1 : ℚ) / (n : ℚ)) ^ k) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_eq : ∀ g : Fin k → Fin n,
      (((sample g) \ A).card : ℚ) =
        ∑ x ∈ Finset.univ \ A, if x ∈ sample g then (1 : ℚ) else 0 := by
    intro g
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
    have : (Finset.univ \ A) ∩ sample g = sample g \ A := by
      ext x; simp [and_comm]
    rw [this]
  rw [mean]
  simp_rw [hcard_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin n,
      (∑ g : Fin k → Fin n, if x ∈ sample g then (1 : ℚ) else 0) =
        (n : ℚ) ^ k - (n - 1 : ℚ) ^ k := by
    intro x
    rw [Finset.sum_boole]
    have hcomp :
        (Finset.univ.filter fun g : Fin k → Fin n => x ∈ sample g).card +
          (Finset.univ.filter fun g : Fin k → Fin n => x ∉ sample g).card = n ^ k := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hdisj :
        (Finset.univ.filter fun g : Fin k → Fin n => x ∉ sample g).card = (n - 1) ^ k := by
      have heq : (Finset.univ.filter fun g : Fin k → Fin n => x ∉ sample g) =
          (Finset.univ.filter fun g : Fin k → Fin n => Disjoint {x} (sample g)) := by
        ext g; simp
      rw [heq, card_disjoint_sample, Finset.card_singleton]
    have hsub : (Finset.univ.filter fun g : Fin k → Fin n => x ∈ sample g).card = n ^ k - (n - 1) ^ k := by
      omega
    have hle : (n - 1) ^ k ≤ n ^ k := Nat.pow_le_pow_left (Nat.sub_le n 1) k
    rw [hsub, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one]
  simp_rw [hinner]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hAcard : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  rw [hAcard, div_pow]
  field_simp [hn0]

lemma sum_powerset_eq_pow {n : ℕ} (S : Finset (Fin n)) (w : ℚ) :
    ∑ T ∈ S.powerset, (w - 1) ^ T.card = w ^ S.card := by
  have h := Finset.sum_powerset_apply_card (f := fun j => (w - 1) ^ j) (x := S)
  rw [h]
  have hbin := add_pow (w - 1) (1 : ℚ) S.card
  simp only [one_pow, mul_one, sub_add_cancel] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul, mul_comm]

lemma sum_powerset_card_mul {n : ℕ} (S : Finset (Fin n)) (w : ℚ) :
    ∑ T ∈ S.powerset, (T.card : ℚ) * (w - 1) ^ (T.card - 1) = (S.card : ℚ) * w ^ (S.card - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 :
          ∑ T ∈ S.powerset, (((insert a T).card : ℚ) * (w - 1) ^ ((insert a T).card - 1)) =
          ∑ T ∈ S.powerset, ((T.card : ℚ) * (w - 1) ^ T.card + (w - 1) ^ T.card) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT]
        push_cast
        ring
      rw [h1, Finset.sum_add_distrib]
      have h2 : ∑ T ∈ S.powerset, (T.card : ℚ) * (w - 1) ^ T.card =
          (w - 1) * ∑ T ∈ S.powerset, (T.card : ℚ) * (w - 1) ^ (T.card - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        cases hTc : T.card with
        | zero => simp
        | succ c => rw [Nat.add_sub_cancel, pow_succ']; ring
      rw [h2, ih, sum_powerset_eq_pow, Finset.card_insert_of_notMem ha]
      cases hSc : S.card with
      | zero => simp
      | succ c =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        push_cast
        ring
    · intro T1 hT1 T2 hT2 heq
      have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
      have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
      have := congrArg (fun U => U.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro U hU hU'
      rcases Finset.mem_image.mp hU' with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T))

lemma mean_pow_card_compl (n m : ℕ) (hn : 1 ≤ n) (w : ℚ) :
    mean (fun f : Fin m → Fin n => w ^ (n - (sample f).card)) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * (w - 1) ^ j * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ f : Fin m → Fin n,
      w ^ (n - (sample f).card) =
        ∑ T : Finset (Fin n), if Disjoint T (sample f) then (w - 1) ^ T.card else 0 := by
    intro f
    have hcard : (Finset.univ \ sample f).card = n - (sample f).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hcard, ← sum_powerset_eq_pow]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp [Finset.subset_sdiff]
  rw [mean]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ T : Finset (Fin n),
      (∑ f : Fin m → Fin n, if Disjoint T (sample f) then (w - 1) ^ T.card else 0) =
        (w - 1) ^ T.card * (((n - T.card : ℕ) : ℚ) ^ m) := by
    intro T
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_disjoint_sample, Nat.cast_pow, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_div]
  have hgroup :
      ∑ T : Finset (Fin n), (w - 1) ^ T.card * ((n - T.card : ℕ) : ℚ) ^ m / (n : ℚ) ^ m =
      ∑ j ∈ Finset.range (n + 1),
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (w - 1) ^ T.card * ((n - T.card : ℕ) : ℚ) ^ m / (n : ℚ) ^ m := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext T
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨T.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T), rfl⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hi hj
      exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      (w - 1) ^ T.card * ((n - T.card : ℕ) : ℚ) ^ m / (n : ℚ) ^ m =
        (w - 1) ^ j * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2, div_pow]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

lemma mean_mul_pow_card_compl (n m : ℕ) (hn : 1 ≤ n) (w : ℚ) :
    mean (fun f : Fin m → Fin n => ((n - (sample f).card : ℕ) : ℚ) * w ^ (n - (sample f).card)) =
      w * ∑ j ∈ Finset.range (n + 1),
        (j : ℚ) * (Nat.choose n j : ℚ) * (w - 1) ^ (j - 1) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
  have hexp : ∀ f : Fin m → Fin n,
      ((n - (sample f).card : ℕ) : ℚ) * w ^ (n - (sample f).card) =
        w * ∑ T : Finset (Fin n),
          if Disjoint T (sample f) then (T.card : ℚ) * (w - 1) ^ (T.card - 1) else 0 := by
    intro f
    have hcard : (Finset.univ \ sample f).card = n - (sample f).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h1 :
        ∑ T : Finset (Fin n),
          (if Disjoint T (sample f) then (T.card : ℚ) * (w - 1) ^ (T.card - 1) else 0) =
        ((Finset.univ \ sample f).card : ℚ) * w ^ ((Finset.univ \ sample f).card - 1) := by
      rw [← sum_powerset_card_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T
      simp [Finset.subset_sdiff]
    rw [h1, hcard]
    cases h : n - (sample f).card with
    | zero => simp
    | succ c => rw [Nat.add_sub_cancel, pow_succ']; ring
  rw [mean]
  simp_rw [hexp]
  rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm]
  congr 1
  have hinner : ∀ T : Finset (Fin n),
      (∑ f : Fin m → Fin n, if Disjoint T (sample f) then (T.card : ℚ) * (w - 1) ^ (T.card - 1) else 0) =
        (T.card : ℚ) * (w - 1) ^ (T.card - 1) * (((n - T.card : ℕ) : ℚ) ^ m) := by
    intro T
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_disjoint_sample, Nat.cast_pow, mul_comm]
  simp_rw [hinner]
  rw [Finset.sum_div]
  have hgroup :
      ∑ T : Finset (Fin n), (T.card : ℚ) * (w - 1) ^ (T.card - 1) * ((n - T.card : ℕ) : ℚ) ^ m / (n : ℚ) ^ m =
      ∑ j ∈ Finset.range (n + 1),
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          (T.card : ℚ) * (w - 1) ^ (T.card - 1) * ((n - T.card : ℕ) : ℚ) ^ m / (n : ℚ) ^ m := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext T
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨T.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T), rfl⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hi hj
      exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      (T.card : ℚ) * (w - 1) ^ (T.card - 1) * ((n - T.card : ℕ) : ℚ) ^ m / (n : ℚ) ^ m =
        (j : ℚ) * (w - 1) ^ (j - 1) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2, div_pow]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

end OMA.S_mo_267889_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_267889_c2.main := by
  open OMA.S_mo_267889_c2 OMA.S_mo_267889_c2_proof in
  refine ⟨?_, by decide +kernel⟩
  intro n m hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hA : expectA n m = (n : ℚ) * (1 - ((n - 1 : ℚ) / (n : ℚ)) ^ m) := by
    have h := mean_card_sdiff n m hn1 ∅
    simpa [expectA] using h
  set r : ℚ := (n - 1 : ℚ) / (n : ℚ)
  set w : ℚ := (n : ℚ) / (n - 1 : ℚ)
  have hrw : ∀ k : ℕ, k ≤ n → r ^ k = r ^ n * w ^ (n - k) := by
    intro k hk
    have hr_ne : r ≠ 0 := div_ne_zero hn1_ne hn0
    have hwr : w = r⁻¹ := by dsimp only [r, w]; rw [inv_div]
    rw [hwr, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hr_ne), ← pow_add,
      Nat.add_sub_of_le hk]
  have hw_sub : w - 1 = 1 / (n - 1 : ℚ) := by
    dsimp only [w]; field_simp [hn1_ne]; ring
  have hB : expectB n m = (n : ℚ) - (1 / (n : ℚ) ^ (n - 1)) *
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℚ) * ((n - 1 : ℚ) ^ (n - j)) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
    have hinner : ∀ f : Fin m → Fin n,
        mean (fun g : Fin (sample f).card → Fin n => ((sample g).card : ℚ)) =
          (n : ℚ) - (n : ℚ) * r ^ n * w ^ (n - (sample f).card) := by
      intro f
      have h := mean_card_sdiff n (sample f).card hn1 ∅
      simp only [Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero] at h
      rw [h, hrw (sample f).card (by simpa using Finset.card_le_univ (sample f))]
      ring
    rw [expectB]
    simp_rw [hinner]
    rw [mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, sub_div, Nat.cast_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero m hn0)]
    have h2 :
        (∑ f : Fin m → Fin n, (n : ℚ) * r ^ n * w ^ (n - (sample f).card)) / (n : ℚ) ^ m =
        (n : ℚ) * r ^ n * mean (fun f : Fin m → Fin n => w ^ (n - (sample f).card)) := by
      rw [mean, ← Finset.mul_sum, mul_div_assoc]
    rw [h2, mean_pow_card_compl n m hn1 w, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hw_sub, one_div_pow]
    have hrn : (n : ℚ) * r ^ n = (n - 1 : ℚ) ^ n / (n : ℚ) ^ (n - 1) := by
      dsimp only [r]
      rw [div_pow]
      have hpow : (n : ℚ) ^ n = (n : ℚ) * (n : ℚ) ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]
      field_simp [hn0]
    have hpow_sub : (n - 1 : ℚ) ^ n / (n - 1 : ℚ) ^ j = (n - 1 : ℚ) ^ (n - j) := by
      rw [div_eq_iff (pow_ne_zero j hn1_ne), ← pow_add, Nat.sub_add_cancel hjn]
    rw [hrn]
    calc (n - 1 : ℚ) ^ n / (n : ℚ) ^ (n - 1) *
          ((Nat.choose n j : ℚ) * (1 / (n - 1 : ℚ) ^ j) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m)
        = (1 / (n : ℚ) ^ (n - 1)) * ((Nat.choose n j : ℚ) * ((n - 1 : ℚ) ^ n / (n - 1 : ℚ) ^ j) *
            (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m) := by ring
      _ = 1 / (n : ℚ) ^ (n - 1) *
            ((Nat.choose n j : ℚ) * (n - 1 : ℚ) ^ (n - j) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m) := by
          rw [hpow_sub]
  have hDiff : expectDiff n m = (n : ℚ) * ((n - 1 : ℚ) / (n : ℚ)) ^ m - (1 / (n : ℚ) ^ (n - 1)) *
      ∑ j ∈ Finset.range (n + 1),
        (j : ℚ) * (Nat.choose n j : ℚ) * ((n - 1 : ℚ) ^ (n - j)) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
    have hinner : ∀ f : Fin m → Fin n,
        mean (fun g : Fin (sample f).card → Fin n => (((sample g) \ (sample f)).card : ℚ)) =
          ((n - (sample f).card : ℕ) : ℚ) -
            r ^ n * (((n - (sample f).card : ℕ) : ℚ) * w ^ (n - (sample f).card)) := by
      intro f
      rw [mean_card_sdiff n (sample f).card hn1 (sample f),
        hrw (sample f).card (by simpa using Finset.card_le_univ (sample f))]
      ring
    rw [expectDiff]
    simp_rw [hinner]
    rw [mean, Finset.sum_sub_distrib, sub_div]
    have h1 :
        (∑ f : Fin m → Fin n, ((n - (sample f).card : ℕ) : ℚ)) / (n : ℚ) ^ m =
          (n : ℚ) * ((n - 1 : ℚ) / (n : ℚ)) ^ m := by
      have hcast : ∀ f : Fin m → Fin n,
          ((n - (sample f).card : ℕ) : ℚ) = (n : ℚ) - ((sample f).card : ℚ) := by
        intro f
        rw [Nat.cast_sub (by simpa using Finset.card_le_univ (sample f))]
      simp_rw [hcast]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, sub_div, Nat.cast_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero m hn0)]
      change (n : ℚ) - expectA n m = _
      rw [hA]; ring
    have h2 :
        (∑ f : Fin m → Fin n, r ^ n * (((n - (sample f).card : ℕ) : ℚ) * w ^ (n - (sample f).card))) / (n : ℚ) ^ m =
          r ^ n * mean (fun f : Fin m → Fin n => ((n - (sample f).card : ℕ) : ℚ) * w ^ (n - (sample f).card)) := by
      rw [mean, ← Finset.mul_sum, mul_div_assoc]
    rw [h1, h2, mean_mul_pow_card_compl n m hn1 w, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel, hw_sub, one_div_pow]
      have hrnw : r ^ n * w = (n - 1 : ℚ) ^ (n - 1) / (n : ℚ) ^ (n - 1) := by
        dsimp only [r, w]
        rw [div_pow]
        have h1 : (n : ℚ) ^ n = (n : ℚ) * (n : ℚ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        have h2 : (n - 1 : ℚ) ^ n = (n - 1 : ℚ) * (n - 1 : ℚ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        rw [h1, h2]
        field_simp [hn0, hn1_ne]
      have hpow_sub : (n - 1 : ℚ) ^ (n - 1) / (n - 1 : ℚ) ^ j = (n - 1 : ℚ) ^ (n - (j + 1)) := by
        rw [div_eq_iff (pow_ne_zero j hn1_ne), ← pow_add]
        congr 1; omega
      rw [hrnw]
      calc (n - 1 : ℚ) ^ (n - 1) / (n : ℚ) ^ (n - 1) *
            (((j + 1 : ℕ) : ℚ) * (Nat.choose n (j + 1) : ℚ) * (1 / (n - 1 : ℚ) ^ j) *
              (((n - (j + 1) : ℕ) : ℚ) / (n : ℚ)) ^ m)
          = (1 / (n : ℚ) ^ (n - 1)) *
              (((j + 1 : ℕ) : ℚ) * (Nat.choose n (j + 1) : ℚ) *
                ((n - 1 : ℚ) ^ (n - 1) / (n - 1 : ℚ) ^ j) *
                (((n - (j + 1) : ℕ) : ℚ) / (n : ℚ)) ^ m) := by ring
        _ = 1 / (n : ℚ) ^ (n - 1) *
              (((j + 1 : ℕ) : ℚ) * (Nat.choose n (j + 1) : ℚ) * (n - 1 : ℚ) ^ (n - (j + 1)) *
                (((n - (j + 1) : ℕ) : ℚ) / (n : ℚ)) ^ m) := by rw [hpow_sub]
  exact ⟨hA, hB, hDiff⟩
