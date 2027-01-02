import OMAStatements.S_mo_267889_c2

namespace OMA.S_mo_267889_c2_proof

open Finset BigOperators Polynomial OMA.S_mo_267889_c2

lemma card_disjoint_sample (n k : ℕ) (T : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin k → Fin n => Disjoint T (sample f)).card =
      (n - T.card) ^ k := by
  rw [show (Finset.univ.filter fun f : Fin k → Fin n => Disjoint T (sample f)) =
      Fintype.piFinset fun _ => Tᶜ by ext; simp [sample, Finset.disjoint_right]]
  simp [Finset.card_compl]

lemma mean_card_sdiff (n k : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n)) :
    mean (fun g : Fin k → Fin n => (((sample g) \ A).card : ℚ)) =
      ((n - A.card : ℕ) : ℚ) * (1 - ((n - 1 : ℚ) / (n : ℚ)) ^ k) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : ∀ g : Fin k → Fin n,
      (((sample g) \ A).card : ℚ) = ∑ x ∈ Aᶜ, (1 - if Disjoint {x} (sample g) then 1 else 0) := by
    intro g
    rw [show sample g \ A = Aᶜ.filter fun x => ¬ Disjoint {x} (sample g) by ext; simp [and_comm],
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  simp_rw [mean, h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_boole, card_disjoint_sample]
  simp [Finset.card_compl, hn, div_pow]
  field_simp

lemma mean_sum_disjoint (n m : ℕ) (a : ℕ → ℚ) (x : ℚ) :
    mean (fun f : Fin m → Fin n => ∑ T ∈ (sample f)ᶜ.powerset, a T.card * x ^ (n - T.card)) =
      ∑ j ∈ Finset.range (n + 1), a j * (Nat.choose n j : ℚ) * x ^ (n - j) * (((n - j : ℕ) : ℚ) / (n : ℚ)) ^ m := by
  rw [mean, Finset.sum_comm' (t' := (Finset.univ : Finset (Fin n)).powerset)
    (s' := fun T => Finset.univ.filter fun f => Disjoint T (sample f))
    (by simp [Finset.subset_compl_iff_disjoint_right])]
  simp_rw [Finset.sum_const, card_disjoint_sample]
  rw [Finset.sum_powerset_apply_card fun j => (n - j) ^ m • (a j * x ^ (n - j)), Finset.sum_div]
  refine Finset.sum_congr (by simp) fun j _ => ?_
  simp [div_pow]
  ring

lemma mean_sub_mul {n k : ℕ} (c : ℚ) (X Y : (Fin k → Fin n) → ℚ) :
    mean (fun f => X f - c * Y f) = mean X - c * mean Y := by
  simp only [mean, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]

lemma sum_poly {n s : ℕ} (U : Finset (Fin n)) (h : s + U.card = n) (x : ℚ) :
    ∑ T ∈ U.powerset, (X : ℚ[X]) ^ T.card * C (x ^ (n - T.card)) = C (x ^ s) * (X + C x) ^ U.card := by
  rw [← Finset.sum_pow_mul_eq_add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have := Finset.card_le_card (Finset.mem_powerset.mp hT)
  rw [show n - T.card = s + (U.card - T.card) by omega, pow_add, map_mul, map_pow C x (U.card - T.card)]
  ring

end OMA.S_mo_267889_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_267889_c2.main := by
  open OMA.S_mo_267889_c2 OMA.S_mo_267889_c2_proof Polynomial in
  refine ⟨?_, by decide +kernel⟩
  intro n m hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA : expectA n m = (n : ℚ) * (1 - ((n - 1 : ℚ) / (n : ℚ)) ^ m) := by
    simpa [expectA] using mean_card_sdiff n m hn1 ∅
  have hs : ∀ f : Fin m → Fin n, (sample f).card + (sample f)ᶜ.card = n := fun f => by
    simpa using (sample f).card_add_card_compl
  refine ⟨hA, ?_, ?_⟩
  · have h : ∀ f : Fin m → Fin n,
        mean (fun g : Fin (sample f).card → Fin n => ((sample g).card : ℚ)) =
          n - 1 / (n : ℚ) ^ (n - 1) * ∑ T ∈ (sample f)ᶜ.powerset, 1 * (n - 1 : ℚ) ^ (n - T.card) := by
      intro f
      have h := congrArg (eval 1) (sum_poly (sample f)ᶜ (hs f) (n - 1 : ℚ))
      simp [eval_finsetSum] at h
      have e : (n : ℚ) ^ (n - 1) * n = n ^ (sample f).card * n ^ (sample f)ᶜ.card := by
        rw [← pow_succ, ← pow_add, hs f, Nat.sub_add_cancel hn1]
      have h' := mean_card_sdiff n (sample f).card hn1 ∅
      simp at h'
      simp only [one_mul]
      rw [h, h', div_pow]
      field_simp
      linear_combination (-(n - 1 : ℚ) ^ (sample f).card) * e
    simp_rw [expectB, h]
    rw [mean_sub_mul, mean_sum_disjoint n m fun _ => 1]
    simp [mean, hn0]
  · have h : ∀ f : Fin m → Fin n,
        mean (fun g : Fin (sample f).card → Fin n => (((sample g) \ (sample f)).card : ℚ)) =
          (n - (sample f).card) - 1 / (n : ℚ) ^ (n - 1) *
            ∑ T ∈ (sample f)ᶜ.powerset, T.card * (n - 1 : ℚ) ^ (n - T.card) := by
      intro f
      have h := congrArg (fun p => (derivative p).eval 1) (sum_poly (sample f)ᶜ (hs f) (n - 1 : ℚ))
      simp [eval_finsetSum, derivative_pow] at h
      have hc : ((sample f)ᶜ.card : ℚ) = n - (sample f).card := eq_sub_of_add_eq' (mod_cast hs f)
      rw [h, mean_card_sdiff n (sample f).card hn1 (sample f), Nat.cast_sub (by have := hs f; omega), ← hc, div_pow]
      cases hk : (sample f)ᶜ.card with
      | zero => simp
      | succ k =>
        rw [show n - 1 = (sample f).card + k by have := hs f; omega, pow_add]
        simp
        field_simp
    simp_rw [expectDiff, h]
    rw [mean_sub_mul, mean_sum_disjoint n m Nat.cast,
      show mean (fun f : Fin m → Fin n => (n : ℚ) - (sample f).card) = n - expectA n m by
        simp [mean, expectA, sub_div, hn0], hA]
    ring
