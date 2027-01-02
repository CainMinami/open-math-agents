import OMAStatements.S_mo_322141_c2
/-
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
/- 下节改编自 Mathlib 的 Archive/Wiedijk100Theorems/AbelRuffini.lean。 -/
namespace AbelRuffini

open Function Polynomial Polynomial.Gal Ideal

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- A quintic polynomial that we will show is irreducible -/
noncomputable def Φ : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

variable {R}

@[simp]
theorem map_Phi {S : Type*} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by simp [Φ]

@[simp]
theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by simp [Φ, coeff_X_pow]

@[simp]
theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (Φ ℚ a b) := by
  rw [← map_Phi a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero), Int.prime_iff_natAbs_prime]
    · rw [leadingCoeff_Phi, mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [Φ, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, ite_true, coeff_C_mul, ite_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [degree_Phi, ← WithBot.coe_zero]
      decide
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (monic_Phi a b)

theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, map_ofNat] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

local instance (p : ℚ[X]) : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
theorem gal_Phi (hab : b < a) (h_irred : Irreducible (Φ ℚ a b)) :
    Bijective (galActionHom (Φ ℚ a b) ℂ) := by
  apply galActionHom_bijective_of_prime_degree' h_irred
  · simp only [natDegree_Phi]; decide
  · rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (real_roots_Phi_le a b).trans (Nat.le_succ 3)
  · simp_rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact real_roots_Phi_ge a b hab

theorem not_solvable_by_rad (p : ℕ) (x : ℂ) (hx : aeval x (Φ ℚ a b) = 0) (hab : b < a)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) : x ∉ solvableByRad ℚ ℂ := by
  have h_irred := irreducible_Phi a b p hp hpa hpb hp2b
  apply mt (isSolvable_gal_of_irreducible · h_irred hx)
  intro h
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_)
    (Group.isSolvable_of_surjective (gal_Phi a b hab h_irred).2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots_Phi a b h_irred.separable]

theorem not_solvable_by_rad' (x : ℂ) (hx : aeval x (Φ ℚ 4 2) = 0) : x ∉ solvableByRad ℚ ℂ := by
  apply not_solvable_by_rad 4 2 2 x hx <;> decide

end AbelRuffini

namespace Construction
open OMA.S_mo_322141_c2
noncomputable section

def Represents (f : Vec 4 → ℝ) : Prop :=
  ∃ (m : ℕ) (M : Fin m → Mat 4), 0 < m ∧
    (∀ k i j, ∃ r : ℚ, M k i j = ↑r) ∧
    (∀ k, ∃ y, form (M k) y < 0) ∧ ∀ x, quartic M x = f x

lemma combine {f g : Vec 4 → ℝ} (hf : Represents f) (hg : Represents g) :
    Represents (fun x => f x + g x) := by
  obtain ⟨m, M, hm, hM, hneg, heq⟩ := hf
  obtain ⟨n, N, hn, hN, hneg', heq'⟩ := hg
  refine ⟨m+n, Fin.append M N, by omega, ?_, ?_, ?_⟩
  · intro k
    cases k using Fin.addCases with
    | left i => simpa using hM i
    | right i => simpa using hN i
  · intro k
    cases k using Fin.addCases with
    | left i => simpa using hneg i
    | right i => simpa using hneg' i
  · intro x
    change quartic _ x = f x + g x
    rw [← heq, ← heq']
    simp [quartic, Fin.sum_univ_add]

lemma singleForm (A : Matrix (Fin 4) (Fin 4) ℚ) (f : Vec 4 → ℝ)
    (h : ∀ x, form (A.map Rat.cast) x = f x) (y : Vec 4) (hy : f y < 0) :
    Represents (fun x => (f x)^2) := by
  refine ⟨1, fun _ => A.map Rat.cast, by decide, fun _ i j => ⟨A i j, rfl⟩,
    fun _ => ⟨y, by rw [h]; exact hy⟩, fun x => ?_⟩
  simp [quartic, h]

/- 取 x = (1,t,t²,t³) 的单位化向量。后两个残差分别来自
   t⁵ - 4t + 2 及其与 t 的乘积。反向论证见 obstruction。
   将 32‖x‖⁴ 减去残差平方和，按二次单项式配方。
   前八项给出交叉项，其余各项补齐平方项系数。
   各二次型的符号选为在全一向量上严格为负。 -/
def penalty (x : Vec 4) : ℝ :=
  (x 0 * x 2 - x 1 ^ 2)^2 + (x 1 * x 3 - x 2 ^ 2)^2 +
  (x 2 * x 3 - 4 * x 0 * x 1 + 2 * x 0 ^ 2)^2 +
  (x 3 ^ 2 - 4 * x 0 * x 2 + 2 * x 0 * x 1)^2

def objective (x : Vec 4) : ℝ :=
  32 * (∑ i, x i ^ 2)^2 - penalty x

lemma term0 : Represents (fun x => ((-1) * x 0 * x 2 + (-1) * x 1 * x 1)^2) := by
  apply singleForm !![0, 0, -1/2, 0; 0, -1, 0, 0; -1/2, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-1) * x 0 * x 2 + (-1) * x 1 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term1 : Represents (fun x => ((-1) * x 1 * x 3 + (-1) * x 2 * x 2)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, -1/2; 0, 0, -1, 0; 0, -1/2, 0, 0]
    (fun x => (-1) * x 1 * x 3 + (-1) * x 2 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term2 : Represents (fun x => ((-2) * x 2 * x 3 + (-2) * x 0 * x 1)^2) := by
  apply singleForm !![0, -2/2, 0, 0; -2/2, 0, 0, 0; 0, 0, 0, -2/2; 0, 0, -2/2, 0]
    (fun x => (-2) * x 2 * x 3 + (-2) * x 0 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term3 : Represents (fun x => ((1) * x 2 * x 3 + (-2) * x 0 * x 0)^2) := by
  apply singleForm !![-2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1/2; 0, 0, 1/2, 0]
    (fun x => (1) * x 2 * x 3 + (-2) * x 0 * x 0) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term4 : Represents (fun x => ((-2) * x 0 * x 1 + (-4) * x 0 * x 0)^2) := by
  apply singleForm !![-4, -2/2, 0, 0; -2/2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-2) * x 0 * x 1 + (-4) * x 0 * x 0) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term5 : Represents (fun x => ((-2) * x 3 * x 3 + (-2) * x 0 * x 2)^2) := by
  apply singleForm !![0, 0, -2/2, 0; 0, 0, 0, 0; -2/2, 0, 0, 0; 0, 0, 0, -2]
    (fun x => (-2) * x 3 * x 3 + (-2) * x 0 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term6 : Represents (fun x => ((1) * x 3 * x 3 + (-2) * x 0 * x 1)^2) := by
  apply singleForm !![0, -2/2, 0, 0; -2/2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
    (fun x => (1) * x 3 * x 3 + (-2) * x 0 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term7 : Represents (fun x => ((-2) * x 0 * x 2 + (-4) * x 0 * x 1)^2) := by
  apply singleForm !![0, -4/2, -2/2, 0; -4/2, 0, 0, 0; -2/2, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-2) * x 0 * x 2 + (-4) * x 0 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term8 : Represents (fun x => ((-2) * x 0 * x 0)^2) := by
  apply singleForm !![-2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-2) * x 0 * x 0) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    exact Or.inl (mul_comm _ _)

lemma term10 : Represents (fun x => ((-4) * x 0 * x 1)^2) := by
  apply singleForm !![0, -4/2, 0, 0; -4/2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-4) * x 0 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term11 : Represents (fun x => ((-1) * x 0 * x 2)^2) := by
  apply singleForm !![0, 0, -1/2, 0; 0, 0, 0, 0; -1/2, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-1) * x 0 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term13 : Represents (fun x => ((-6) * x 0 * x 2)^2) := by
  apply singleForm !![0, 0, -6/2, 0; 0, 0, 0, 0; -6/2, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-6) * x 0 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term14 : Represents (fun x => ((-8) * x 0 * x 3)^2) := by
  apply singleForm !![0, 0, 0, -8/2; 0, 0, 0, 0; 0, 0, 0, 0; -8/2, 0, 0, 0]
    (fun x => (-8) * x 0 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term15 : Represents (fun x => ((-1) * x 1 * x 1)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-1) * x 1 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]

lemma term16 : Represents (fun x => ((-2) * x 1 * x 1)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, -2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-2) * x 1 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    exact Or.inl (mul_comm _ _)

lemma term17 : Represents (fun x => ((-5) * x 1 * x 1)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, -5, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    (fun x => (-5) * x 1 * x 1) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    exact Or.inl (mul_comm _ _)

lemma term18 : Represents (fun x => ((-8) * x 1 * x 2)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, -8/2, 0; 0, -8/2, 0, 0; 0, 0, 0, 0]
    (fun x => (-8) * x 1 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term19 : Represents (fun x => ((-1) * x 1 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, -1/2; 0, 0, 0, 0; 0, -1/2, 0, 0]
    (fun x => (-1) * x 1 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term20 : Represents (fun x => ((-5) * x 1 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, -5/2; 0, 0, 0, 0; 0, -5/2, 0, 0]
    (fun x => (-5) * x 1 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term21 : Represents (fun x => ((-6) * x 1 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, -6/2; 0, 0, 0, 0; 0, -6/2, 0, 0]
    (fun x => (-6) * x 1 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term22 : Represents (fun x => ((-1) * x 2 * x 2)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]
    (fun x => (-1) * x 2 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]

lemma term23 : Represents (fun x => ((-2) * x 2 * x 2)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -2, 0; 0, 0, 0, 0]
    (fun x => (-2) * x 2 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    exact Or.inl (mul_comm _ _)

lemma term24 : Represents (fun x => ((-5) * x 2 * x 2)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -5, 0; 0, 0, 0, 0]
    (fun x => (-5) * x 2 * x 2) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    exact Or.inl (mul_comm _ _)

lemma term25 : Represents (fun x => ((-3) * x 2 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -3/2; 0, 0, -3/2, 0]
    (fun x => (-3) * x 2 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term26 : Represents (fun x => ((-7) * x 2 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -7/2; 0, 0, -7/2, 0]
    (fun x => (-7) * x 2 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    ring!

lemma term27 : Represents (fun x => ((-1) * x 3 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]
    (fun x => (-1) * x 3 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]

lemma term28 : Represents (fun x => ((-5) * x 3 * x 3)^2) := by
  apply singleForm !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -5]
    (fun x => (-5) * x 3 * x 3) _ (fun _ => 1)
  · norm_num
  · intro x
    norm_num [form, Fin.sum_univ_succ, show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
    exact Or.inl (mul_comm _ _)

set_option maxHeartbeats 1000000 in
lemma build : Represents objective := by
  have h := (combine (combine (combine (combine (combine term0 term1) (combine term2 term3)) (combine (combine term4 term5) (combine term6 term7))) (combine (combine (combine term8 term8) (combine term10 term11)) (combine (combine term11 term13) (combine term14 term15)))) (combine (combine (combine (combine term16 term17) (combine term18 term19)) (combine (combine term20 term21) (combine term22 term23))) (combine (combine (combine term24 term25) (combine term26 term27)) term28)))
  convert h using 1
  funext x
  simp only [objective, penalty, Fin.sum_univ_four]
  ring

lemma attained : ∃ x ∈ sphere 4, penalty x = 0 := by
  obtain ⟨t, _, _, ht, _⟩ := AbelRuffini.real_roots_Phi_ge_aux 4 2 (by decide)
  norm_num [AbelRuffini.Φ] at ht
  let r := Real.sqrt (1 + t^2 + (t^2)^2 + (t^3)^2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = 1 + t^2 + (t^2)^2 + (t^3)^2 := Real.sq_sqrt (by positivity)
  refine ⟨![1/r,t/r,t^2/r,t^3/r], ?_, ?_⟩
  · simp [sphere, Fin.sum_univ_four, Matrix.cons_val]
    field_simp
    nlinarith [hr2]
  · simp [penalty, Matrix.cons_val]
    field_simp
    ring_nf
    grind

lemma obstruction (a b c d : ℝ) (hs : a^2 + b^2 + c^2 + d^2 = 1)
    (h₁ : a*c - b^2 = 0) (h₂ : b*d - c^2 = 0)
    (h₃ : c*d - 4*a*b + 2*a^2 = 0) (h₄ : d^2 - 4*a*c + 2*a*b = 0) :
    (a : ℂ) ∈ solvableByRad ℚ ℂ → (b : ℂ) ∉ solvableByRad ℚ ℂ := by
  have ha : a ≠ 0 := by
    intro h
    subst a
    have hb : b = 0 := by nlinarith
    subst b
    have hc : c = 0 := by nlinarith
    subst c
    nlinarith
  have hb : b ≠ 0 := by
    intro h
    subst b
    have hc : c = 0 := by nlinarith
    subst c
    apply ha
    nlinarith
  let t := b/a
  have eb : b = t*a := (div_mul_cancel₀ b ha).symm
  have ec : c = t^2*a := by
    apply mul_left_cancel₀ ha
    rw [eb] at h₁
    linear_combination h₁
  have ed : d = t^3*a := by
    apply mul_left_cancel₀ hb
    rw [eb, ec] at h₂
    rw [eb]
    linear_combination h₂
  have ht : t^5 - 4*t + 2 = 0 := by
    rw [eb, ec, ed] at h₃
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    linear_combination h₃
  intro ra rb
  apply AbelRuffini.not_solvable_by_rad' (t : ℂ)
  · norm_num [AbelRuffini.Φ]
    exact_mod_cast ht
  · unfold t
    rw [Complex.ofReal_div]
    exact div_mem rb ra

lemma nonconvex (n : ℕ) (hn : 0 < n) : ¬ Convex ℝ (sphere n) := by
  let e : Vec n := fun i => if i = ⟨0, hn⟩ then 1 else 0
  have he : e ∈ sphere n := by simp [sphere, e]
  have he' : -e ∈ sphere n := by simpa [sphere] using he
  intro h
  have hh := h he he' (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp [sphere] at hh

lemma extract (x : Vec 4) (hx : x ∈ sphere 4) (hp : penalty x = 0) :
    ∃ i, (x i : ℂ) ∉ solvableByRad ℚ ℂ := by
  simp only [sphere, Set.mem_setOf_eq, Fin.sum_univ_four] at hx
  unfold penalty at hp
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hp
  simp only [sq_eq_zero_iff] at hp
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hp
  by_contra! h
  exact obstruction _ _ _ _ hx h₁ h₂ h₃ h₄ (h 0) (h 1)

end
end Construction

open Construction OMA.S_mo_322141_c2

theorem OMA.solution : type_of% @OMA.S_mo_322141_c2.main := by
  obtain ⟨m,M,hm,hr,hn,hq⟩ := build
  obtain ⟨z,hz,hp⟩ := attained
  have eq (x : Vec 4) (hx : x ∈ sphere 4) : quartic M x = 32 - penalty x := by
    change ∑ i, (x i)^2 = 1 at hx
    rw [hq, objective, hx]
    ring
  have nonneg (x : Vec 4) : 0 ≤ penalty x := by unfold penalty; positivity
  refine ⟨nonconvex,m,M,hm,hr,hn,⟨z,hz,?_⟩,?_⟩
  · intro y hy
    rw [eq y hy, eq z hz, hp]
    exact sub_le_sub_left (nonneg y) _
  · rintro x ⟨hx, hmax⟩
    have h := hmax z hz
    rw [eq z hz, hp, eq x hx] at h
    exact extract x hx (by linarith [nonneg x])
