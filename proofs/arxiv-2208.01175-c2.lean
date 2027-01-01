import OMAStatements.S_arxiv_2208_01175_c2
import Mathlib

namespace PfPlabic
open LaurentPolynomial OMA.S_arxiv_2208_01175_c2

section count
variable {K : Type} [Field K] [Fintype K]

def Good (n : ℕ) (p : (Fin (n + 2) → K) × (Fin n → K)) : Prop := p.1 (Fin.last (n + 1)) ≠ 0 ∧
    ∀ i : Fin n, p.1 i.succ.castSucc * p.2 i = p.1 i.castSucc.castSucc + p.1 i.succ.succ

open Classical in
noncomputable def S (n : ℕ) (a : K) : Finset ((Fin (n + 2) → K) × (Fin n → K)) :=
  Finset.univ.filter (fun p => Good n p ∧ p.1 0 = a)

open Classical in
noncomputable def B (n : ℕ) (a : K) : Finset ((Fin (n + 2) → K) × (Fin n → K)) :=
  Finset.univ.filter (fun p => Good n p ∧ p.1 0 = 0 ∧ p.1 1 = a)

omit [Fintype K] in
lemma good_cons (n : ℕ) (a y : K) (x : Fin (n + 2) → K) (x' : Fin n → K) :
    Good (n + 1) (Fin.cons a x, Fin.cons y x') ↔ x 0 * y = a + x 1 ∧ Good n (x, x') := by
  unfold Good
  have hl : (Fin.cons a x : Fin (n + 3) → K) (Fin.last (n + 2)) = x (Fin.last (n + 1)) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  simp only [hl, Fin.forall_fin_succ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨h1, h2, h3⟩

open Classical in
lemma mem_S (n : ℕ) (a : K) (p) : p ∈ S n a ↔ Good n p ∧ p.1 0 = a := by simp [S]

open Classical in
lemma mem_B (n : ℕ) (a : K) (p) : p ∈ B n a ↔ Good n p ∧ p.1 0 = 0 ∧ p.1 1 = a := by simp [B]

open Classical in
/-- Split off the first equation. -/
lemma S_succ (n : ℕ) (a : K) : (S (n + 1) a).card =
    ∑ p : (Fin (n + 2) → K) × (Fin n → K), if Good n p then
      (Finset.univ.filter (fun y : K => p.1 0 * y = a + p.1 1)).card else 0 := by
  have h1 : (S (n + 1) a).card = ((Finset.univ : Finset (((Fin (n + 2) → K) × (Fin n → K)) × K)).filter
      (fun t => Good n t.1 ∧ t.1.1 0 * t.2 = a + t.1.1 1)).card := by
    symm
    apply Finset.card_bij (fun t _ => ((Fin.cons a t.1.1 : Fin (n + 3) → K), (Fin.cons t.2 t.1.2 : Fin (n + 1) → K)))
    · rintro ⟨⟨x, x'⟩, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [mem_S]
      exact ⟨(good_cons n a y x x').2 ⟨h.2, h.1⟩, rfl⟩
    · rintro ⟨⟨x, x'⟩, y⟩ _ ⟨⟨u, u'⟩, v⟩ _ h
      simp only [Prod.mk.injEq, Fin.cons_inj, true_and] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · rintro ⟨x, x'⟩ h
      rw [mem_S] at h
      obtain ⟨h, h0⟩ := h
      have ex : x = Fin.cons a (Fin.tail x) := by
        rw [← h0]; exact (Fin.cons_self_tail x).symm
      have ex' : x' = Fin.cons (x' 0) (Fin.tail x') := (Fin.cons_self_tail x').symm
      rw [ex, ex'] at h
      have := (good_cons _ _ _ _ _).1 h
      refine ⟨⟨⟨Fin.tail x, Fin.tail x'⟩, x' 0⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨this.2, this.1⟩
      · exact Prod.ext ex.symm ex'.symm
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : Good n p
  · simp only [hp, true_and, if_true]; rw [Finset.card_filter]
  · simp [hp]

open Classical in
lemma eq_card (c b : K) (hc : c ≠ 0) : (Finset.univ.filter (fun y : K => c * y = b)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨b / c, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [eq_div_iff hc, mul_comm]

open Classical in
lemma S_rec (n : ℕ) (a : K) : (S (n + 1) a).card =
    ∑ c ∈ Finset.univ.erase (0 : K), (S n c).card + Fintype.card K * (B n (-a)).card := by
  have e1 : ∑ c ∈ Finset.univ.erase (0 : K), (S n c).card =
      ∑ p : (Fin (n + 2) → K) × (Fin n → K), if Good n p ∧ p.1 0 ≠ 0 then 1 else 0 := by
    rw [← Finset.card_filter]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1 0) (t := Finset.univ.erase (0 : K))]
    · apply Finset.sum_congr rfl
      intro c hc
      congr 1
      ext p
      have := Finset.ne_of_mem_erase hc
      rw [mem_S, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨⟨Finset.mem_univ _, h1, this⟩, rfl⟩
      · rintro ⟨⟨_, h1, _⟩, rfl⟩; exact ⟨h1, rfl⟩
    · intro p hp
      have := (Finset.mem_filter.1 hp).2.2
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨this, Finset.mem_univ _⟩)
  have e2 : Fintype.card K * (B n (-a)).card =
      ∑ p : (Fin (n + 2) → K) × (Fin n → K), if Good n p ∧ p.1 0 = 0 ∧ p.1 1 = -a then Fintype.card K else 0 := by
    rw [B, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  rw [S_succ, e1, e2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : Good n p
  · by_cases h0 : p.1 0 = 0
    · by_cases h1 : p.1 1 = -a
      · simp [hp, h0, h1]
      · have : ¬ (0 = a + p.1 1) := fun h => h1 (by linear_combination -h)
        simp [hp, h0, h1, this]
    · simp [hp, h0, eq_card]
  · simp [hp]

open Classical in
lemma B_zero (a : K) (ha : a ≠ 0) : (B 0 a).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(![0, a], Fin.elim0), ?_⟩
  ext ⟨x, x'⟩
  rw [mem_B, Finset.mem_singleton]
  simp only [Good]
  constructor
  · rintro ⟨-, h0, h1⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    have h1 : x = ![0, a] := congrArg Prod.fst h
    subst h1
    exact ⟨⟨ha, fun i => i.elim0⟩, rfl, rfl⟩

open Classical in
lemma B_succ (n : ℕ) (a : K) (ha : a ≠ 0) : (B (n + 1) a).card = (S n a).card := by
  symm
  apply Finset.card_bij (fun p _ => ((Fin.cons 0 p.1 : Fin (n + 3) → K), (Fin.cons (p.1 1 / a) p.2 : Fin (n + 1) → K)))
  · rintro ⟨x, x'⟩ h
    rw [mem_S] at h
    rw [mem_B]
    refine ⟨(good_cons _ _ _ _ _).2 ⟨?_, h.1⟩, rfl, h.2⟩
    rw [h.2]; field_simp; ring
  · rintro ⟨x, x'⟩ _ ⟨u, u'⟩ _ h
    simp only [Prod.mk.injEq, Fin.cons_inj, true_and] at h
    obtain ⟨rfl, _, rfl⟩ := h
    rfl
  · rintro ⟨x, x'⟩ h
    rw [mem_B] at h
    obtain ⟨h, h0, h1⟩ := h
    have ex : x = Fin.cons 0 (Fin.tail x) := by
      rw [← h0]; exact (Fin.cons_self_tail x).symm
    have ex' : x' = Fin.cons (x' 0) (Fin.tail x') := (Fin.cons_self_tail x').symm
    have h1' : Fin.tail x 0 = a := h1
    rw [ex, ex'] at h
    have := (good_cons _ _ _ _ _).1 h
    refine ⟨⟨Fin.tail x, Fin.tail x'⟩, ?_, ?_⟩
    · rw [mem_S]
      exact ⟨this.2, h1'⟩
    · have e : Fin.tail x 1 / a = x' 0 := by
        have := this.1
        rw [h1'] at this
        rw [div_eq_iff ha]; linear_combination -this
      simp only [e]
      exact Prod.ext ex.symm ex'.symm

open Classical in
lemma S_zero (a : K) : (S 0 a).card = Fintype.card K - 1 := by
  rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ (0 : K))]
  symm
  apply Finset.card_bij (fun b _ => ((![a, b] : Fin 2 → K), (Fin.elim0 : Fin 0 → K)))
  · intro b hb
    rw [mem_S]
    simp only [Good]
    exact ⟨⟨Finset.ne_of_mem_erase hb, fun i => i.elim0⟩, rfl⟩
  · intro b _ c _ h
    exact congrFun (congrArg Prod.fst h) 1
  · rintro ⟨x, x'⟩ h
    rw [mem_S] at h
    simp only [Good] at h
    refine ⟨x 1, Finset.mem_erase.2 ⟨h.1.1, Finset.mem_univ _⟩, ?_⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
    fin_cases i
    · exact h.2.symm
    · rfl

/-- The common value of the counts. -/
noncomputable def N (q : ℝ) : ℕ → ℝ
  | 0 => q - 1
  | 1 => (q - 1) * (q - 1) + q
  | n + 2 => (q - 1) * N q (n + 1) + q * N q n

open Classical in
lemma S_card (n : ℕ) : ∀ a : K, a ≠ 0 → ((S n a).card : ℝ) = N (Fintype.card K) n := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have er : (((Finset.univ : Finset K).erase 0).card : ℝ) = (Fintype.card K : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.cast_sub hq, Nat.cast_one]
  have hs : ∀ m v, (∀ a : K, a ≠ 0 → ((S m a).card : ℝ) = v) →
      ((∑ c ∈ Finset.univ.erase (0 : K), (S m c).card : ℕ) : ℝ) = ((Fintype.card K : ℝ) - 1) * v := by
    intro m v h
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun c hc => h c (Finset.ne_of_mem_erase hc)), Finset.sum_const,
      nsmul_eq_mul, er]
  have h0 : ∀ a : K, a ≠ 0 → ((S 0 a).card : ℝ) = (Fintype.card K : ℝ) - 1 := by
    intro a _
    rw [S_zero, Nat.cast_sub hq, Nat.cast_one]
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one =>
    intro a ha
    rw [S_rec, Nat.cast_add, hs 0 _ h0, B_zero _ (neg_ne_zero.2 ha), N]
    simp
  | more n ih1 ih2 =>
    intro a ha
    rw [S_rec, Nat.cast_add, hs _ _ ih2, B_succ _ _ (neg_ne_zero.2 ha), Nat.cast_mul, ih1 _ (neg_ne_zero.2 ha), N]

end count

lemma coeff_T_mul (m j : ℤ) (f : ℝ[T;T⁻¹]) : (T m * f).coeff j = f.coeff (j - m) := by
  have := AddMonoidAlgebra.coeff_single_mul_apply f (1 : ℝ) m j
  rw [one_mul, neg_add_eq_sub] at this
  exact this

lemma coeff_C_mul (c : ℝ) (j : ℤ) (f : ℝ[T;T⁻¹]) : (C c * f).coeff j = c * f.coeff j := by
  have := AddMonoidAlgebra.coeff_single_mul_apply f c (0 : ℤ) j
  rw [neg_zero, zero_add] at this
  exact this

/-- Leading coefficients. -/
noncomputable def lead (z : ℝ) : ℕ → ℝ
  | 0 => z⁻¹
  | 1 => 1
  | k + 2 => lead z k + z * lead z (k + 1)

lemma lead_pos (z : ℝ) (hz : 0 < z) (k : ℕ) : 0 < lead z k := by
  induction k using Nat.twoStepInduction with
  | zero => exact inv_pos.2 hz
  | one => exact one_pos
  | more k h1 h2 => rw [lead]; positivity

lemma top (z : ℝ) (hz : 0 < z) (k : ℕ) : IsTop (homfly z k) (1 - k) (lead z k) := by
  refine ⟨?_, (lead_pos z hz k).ne', ?_⟩
  · induction k using Nat.twoStepInduction with
    | zero => simp [homfly, lead, coeff_C_mul]
    | one => simp [homfly, lead, ← T_zero]
    | more k h1 h2 =>
      rw [homfly, lead, coeff_T_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul, coeff_C_mul,
        ← h1, ← h2]
      have e1 : (1 - ((k + 2 : ℕ) : ℤ)) - -1 - -1 = 1 - (k : ℤ) := by push_cast; ring
      have e2 : (1 - ((k + 2 : ℕ) : ℤ)) - -1 = 1 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2]
  · induction k using Nat.twoStepInduction with
    | zero =>
      intro j hj
      simp at hj
      have h1 : ¬ (1 = j) := by omega
      have h2 : ¬ (-1 = j) := by omega
      simp [homfly, coeff_C_mul, h1, h2]
    | one =>
      intro j hj
      simp at hj
      have h1 : ¬ (0 = j) := by omega
      simp [homfly, ← T_zero, h1]
    | more k h1 h2 =>
      intro j hj
      push_cast at hj h2
      rw [homfly, coeff_T_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T_mul, coeff_C_mul,
        h1 _ (by omega), h2 _ (by omega)]
      simp

lemma match_up (q s : ℝ) (hs : 1 < s) (hq : s ^ 2 = q) (n : ℕ) :
    N q n / (q - 1) = s ^ n * lead (s - s⁻¹) (n + 1) := by
  have h0 : s ≠ 0 := by positivity
  have h1 : q - 1 ≠ 0 := by nlinarith
  have hz : s - s⁻¹ = (q - 1) / s := by rw [← hq]; field_simp
  rw [div_eq_iff h1]
  induction n using Nat.twoStepInduction with
  | zero => simp [N, lead]
  | one =>
    simp only [N, lead, hz]
    field_simp
    rw [hq]; ring
  | more n e1 e2 =>
    have hl : lead (s - s⁻¹) (n + 2 + 1) =
        lead (s - s⁻¹) (n + 1) + (s - s⁻¹) * lead (s - s⁻¹) (n + 1 + 1) := rfl
    rw [N, e1, e2, hl]
    generalize lead (s - s⁻¹) (n + 1 + 1) = B
    generalize lead (s - s⁻¹) (n + 1) = A
    rw [hz]
    field_simp
    rw [← hq]; ring

end PfPlabic

open LaurentPolynomial OMA.S_arxiv_2208_01175_c2 PfPlabic in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175_c2.main := by
  constructor
  · intro z _ k
    have h : (T 1 * T (-1) : ℝ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
    rw [homfly]
    linear_combination (T (-1) * homfly z k + C z * homfly z (k + 1)) * h
  · intro K _ _ n q s hq hs hsq
    have hq1 : 1 < q := by rw [hq]; exact_mod_cast Fintype.one_lt_card
    have hs1 : 1 < s := by nlinarith
    have hz : 0 < s - s⁻¹ := by
      have := inv_lt_one_of_one_lt₀ hs1
      linarith
    refine ⟨_, _, top _ hz (n + 1), ?_⟩
    have hc : (Nat.card (Points K n) : ℝ) = N q n := by
      classical
      rw [hq, ← S_card n (1 : K) one_ne_zero]
      congr 1
      rw [Points, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext p
      rw [mem_S, Finset.mem_filter]
      simp only [Good]
      constructor
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨⟨h2, h3⟩, h1⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩; exact ⟨Finset.mem_univ _, h1, h2, h3⟩
    rw [hc, match_up q s hs1 hsq]
    congr 1
    have : (1 - ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) := by push_cast; ring
    rw [this, inv_zpow, zpow_neg, inv_inv, zpow_natCast]
