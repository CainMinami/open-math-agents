import OMAStatements.S_arxiv_2405_12013_c2

namespace OMA.P_arxiv_2405_12013_c2

open OMA.S_arxiv_2405_12013_c2

private lemma parent_thm :
    ∀ (n : ℕ) (c₁ c₂ : ℤ) (d : ℕ → ℤ),
      0 ≤ c₂ → c₂ ≤ c₁ → c₁ < (n : ℤ) →
      (∀ i < n, c₂ ≤ d i ∧ d i ≤ c₁) →
      (c₁ - c₂ + 1) ^ 2 ≤ 4 * c₂ * ((n : ℤ) - c₁ - 1) →
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        (∑ i ∈ Finset.range k, d i) ≤
          (k : ℤ) * ((k : ℤ) - 1) +
            ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
  intro n c₁ c₂ d hc₂ hc₂₁ hc₁n hd hcond k hk1 hkn
  have hlhs : (∑ i ∈ Finset.range k, d i) ≤ (k : ℤ) * c₁ := by
    calc (∑ i ∈ Finset.range k, d i)
        ≤ ∑ _i ∈ Finset.range k, c₁ :=
          Finset.sum_le_sum fun i hi => (hd i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)).2
      _ = (k : ℤ) * c₁ := by simp
  by_cases hkc₂ : (k : ℤ) ≤ c₂
  · have hrhs : (∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ)) =
        ((n - k : ℕ) : ℤ) * (k : ℤ) := by
      calc (∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ))
          = ∑ _i ∈ Finset.range (n - k), (k : ℤ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hlt : k + i < n := by
              have := Finset.mem_range.mp hi
              omega
            exact min_eq_right (le_trans hkc₂ (hd (k + i) hlt).1)
        _ = ((n - k : ℕ) : ℤ) * (k : ℤ) := by simp
    have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    rw [hrhs, hnk]
    nlinarith
  · by_cases hkc₁ : c₁ < (k : ℤ)
    · have hrhs : (0 : ℤ) ≤ ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hlt : k + i < n := by
          have := Finset.mem_range.mp hi
          omega
        exact le_min (le_trans hc₂ (hd (k + i) hlt).1) (by omega)
      nlinarith
    · have hrhs : ((n - k : ℕ) : ℤ) * c₂ ≤
          ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
        calc ((n - k : ℕ) : ℤ) * c₂
            = ∑ _i ∈ Finset.range (n - k), c₂ := by simp
          _ ≤ ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hlt : k + i < n := by
                have := Finset.mem_range.mp hi
                omega
              exact le_min (hd (k + i) hlt).1 (by omega)
      have hnk : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      rw [hnk] at hrhs
      nlinarith [sq_nonneg (2 * (k : ℤ) - (c₁ + c₂ + 1))]

private lemma prop_2_2 :
    ∀ (n c₁ c₂ : ℕ) (d : ℕ → ℕ),
      c₂ ≤ c₁ → c₁ < n →
      (∀ i < n, c₂ ≤ d i ∧ d i ≤ c₁) →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (k ≤ c₂ ∨ c₁ < k) → egAt n d k := by
  intro n c₁ c₂ d _ hc₁n hd k hk1 hkn hcase
  unfold egAt
  have hlhs : (∑ i ∈ Finset.range k, d i) ≤ k * c₁ := by
    calc (∑ i ∈ Finset.range k, d i)
        ≤ ∑ _i ∈ Finset.range k, c₁ :=
          Finset.sum_le_sum fun i hi => (hd i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)).2
      _ = k * c₁ := by simp
  rcases hcase with hle | hgt
  · have hrhs : (∑ i ∈ Finset.range (n - k), min (d (k + i)) k) = (n - k) * k := by
      calc (∑ i ∈ Finset.range (n - k), min (d (k + i)) k)
          = ∑ _i ∈ Finset.range (n - k), k := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hlt : k + i < n := by
              have := Finset.mem_range.mp hi
              omega
            exact min_eq_right (le_trans hle (hd (k + i) hlt).1)
        _ = (n - k) * k := by simp
    rw [hrhs]
    have hmul : k * c₁ ≤ k * (n - 1) := Nat.mul_le_mul_left k (by omega)
    have hEq : k * (k - 1) + (n - k) * k = k * (n - 1) := by
      zify [hk1, hkn, show 1 ≤ n by omega]
      ring
    omega
  · have hmul : k * c₁ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
    omega

private lemma egAt_const_lt (n c : ℕ) (hcn : c < n) (d : ℕ → ℕ)
    (hd : ∀ i < n, d i = c) : HasEG n d := by
  intro k hk1 hkn
  unfold egAt
  have hlhs : (∑ i ∈ Finset.range k, d i) = k * c := by
    calc (∑ i ∈ Finset.range k, d i)
        = ∑ _i ∈ Finset.range k, c :=
          Finset.sum_congr rfl fun i hi => hd i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)
      _ = k * c := by simp
  have hrhs : (∑ i ∈ Finset.range (n - k), min (d (k + i)) k) = (n - k) * min c k := by
    calc (∑ i ∈ Finset.range (n - k), min (d (k + i)) k)
        = ∑ _i ∈ Finset.range (n - k), min c k := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : k + i < n := by
            have := Finset.mem_range.mp hi
            omega
          rw [hd (k + i) hlt]
      _ = (n - k) * min c k := by simp
  rw [hlhs, hrhs]
  by_cases hkc : k ≤ c
  · rw [min_eq_right hkc]
    zify [hk1, hkn]
    nlinarith
  · rw [min_eq_left (by omega)]
    zify [hk1, hkn]
    nlinarith

private lemma sum_primitive (n k a c₁ c₂ : ℕ) (d : ℕ → ℕ)
    (hkn : k < n)
    (h1 : ∀ i < k, d i = c₁) (h2 : d k = a) (h3 : ∀ i : ℕ, k < i → i < n → d i = c₂) :
    (∑ i ∈ Finset.range n, d i) = k * c₁ + a + (n - 1 - k) * c₂ := by
  have hsplit : n = (k + 1) + (n - 1 - k) := by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have s1 : (∑ i ∈ Finset.range k, d i) = k * c₁ := by
    calc (∑ i ∈ Finset.range k, d i)
        = ∑ _i ∈ Finset.range k, c₁ := Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi)
      _ = k * c₁ := by simp
  have s3 : (∑ i ∈ Finset.range (n - 1 - k), d (k + 1 + i)) = (n - 1 - k) * c₂ := by
    calc (∑ i ∈ Finset.range (n - 1 - k), d (k + 1 + i))
        = ∑ _i ∈ Finset.range (n - 1 - k), c₂ := by
          refine Finset.sum_congr rfl fun i hi => h3 (k + 1 + i) (by omega) ?_
          have := Finset.mem_range.mp hi
          omega
      _ = (n - 1 - k) * c₂ := by simp
  rw [s1, h2, s3]

private lemma legSeq_props (n S c₁ c₂ : ℕ)
    (hn : 1 ≤ n) (hc : c₂ ≤ c₁) (hlo : n * c₂ ≤ S) (hhi : S ≤ n * c₁) :
    InDSeq n S c₁ c₂ (legSeq n S c₁ c₂) ∧ IsPrimitive n c₁ c₂ (legSeq n S c₁ c₂) := by
  by_cases heq : c₁ = c₂
  · subst heq
    have hS : S = n * c₁ := le_antisymm hhi hlo
    have hfun : ∀ i, legSeq n S c₁ c₁ i = c₁ := fun i => by simp [legSeq]
    refine ⟨⟨?_, ?_, ?_⟩, 0, hn, c₁, le_rfl, le_rfl, ?_, hfun 0, ?_⟩
    · intro i j _ _; simp [hfun]
    · intro i _; simp [hfun]
    · rw [hS]; calc (∑ i ∈ Finset.range n, legSeq n (n * c₁) c₁ c₁ i)
          = ∑ _i ∈ Finset.range n, c₁ := Finset.sum_congr rfl fun i _ => by simp [legSeq]
        _ = n * c₁ := by simp
    · intro i hi; omega
    · intro i _ _; exact hfun i
  · have hlt : c₂ < c₁ := lt_of_le_of_ne hc (Ne.symm heq)
    set α := (S - n * c₂) / (c₁ - c₂) with hα_def
    set r := (S - n * c₂) % (c₁ - c₂) with hr_def
    have hdm : (c₁ - c₂) * α + r = S - n * c₂ := Nat.div_add_mod (S - n * c₂) (c₁ - c₂)
    have hrmod : r < c₁ - c₂ := Nat.mod_lt (S - n * c₂) (by omega)
    have hαle : α ≤ n := by
      have : (c₁ - c₂) * α ≤ (c₁ - c₂) * n := by
        have hsub : S - n * c₂ ≤ n * (c₁ - c₂) := by
          zify [hlo, hc] at hhi ⊢
          nlinarith
        nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hleg : ∀ i, legSeq n S c₁ c₂ i =
        if i < α then c₁
        else if i = α then S - (α * c₁ + (n - 1 - α) * c₂)
        else c₂ := fun i => by
      simp [legSeq, heq, hα_def]
    by_cases hαn : α = n
    · have hS : S = n * c₁ := by
        have hr0 : r = 0 := by
          have : S - n * c₂ ≤ n * (c₁ - c₂) := by
            zify [hlo, hc] at hhi ⊢
            nlinarith
          rw [hαn] at hdm
          nlinarith
        rw [hαn, hr0] at hdm
        zify [hlo, hc] at hdm ⊢
        nlinarith
      have hval : ∀ i < n, legSeq n S c₁ c₂ i = c₁ := fun i hi => by
        rw [hleg i, if_pos (by omega)]
      refine ⟨⟨?_, ?_, ?_⟩, n - 1, by omega, c₁, hc, le_rfl, ?_, hval (n - 1) (by omega), ?_⟩
      · intro i j hij hj; rw [hval i (by omega), hval j hj]
      · intro i hi; rw [hval i hi]; exact ⟨hc, le_rfl⟩
      · calc (∑ i ∈ Finset.range n, legSeq n S c₁ c₂ i)
            = ∑ _i ∈ Finset.range n, c₁ := Finset.sum_congr rfl fun i hi => hval i (Finset.mem_range.mp hi)
          _ = S := by simp [hS]
      · intro i hi; exact hval i (by omega)
      · intro i hi1 hi2; omega
    · have hαlt : α < n := lt_of_le_of_ne hαle hαn
      set a := S - (α * c₁ + (n - 1 - α) * c₂) with ha_def
      have ha_eq : a = c₂ + r := by
        have hle_sum : α * c₁ + (n - 1 - α) * c₂ ≤ S := by
          zify [hn, hc, hlo, show α ≤ n - 1 by omega] at hdm ⊢
          nlinarith
        zify [hn, hle_sum, hc, hlo, show α ≤ n - 1 by omega] at hdm ha_def ⊢
        nlinarith
      have ha_lo : c₂ ≤ a := by omega
      have ha_hi : a ≤ c₁ := by omega
      have h1 : ∀ i < α, legSeq n S c₁ c₂ i = c₁ := fun i hi => by
        rw [hleg i, if_pos hi]
      have h2 : legSeq n S c₁ c₂ α = a := by
        rw [hleg α, if_neg (lt_irrefl α), if_pos rfl]
      have h3 : ∀ i, α < i → i < n → legSeq n S c₁ c₂ i = c₂ := fun i hi _ => by
        rw [hleg i, if_neg (by omega), if_neg (by omega)]
      refine ⟨⟨?_, ?_, ?_⟩, α, hαlt, a, ha_lo, ha_hi, h1, h2, h3⟩
      · intro i j hij hj
        rw [hleg i, hleg j]
        split_ifs <;> omega
      · intro i hi
        rw [hleg i]
        split_ifs <;> omega
      · rw [sum_primitive n α a c₁ c₂ (legSeq n S c₁ c₂) hαlt h1 h2 h3]
        have hle_sum : α * c₁ + (n - 1 - α) * c₂ ≤ S := by
          zify [hn, hc, hlo, show α ≤ n - 1 by omega] at hdm ⊢
          nlinarith
        omega

private lemma sum_bump_int (d : ℕ → ℕ) (l m k : ℕ) (hlm : l ≠ m) (hdm : 1 ≤ d m) :
    (∑ i ∈ Finset.range k, (bump d l m i : ℤ)) =
      (∑ i ∈ Finset.range k, (d i : ℤ)) +
        (if l < k then (1 : ℤ) else 0) -
        (if m < k then (1 : ℤ) else 0) := by
  have hterm : ∀ i, (bump d l m i : ℤ) =
      (d i : ℤ) + (if i = l then (1 : ℤ) else 0) - (if i = m then (1 : ℤ) else 0) := by
    intro i
    unfold bump
    by_cases hil : i = l
    · subst hil
      simp [hlm]
    · by_cases him : i = m
      · subst him
        simp [hil, hdm]
      · simp [hil, him]
  calc (∑ i ∈ Finset.range k, (bump d l m i : ℤ))
      = ∑ i ∈ Finset.range k,
          ((d i : ℤ) + (if i = l then (1 : ℤ) else 0) - (if i = m then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i ∈ Finset.range k, (d i : ℤ)) +
          (∑ i ∈ Finset.range k, (if i = l then (1 : ℤ) else 0)) -
          (∑ i ∈ Finset.range k, (if i = m then (1 : ℤ) else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.range k, (d i : ℤ)) +
          (if l < k then (1 : ℤ) else 0) -
          (if m < k then (1 : ℤ) else 0) := by
        simp [Finset.sum_ite_eq']

private lemma bump_spec :
    ∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ) (l m : ℕ),
      InDSeq n S c₁ c₂ d → l < m → m < n → d l < c₁ → c₂ < d m →
      (∀ i < l, d i = c₁) → (∀ i : ℕ, m < i → i < n → d i = c₂) →
      InDSeq n S c₁ c₂ (bump d l m) ∧
        LexLT n d (bump d l m) ∧
        (HasEG n (bump d l m) → HasEG n d) := by
  intro n S c₁ c₂ d l m ⟨hni, hbnd, hsum⟩ hlm hmn hdl hdm hpre hsuf
  have hdm1 : 1 ≤ d m := by omega
  have hne : l ≠ m := ne_of_lt hlm
  have hin : InDSeq n S c₁ c₂ (bump d l m) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      unfold bump
      by_cases hil : i = l
      · by_cases hjl : j = l
        · simp [hil, hjl]
        · by_cases hjm : j = m
          · rw [hil, hjm]
            simp [hne.symm]
            have := hni l m (le_of_lt hlm) hmn
            omega
          · rw [hil]
            simp [hjl, hjm]
            have := hni l j (by omega) hj
            omega
      · by_cases him : i = m
        · by_cases hjl : j = l
          · omega
          · by_cases hjm : j = m
            · simp [him, hjm]
            · rw [him]
              simp [hne.symm, hjl, hjm]
              rw [hsuf j (by omega) hj]
              omega
        · by_cases hjl : j = l
          · rw [hjl]
            have : i < l := by omega
            simp [hil, him, hpre i this]
            omega
          · by_cases hjm : j = m
            · rw [hjm]
              simp [hil, him, hne.symm]
              have := hni i m (by omega) hmn
              omega
            · simp [hil, him, hjl, hjm]
              exact hni i j hij hj
    · intro i hi
      unfold bump
      by_cases hil : i = l
      · rw [hil]
        have := (hbnd l (by omega)).1
        simp only [if_true]
        omega
      · by_cases him : i = m
        · rw [him]
          have := (hbnd m hmn).2
          simp only [if_neg hne.symm, if_true]
          omega
        · simp only [if_neg hil, if_neg him]
          exact hbnd i hi
    · have hz := sum_bump_int d l m n hne hdm1
      rw [if_pos (by omega : l < n), if_pos hmn] at hz
      have hz' : (∑ i ∈ Finset.range n, bump d l m i : ℤ) = (∑ i ∈ Finset.range n, d i : ℤ) := by
        simpa using hz
      rw [← hsum]
      exact_mod_cast hz'
  have hlex : LexLT n d (bump d l m) := by
    refine ⟨l, by omega, ?_, ?_⟩
    · intro i hi
      unfold bump
      simp [show i ≠ l by omega, show i ≠ m by omega]
    · unfold bump
      simp
  have heg : HasEG n (bump d l m) → HasEG n d := by
    intro hEG k hk1 hkn
    have hbk := hEG k hk1 hkn
    unfold egAt at hbk ⊢
    by_cases hkl : k ≤ l
    · have hL : (∑ i ∈ Finset.range k, bump d l m i) = ∑ i ∈ Finset.range k, d i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        unfold bump
        simp [show i ≠ l by omega, show i ≠ m by omega]
      have hR : (∑ i ∈ Finset.range (n - k), min (bump d l m (k + i)) k) ≤
          ∑ i ∈ Finset.range (n - k), min (d (k + i)) k := by
        have hdiff : ∀ i, (min (bump d l m (k + i)) k : ℤ) =
            (min (d (k + i)) k : ℤ) +
              (if k + i = l then (min (d l + 1) k : ℤ) - (min (d l) k : ℤ) else 0) +
              (if k + i = m then (min (d m - 1) k : ℤ) - (min (d m) k : ℤ) else 0) := by
          intro i
          unfold bump
          by_cases h1 : k + i = l
          · simp [h1, hne]
          · by_cases h2 : k + i = m
            · simp only [h2, hne.symm, if_false, if_true]
              have hm1 : ((d m - 1 : ℕ) : ℤ) = (d m : ℤ) - 1 := by omega
              rw [hm1]
              ring
            · simp [h1, h2]
        have hz : (∑ i ∈ Finset.range (n - k), (min (bump d l m (k + i)) k : ℤ)) =
            (∑ i ∈ Finset.range (n - k), (min (d (k + i)) k : ℤ)) +
              ((min (d l + 1) k : ℤ) - (min (d l) k : ℤ)) +
              ((min (d m - 1) k : ℤ) - (min (d m) k : ℤ)) := by
          calc (∑ i ∈ Finset.range (n - k), (min (bump d l m (k + i)) k : ℤ))
              = ∑ i ∈ Finset.range (n - k),
                  ((min (d (k + i)) k : ℤ) +
                    (if k + i = l then (min (d l + 1) k : ℤ) - (min (d l) k : ℤ) else 0) +
                    (if k + i = m then (min (d m - 1) k : ℤ) - (min (d m) k : ℤ) else 0)) :=
                Finset.sum_congr rfl fun i _ => hdiff i
            _ = (∑ i ∈ Finset.range (n - k), (min (d (k + i)) k : ℤ)) +
                  (∑ i ∈ Finset.range (n - k),
                    (if k + i = l then (min (d l + 1) k : ℤ) - (min (d l) k : ℤ) else 0)) +
                  (∑ i ∈ Finset.range (n - k),
                    (if k + i = m then (min (d m - 1) k : ℤ) - (min (d m) k : ℤ) else 0)) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ = (∑ i ∈ Finset.range (n - k), (min (d (k + i)) k : ℤ)) +
                  ((min (d l + 1) k : ℤ) - (min (d l) k : ℤ)) +
                  ((min (d m - 1) k : ℤ) - (min (d m) k : ℤ)) := by
                have s1 : (∑ i ∈ Finset.range (n - k),
                    (if k + i = l then (min (d l + 1) k : ℤ) - (min (d l) k : ℤ) else 0)) =
                    (min (d l + 1) k : ℤ) - (min (d l) k : ℤ) := by
                  have hsub : l - k ∈ Finset.range (n - k) := Finset.mem_range.mpr (by omega)
                  rw [Finset.sum_eq_single (l - k)]
                  · simp [show k + (l - k) = l by omega]
                  · intro b _ hb; simp [show k + b ≠ l by omega]
                  · intro h; exact absurd hsub h
                have s2 : (∑ i ∈ Finset.range (n - k),
                    (if k + i = m then (min (d m - 1) k : ℤ) - (min (d m) k : ℤ) else 0)) =
                    (min (d m - 1) k : ℤ) - (min (d m) k : ℤ) := by
                  have hsub : m - k ∈ Finset.range (n - k) := Finset.mem_range.mpr (by omega)
                  rw [Finset.sum_eq_single (m - k)]
                  · simp [show k + (m - k) = m by omega]
                  · intro b _ hb; simp [show k + b ≠ m by omega]
                  · intro h; exact absurd hsub h
                rw [s1, s2]
        have hdm_le_dl : d m ≤ d l := hni l m (le_of_lt hlm) hmn
        have hle0 : ((min (d l + 1) k : ℤ) - (min (d l) k : ℤ)) +
            ((min (d m - 1) k : ℤ) - (min (d m) k : ℤ)) ≤ 0 := by
          omega
        have hz' : (∑ i ∈ Finset.range (n - k), (min (bump d l m (k + i)) k : ℤ)) ≤
            ∑ i ∈ Finset.range (n - k), (min (d (k + i)) k : ℤ) := by omega
        exact_mod_cast hz'
      omega
    · by_cases hkm : k ≤ m
      · have hL : (∑ i ∈ Finset.range k, d i) ≤ ∑ i ∈ Finset.range k, bump d l m i := by
          have hz := sum_bump_int d l m k hne hdm1
          rw [if_pos (by omega : l < k), if_neg (by omega : ¬ m < k)] at hz
          have : (∑ i ∈ Finset.range k, d i : ℤ) ≤ ∑ i ∈ Finset.range k, bump d l m i := by
            push_cast at hz ⊢
            linarith
          exact_mod_cast this
        have hR : (∑ i ∈ Finset.range (n - k), min (bump d l m (k + i)) k) ≤
            ∑ i ∈ Finset.range (n - k), min (d (k + i)) k := by
          refine Finset.sum_le_sum fun i _ => min_le_min_right k ?_
          unfold bump
          by_cases h1 : k + i = l
          · omega
          · by_cases h2 : k + i = m
            · rw [if_neg h1, if_pos h2, h2]; omega
            · rw [if_neg h1, if_neg h2]
        omega
      · have hL : (∑ i ∈ Finset.range k, bump d l m i) = ∑ i ∈ Finset.range k, d i := by
          have hz := sum_bump_int d l m k hne hdm1
          rw [if_pos (by omega : l < k), if_pos (by omega : m < k)] at hz
          have : (∑ i ∈ Finset.range k, bump d l m i : ℤ) = ∑ i ∈ Finset.range k, d i := by
            push_cast at hz ⊢
            linarith
          exact_mod_cast this
        have hR : (∑ i ∈ Finset.range (n - k), min (bump d l m (k + i)) k) =
            ∑ i ∈ Finset.range (n - k), min (d (k + i)) k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold bump
          simp [show k + i ≠ l by omega, show k + i ≠ m by omega]
        omega
  exact ⟨hin, hlex, heg⟩

private lemma prim_unique (n S c₁ c₂ : ℕ) (d e : ℕ → ℕ)
    (hd : InDSeq n S c₁ c₂ d) (he : InDSeq n S c₁ c₂ e)
    (hpd : IsPrimitive n c₁ c₂ d) (hpe : IsPrimitive n c₁ c₂ e) :
    ∀ i < n, d i = e i := by
  obtain ⟨k, hkn, a, ha_lo, ha_hi, hd1, hd2, hd3⟩ := hpd
  obtain ⟨l, hln, b, hb_lo, hb_hi, he1, he2, he3⟩ := hpe
  have hsd := sum_primitive n k a c₁ c₂ d hkn hd1 hd2 hd3
  have hse := sum_primitive n l b c₁ c₂ e hln he1 he2 he3
  have hsumEq : k * c₁ + a + (n - 1 - k) * c₂ = l * c₁ + b + (n - 1 - l) * c₂ := by
    rw [← hsd, ← hse, hd.2.2, he.2.2]
  have hc₂₁ : c₂ ≤ c₁ := le_trans ha_lo ha_hi
  by_cases heqc : c₁ = c₂
  · subst heqc
    intro i hi
    have hdi : d i = c₁ := by
      by_cases h1 : i < k
      · exact hd1 i h1
      · by_cases h2 : i = k
        · subst h2; omega
        · exact hd3 i (by omega) hi
    have hei : e i = c₁ := by
      by_cases h1 : i < l
      · exact he1 i h1
      · by_cases h2 : i = l
        · subst h2; omega
        · exact he3 i (by omega) hi
    rw [hdi, hei]
  · have hltc : c₂ < c₁ := lt_of_le_of_ne hc₂₁ (Ne.symm heqc)
    have aux : ∀ (k l a b : ℕ) (d e : ℕ → ℕ),
        k < l → l < n → c₂ ≤ a → a ≤ c₁ → c₂ ≤ b → b ≤ c₁ →
        (∀ i < k, d i = c₁) → d k = a → (∀ i, k < i → i < n → d i = c₂) →
        (∀ i < l, e i = c₁) → e l = b → (∀ i, l < i → i < n → e i = c₂) →
        k * c₁ + a + (n - 1 - k) * c₂ = l * c₁ + b + (n - 1 - l) * c₂ →
        ∀ i < n, d i = e i := by
      intro k l a b d e hkl hln ha1 ha2 hb1 hb2 hd1 hd2 hd3 he1 he2 he3 hEq i hi
      have hkn1 : k ≤ n - 1 := by omega
      have hln1 : l ≤ n - 1 := by omega
      have hEq_z : (k : ℤ) * c₁ + a + ((n - 1 : ℕ) - k) * c₂ =
          (l : ℤ) * c₁ + b + ((n - 1 : ℕ) - l) * c₂ := by
        zify [hkn1, hln1] at hEq; exact hEq
      have hdiff_z : ((l : ℤ) - (k + 1)) * ((c₁ : ℤ) - c₂) + ((c₁ : ℤ) - a) + ((b : ℤ) - c₂) = 0 := by
        linarith
      have ht1 : (0 : ℤ) ≤ ((l : ℤ) - (k + 1)) * ((c₁ : ℤ) - c₂) :=
        mul_nonneg (by omega) (by omega)
      have haEq : a = c₁ := by omega
      have hzero_mul : ((l : ℤ) - (k + 1)) * ((c₁ : ℤ) - c₂) = 0 := by omega
      have hlEq : l = k + 1 := by
        have : (c₁ : ℤ) - c₂ ≠ 0 := by omega
        have := (mul_eq_zero.mp hzero_mul).resolve_right this
        omega
      have hbEq : b = c₂ := by omega
      by_cases h1 : i < k
      · rw [hd1 i h1, he1 i (by omega)]
      · by_cases h2 : i = k
        · rw [h2, hd2, haEq, he1 k (by omega)]
        · by_cases h3 : i = l
          · rw [h3, hd3 l hkl hln, he2, hbEq]
          · rw [hd3 i (by omega) hi, he3 i (by omega) hi]
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · exact aux k l a b d e hkl hln ha_lo ha_hi hb_lo hb_hi hd1 hd2 hd3 he1 he2 he3 hsumEq
    · subst hkl
      have hab : a = b := by omega
      intro i hi
      by_cases h1 : i < k
      · rw [hd1 i h1, he1 i h1]
      · by_cases h2 : i = k
        · subst h2; rw [hd2, he2, hab]
        · rw [hd3 i (by omega) hi, he3 i (by omega) hi]
    · exact fun i hi =>
        (aux l k b a e d hkl hkn hb_lo hb_hi ha_lo ha_hi he1 he2 he3 hd1 hd2 hd3 hsumEq.symm i hi).symm

private lemma lexmax_spec :
    ∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
      InDSeq n S c₁ c₂ d →
      (IsPrimitive n c₁ c₂ d → ∀ i < n, d i = legSeq n S c₁ c₂ i) ∧
      ((∃ i < n, d i ≠ legSeq n S c₁ c₂ i) → LexLT n d (legSeq n S c₁ c₂)) := by
  classical
  intro n S c₁ c₂ d hd
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ i hi => by omega, fun ⟨i, hi, _⟩ => by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hlo : n * c₂ ≤ S := by
    rw [← hd.2.2]
    calc n * c₂ = ∑ _i ∈ Finset.range n, c₂ := by simp
      _ ≤ ∑ i ∈ Finset.range n, d i :=
          Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).1
  have hhi : S ≤ n * c₁ := by
    rw [← hd.2.2]
    calc (∑ i ∈ Finset.range n, d i)
        ≤ ∑ _i ∈ Finset.range n, c₁ :=
          Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).2
      _ = n * c₁ := by simp
  have hc : c₂ ≤ c₁ := by
    have := hd.2.1 0 (by omega)
    omega
  obtain ⟨hleg_in, hleg_prim⟩ := legSeq_props n S c₁ c₂ hn1 hc hlo hhi
  refine ⟨fun hpd => prim_unique n S c₁ c₂ d (legSeq n S c₁ c₂) hd hleg_in hpd hleg_prim, ?_⟩
  intro hex
  let j := Nat.find hex
  have hj : j < n ∧ d j ≠ legSeq n S c₁ c₂ j := Nat.find_spec hex
  have hpre : ∀ i < j, d i = legSeq n S c₁ c₂ i := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi ⟨lt_trans hi hj.1, hne⟩
  refine ⟨j, hj.1, hpre, ?_⟩
  by_contra hge
  have hgt : legSeq n S c₁ c₂ j < d j := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hj.2)
  have hlj_lt : legSeq n S c₁ c₂ j < c₁ := lt_of_lt_of_le hgt (hd.2.1 j hj.1).2
  have hsuf : ∀ i, j < i → i < n → legSeq n S c₁ c₂ i = c₂ := by
    intro i hij hin
    have hne : c₁ ≠ c₂ := by
      intro h; subst h
      have := (hleg_in.2.1 j hj.1).1
      omega
    simp only [legSeq, if_neg hne] at hlj_lt ⊢
    set α := (S - n * c₂) / (c₁ - c₂)
    have hjge : α ≤ j := by
      by_contra hlt
      rw [if_pos (by omega)] at hlj_lt
      omega
    rw [if_neg (by omega), if_neg (by omega)]
  have hlt_sum : (∑ i ∈ Finset.range n, legSeq n S c₁ c₂ i) < ∑ i ∈ Finset.range n, d i := by
    refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_range.mpr hj.1, hgt⟩
    intro i hi
    have hin := Finset.mem_range.mp hi
    by_cases h1 : i < j
    · rw [hpre i h1]
    · by_cases h2 : i = j
      · subst h2; exact le_of_lt hgt
      · rw [hsuf i (by omega) hin]; exact (hd.2.1 i hin).1
  rw [hleg_in.2.2, hd.2.2] at hlt_sum
  exact lt_irrefl S hlt_sum

private def weight (n c₁ : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (c₁ + 1) ^ (n - 1 - i) * d i

private lemma weight_lt (n c₁ : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i ≤ c₁) :
    weight n c₁ d < (c₁ + 1) ^ n := by
  induction n with
  | zero => simp [weight]
  | succ m ih =>
    unfold weight
    rw [Finset.sum_range_succ]
    have hstep : ∀ i ∈ Finset.range m, (c₁ + 1) ^ (m - i) * d i =
        (c₁ + 1) * ((c₁ + 1) ^ (m - 1 - i) * d i) := by
      intro i hi
      have him := Finset.mem_range.mp hi
      have hexp : m - i = (m - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hsum : (∑ i ∈ Finset.range m, (c₁ + 1) ^ (m - i) * d i) =
        (c₁ + 1) * weight m c₁ d := by
      unfold weight
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hstep
    have h0 : (c₁ + 1) ^ (m - m) * d m = d m := by simp
    have hbound : weight m c₁ d < (c₁ + 1) ^ m := ih (fun i hi => hd i (by omega))
    have hdm : d m ≤ c₁ := hd m (by omega)
    calc (∑ i ∈ Finset.range m, (c₁ + 1) ^ (m - i) * d i) + (c₁ + 1) ^ (m - m) * d m
        = (c₁ + 1) * weight m c₁ d + d m := by rw [hsum, h0]
      _ ≤ (c₁ + 1) * ((c₁ + 1) ^ m - 1) + c₁ := by
          have : weight m c₁ d ≤ (c₁ + 1) ^ m - 1 := by omega
          nlinarith
      _ = (c₁ + 1) ^ (m + 1) - 1 := by
          have hp : 1 ≤ (c₁ + 1) ^ m := Nat.one_le_pow m (c₁ + 1) (by omega)
          rw [pow_succ]
          zify [hp, show 1 ≤ (c₁ + 1) ^ m * (c₁ + 1) by nlinarith]
          ring
      _ < (c₁ + 1) ^ (m + 1) := by
          have : 1 ≤ (c₁ + 1) ^ (m + 1) := Nat.one_le_pow (m + 1) (c₁ + 1) (by omega)
          omega

private lemma weight_bump_lt (n c₁ : ℕ) (d : ℕ → ℕ) (l m : ℕ)
    (hlm : l < m) (hmn : m < n) (hc₁ : 1 ≤ c₁) (hdm : 1 ≤ d m) :
    weight n c₁ d < weight n c₁ (bump d l m) := by
  have hne : l ≠ m := ne_of_lt hlm
  have hterm : ∀ i, ((c₁ + 1) ^ (n - 1 - i) * bump d l m i : ℤ) =
      ((c₁ + 1) ^ (n - 1 - i) * d i : ℤ) +
        (if i = l then ((c₁ + 1) ^ (n - 1 - l) : ℤ) else 0) -
        (if i = m then ((c₁ + 1) ^ (n - 1 - m) : ℤ) else 0) := by
    intro i
    unfold bump
    by_cases h1 : i = l
    · subst h1; simp [hne]; ring
    · by_cases h2 : i = m
      · rw [h2]
        simp [hne.symm]
        have hd_cast : ((d m - 1 : ℕ) : ℤ) = (d m : ℤ) - 1 := by omega
        push_cast [hd_cast]
        ring
      · simp [h1, h2]
  have hz : (weight n c₁ (bump d l m) : ℤ) =
      (weight n c₁ d : ℤ) + ((c₁ + 1) ^ (n - 1 - l) : ℤ) - ((c₁ + 1) ^ (n - 1 - m) : ℤ) := by
    unfold weight
    push_cast
    calc (∑ i ∈ Finset.range n, ((c₁ + 1 : ℤ) ^ (n - 1 - i) * (bump d l m i : ℤ)))
        = ∑ i ∈ Finset.range n,
            (((c₁ + 1 : ℤ) ^ (n - 1 - i) * (d i : ℤ)) +
              (if i = l then ((c₁ + 1 : ℤ) ^ (n - 1 - l)) else 0) -
              (if i = m then ((c₁ + 1 : ℤ) ^ (n - 1 - m)) else 0)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i ∈ Finset.range n, ((c₁ + 1 : ℤ) ^ (n - 1 - i) * (d i : ℤ))) +
            (∑ i ∈ Finset.range n, (if i = l then ((c₁ + 1 : ℤ) ^ (n - 1 - l)) else 0)) -
            (∑ i ∈ Finset.range n, (if i = m then ((c₁ + 1 : ℤ) ^ (n - 1 - m)) else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
          simp [Finset.sum_ite_eq', show l < n by omega, hmn]
  have hpow : (c₁ + 1) ^ (n - 1 - m) < (c₁ + 1) ^ (n - 1 - l) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hpowz : ((c₁ + 1) ^ (n - 1 - m) : ℤ) < ((c₁ + 1) ^ (n - 1 - l) : ℤ) := by exact_mod_cast hpow
  have : (weight n c₁ d : ℤ) < (weight n c₁ (bump d l m) : ℤ) := by linarith
  exact_mod_cast this

private lemma simple_bwd (n S c₁ c₂ : ℕ) (hn : 1 ≤ n)
    (hlegEG : HasEG n (legSeq n S c₁ c₂)) :
    ∀ d : ℕ → ℕ, InDSeq n S c₁ c₂ d → HasEG n d := by
  have haux : ∀ t : ℕ, ∀ d : ℕ → ℕ, InDSeq n S c₁ c₂ d →
      (c₁ + 1) ^ n - weight n c₁ d ≤ t → HasEG n d := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro d hd ht
      by_cases hprim : IsPrimitive n c₁ c₂ d
      · have heq := (lexmax_spec n S c₁ c₂ d hd).1 hprim
        intro k hk1 hkn
        have hlk := hlegEG k hk1 hkn
        unfold egAt at hlk ⊢
        have hL : (∑ i ∈ Finset.range k, d i) = ∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i :=
          Finset.sum_congr rfl fun i hi => heq i (lt_of_lt_of_le (Finset.mem_range.mp hi) hkn)
        have hR : (∑ i ∈ Finset.range (n - k), min (d (k + i)) k) =
            ∑ i ∈ Finset.range (n - k), min (legSeq n S c₁ c₂ (k + i)) k := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : k + i < n := by have := Finset.mem_range.mp hi; omega
          rw [heq (k + i) hlt]
        rw [hL, hR]
        exact hlk
      · let bad := (Finset.range n).filter (fun i => c₂ < d i ∧ d i < c₁)
        have hcard : 2 ≤ bad.card := by
          by_contra hlt2
          push Not at hlt2
          have hcard01 : bad.card = 0 ∨ bad.card = 1 := by omega
          rcases hcard01 with h0 | h1
          · have hbad_empty : ∀ i < n, d i = c₂ ∨ d i = c₁ := by
              intro i hi
              have hnot : i ∉ bad := by
                rw [Finset.card_eq_zero.mp h0]
                simp
              have hb := hd.2.1 i hi
              simp only [bad, Finset.mem_filter, Finset.mem_range] at hnot
              omega
            let highs := (Finset.range n).filter (fun i => d i = c₁)
            by_cases hh : highs.Nonempty
            · let k := highs.max' hh
              have hkn : k < n := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem highs hh)).1)
              have hdk : d k = c₁ := (Finset.mem_filter.mp (Finset.max'_mem highs hh)).2
              refine hprim ⟨k, hkn, c₁, (by have := (hd.2.1 k hkn).1; omega), le_rfl, ?_, hdk, ?_⟩
              · intro i hi
                have h1 := hd.1 i k (le_of_lt hi) hkn
                have h2 := (hd.2.1 i (lt_trans hi hkn)).2
                omega
              · intro i hki hin
                rcases hbad_empty i hin with hc2 | hc1
                · exact hc2
                · exfalso
                  have hmem : i ∈ highs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hc1⟩
                  have := Finset.le_max' highs i hmem
                  omega
            · have hall : ∀ i < n, d i = c₂ := by
                intro i hi
                rcases hbad_empty i hi with hc2 | hc1
                · exact hc2
                · exfalso
                  exact hh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hc1⟩⟩
              have hc21 : c₂ ≤ c₁ := by have := hd.2.1 0 (by omega); omega
              exact hprim ⟨0, by omega, c₂, le_rfl, hc21, fun i hi => by omega,
                hall 0 (by omega), fun i _ hi => hall i hi⟩
          · obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp h1
            have hkmem : k ∈ bad := by rw [hk_eq]; simp
            have hkn : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hkmem).1
            have hdk : c₂ < d k ∧ d k < c₁ := (Finset.mem_filter.mp hkmem).2
            refine hprim ⟨k, hkn, d k, le_of_lt hdk.1, le_of_lt hdk.2, ?_, rfl, ?_⟩
            · intro i hi
              have hnot : i ∉ bad := by rw [hk_eq]; simp; omega
              have hge : d k ≤ d i := hd.1 i k (le_of_lt hi) hkn
              have hle : d i ≤ c₁ := (hd.2.1 i (lt_trans hi hkn)).2
              simp only [bad, Finset.mem_filter, Finset.mem_range] at hnot
              omega
            · intro i hki hin
              have hnot : i ∉ bad := by rw [hk_eq]; simp; omega
              have hle : d i ≤ d k := hd.1 k i (le_of_lt hki) hin
              have hge : c₂ ≤ d i := (hd.2.1 i hin).1
              simp only [bad, Finset.mem_filter, Finset.mem_range] at hnot
              omega
        have hne : bad.Nonempty := Finset.card_pos.mp (by omega)
        let l := bad.min' hne
        let m := bad.max' hne
        have hlmem : l ∈ bad := Finset.min'_mem bad hne
        have hmmem : m ∈ bad := Finset.max'_mem bad hne
        have hln : l < n := Finset.mem_range.mp (Finset.mem_filter.mp hlmem).1
        have hmn : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hmmem).1
        have hdl : c₂ < d l ∧ d l < c₁ := (Finset.mem_filter.mp hlmem).2
        have hdm : c₂ < d m ∧ d m < c₁ := (Finset.mem_filter.mp hmmem).2
        have hlm : l < m := by
          have hle : l ≤ m := Finset.min'_le bad m hmmem
          refine lt_of_le_of_ne hle fun heq => ?_
          have hsub : bad ⊆ {l} := by
            intro x hx
            have h1 : l ≤ x := Finset.min'_le bad x hx
            have h2 : x ≤ m := Finset.le_max' bad x hx
            simp; omega
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hpre : ∀ i < l, d i = c₁ := by
          intro i hi
          have hnot : i ∉ bad := fun hx => absurd (Finset.min'_le bad i hx) (by omega)
          have hge : d l ≤ d i := hd.1 i l (le_of_lt hi) hln
          have hle : d i ≤ c₁ := (hd.2.1 i (lt_trans hi hln)).2
          simp only [bad, Finset.mem_filter, Finset.mem_range] at hnot
          omega
        have hsuf : ∀ i, m < i → i < n → d i = c₂ := by
          intro i hmi hin
          have hnot : i ∉ bad := fun hx => absurd (Finset.le_max' bad i hx) (by omega)
          have hle : d i ≤ d m := hd.1 m i (le_of_lt hmi) hin
          have hge : c₂ ≤ d i := (hd.2.1 i hin).1
          simp only [bad, Finset.mem_filter, Finset.mem_range] at hnot
          omega
        obtain ⟨hd'_in, _, hd'_eg⟩ := bump_spec n S c₁ c₂ d l m hd hlm hmn hdl.2 hdm.1 hpre hsuf
        have hw_lt : weight n c₁ d < weight n c₁ (bump d l m) :=
          weight_bump_lt n c₁ d l m hlm hmn (by omega) (by omega)
        have hw_hi : weight n c₁ (bump d l m) < (c₁ + 1) ^ n :=
          weight_lt n c₁ (bump d l m) (fun i hi => (hd'_in.2.1 i hi).2)
        have hdec : (c₁ + 1) ^ n - weight n c₁ (bump d l m) < t := by omega
        exact hd'_eg (ih _ hdec (bump d l m) hd'_in le_rfl)
  exact fun d hd => haux _ d hd le_rfl

private def egDelta (n : ℕ) (d : ℕ → ℕ) (k : ℕ) : ℤ :=
  (∑ i ∈ Finset.range k, (d i : ℤ)) - (k : ℤ) * ((k : ℤ) - 1) -
    ∑ i ∈ Finset.range (n - k), min (d (k + i) : ℤ) (k : ℤ)

private def tailCnt (n : ℕ) (d : ℕ → ℕ) (k t : ℕ) : ℕ :=
  ((Finset.range (n - k)).filter (fun i => t ≤ d (k + i))).card

private lemma egAt_iff_delta (n : ℕ) (d : ℕ → ℕ) (k : ℕ) (hk1 : 1 ≤ k) :
    egAt n d k ↔ egDelta n d k ≤ 0 := by
  unfold egAt egDelta
  have h1 : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    zify [hk1]
  have h2 : ((∑ i ∈ Finset.range (n - k), min (d (k + i)) k : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (n - k), min (d (k + i) : ℤ) (k : ℤ) := by
    push_cast
    rfl
  constructor
  · intro h
    have hz : (∑ i ∈ Finset.range k, (d i : ℤ)) ≤
        ((k * (k - 1) : ℕ) : ℤ) + ((∑ i ∈ Finset.range (n - k), min (d (k + i)) k : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [h1, h2] at hz
    linarith
  · intro h
    have hz : (∑ i ∈ Finset.range k, (d i : ℤ)) ≤
        ((k * (k - 1) : ℕ) : ℤ) + ((∑ i ∈ Finset.range (n - k), min (d (k + i)) k : ℕ) : ℤ) := by
      rw [h1, h2]
      linarith
    exact_mod_cast hz

private lemma delta_succ (n : ℕ) (d : ℕ → ℕ) (k : ℕ) (hkn : k < n) :
    egDelta n d (k + 1) - egDelta n d k =
      (d k : ℤ) - 2 * (k : ℤ) + min (d k : ℤ) (k : ℤ) - (tailCnt n d (k + 1) (k + 1) : ℤ) := by
  unfold egDelta
  have hrange : n - k = (n - (k + 1)) + 1 := by omega
  have htail_split :
      (∑ i ∈ Finset.range (n - k), min (d (k + i) : ℤ) (k : ℤ)) =
        min (d k : ℤ) (k : ℤ) +
          ∑ i ∈ Finset.range (n - (k + 1)), min (d (k + 1 + i) : ℤ) (k : ℤ) := by
    rw [hrange, Finset.sum_range_succ']
    have : (∑ i ∈ Finset.range (n - (k + 1)), min (d (k + (i + 1)) : ℤ) (k : ℤ)) =
        ∑ i ∈ Finset.range (n - (k + 1)), min (d (k + 1 + i) : ℤ) (k : ℤ) :=
      Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    simp [this, add_comm]
  have htail_diff :
      (∑ i ∈ Finset.range (n - (k + 1)), min (d (k + 1 + i) : ℤ) ((k + 1 : ℕ) : ℤ)) -
        (∑ i ∈ Finset.range (n - (k + 1)), min (d (k + 1 + i) : ℤ) (k : ℤ)) =
        (tailCnt n d (k + 1) (k + 1) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i, min (d (k + 1 + i) : ℤ) ((k + 1 : ℕ) : ℤ) - min (d (k + 1 + i) : ℤ) (k : ℤ) =
        if k + 1 ≤ d (k + 1 + i) then (1 : ℤ) else 0 := by
      intro i
      split_ifs <;> omega
    calc (∑ i ∈ Finset.range (n - (k + 1)),
            (min (d (k + 1 + i) : ℤ) ((k + 1 : ℕ) : ℤ) - min (d (k + 1 + i) : ℤ) (k : ℤ)))
        = ∑ i ∈ Finset.range (n - (k + 1)), (if k + 1 ≤ d (k + 1 + i) then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ => hpt i
      _ = (tailCnt n d (k + 1) (k + 1) : ℤ) := by
          unfold tailCnt
          simp [Finset.sum_boole]
  rw [Finset.sum_range_succ, htail_split]
  push_cast at htail_diff ⊢
  linarith

private lemma tailCnt_mono (n : ℕ) (d : ℕ → ℕ) (k : ℕ) :
    tailCnt n d (k + 1) (k + 1) ≤ tailCnt n d (k + 1) k := by
  unfold tailCnt
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  omega

private lemma tailCnt_split (n : ℕ) (d : ℕ → ℕ) (k : ℕ) (hkn : k < n) (hdk : k ≤ d k) :
    tailCnt n d k k = 1 + tailCnt n d (k + 1) k := by
  unfold tailCnt
  have hrange : n - k = (n - (k + 1)) + 1 := by omega
  have h0 : 0 ∈ Finset.range (n - k) := Finset.mem_range.mpr (by omega)
  have heq : (Finset.range (n - k)).filter (fun i => k ≤ d (k + i)) =
      insert 0 (((Finset.range (n - (k + 1))).filter (fun i => k ≤ d (k + 1 + i))).image (· + 1)) := by
    ext x
    cases x with
    | zero => simp [hrange, hdk]
    | succ y =>
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.succ_inj]
      constructor
      · rintro ⟨hy, hd⟩
        refine ⟨y, ⟨by omega, ?_⟩, rfl⟩
        convert hd using 2
        omega
      · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
        refine ⟨by omega, ?_⟩
        convert hd using 2
        omega
  rw [heq, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · omega
  · intro a b hab; exact Nat.add_right_cancel hab
  · simp

private lemma tv_plus :
    ∀ (n : ℕ) (d : ℕ → ℕ),
      IsNonInc n d → (∀ i < n, d i < n) →
      (HasEG n d ↔ ∀ k : ℕ, 1 ≤ k → k < n → d k < d (k - 1) → egAt n d k) := by
  intro n d hni hlt
  constructor
  · intro h k hk1 hkn _; exact h k hk1 (le_of_lt hkn)
  · intro hdrops
    by_contra hnotEG
    unfold HasEG at hnotEG
    push Not at hnotEG
    obtain ⟨k0, hk01, hk0n, hk0bad⟩ := hnotEG
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨k0, Finset.mem_Icc.mpr ⟨hk01, hk0n⟩⟩
    let M := (Finset.Icc 1 n).sup' hIcc_ne (fun k => egDelta n d k)
    have hM_pos : 0 < M := by
      have h0 : 0 < egDelta n d k0 := by
        have := (egAt_iff_delta n d k0 hk01).not.mp hk0bad
        omega
      exact lt_of_lt_of_le h0 (Finset.le_sup' (fun k => egDelta n d k) (Finset.mem_Icc.mpr ⟨hk01, hk0n⟩))
    let T := (Finset.Icc 1 n).filter (fun k => egDelta n d k = M)
    have hT_ne : T.Nonempty := by
      obtain ⟨j, hjmem, hjval⟩ := Finset.exists_mem_eq_sup' hIcc_ne (fun k => egDelta n d k)
      exact ⟨j, Finset.mem_filter.mpr ⟨hjmem, hjval.symm⟩⟩
    let k := T.min' hT_ne
    have hkT : k ∈ T := Finset.min'_mem T hT_ne
    have hkIcc : k ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hkT).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hkIcc).2
    have hdk_M : egDelta n d k = M := (Finset.mem_filter.mp hkT).2
    have hk_lt_n : k < n := by
      refine lt_of_le_of_ne hkn fun heq => ?_
      have hsum : (∑ i ∈ Finset.range n, (d i : ℤ)) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
        calc (∑ i ∈ Finset.range n, (d i : ℤ))
            ≤ ∑ _i ∈ Finset.range n, ((n : ℤ) - 1) :=
              Finset.sum_le_sum fun i hi => by
                have := hlt i (Finset.mem_range.mp hi); omega
          _ = (n : ℤ) * ((n : ℤ) - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdn : egDelta n d n ≤ 0 := by
        unfold egDelta
        simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero]
        have heq_mul : (n : ℤ) * ((n : ℤ) - 1) = (n : ℤ) * (n : ℤ) - (n : ℤ) := by ring
        linarith
      rw [heq] at hdk_M
      linarith
    have hdrop : d k < d (k - 1) := by
      by_contra hnodrop
      have hdeq : d (k - 1) = d k := le_antisymm (not_lt.mp hnodrop) (hni (k - 1) k (by omega) hk_lt_n)
      by_cases hk_eq_1 : k = 1
      · have hd1 : egDelta n d 1 = (d 0 : ℤ) - (tailCnt n d 1 1 : ℤ) := by
          unfold egDelta
          have hpt : ∀ i, min (d (1 + i) : ℤ) 1 = if 1 ≤ d (1 + i) then (1 : ℤ) else 0 := by
            intro i; split_ifs <;> omega
          have hsum : (∑ i ∈ Finset.range (n - 1), min (d (1 + i) : ℤ) 1) = (tailCnt n d 1 1 : ℤ) := by
            unfold tailCnt
            calc (∑ i ∈ Finset.range (n - 1), min (d (1 + i) : ℤ) 1)
                = ∑ i ∈ Finset.range (n - 1), (if 1 ≤ d (1 + i) then (1 : ℤ) else 0) :=
                  Finset.sum_congr rfl fun i _ => hpt i
              _ = _ := by simp [Finset.sum_boole]
          simp [hsum]
        rw [hk_eq_1] at hdk_M hdeq hk_lt_n
        simp only [Nat.sub_self] at hdeq
        have hd0_pos : 1 ≤ d 0 := by
          have : 0 < (d 0 : ℤ) - (tailCnt n d 1 1 : ℤ) := by linarith
          omega
        have hstep := delta_succ n d 1 hk_lt_n
        have hcnt_sp := tailCnt_split n d 1 hk_lt_n (by omega : 1 ≤ d 1)
        have hcnt_mo := tailCnt_mono n d 1
        have hmin1 : min (d 1 : ℤ) 1 = 1 := min_eq_right (by exact_mod_cast (by omega : 1 ≤ d 1))
        have h2_gt : M < egDelta n d 2 := by
          have hdeq' : (d 0 : ℤ) = (d 1 : ℤ) := by exact_mod_cast hdeq
          have hsp' : (tailCnt n d 1 1 : ℤ) = 1 + (tailCnt n d 2 1 : ℤ) := by exact_mod_cast hcnt_sp
          have hmo' : (tailCnt n d 2 2 : ℤ) ≤ (tailCnt n d 2 1 : ℤ) := by exact_mod_cast hcnt_mo
          rw [Nat.cast_one, hmin1] at hstep
          linarith only [hdk_M, hd1, hstep, hdeq', hsp', hmo', hM_pos]
        have h2_le : egDelta n d 2 ≤ M :=
          Finset.le_sup' (fun j => egDelta n d j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        linarith
      · set k' := k - 1
        have hk'_pos : 1 ≤ k' := by omega
        have hk'_lt : k' < n := by omega
        have hk_succ : k = k' + 1 := by omega
        have hprev_lt : egDelta n d k' < M := by
          have hle : egDelta n d k' ≤ M :=
            Finset.le_sup' (fun j => egDelta n d j) (Finset.mem_Icc.mpr ⟨hk'_pos, le_of_lt hk'_lt⟩)
          refine lt_of_le_of_ne hle fun heq => ?_
          have hmem : k' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'_pos, le_of_lt hk'_lt⟩, heq⟩
          have := Finset.min'_le T k' hmem
          omega
        have hdiff1 := delta_succ n d k' hk'_lt
        rw [← hk_succ] at hdiff1
        by_cases hvk : d k < k
        · have hcnt0 : tailCnt n d k k = 0 := by
            unfold tailCnt
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi
            have hlt' : k + i < n := by have := Finset.mem_range.mp hi; omega
            have := hni k (k + i) (by omega) hlt'
            omega
          have hle0 : egDelta n d k - egDelta n d k' ≤ 0 := by
            have hmin : min (d k' : ℤ) (k' : ℤ) = (d k' : ℤ) := min_eq_left (by omega)
            rw [hcnt0, hmin] at hdiff1
            omega
          linarith
        · have hkv : k ≤ d k := not_lt.mp hvk
          have hdiff2 := delta_succ n d k hk_lt_n
          have hcnt_sp := tailCnt_split n d k hk_lt_n hkv
          have hcnt_mo := tailCnt_mono n d k
          have hmin1 : min (d k' : ℤ) (k' : ℤ) = (k' : ℤ) := min_eq_right (by omega)
          have hmin2 : min (d k : ℤ) (k : ℤ) = (k : ℤ) := min_eq_right (by omega)
          rw [hmin1] at hdiff1
          rw [hmin2] at hdiff2
          have hnext_gt : M < egDelta n d (k + 1) := by
            have hdeq' : (d k' : ℤ) = (d k : ℤ) := by exact_mod_cast hdeq
            have hk_cast : (k : ℤ) = (k' : ℤ) + 1 := by omega
            have hsp_cast : (tailCnt n d k k : ℤ) = 1 + (tailCnt n d (k + 1) k : ℤ) := by exact_mod_cast hcnt_sp
            have hmo_cast : (tailCnt n d (k + 1) (k + 1) : ℤ) ≤ (tailCnt n d (k + 1) k : ℤ) := by exact_mod_cast hcnt_mo
            linarith
          have hnext_le : egDelta n d (k + 1) ≤ M :=
            Finset.le_sup' (fun j => egDelta n d j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          linarith
    have heg_k := hdrops k hk1 hk_lt_n hdrop
    have hle0 := (egAt_iff_delta n d k hk1).mp heg_k
    linarith

private lemma phiFG_diag (n c : ℕ) (hcn : c < n) : phiFG n c c := by
  intro k hk1 hkn
  by_cases h : n ≤ 2 * k
  · have hcz : (c : ℤ) ≤ (n : ℤ) - 1 := by omega
    have hz : (c : ℤ) * (k : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) + (c : ℤ) * ((n : ℤ) - (k : ℤ)) := by
      have : (0 : ℤ) ≤ (2 * (k : ℤ) - (n : ℤ)) := by omega
      have hsub : (2 * (k : ℤ) - (n : ℤ)) * (c : ℤ) ≤ (2 * (k : ℤ) - (n : ℤ)) * ((n : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left hcz this
      have hrem : (2 * (k : ℤ) - (n : ℤ)) * ((n : ℤ) - 1) ≤ (k : ℤ) * ((k : ℤ) - 1) := by
        nlinarith [sq_nonneg ((n : ℤ) - (k : ℤ))]
      linarith
    have hnat : c * k ≤ k * (k - 1) + c * (n - k) := by
      zify [hk1, hkn]
      exact hz
    omega
  · have : c * k ≤ c * (n - k) := Nat.mul_le_mul_left c (by omega)
    omega

private lemma surprise_thm :
    ∀ (n c₁ c₂ : ℕ),
      c₂ ≤ c₁ → c₁ < n →
      (∀ (S : ℕ) (d : ℕ → ℕ), Even S → InDSeq n S c₁ c₂ d → HasEG n d) →
      phiFG n c₁ c₂ := by
  intro n c₁ c₂ hc hc₁n hFG k hk1 hkn
  by_cases heq : c₁ = c₂
  · subst heq
    exact phiFG_diag n c₁ hc₁n k hk1 hkn
  · by_cases hkn_eq : k = n
    · rw [hkn_eq]
      have : c₁ * n ≤ n * (n - 1) := by
        rw [mul_comm c₁ n]
        exact Nat.mul_le_mul_left n (by omega)
      omega
    · have hltc : c₂ < c₁ := lt_of_le_of_ne hc (Ne.symm heq)
      have hklt : k < n := lt_of_le_of_ne hkn hkn_eq
      let S0 := k * c₁ + (n - k) * c₂
      rcases Nat.even_or_odd S0 with hEven | hOdd
      · let d0 : ℕ → ℕ := fun i => if i < k then c₁ else c₂
        have hd0 : InDSeq n S0 c₁ c₂ d0 := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij _; dsimp only [d0]; split_ifs <;> omega
          · intro i _; dsimp only [d0]; split_ifs <;> omega
          · conv_lhs => rw [show n = k + (n - k) by omega]
            rw [Finset.sum_range_add]
            have s1 : (∑ i ∈ Finset.range k, d0 i) = k * c₁ := by
              calc (∑ i ∈ Finset.range k, d0 i)
                  = ∑ _i ∈ Finset.range k, c₁ :=
                    Finset.sum_congr rfl fun i hi => by simp [d0, Finset.mem_range.mp hi]
                _ = k * c₁ := by simp
            have s2 : (∑ i ∈ Finset.range (n - k), d0 (k + i)) = (n - k) * c₂ := by
              calc (∑ i ∈ Finset.range (n - k), d0 (k + i))
                  = ∑ _i ∈ Finset.range (n - k), c₂ :=
                    Finset.sum_congr rfl fun i _ => by simp [d0]
                _ = (n - k) * c₂ := by simp
            rw [s1, s2]
        have heg := hFG S0 d0 hEven hd0 k hk1 hkn
        unfold egAt at heg
        have hL : (∑ i ∈ Finset.range k, d0 i) = c₁ * k := by
          calc (∑ i ∈ Finset.range k, d0 i)
              = ∑ _i ∈ Finset.range k, c₁ :=
                Finset.sum_congr rfl fun i hi => by simp [d0, Finset.mem_range.mp hi]
            _ = c₁ * k := by simp [mul_comm]
        have hR : (∑ i ∈ Finset.range (n - k), min (d0 (k + i)) k) ≤ c₂ * (n - k) := by
          calc (∑ i ∈ Finset.range (n - k), min (d0 (k + i)) k)
              ≤ ∑ _i ∈ Finset.range (n - k), c₂ :=
                Finset.sum_le_sum fun i _ => by simp [d0]
            _ = c₂ * (n - k) := by simp [mul_comm]
        omega
      · let S1 := S0 + 1
        have hEven1 : Even S1 := hOdd.add_one
        let d1 : ℕ → ℕ := fun i => if i < k then c₁ else if i = k then c₂ + 1 else c₂
        have hd1 : InDSeq n S1 c₁ c₂ d1 := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j hij _; dsimp only [d1]; split_ifs <;> omega
          · intro i _; dsimp only [d1]; split_ifs <;> omega
          · rw [sum_primitive n k (c₂ + 1) c₁ c₂ d1 hklt
              (fun i hi => by simp [d1, hi])
              (by simp [d1])
              (fun i hi _ => by simp [d1, show ¬ i < k by omega, show i ≠ k by omega])]
            have hmul : (n - k) * c₂ = c₂ + (n - 1 - k) * c₂ := by
              rw [show n - k = (n - 1 - k) + 1 by omega, add_mul, one_mul, add_comm]
            dsimp only [S1, S0]
            omega
        have heg := hFG S1 d1 hEven1 hd1 k hk1 hkn
        unfold egAt at heg
        have hL : (∑ i ∈ Finset.range k, d1 i) = c₁ * k := by
          calc (∑ i ∈ Finset.range k, d1 i)
              = ∑ _i ∈ Finset.range k, c₁ :=
                Finset.sum_congr rfl fun i hi => by simp [d1, Finset.mem_range.mp hi]
            _ = c₁ * k := by simp [mul_comm]
        have hR : (∑ i ∈ Finset.range (n - k), min (d1 (k + i)) k) ≤ c₂ * (n - k) + 1 := by
          have hsp : n - k = (n - 1 - k) + 1 := by omega
          rw [hsp, Finset.sum_range_succ']
          have h0 : min (d1 (k + 0)) k ≤ c₂ + 1 := by simp [d1]
          have htail : (∑ i ∈ Finset.range (n - 1 - k), min (d1 (k + (i + 1))) k) ≤
              (n - 1 - k) * c₂ := by
            calc (∑ i ∈ Finset.range (n - 1 - k), min (d1 (k + (i + 1))) k)
                ≤ ∑ _i ∈ Finset.range (n - 1 - k), c₂ :=
                  Finset.sum_le_sum fun i _ => by
                    simp [d1, show ¬ k + (i + 1) < k by omega]
              _ = (n - 1 - k) * c₂ := by simp
          have hmul : c₂ * (n - k) = c₂ + (n - 1 - k) * c₂ := by
            rw [hsp]; ring
          have hgoal : (∑ i ∈ Finset.range (n - 1 - k), min (d1 (k + (i + 1))) k) + min (d1 (k + 0)) k ≤
              c₂ * (n - k) + 1 := by omega
          rwa [hsp] at hgoal
        omega

private lemma legSeq_eg_at_drop (n S c₁ c₂ k a : ℕ)
    (_hc : c₂ ≤ c₁) (hc₁n : c₁ < n) (hklt : k < n)
    (_ha_lo : c₂ ≤ a) (_ha_hi : a ≤ c₁)
    (h1 : ∀ i < k, legSeq n S c₁ c₂ i = c₁)
    (h2 : legSeq n S c₁ c₂ k = a)
    (h3 : ∀ i, k < i → i < n → legSeq n S c₁ c₂ i = c₂)
    (hbound : InDSeq n S c₁ c₂ (legSeq n S c₁ c₂))
    (hEGk : 1 ≤ k → egAt n (legSeq n S c₁ c₂) k)
    (hEGk1 : k + 1 < n → egAt n (legSeq n S c₁ c₂) (k + 1)) :
    HasEG n (legSeq n S c₁ c₂) := by
  refine (tv_plus n (legSeq n S c₁ c₂) hbound.1
    (fun i hi => lt_of_le_of_lt (hbound.2.1 i hi).2 hc₁n)).mpr ?_
  intro j hj1 hjn hdrop
  by_cases hjk : j = k
  · subst hjk; exact hEGk hj1
  · by_cases hjk1 : j = k + 1
    · subst hjk1; exact hEGk1 hjn
    · exfalso
      by_cases hlt : j < k
      · rw [h1 j hlt, h1 (j - 1) (by omega)] at hdrop; omega
      · rw [h3 j (by omega) hjn, h3 (j - 1) (by omega) (by omega)] at hdrop; omega

private lemma jms2_thm :
    ∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
      c₂ ≤ c₁ → c₁ < n → jmsStar n S c₁ c₂ → InDSeq n S c₁ c₂ d → HasEG n d := by
  intro n S c₁ c₂ d hc hc₁n hjms hd
  have hn1 : 1 ≤ n := by omega
  have hlo : n * c₂ ≤ S := by
    rw [← hd.2.2]
    calc n * c₂ = ∑ _i ∈ Finset.range n, c₂ := by simp
      _ ≤ ∑ i ∈ Finset.range n, d i :=
          Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).1
  have hhi : S ≤ n * c₁ := by
    rw [← hd.2.2]
    calc (∑ i ∈ Finset.range n, d i)
        ≤ ∑ _i ∈ Finset.range n, c₁ :=
          Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).2
      _ = n * c₁ := by simp
  by_cases heq : c₁ = c₂
  · subst heq
    refine egAt_const_lt n c₁ hc₁n d fun i hi => ?_
    have := hd.2.1 i hi; omega
  · have hltc : c₂ < c₁ := lt_of_le_of_ne hc (Ne.symm heq)
    obtain ⟨hleg_in, _⟩ := legSeq_props n S c₁ c₂ hn1 hc hlo hhi
    refine simple_bwd n S c₁ c₂ hn1 ?_ d hd
    set k := (S - n * c₂) / (c₁ - c₂) with hk_def
    set r := (S - n * c₂) % (c₁ - c₂) with hr_def
    have hdm : (c₁ - c₂) * k + r = S - n * c₂ := Nat.div_add_mod (S - n * c₂) (c₁ - c₂)
    have hrmod : r < c₁ - c₂ := Nat.mod_lt (S - n * c₂) (by omega)
    have hkle : k ≤ n := by
      have : (c₁ - c₂) * k ≤ (c₁ - c₂) * n := by
        have hsub : S - n * c₂ ≤ n * (c₁ - c₂) := by
          zify [hlo, hc] at hhi ⊢; nlinarith
        nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    by_cases hkn_eq : k = n
    · refine egAt_const_lt n c₁ hc₁n (legSeq n S c₁ c₂) fun i hi => ?_
      simp [legSeq, heq, ← hk_def, hkn_eq, hi]
    · have hklt : k < n := lt_of_le_of_ne hkle hkn_eq
      set a := S - (k * c₁ + (n - 1 - k) * c₂) with ha_def
      have ha_eq : a = c₂ + r := by
        have hle_sum : k * c₁ + (n - 1 - k) * c₂ ≤ S := by
          zify [hn1, hc, hlo, show k ≤ n - 1 by omega] at hdm ⊢; nlinarith
        zify [hn1, hle_sum, hc, hlo, show k ≤ n - 1 by omega] at hdm ha_def ⊢; nlinarith
      have h1 : ∀ i < k, legSeq n S c₁ c₂ i = c₁ := fun i hi => by
        simp [legSeq, heq, ← hk_def, hi]
      have h2 : legSeq n S c₁ c₂ k = a := by
        simp [legSeq, heq, ← hk_def, ← ha_def]
      have h3 : ∀ i, k < i → i < n → legSeq n S c₁ c₂ i = c₂ := fun i hi _ => by
        simp [legSeq, heq, ← hk_def, show ¬ i < k by omega, show i ≠ k by omega]
      have hS_eq : (S : ℚ) = (n : ℚ) * c₂ + (k : ℚ) * ((c₁ : ℚ) - c₂) + (r : ℚ) := by
        have hdmq : ((c₁ : ℚ) - c₂) * k + r = (S : ℚ) - n * c₂ := by
          have := congrArg (fun x : ℕ => (x : ℚ)) hdm
          push_cast [Nat.cast_sub hlo, Nat.cast_sub hc] at this
          linarith
        linarith
      have hgap : (0 : ℚ) < (c₁ : ℚ) - c₂ := by
        have : c₂ < c₁ := hltc
        exact_mod_cast (Nat.sub_pos_of_lt this)
      set x : ℚ := (r : ℚ) / ((c₁ : ℚ) - c₂) with hx_def
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        rw [hx_def, div_le_one hgap]
        have : (r : ℚ) < (c₁ : ℚ) - c₂ := by
          have : r + c₂ < c₁ := by omega
          have hq : (r : ℚ) + c₂ < c₁ := by exact_mod_cast this
          linarith
        linarith
      have hr_eq : (r : ℚ) = x * ((c₁ : ℚ) - c₂) := by
        rw [hx_def, div_mul_cancel₀ _ (ne_of_gt hgap)]
      have hnew2 : (k : ℚ) * c₁ ≤
          (k : ℚ) * (k - 1) + ((n : ℚ) - k) * c₂ + x * (2 * k + x - c₁ - 1 - c₂) := by
        have hjq : ((S : ℚ) - n * c₂) * (n * c₁ - S) ≤
            ((c₁ : ℚ) - c₂) * (((S : ℚ) - n * c₂) * (n - c₁ - 1) + (n * c₁ - S) * c₂) := by
          unfold jmsStar at hjms
          exact_mod_cast hjms
        rw [hS_eq, hr_eq] at hjq
        have hpos : (0 : ℚ) < ((c₁ : ℚ) - c₂) ^ 2 := by positivity
        nlinarith
      refine legSeq_eg_at_drop n S c₁ c₂ k a hc hc₁n hklt (by omega) (by omega) h1 h2 h3 hleg_in ?_ ?_
      · intro hk1
        by_cases htriv : k ≤ c₂ ∨ c₁ < k
        · exact prop_2_2 n c₁ c₂ (legSeq n S c₁ c₂) hc hc₁n hleg_in.2.1 k hk1 (le_of_lt hklt) htriv
        · push Not at htriv
          unfold egAt
          have hL : (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i) = k * c₁ := by
            calc (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i)
                = ∑ _i ∈ Finset.range k, c₁ :=
                  Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi)
              _ = k * c₁ := by simp
          have hR : (∑ i ∈ Finset.range (n - k), min (legSeq n S c₁ c₂ (k + i)) k) =
              min a k + (n - 1 - k) * c₂ := by
            rw [show n - k = (n - 1 - k) + 1 by omega, Finset.sum_range_succ']
            have h0 : min (legSeq n S c₁ c₂ (k + 0)) k = min a k := by
              rw [add_zero, h2]
            have htail : (∑ i ∈ Finset.range (n - 1 - k), min (legSeq n S c₁ c₂ (k + (i + 1))) k) =
                (n - 1 - k) * c₂ := by
              calc (∑ i ∈ Finset.range (n - 1 - k), min (legSeq n S c₁ c₂ (k + (i + 1))) k)
                  = ∑ _i ∈ Finset.range (n - 1 - k), c₂ := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have hlt' : k + (i + 1) < n := by have := Finset.mem_range.mp hi; omega
                    rw [h3 (k + (i + 1)) (by omega) hlt', min_eq_left (by omega)]
                _ = (n - 1 - k) * c₂ := by simp
            rw [h0, htail, add_comm]
          rw [hL, hR]
          have hkc2 : (c₂ : ℚ) < (k : ℚ) := by exact_mod_cast htriv.1
          have hkc1 : (k : ℚ) ≤ (c₁ : ℚ) := by exact_mod_cast htriv.2
          have hq1 : x * (2 * (k : ℚ) + x - c₁ - 1 - c₂) ≤ r := by
            have h1 : (r : ℚ) - x * (2 * (k : ℚ) + x - c₁ - 1 - c₂) =
                x * (2 * (c₁ : ℚ) - 2 * k + 1 - x) := by rw [hr_eq]; ring
            have hpos : 0 ≤ x * (2 * (c₁ : ℚ) - 2 * k + 1 - x) :=
              mul_nonneg hx0 (by linarith [hkc1, hx1])
            linarith
          have hq2 : x * (2 * (k : ℚ) + x - c₁ - 1 - c₂) ≤ (k : ℚ) - c₂ := by
            have h2 : ((k : ℚ) - c₂) - x * (2 * (k : ℚ) + x - c₁ - 1 - c₂) =
                (1 - x) * ((k : ℚ) - c₂) + x * ((c₁ : ℚ) - k) + x * (1 - x) := by ring
            have t1 : 0 ≤ (1 - x) * ((k : ℚ) - c₂) :=
              mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hkc2.le)
            have t2 : 0 ≤ x * ((c₁ : ℚ) - k) :=
              mul_nonneg hx0 (sub_nonneg.mpr hkc1)
            have t3 : 0 ≤ x * (1 - x) :=
              mul_nonneg hx0 (sub_nonneg.mpr hx1)
            linarith only [h2, t1, t2, t3]
          have hmin_q : (min a k : ℚ) - c₂ = min (r : ℚ) ((k : ℚ) - c₂) := by
            have haq : (a : ℚ) = (c₂ : ℚ) + r := by exact_mod_cast ha_eq
            rcases le_total (a : ℚ) (k : ℚ) with h | h
            · rw [min_eq_left h, min_eq_left (by linarith only [haq, h])]
              linarith only [haq]
            · rw [min_eq_right h, min_eq_right (by linarith only [haq, h])]
          have hgoal_q : (k : ℚ) * c₁ ≤ (k : ℚ) * (k - 1) + (min a k : ℚ) + (n - 1 - k : ℕ) * c₂ := by
            have hnk : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - k - 1 := by
              rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub hn1]; push_cast; ring
            rw [hnk]
            have hmin_le : x * (2 * (k : ℚ) + x - c₁ - 1 - c₂) ≤ min (r : ℚ) ((k : ℚ) - c₂) :=
              le_min hq1 hq2
            linarith only [hnew2, hmin_le, hmin_q]
          have hnat_q : ((k * c₁ : ℕ) : ℚ) ≤ ((k * (k - 1) + (min a k + (n - 1 - k) * c₂) : ℕ) : ℚ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_min]
            linarith only [hgoal_q]
          exact (Nat.cast_le (α := ℚ)).mp hnat_q
      · intro hk1n
        by_cases htriv : k + 1 ≤ c₂ ∨ c₁ < k + 1
        · exact prop_2_2 n c₁ c₂ (legSeq n S c₁ c₂) hc hc₁n hleg_in.2.1 (k + 1) (Nat.succ_pos k) (le_of_lt hk1n) htriv
        · push Not at htriv
          unfold egAt
          have hL : (∑ i ∈ Finset.range (k + 1), legSeq n S c₁ c₂ i) = k * c₁ + a := by
            have hL1 : (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i) = k * c₁ := by
              calc (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i)
                  = ∑ _i ∈ Finset.range k, c₁ :=
                    Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi)
                _ = k * c₁ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
            rw [Finset.sum_range_succ, h2, hL1]
          have hR : (∑ i ∈ Finset.range (n - (k + 1)), min (legSeq n S c₁ c₂ (k + 1 + i)) (k + 1)) =
              (n - 1 - k) * c₂ := by
            rw [show n - (k + 1) = n - 1 - k by omega]
            calc (∑ i ∈ Finset.range (n - 1 - k), min (legSeq n S c₁ c₂ (k + 1 + i)) (k + 1))
                = ∑ _i ∈ Finset.range (n - 1 - k), c₂ := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hlt' : k + 1 + i < n := by have := Finset.mem_range.mp hi; omega
                  rw [h3 (k + 1 + i) (by omega) hlt', min_eq_left (by omega)]
              _ = (n - 1 - k) * c₂ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          rw [hL, hR]
          have hgoal_q : (k : ℚ) * c₁ + a ≤ ((k + 1 : ℕ) : ℚ) * k + (n - 1 - k : ℕ) * c₂ := by
            have haq : (a : ℚ) = (c₂ : ℚ) + r := by exact_mod_cast ha_eq
            have hnk : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - k - 1 := by
              rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub hn1]; push_cast; ring
            have hkc₂ : (c₂ : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : c₂ ≤ k)
            have hfact : (2 * (k : ℚ) - c₂ - a) - x * (2 * (k : ℚ) + x - c₁ - 1 - c₂) =
                (1 - x) * (2 * (k : ℚ) - 2 * c₂ + x) := by
              rw [haq, hr_eq]; ring
            have hnn : 0 ≤ (1 - x) * (2 * (k : ℚ) - 2 * c₂ + x) :=
              mul_nonneg (sub_nonneg.mpr hx1) (by linarith only [hkc₂, hx0])
            rw [hnk, Nat.cast_add, Nat.cast_one]
            linarith only [hnew2, hfact, hnn]
          have hnat_q : ((k * c₁ + a : ℕ) : ℚ) ≤ (((k + 1) * k + (n - 1 - k) * c₂ : ℕ) : ℚ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
            exact hgoal_q
          exact (Nat.cast_le (α := ℚ)).mp hnat_q

private lemma gs_disc_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (n S c₁ : ℕ) (hS : 2 * n ≤ S)
    (hc₁ : (c₁ : ℝ) ^ 2 ≤ (1 - ε) * (S : ℝ))
    (hn : (1 : ℝ) / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) ≤ (n : ℝ)) :
    (2 * (c₁ : ℝ) + 1) ^ 2 ≤ 4 * (S : ℝ) := by
  have h1ε0 : 0 ≤ 1 - ε := by linarith
  have h1ε1 : 1 - ε < 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - ε) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    simpa using h1ε1
  have hden_pos : 0 < 1 - Real.sqrt (1 - ε) := by linarith
  have hS_ge : (1 : ℝ) / (4 * (1 - Real.sqrt (1 - ε)) ^ 2) ≤ (S : ℝ) := by
    have h2n : 2 * (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have : 2 * ((1 : ℝ) / (8 * (1 - Real.sqrt (1 - ε)) ^ 2)) =
        (1 : ℝ) / (4 * (1 - Real.sqrt (1 - ε)) ^ 2) := by
      field_simp; ring
    linarith
  have hS_nn : 0 ≤ (S : ℝ) := by positivity
  have hprod : 1 ≤ (2 * (1 - Real.sqrt (1 - ε)) * Real.sqrt (S : ℝ)) ^ 2 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 4 * (1 - Real.sqrt (1 - ε)) ^ 2)).mp hS_ge
    rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn]
    linarith
  have hlin : 1 ≤ 2 * (1 - Real.sqrt (1 - ε)) * Real.sqrt (S : ℝ) := by
    nlinarith [mul_nonneg hden_pos.le (Real.sqrt_nonneg (S : ℝ))]
  have hc₁_le : (c₁ : ℝ) ≤ Real.sqrt (1 - ε) * Real.sqrt (S : ℝ) := by
    rw [← Real.sqrt_mul h1ε0]
    exact Real.le_sqrt_of_sq_le hc₁
  have htop : 2 * (c₁ : ℝ) + 1 ≤ 2 * Real.sqrt (S : ℝ) := by linarith
  have hsq : (2 * (c₁ : ℝ) + 1) ^ 2 ≤ (2 * Real.sqrt (S : ℝ)) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ c₁ by positivity]
  rw [mul_pow, Real.sq_sqrt hS_nn] at hsq
  linarith

private lemma gs_thm :
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
        2 ≤ c₂ → c₂ ≤ c₁ → c₁ < n →
        (c₁ : ℝ) ^ 2 ≤ (1 - ε) * (S : ℝ) →
        (1 : ℝ) / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) ≤ (n : ℝ) →
        InDSeq n S c₁ c₂ d → HasEG n d := by
  intro ε hε0 hε1 n S c₁ c₂ d hc₂ hc hc₁n hc₁ hn hd
  have hn1 : 1 ≤ n := by omega
  have hlo : n * c₂ ≤ S := by
    rw [← hd.2.2]
    calc n * c₂ = ∑ _i ∈ Finset.range n, c₂ := by simp
      _ ≤ ∑ i ∈ Finset.range n, d i :=
          Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).1
  have hhi : S ≤ n * c₁ := by
    rw [← hd.2.2]
    calc (∑ i ∈ Finset.range n, d i)
        ≤ ∑ _i ∈ Finset.range n, c₁ :=
          Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).2
      _ = n * c₁ := by simp
  have h2n : 2 * n ≤ S := by nlinarith
  have hdisc := gs_disc_bound ε hε0 hε1 n S c₁ h2n hc₁ hn
  by_cases heq : c₁ = c₂
  · subst heq
    refine egAt_const_lt n c₁ hc₁n d fun i hi => ?_
    have := hd.2.1 i hi; omega
  · have hltc : c₂ < c₁ := lt_of_le_of_ne hc (Ne.symm heq)
    obtain ⟨hleg_in, _⟩ := legSeq_props n S c₁ c₂ hn1 hc hlo hhi
    refine simple_bwd n S c₁ c₂ hn1 ?_ d hd
    set k := (S - n * c₂) / (c₁ - c₂) with hk_def
    set r := (S - n * c₂) % (c₁ - c₂) with hr_def
    have hdm : (c₁ - c₂) * k + r = S - n * c₂ := Nat.div_add_mod (S - n * c₂) (c₁ - c₂)
    have hrmod : r < c₁ - c₂ := Nat.mod_lt (S - n * c₂) (by omega)
    have hkle : k ≤ n := by
      have : (c₁ - c₂) * k ≤ (c₁ - c₂) * n := by
        have hsub : S - n * c₂ ≤ n * (c₁ - c₂) := by
          zify [hlo, hc] at hhi ⊢; nlinarith
        nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    by_cases hkn_eq : k = n
    · refine egAt_const_lt n c₁ hc₁n (legSeq n S c₁ c₂) fun i hi => ?_
      simp [legSeq, heq, ← hk_def, hkn_eq, hi]
    · have hklt : k < n := lt_of_le_of_ne hkle hkn_eq
      set a := S - (k * c₁ + (n - 1 - k) * c₂) with ha_def
      have ha_eq : a = c₂ + r := by
        have hle_sum : k * c₁ + (n - 1 - k) * c₂ ≤ S := by
          zify [hn1, hc, hlo, show k ≤ n - 1 by omega] at hdm ⊢; nlinarith
        zify [hn1, hle_sum, hc, hlo, show k ≤ n - 1 by omega] at hdm ha_def ⊢; nlinarith
      have h1 : ∀ i < k, legSeq n S c₁ c₂ i = c₁ := fun i hi => by
        simp [legSeq, heq, ← hk_def, hi]
      have h2 : legSeq n S c₁ c₂ k = a := by
        simp [legSeq, heq, ← hk_def, ← ha_def]
      have h3 : ∀ i, k < i → i < n → legSeq n S c₁ c₂ i = c₂ := fun i hi _ => by
        simp [legSeq, heq, ← hk_def, show ¬ i < k by omega, show i ≠ k by omega]
      have hS_eq : (S : ℝ) = (k : ℝ) * c₁ + a + ((n - 1 - k : ℕ) : ℝ) * c₂ := by
        have hle_sum : k * c₁ + (n - 1 - k) * c₂ ≤ S := by
          zify [hn1, hc, hlo, show k ≤ n - 1 by omega] at hdm ⊢; nlinarith
        have hnat : S = k * c₁ + a + (n - 1 - k) * c₂ := by omega
        exact_mod_cast hnat
      refine legSeq_eg_at_drop n S c₁ c₂ k a hc hc₁n hklt (by omega) (by omega) h1 h2 h3 hleg_in ?_ ?_
      · intro hk1
        by_cases htriv : k ≤ c₂ ∨ c₁ < k
        · exact prop_2_2 n c₁ c₂ (legSeq n S c₁ c₂) hc hc₁n hleg_in.2.1 k hk1 (le_of_lt hklt) htriv
        · push Not at htriv
          unfold egAt
          have hL : (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i) = k * c₁ := by
            calc (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i)
                = ∑ _i ∈ Finset.range k, c₁ :=
                  Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi)
              _ = k * c₁ := by simp
          have hR : (∑ i ∈ Finset.range (n - k), min (legSeq n S c₁ c₂ (k + i)) k) =
              min a k + (n - 1 - k) * c₂ := by
            rw [show n - k = (n - 1 - k) + 1 by omega, Finset.sum_range_succ']
            have h0 : min (legSeq n S c₁ c₂ (k + 0)) k = min a k := by
              rw [add_zero, h2]
            have htail : (∑ i ∈ Finset.range (n - 1 - k), min (legSeq n S c₁ c₂ (k + (i + 1))) k) =
                (n - 1 - k) * c₂ := by
              calc (∑ i ∈ Finset.range (n - 1 - k), min (legSeq n S c₁ c₂ (k + (i + 1))) k)
                  = ∑ _i ∈ Finset.range (n - 1 - k), c₂ := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    have hlt' : k + (i + 1) < n := by have := Finset.mem_range.mp hi; omega
                    rw [h3 (k + (i + 1)) (by omega) hlt', min_eq_left (by omega)]
                _ = (n - 1 - k) * c₂ := by simp
            rw [h0, htail, add_comm]
          rw [hL, hR]
          have hgoal_r : (k : ℝ) * c₁ ≤ (k : ℝ) * (k - 1) + (min a k : ℝ) + ((n - 1 - k : ℕ) : ℝ) * c₂ := by
            rcases le_total a k with hak | hka
            · rw [min_eq_left (by exact_mod_cast hak)]
              nlinarith [sq_nonneg (2 * (k : ℝ) - (2 * c₁ + 1))]
            · rw [min_eq_right (by exact_mod_cast hka)]
              have ha_le : (a : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (by omega : a ≤ c₁)
              nlinarith [sq_nonneg ((k : ℝ) - c₁)]
          have hnat_r : ((k * c₁ : ℕ) : ℝ) ≤ ((k * (k - 1) + (min a k + (n - 1 - k) * c₂) : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1]
            push_cast
            linarith
          exact_mod_cast hnat_r
      · intro hk1n
        by_cases htriv : k + 1 ≤ c₂ ∨ c₁ < k + 1
        · exact prop_2_2 n c₁ c₂ (legSeq n S c₁ c₂) hc hc₁n hleg_in.2.1 (k + 1) (Nat.succ_pos k) (le_of_lt hk1n) htriv
        · push Not at htriv
          unfold egAt
          have hL : (∑ i ∈ Finset.range (k + 1), legSeq n S c₁ c₂ i) = k * c₁ + a := by
            rw [Finset.sum_range_succ, h2]
            congr 1
            calc (∑ i ∈ Finset.range k, legSeq n S c₁ c₂ i)
                = ∑ _i ∈ Finset.range k, c₁ :=
                  Finset.sum_congr rfl fun i hi => h1 i (Finset.mem_range.mp hi)
              _ = k * c₁ := by simp
          have hR : (∑ i ∈ Finset.range (n - (k + 1)), min (legSeq n S c₁ c₂ (k + 1 + i)) (k + 1)) =
              (n - 1 - k) * c₂ := by
            rw [show n - (k + 1) = n - 1 - k by omega]
            calc (∑ i ∈ Finset.range (n - 1 - k), min (legSeq n S c₁ c₂ (k + 1 + i)) (k + 1))
                = ∑ _i ∈ Finset.range (n - 1 - k), c₂ := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hlt' : k + 1 + i < n := by have := Finset.mem_range.mp hi; omega
                  rw [h3 (k + 1 + i) (by omega) hlt', min_eq_left (by omega)]
              _ = (n - 1 - k) * c₂ := by simp
          rw [hL, hR]
          have ha_le : (a : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (by omega : a ≤ c₁)
          have hgoal_r : (k : ℝ) * c₁ + a ≤ ((k + 1 : ℕ) : ℝ) * k + ((n - 1 - k : ℕ) : ℝ) * c₂ := by
            have hrem : ((n - 1 - k : ℕ) : ℝ) * c₂ = (S : ℝ) - (k : ℝ) * c₁ - a := by
              rw [hS_eq]; ring
            have hsq : (0 : ℝ) ≤ (2 * ((k : ℝ) + 1) - (2 * c₁ + 1)) ^ 2 := sq_nonneg _
            have hmul : (k : ℝ) * c₁ + a ≤ ((k : ℝ) + 1) * c₁ := by linarith [ha_le]
            have hident : 4 * (((k : ℝ) + 1) * k + (S : ℝ) - 2 * (((k : ℝ) + 1) * c₁)) =
                (2 * ((k : ℝ) + 1) - (2 * c₁ + 1)) ^ 2 + (4 * (S : ℝ) - (2 * (c₁ : ℝ) + 1) ^ 2) := by
              ring
            rw [hrem, Nat.cast_add, Nat.cast_one]
            linarith only [hsq, hdisc, hmul, hident]
          have hnat_r : ((k * c₁ + a : ℕ) : ℝ) ≤ (((k + 1) * k + (n - 1 - k) * c₂ : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
            exact hgoal_r
          exact (Nat.cast_le (α := ℝ)).mp hnat_r

private lemma d0_lemmas (m : ℕ) (hm : 4 ≤ m) :
    InDSeq (2 * m) (4 * m) m 1 (d0Seq m) ∧
    Even (4 * m) ∧
    ¬ jmsStar (2 * m) (4 * m) m 1 ∧
    ((4 * (m : ℤ) - 1 * (2 * (m : ℤ))) * ((m : ℤ) * (2 * (m : ℤ)) - 4 * (m : ℤ)) -
        ((m : ℤ) - 1) *
          ((4 * (m : ℤ) - 1 * (2 * (m : ℤ))) * (2 * (m : ℤ) - (m : ℤ) - 1) +
            ((m : ℤ) * (2 * (m : ℤ)) - 4 * (m : ℤ)) * 1) =
      2 * (m : ℤ) ^ 2 - 6 * (m : ℤ)) ∧
    HasEG (2 * m) (d0Seq m) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 * m →
      (∑ i ∈ Finset.range k, d0Seq m i) ≤ k * (k - 1) + (2 * m - k) + 1) := by
  have hsum : (∑ i ∈ Finset.range (2 * m), d0Seq m i) = 4 * m := by
    rw [show 2 * m = 3 + (2 * m - 3) by omega, Finset.sum_range_add]
    have h1 : (∑ i ∈ Finset.range 3, d0Seq m i) = m + m + 3 := by
      simp [Finset.sum_range_succ, d0Seq]
    have h2 : (∑ i ∈ Finset.range (2 * m - 3), d0Seq m (3 + i)) = 2 * m - 3 := by
      calc (∑ i ∈ Finset.range (2 * m - 3), d0Seq m (3 + i))
          = ∑ _i ∈ Finset.range (2 * m - 3), 1 :=
            Finset.sum_congr rfl fun i _ => by simp [d0Seq, show ¬ 3 + i < 2 by omega, show 3 + i ≠ 2 by omega]
        _ = 2 * m - 3 := by simp
    omega
  have hin : InDSeq (2 * m) (4 * m) m 1 (d0Seq m) := by
    refine ⟨?_, ?_, hsum⟩
    · intro i j hij _; dsimp only [d0Seq]; split_ifs <;> omega
    · intro i _; dsimp only [d0Seq]; split_ifs <;> omega
  have hev : Even (4 * m) := ⟨2 * m, by omega⟩
  have hdiff :
      (4 * (m : ℤ) - 1 * (2 * (m : ℤ))) * ((m : ℤ) * (2 * (m : ℤ)) - 4 * (m : ℤ)) -
        ((m : ℤ) - 1) *
          ((4 * (m : ℤ) - 1 * (2 * (m : ℤ))) * (2 * (m : ℤ) - (m : ℤ) - 1) +
            ((m : ℤ) * (2 * (m : ℤ)) - 4 * (m : ℤ)) * 1) =
        2 * (m : ℤ) ^ 2 - 6 * (m : ℤ) := by
    ring
  have hnot_jms : ¬ jmsStar (2 * m) (4 * m) m 1 := by
    unfold jmsStar
    push_cast
    intro h
    have hpos : (0 : ℤ) < 2 * (m : ℤ) ^ 2 - 6 * (m : ℤ) := by nlinarith
    linarith
  have heg : HasEG (2 * m) (d0Seq m) := by
    refine (tv_plus (2 * m) (d0Seq m) hin.1 (fun i hi => lt_of_le_of_lt (hin.2.1 i hi).2 (by omega))).mpr ?_
    intro k hk1 hkn hdrop
    by_cases hk2 : k = 2
    · subst hk2
      unfold egAt
      have hL : (∑ i ∈ Finset.range 2, d0Seq m i) = 2 * m := by
        simp [Finset.sum_range_succ, d0Seq]; omega
      have hR : (∑ i ∈ Finset.range (2 * m - 2), min (d0Seq m (2 + i)) 2) = 2 + (2 * m - 3) := by
        rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, Finset.sum_range_succ']
        have h0 : min (d0Seq m (2 + 0)) 2 = 2 := by simp [d0Seq]
        have htail : (∑ i ∈ Finset.range (2 * m - 3), min (d0Seq m (2 + (i + 1))) 2) = 2 * m - 3 := by
          calc (∑ i ∈ Finset.range (2 * m - 3), min (d0Seq m (2 + (i + 1))) 2)
              = ∑ _i ∈ Finset.range (2 * m - 3), 1 :=
                Finset.sum_congr rfl fun i _ => by
                  simp [d0Seq, show ¬ 2 + (i + 1) < 2 by omega]
            _ = 2 * m - 3 := by simp
        omega
      omega
    · by_cases hk3 : k = 3
      · subst hk3
        unfold egAt
        have hL : (∑ i ∈ Finset.range 3, d0Seq m i) = 2 * m + 3 := by
          simp [Finset.sum_range_succ, d0Seq]; omega
        have hR : (∑ i ∈ Finset.range (2 * m - 3), min (d0Seq m (3 + i)) 3) = 2 * m - 3 := by
          calc (∑ i ∈ Finset.range (2 * m - 3), min (d0Seq m (3 + i)) 3)
              = ∑ _i ∈ Finset.range (2 * m - 3), 1 :=
                Finset.sum_congr rfl fun i _ => by
                  simp [d0Seq, show ¬ 3 + i < 2 by omega, show 3 + i ≠ 2 by omega]
            _ = 2 * m - 3 := by simp
        omega
      · exfalso
        dsimp only [d0Seq] at hdrop
        split_ifs at hdrop <;> omega
  have hweak : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m →
      (∑ i ∈ Finset.range k, d0Seq m i) ≤ k * (k - 1) + (2 * m - k) + 1 := by
    intro k hk1 hkn
    by_cases h1 : k = 1
    · subst h1; simp [d0Seq]; omega
    · by_cases h2 : k = 2
      · subst h2; simp [Finset.sum_range_succ, d0Seq]; omega
      · have hk3 : 3 ≤ k := by omega
        have hL : (∑ i ∈ Finset.range k, d0Seq m i) = 2 * m + k := by
          rw [show k = 3 + (k - 3) by omega, Finset.sum_range_add]
          have ha : (∑ i ∈ Finset.range 3, d0Seq m i) = 2 * m + 3 := by
            simp [Finset.sum_range_succ, d0Seq]; omega
          have hb : (∑ i ∈ Finset.range (k - 3), d0Seq m (3 + i)) = k - 3 := by
            calc (∑ i ∈ Finset.range (k - 3), d0Seq m (3 + i))
                = ∑ _i ∈ Finset.range (k - 3), 1 :=
                  Finset.sum_congr rfl fun i _ => by
                    simp [d0Seq, show ¬ 3 + i < 2 by omega, show 3 + i ≠ 2 by omega]
              _ = k - 3 := by simp
          omega
        rw [hL]
        zify [hk1, hkn]
        nlinarith
  exact ⟨hin, hev, hnot_jms, hdiff, heg, hweak⟩

end OMA.P_arxiv_2405_12013_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12013_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_arxiv_2405_12013_c2.parent_thm
  · exact OMA.P_arxiv_2405_12013_c2.prop_2_2
  · intro n S c₁ c₂ hn hc _ hlo hhi
    exact OMA.P_arxiv_2405_12013_c2.legSeq_props n S c₁ c₂ hn hc hlo hhi
  · exact OMA.P_arxiv_2405_12013_c2.bump_spec
  · exact OMA.P_arxiv_2405_12013_c2.lexmax_spec
  · intro n S c₁ c₂ hn hc _ hlo hhi
    constructor
    · exact OMA.P_arxiv_2405_12013_c2.simple_bwd n S c₁ c₂ hn
    · intro hall
      exact hall _ (OMA.P_arxiv_2405_12013_c2.legSeq_props n S c₁ c₂ hn hc hlo hhi).1
  · intro φ
    constructor
    · intro h n S c₁ c₂ hn hc hc₁n hlo hhi hφ
      exact h n S c₁ c₂ _ hc hc₁n hφ (OMA.P_arxiv_2405_12013_c2.legSeq_props n S c₁ c₂ hn hc hlo hhi).1
    · intro h n S c₁ c₂ d hc hc₁n hφ hd
      have hn : 1 ≤ n := by omega
      have hlo : n * c₂ ≤ S := by
        rw [← hd.2.2]
        calc n * c₂ = ∑ _i ∈ Finset.range n, c₂ := by simp
          _ ≤ ∑ i ∈ Finset.range n, d i :=
              Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).1
      have hhi : S ≤ n * c₁ := by
        rw [← hd.2.2]
        calc (∑ i ∈ Finset.range n, d i)
            ≤ ∑ _i ∈ Finset.range n, c₁ :=
              Finset.sum_le_sum fun i hi => (hd.2.1 i (Finset.mem_range.mp hi)).2
          _ = n * c₁ := by simp
      exact OMA.P_arxiv_2405_12013_c2.simple_bwd n S c₁ c₂ hn (h n S c₁ c₂ hn hc hc₁n hlo hhi hφ) d hd
  · refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ⟨3, by norm_num⟩, ⟨0, by norm_num, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩, ?_⟩
      · intro i j hij _; dsimp only; split_ifs <;> omega
      · intro i _; dsimp only; split_ifs <;> omega
      · decide
      · intro i hi; omega
      · simp
      · intro i hi _; simp [show i ≠ 0 by omega]
      · rintro ⟨k, hk1, hk5, a, _, _, hpre, _, _⟩
        have := hpre 0 (by omega)
        simp at this
    · refine ⟨⟨?_, ?_, ?_⟩, ⟨5, by norm_num⟩, by simp, by simp, ?_⟩
      · intro i j hij _; dsimp only; split_ifs <;> omega
      · intro i _; dsimp only; split_ifs <;> omega
      · decide
      · intro hni
        have := hni 2 3 (by norm_num) (by norm_num)
        simp [OMA.S_arxiv_2405_12013_c2.bump] at this
  · exact OMA.P_arxiv_2405_12013_c2.tv_plus
  · exact OMA.P_arxiv_2405_12013_c2.surprise_thm
  · exact OMA.P_arxiv_2405_12013_c2.jms2_thm
  · constructor
    · refine ⟨?_, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
      unfold OMA.S_arxiv_2405_12013_c2.jmsStar; norm_num
    · refine ⟨?_, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
      unfold OMA.S_arxiv_2405_12013_c2.jmsStar; norm_num
  · exact OMA.P_arxiv_2405_12013_c2.gs_thm
  · intro n S c₁ c₂ d hc₂ hc hc₁n hc₁ hd
    refine OMA.P_arxiv_2405_12013_c2.gs_thm (8 / 9 : ℝ) (by norm_num) (by norm_num) n S c₁ c₂ d
      hc₂ hc hc₁n (by linarith) ?_ hd
    have hsqrt : Real.sqrt (1 - (8 / 9 : ℝ)) = 1 / 3 := by
      rw [show (1 : ℝ) - 8 / 9 = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    norm_num
    linarith
  · intro ε hε0 hε1
    refine ⟨Nat.ceil ((1 : ℝ) / (8 * (1 - Real.sqrt (1 - ε)) ^ 2)), ?_⟩
    intro n S c₁ c₂ d hN hc₂ _ hc hc₁n hc₁ hd
    exact OMA.P_arxiv_2405_12013_c2.gs_thm ε hε0 hε1 n S c₁ c₂ d hc₂ hc hc₁n hc₁
      (le_trans (Nat.le_ceil _) (by exact_mod_cast hN)) hd
  · exact OMA.P_arxiv_2405_12013_c2.d0_lemmas
