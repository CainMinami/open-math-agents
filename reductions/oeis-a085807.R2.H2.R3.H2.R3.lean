import OMAReductions.R_oeis_a085807_R2_H2_R3

/-!
# A085807. Compensating short crossings by long crossings
For qtyan0721 with OpenAI Codex (GPT-6).
Balance, layers, crossing and band_sum reuse our reduction in PR #426132.
Here a negative gap is allowed on short crossings. We test the gap
at the mean length, and the interpolation at this length between any
two crossings on its opposite sides. No division or choice of transport
is needed in the two open hypotheses.
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H2_R3
open Finset

lemma balance {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (k : ℕ) :
    (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).card = (((Ico 1 n).filter fun i => f i ≤ k ∧ k < i)).card := by
  let W := fun i : ℕ => if i ≤ k then (1 : ℕ) else 0
  have total : (∑ d ∈ Ico 1 n, W (f d)) = ∑ d ∈ Ico 1 n, W d := by
    apply sum_bij (fun d _ => f d)
    · exact fun _ hd => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hd))
    · exact fun _ hd _ he => hf.injOn (mem_Ico.mp hd) (mem_Ico.mp he)
    · intro e he
      obtain ⟨d, hd, rfl⟩ := hf.surjOn (mem_Ico.mp he)
      exact ⟨d, mem_Ico.mpr hd, rfl⟩
    · exact fun _ _ => rfl
  have aux : (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).card + ∑ d ∈ Ico 1 n, W (f d) =
      (((Ico 1 n).filter fun i => f i ≤ k ∧ k < i)).card + ∑ d ∈ Ico 1 n, W d := by
    have cc (p : ℕ → Prop) [DecidablePred p] : ((Ico 1 n).filter p).card = ∑ i ∈ Ico 1 n, if p i then 1 else 0 := by simp
    rw [cc, cc, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    unfold W
    split_ifs <;> omega
  rw [total] at aux
  exact Nat.add_right_cancel aux

lemma layers {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (G : ℕ → ℝ) :
    (∑ d ∈ Ico 1 n, G d * ((f d : ℝ) - d)) =
      ∑ k ∈ range n, ((∑ i ∈ ((Ico 1 n).filter fun i => i ≤ k ∧ k < f i), G i) - ∑ j ∈ ((Ico 1 n).filter fun i => f i ≤ k ∧ k < i), G j) := by
  simp only [sum_filter, ← sum_sub_distrib]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun d hd => ?_
  have count (i : ℕ) (hi : i < n) :
      (∑ k ∈ range n, if k < i then G d else 0) = (i : ℝ) * G d := by
    rw [← sum_filter]
    have he : (range n).filter (fun k => k < i) = range i := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    rw [he, sum_const, card_range, nsmul_eq_mul]
  rw [mul_comm, sub_mul, ← count (f d) (hf.mapsTo (mem_Ico.mp hd)).2,
    ← count d (mem_Ico.mp hd).2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ring

lemma compare_sums (G : ℕ → ℝ) (s u : Finset ℕ) (hc : s.card = u.card)
    (hs : s.Nonempty) (h : ∀ i ∈ s, ∀ j ∈ u, G j < G i) :
    (∑ j ∈ u, G j) < ∑ i ∈ s, G i := by
  have hu := card_pos.mp (hc ▸ card_pos.mpr hs : 0 < u.card)
  have hh : (∑ _i ∈ s, ∑ j ∈ u, G j) < ∑ i ∈ s, ∑ _j ∈ u, G i :=
    sum_lt_sum_of_nonempty hs fun i hi => sum_lt_sum_of_nonempty hu (h i hi)
  simp only [sum_const, nsmul_eq_mul, hc, ← mul_sum] at hh
  exact lt_of_mul_lt_mul_left hh (Nat.cast_nonneg _)

lemma crossing {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (hm : ∃ d ∈ Ico 1 n, f d ≠ d) (G : ℕ → ℝ)
    (hg : ∀ k, ∀ i ∈ ((Ico 1 n).filter fun i => i ≤ k ∧ k < f i), ∀ j ∈ ((Ico 1 n).filter fun i => f i ≤ k ∧ k < i), G j < G i) :
    0 < ∑ d ∈ Ico 1 n, G d * ((f d : ℝ) - d) := by
  have grow (k : ℕ) (h : (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).Nonempty) :=
    sub_pos.mpr (compare_sums G _ _ (balance hf k) h (hg k))
  rw [layers hf]
  apply sum_pos'
  · intro k _
    by_cases h : (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).Nonempty
    · exact (grow k h).le
    have h₁ := not_nonempty_iff_eq_empty.mp h
    have h₂ := balance hf k
    rw [h₁, card_empty, eq_comm, card_eq_zero] at h₂
    simp [h₁, h₂]
  obtain ⟨d, hd, he⟩ := hm
  rcases lt_or_gt_of_ne he with h | h
  · have h₀ : (((Ico 1 n).filter fun i => f i ≤ (f d) ∧ (f d) < i)).Nonempty := ⟨d, mem_filter.mpr ⟨hd, le_rfl, h⟩⟩
    refine ⟨f d, mem_range.mpr (h.trans (mem_Ico.mp hd).2), grow _ ?_⟩
    rw [← card_pos, balance hf]
    exact card_pos.mpr h₀
  · exact ⟨d, mem_range.mpr (mem_Ico.mp hd).2, grow d ⟨d, mem_filter.mpr ⟨hd, le_rfl, h⟩⟩⟩

lemma band_sum {n : ℕ} (f : ℕ → ℕ) (hf : f 0 = 0)
    (D : Fin n → Fin n → ℕ) (hd : ∀ i j, D i j < n)
    (W : Equiv.Perm (Fin n) → Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ i, W σ i * ((f (D i (σ i)) : ℝ) - D i (σ i))) =
      ∑ d ∈ Ico 1 n, (∑ σ : Equiv.Perm (Fin n), ∑ i,
        if D i (σ i) = d then W σ i else 0) * ((f d : ℝ) - d) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := Ico 1 n)]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm (s := Ico 1 n)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  by_cases he : D i (σ i) = 0
  · simp [he, hf]
  · rw [if_pos (mem_Ico.mpr ⟨Nat.pos_of_ne_zero he, hd _ _⟩)]

/-- Strict separation on a finite list, including empty sides. -/
lemma separate {ι : Type} (s : Finset ι) (x y : ι → ℝ)
    (h₀ : ∀ i ∈ s, x i = 0 → 0 < y i)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i < 0 → 0 < x j → x i * y j < x j * y i) :
    ∃ a : ℝ, ∀ i ∈ s, a * x i < y i := by
  classical
  let l := s.filter fun i => x i < 0
  let u := s.filter fun i => 0 < x i
  have make (a : ℝ) (hl : ∀ i ∈ l, y i / x i < a) (hu : ∀ i ∈ u, a < y i / x i) :
      ∀ i ∈ s, a * x i < y i := by
    intro i hi
    rcases lt_trichotomy (x i) 0 with h'|h'|h'
    · exact (div_lt_iff_of_neg h').mp (hl i (mem_filter.mpr ⟨hi,h'⟩))
    · simpa [h'] using h₀ i hi h'
    · exact (lt_div_iff₀ h').mp (hu i (mem_filter.mpr ⟨hi,h'⟩))
  by_cases hl : l.Nonempty
  · obtain ⟨i,hi,hi'⟩ := exists_max_image l (fun i => y i / x i) hl
    by_cases hu : u.Nonempty
    · obtain ⟨j,hj,hj'⟩ := exists_min_image u (fun j => y j / x j) hu
      obtain ⟨im,ih⟩ := mem_filter.mp hi
      obtain ⟨jm,jh⟩ := mem_filter.mp hj
      have hp : y i / x i < y j / x j := by
        rw [div_lt_iff_of_neg ih, div_mul_eq_mul_div, div_lt_iff₀ jh]
        simpa only [mul_comm] using h i im j jm ih jh
      obtain ⟨a,ha,hb⟩ := exists_between hp
      exact ⟨a,make a (fun k hk => lt_of_le_of_lt (hi' k hk) ha)
        (fun k hk => lt_of_lt_of_le hb (hj' k hk))⟩
    · exact ⟨_,make (y i / x i + 1) (fun k hk => lt_of_le_of_lt (hi' k hk)
        (lt_add_one _)) (fun j hj => (hu ⟨j,hj⟩).elim)⟩
  · by_cases hu : u.Nonempty
    · obtain ⟨j,hj,hj'⟩ := exists_min_image u (fun j => y j / x j) hu
      exact ⟨_,make (y j / x j - 1) (fun i hi => (hl ⟨i,hi⟩).elim)
        (fun k hk => lt_of_lt_of_le (sub_one_lt _) (hj' k hk))⟩
    · exact ⟨0,make 0 (fun i hi => (hl ⟨i,hi⟩).elim) (fun j hj => (hu ⟨j,hj⟩).elim)⟩

/-- The displacement pairing annihilates a distance term corrected
by a single signed offset, even when many cuts are crossed at once. -/
lemma cancel {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (G : ℕ → ℝ) (a : ℝ) :
    let δ (i : ℕ) := (f i : ℝ) - i
    let L := ∑ d ∈ Ico 1 n, |δ d|
    let S := ∑ d ∈ Ico 1 n, (δ d)^2
    let B (i : ℕ) := G i + a * (L * i + (if i < f i then S else -S) / 2)
    (∑ i ∈ Ico 1 n, B i * δ i) = ∑ i ∈ Ico 1 n, G i * δ i := by
  intro δ L S B
  have he : (∑ i ∈ Ico 1 n, (f i : ℝ)^2) = ∑ i ∈ Ico 1 n, (i : ℝ)^2 := by
    apply sum_bij (fun i _ => f i)
    · exact fun _ hi => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hi))
    · exact fun _ hi _ hj => hf.injOn (mem_Ico.mp hi) (mem_Ico.mp hj)
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := hf.surjOn (mem_Ico.mp hj)
      exact ⟨i,mem_Ico.mpr hi,rfl⟩
    · exact fun _ _ => rfl
  have hd (i : ℕ) : B i * δ i = G i * δ i +
      a*L/2 * ((f i : ℝ)^2 - (i : ℝ)^2 - (δ i)^2) + a*S/2 * |δ i| := by
    unfold B δ
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_gt h)))]
      ring
  simp only [hd, sum_add_distrib, ← mul_sum, sum_sub_distrib, he]
  change _ + a*L/2 * (_ - _ - S) + a*S/2 * L = _
  ring


/-- At the mean length itself the cofactor gap must be positive. -/
def H1 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  ∀ t ∈ Set.Ico (0 : ℝ) 1,
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let A (i j : Fin n) := (D i j : ℝ) + t * ((f (D i j) : ℝ) - D i j)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, A k (σ k)) else 0
  let L := ∑ d ∈ Ico 1 n, |(f d : ℝ) - d|
  let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
  let C := ((Ico 1 n) ×ˢ (Ico 1 n)).filter fun p =>
    p.1 < p.2 ∧ p.1 < f p.1 ∧ f p.2 < p.2 ∧ f p.2 < f p.1
  let x (p : ℕ × ℕ) := L * ((p.2 : ℝ) - p.1) - S
  let y (p : ℕ × ℕ) := G p.1 - G p.2
  ∀ p ∈ C, x p = 0 → 0 < y p

/-- The chord between a shorter and a longer crossing has positive
height at the mean length. The crossings may use different cuts. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  ∀ t ∈ Set.Ico (0 : ℝ) 1,
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let A (i j : Fin n) := (D i j : ℝ) + t * ((f (D i j) : ℝ) - D i j)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, A k (σ k)) else 0
  let L := ∑ d ∈ Ico 1 n, |(f d : ℝ) - d|
  let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
  let C := ((Ico 1 n) ×ˢ (Ico 1 n)).filter fun p =>
    p.1 < p.2 ∧ p.1 < f p.1 ∧ f p.2 < p.2 ∧ f p.2 < f p.1
  let x (p : ℕ × ℕ) := L * ((p.2 : ℝ) - p.1) - S
  let y (p : ℕ × ℕ) := G p.1 - G p.2
  ∀ p ∈ C, ∀ r ∈ C, x p < 0 → 0 < x r → x p * y r < x r * y p

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3.H2 := by
  intro h₁ h₂ n f hn h0 hf hm t ht D E A hz
  have hd (i j : Fin n) : D i j < n := by unfold D; omega
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, A k (σ k)) else 0
  let L := ∑ d ∈ Ico 1 n, |(f d : ℝ) - d|
  let S := ∑ d ∈ Ico 1 n, ((f d : ℝ) - d)^2
  let C := ((Ico 1 n) ×ˢ (Ico 1 n)).filter fun p =>
    p.1 < p.2 ∧ p.1 < f p.1 ∧ f p.2 < p.2 ∧ f p.2 < f p.1
  let x (p : ℕ × ℕ) := L * ((p.2 : ℝ) - p.1) - S
  let y (p : ℕ × ℕ) := G p.1 - G p.2
  obtain ⟨a,ha⟩ := separate C x y (h₁ n f hn h0 hf t ht) (h₂ n f hn h0 hf t ht)
  let B (i : ℕ) := G i + a * (L * i + (if i < f i then S else -S) / 2)
  have hp := crossing hf hm B (by
    intro k i hi j hj
    obtain ⟨hi, hik, hki⟩ := mem_filter.mp hi
    obtain ⟨hj, hjk, hkj⟩ := mem_filter.mp hj
    have hc : (i,j) ∈ C := mem_filter.mpr
      ⟨mem_product.mpr ⟨hi,hj⟩,by simp only; exact ⟨by omega,by omega,by omega,by omega⟩⟩
    have ha' : a * (L * ((j : ℝ) - i) - S) < G i - G j := ha (i,j) hc
    unfold B
    rw [if_pos (show i < f i by omega), if_neg (show ¬j < f j by omega)]
    linarith only [ha'])
  unfold E at hz
  rw [band_sum f h0 D hd (fun σ i => ∏ k ∈ univ.erase i, A k (σ k))] at hz
  exact (hp.ne' ((cancel hf G a).trans hz)).elim

end OMA.R_oeis_a085807_R2_H2_R3_H2_R3
