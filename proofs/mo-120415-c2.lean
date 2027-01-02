import OMAStatements.S_mo_120415_c2
import Mathlib

namespace DyadicCross
open OMA.S_mo_120415_c2 Set

/-- If `|f (x+h) - f x| ≥ h` for all dyadic intervals inside `[a,b]`, then `|f b - f a| ≥ b - a`. -/
private lemma rigid {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ |x - y|)
    (H : ∀ (i : ℤ) (m n : ℕ), a ≤ (i : ℝ) / 2 ^ m → (i : ℝ) / 2 ^ m + 1 / 2 ^ n ≤ b →
      1 / 2 ^ n ≤ |f (i / 2 ^ m + 1 / 2 ^ n) - f (i / 2 ^ m)|) : b - a ≤ |f b - f a| := by
  by_contra hcon
  push Not at hcon
  set δ := min (b - a) (b - a - |f b - f a|) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by linarith) (show (1/2 : ℝ) < 1 by norm_num)
  set h : ℝ := 1 / 2 ^ (N + 1) with hh
  have h0 : 0 < h := by positivity
  have h2h : 1 / 2 ^ N = 2 * h := by rw [hh, pow_succ]; field_simp
  have hhN : 2 * h < δ / 4 := by rw [← h2h, ← one_div_pow]; exact hN
  have hδ1 : δ ≤ b - a := min_le_left _ _
  have hδ2 : δ ≤ b - a - |f b - f a| := min_le_right _ _
  set i : ℤ := ⌈a / h⌉ with hi
  have hi1 : a ≤ i * h := by rw [← div_le_iff₀ h0]; exact Int.le_ceil _
  have hi2 : i * h < a + h := by
    have := Int.ceil_lt_add_one (a / h)
    rw [← hi, ← lt_div_iff₀ h0] at *
    rw [add_div, div_self h0.ne']; exact this
  have hpt : ∀ k : ℤ, (k : ℝ) / 2 ^ (N + 1) = k * h := fun k => by rw [hh]; ring
  set F : ℕ → ℝ := fun k => f ((i + k : ℤ) * h) with hF
  have mem : ∀ k : ℕ, (i + k : ℤ) * h ≤ b → (((i + k : ℤ) : ℝ) * h) ∈ Icc a b := fun k hk =>
    ⟨hi1.trans (by push_cast; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]), hk⟩
  have A1 : ∀ k : ℕ, ((i + (k + 1 : ℕ) : ℤ) : ℝ) * h ≤ b → |F (k + 1) - F k| = h := by
    intro k hk
    have e : ((i + (k + 1 : ℕ) : ℤ) : ℝ) * h = (i + k : ℤ) * h + h := by push_cast; ring
    have hk' : ((i + k : ℤ) : ℝ) * h ≤ b := by linarith
    have h1 := H (i + k) (N + 1) (N + 1) (by rw [hpt]; exact (mem k hk').1) (by rw [hpt, ← hh, ← e]; exact hk)
    rw [hpt, ← hh, ← e] at h1
    refine le_antisymm ?_ h1
    have h2 := hL _ (mem _ hk) _ (mem _ hk')
    rwa [e, add_sub_cancel_left, abs_of_pos h0, ← e] at h2
  have A2 : ∀ k : ℕ, ((i + (k + 2 : ℕ) : ℤ) : ℝ) * h ≤ b → 2 * h ≤ |F (k + 2) - F k| := by
    intro k hk
    have e : ((i + (k + 2 : ℕ) : ℤ) : ℝ) * h = (i + k : ℤ) * h + 2 * h := by push_cast; ring
    have hk' : ((i + k : ℤ) : ℝ) * h ≤ b := by linarith
    have h1 := H (i + k) (N + 1) N (by rw [hpt]; exact (mem k hk').1) (by rw [hpt, h2h, ← e]; exact hk)
    rw [hpt, h2h, ← e] at h1
    exact h1
  have A3 : ∀ k : ℕ, ((i + (k + 1 : ℕ) : ℤ) : ℝ) * h ≤ b → F (k + 1) - F k = F 1 - F 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : ((i + (k + 1 : ℕ) : ℤ) : ℝ) * h ≤ b := by push_cast at hk ⊢; nlinarith
      rw [← ih hk']
      have a1 := A1 _ hk
      have a2 := A1 _ hk'
      have a3 := A2 _ hk
      have e : F (k + 2) - F k = (F (k + 1 + 1) - F (k + 1)) + (F (k + 1) - F k) := by ring
      rw [e] at a3
      rcases abs_choice (F (k + 1 + 1) - F (k + 1)) with c1 | c1 <;>
      rcases abs_choice (F (k + 1) - F k) with c2 | c2 <;> rw [c1] at a1 <;> rw [c2] at a2
      · linarith
      · rw [show F (k + 1 + 1) - F (k + 1) + (F (k + 1) - F k) = 0 by linarith, abs_zero] at a3; linarith
      · rw [show F (k + 1 + 1) - F (k + 1) + (F (k + 1) - F k) = 0 by linarith, abs_zero] at a3; linarith
      · linarith
  have A4 : ∀ k : ℕ, ((i + k : ℤ) : ℝ) * h ≤ b → F k - F 0 = k * (F 1 - F 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : ((i + k : ℤ) : ℝ) * h ≤ b := by push_cast at hk ⊢; nlinarith
      have := A3 k hk
      have := ih hk'
      push_cast; linarith
  have hnn : 0 ≤ (b - i * h) / h := div_nonneg (by linarith) h0.le
  set K : ℕ := ⌊(b - i * h) / h⌋₊ with hK
  have K1 : (K : ℝ) * h ≤ b - i * h := by rw [← le_div_iff₀ h0]; exact Nat.floor_le hnn
  have K2 : b - i * h < (K + 1) * h := by rw [← div_lt_iff₀ h0]; exact Nat.lt_floor_add_one _
  have hKb : ((i + K : ℤ) : ℝ) * h ≤ b := by push_cast; linarith
  have h1b : ((i + (0 + 1 : ℕ) : ℤ) : ℝ) * h ≤ b := by push_cast; linarith
  have B1 : |F K - F 0| = K * h := by
    rw [A4 K hKb, abs_mul, Nat.abs_cast]; congr 1; exact A1 0 h1b
  have hmK := mem K hKb
  have hm0 := mem 0 (by push_cast; linarith)
  have B2 := hL b ⟨hab.le, le_rfl⟩ _ hmK
  have B3 := hL _ hm0 a ⟨le_rfl, hab.le⟩
  have B2' : |f b - F K| ≤ h := B2.trans (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have B3' : |F 0 - f a| ≤ h := B3.trans (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have B4 : |F K - F 0| ≤ |f b - F K| + |f b - f a| + |F 0 - f a| := by
    have t1 := abs_sub (f b - f a) (f b - F K)
    have t2 := abs_sub (f b - f a - (f b - F K)) (F 0 - f a)
    rw [show f b - f a - (f b - F K) - (F 0 - f a) = F K - F 0 by ring] at t2
    linarith
  nlinarith

/-- A dyadic rectangle condition: `f` stays in a dyadic interval of length `h` over a dyadic interval of length `h`. -/
private lemma box {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ |x - y|) (hlt : |f b - f a| < b - a) :
    ∃ (m n : ℕ) (i j : ℤ), Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n) ⊆ Icc a b ∧
      MapsTo f (Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n)) (Icc ((j : ℝ) / 2 ^ m) (j / 2 ^ m + 1 / 2 ^ n)) := by
  by_contra hno
  refine absurd (rigid hab hL fun i m n ha hb => ?_) (not_le.2 hlt)
  by_contra hd
  push Not at hd
  apply hno
  set x : ℝ := i / 2 ^ m with hx
  set h : ℝ := 1 / 2 ^ n with hh
  have h0 : 0 < h := by positivity
  have hsub : Icc x (x + h) ⊆ Icc a b := Icc_subset_Icc ha hb
  have hcont : ContinuousOn f (Icc x (x + h)) := by
    have : LipschitzOnWith 1 f (Icc x (x + h)) := LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      simpa [Real.dist_eq] using hL u (hsub hu) v (hsub hv)
    exact this.continuousOn
  have hne : (Icc x (x + h)).Nonempty := ⟨x, le_rfl, by linarith⟩
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hosc : f u - f v < h := by
    have hx1 : x ∈ Icc x (x + h) := ⟨le_rfl, by linarith⟩
    have hx2 : x + h ∈ Icc x (x + h) := ⟨by linarith, le_rfl⟩
    have e1 := abs_le.1 (hL u (hsub hu) v (hsub hv))
    have hd := abs_lt.1 hd
    rcases le_total u v with huv | huv
    · have e2 := abs_le.1 (hL u (hsub hu) x (hsub hx1))
      have e3 := abs_le.1 (hL (x + h) (hsub hx2) v (hsub hv))
      rw [abs_of_nonneg (by linarith [hu.1])] at e2
      rw [abs_of_nonneg (by linarith [hv.2])] at e3
      rw [abs_of_nonpos (by linarith)] at e1
      linarith
    · have e2 := abs_le.1 (hL v (hsub hv) x (hsub hx1))
      have e3 := abs_le.1 (hL (x + h) (hsub hx2) u (hsub hu))
      rw [abs_of_nonneg (by linarith [hv.1])] at e2
      rw [abs_of_nonneg (by linarith [hu.2])] at e3
      rw [abs_of_nonneg (by linarith)] at e1
      linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < h - (f u - f v) by linarith) (show (1/2 : ℝ) < 1 by norm_num)
  set g : ℝ := 1 / 2 ^ (m + N) with hg
  have g0 : 0 < g := by positivity
  have hgN : g ≤ (1/2) ^ N := by
    rw [hg, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hx' : ((i * 2 ^ N : ℤ) : ℝ) / 2 ^ (m + N) = x := by
    rw [hx, pow_add]; push_cast; field_simp
  set j : ℤ := ⌈(f u - h) / g⌉ with hj
  have j1 : f u - h ≤ j * g := by rw [← div_le_iff₀ g0]; exact Int.le_ceil _
  have j2 : j * g < f u - h + g := by
    have := Int.ceil_lt_add_one ((f u - h) / g)
    rw [← lt_div_iff₀ g0, add_div, div_self g0.ne']; exact this
  have hjg : (j : ℝ) / 2 ^ (m + N) = j * g := by rw [hg]; ring
  refine ⟨m + N, n, i * 2 ^ N, j, ?_⟩
  rw [hx', hjg, ← hh]
  refine ⟨hsub, fun t ht => ?_⟩
  have t1 : f t ≤ f u := humax ht
  have t2 : f v ≤ f t := hvmin ht
  exact ⟨by linarith, by linarith⟩

private lemma cross {A : Set (ℝ × ℝ)} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ |x - y|) (hlt : |f b - f a| < b - a)
    (hA : (∀ x ∈ Icc a b, (x, f x) ∈ A) ∨ (∀ x ∈ Icc a b, (f x, x) ∈ A)) : CrossesSome A := by
  obtain ⟨m, n, i, j, hsub, hmap⟩ := box hab hL hlt
  have h0 : (0:ℝ) < 1 / 2 ^ n := by positivity
  have hcont : ContinuousOn f (Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n)) := by
    have : LipschitzOnWith 1 f (Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n)) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
        simpa [Real.dist_eq] using hL u (hsub hu) v (hsub hv)
    exact this.continuousOn
  have hconn := isConnected_Icc (show (i : ℝ) / 2 ^ m ≤ i / 2 ^ m + 1 / 2 ^ n by linarith)
  have e1 : (i : ℝ) / 2 ^ m ∈ Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n) := ⟨le_rfl, by linarith⟩
  have e2 : (i : ℝ) / 2 ^ m + 1 / 2 ^ n ∈ Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n) := ⟨by linarith, le_rfl⟩
  rcases hA with hA | hA
  · refine ⟨m, n, i, j, (fun t => (t, f t)) '' Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n), ?_,
      hconn.image _ (continuousOn_id.prodMk hcont), Or.inl ⟨⟨_, mem_image_of_mem _ e1, rfl⟩, _, mem_image_of_mem _ e2, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hA t (hsub ht), ht, hmap ht⟩
  · refine ⟨m, n, j, i, (fun t => (f t, t)) '' Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n), ?_,
      hconn.image _ (hcont.prodMk continuousOn_id), Or.inr ⟨⟨_, mem_image_of_mem _ e1, rfl⟩, _, mem_image_of_mem _ e2, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hA t (hsub ht), hmap ht, ht⟩

/-- Affine interpolation data of a segment with `|Δy| < Δx`. -/
private lemma seg {a b c d : ℝ} (h : |c - d| < b - a) :
    ∃ f : ℝ → ℝ, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ |x - y|) ∧ |f b - f a| < b - a ∧
      ∀ x ∈ Icc a b, ∃ t ∈ Icc (0:ℝ) 1, a + t * (b - a) = x ∧ c + t * (d - c) = f x := by
  have hab : 0 < b - a := (abs_nonneg _).trans_lt h
  have hs : |(d - c) / (b - a)| ≤ 1 := by
    rw [abs_div, abs_of_pos hab, div_le_one hab, abs_sub_comm]; exact h.le
  refine ⟨fun x => c + (x - a) / (b - a) * (d - c), fun x _ y _ => ?_, ?_, fun x hx => ?_⟩
  · have : c + (x - a) / (b - a) * (d - c) - (c + (y - a) / (b - a) * (d - c)) = (d - c) / (b - a) * (x - y) := by
      ring
    rw [this, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  · have : c + (b - a) / (b - a) * (d - c) - (c + (a - a) / (b - a) * (d - c)) = d - c := by
      rw [div_self hab.ne']; ring
    simp only [this]; rwa [abs_sub_comm]
  · refine ⟨(x - a) / (b - a), ⟨div_nonneg (by linarith [hx.1]) hab.le, (div_le_one hab).2 (by linarith [hx.2])⟩, ?_, rfl⟩
    field_simp; ring

private lemma seg_mem {p q : ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ segment ℝ p q := by
  rw [segment_eq_image']
  exact ⟨t, ht, by ext <;> simp⟩

private lemma segcross {A : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hA : segment ℝ p q ⊆ A)
    (h : |p.2 - q.2| < q.1 - p.1 ∨ |p.1 - q.1| < q.2 - p.2) : CrossesSome A := by
  rcases h with h | h
  · obtain ⟨f, h1, h2, h3⟩ := seg h
    refine cross (by linarith [abs_nonneg (p.2 - q.2)]) h1 h2 (Or.inl fun x hx => ?_)
    obtain ⟨t, ht, e1, e2⟩ := h3 x hx
    rw [← e1, ← e2] at *
    exact e1 ▸ hA (seg_mem ht)
  · obtain ⟨f, h1, h2, h3⟩ := seg h
    refine cross (by linarith [abs_nonneg (p.1 - q.1)]) h1 h2 (Or.inr fun x hx => ?_)
    obtain ⟨t, ht, e1, e2⟩ := h3 x hx
    have := hA (seg_mem ht)
    rwa [e1, e2] at this

end DyadicCross

open OMA.S_mo_120415_c2 DyadicCross Set in
theorem OMA.solution : type_of% @OMA.S_mo_120415_c2.main := by
  refine ⟨fun A f a b hab hL hA => ?_, fun A p q hA hne => ?_⟩
  · by_cases hlt : |f b - f a| < b - a
    · exact Or.inl (cross hab hL hlt hA)
    · push Not at hlt
      have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      refine Or.inr ?_
      rcases abs_choice (f b - f a) with h | h <;> rw [h] at hlt
      · left; intro x hx
        have e1 := abs_le.1 (hL x hx a ma)
        have e2 := abs_le.1 (hL b mb x hx)
        rw [abs_of_nonneg (by linarith [hx.1])] at e1
        rw [abs_of_nonneg (by linarith [hx.2])] at e2
        linarith
      · right; intro x hx
        have e1 := abs_le.1 (hL x hx a ma)
        have e2 := abs_le.1 (hL b mb x hx)
        rw [abs_of_nonneg (by linarith [hx.1])] at e1
        rw [abs_of_nonneg (by linarith [hx.2])] at e2
        linarith
  · have hA' : segment ℝ q p ⊆ A := by rwa [segment_symm]
    rcases lt_or_gt_of_ne hne with h | h
    · rcases abs_choice (p.2 - q.2) with c | c
      · refine segcross hA' (Or.inr ?_); rw [abs_sub_comm]; linarith
      · refine segcross hA (Or.inr ?_); linarith
    · rcases abs_choice (p.1 - q.1) with c | c
      · refine segcross hA' (Or.inl ?_); rw [abs_sub_comm]; linarith
      · refine segcross hA (Or.inl ?_); linarith
