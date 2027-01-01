import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1
import Mathlib

/-!
The discriminant used here is the integral short-model polynomial, with the
factor -16 omitted. The cusp estimate below counts even without any rank,
minimality or smoothness savings. It uses the height cutoff in the A direction.
-/
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2

open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve

lemma interval_count (T : Finset ℤ) (Y : ℝ) (hY : 0 ≤ Y)
    (h : ∀ a ∈ T, ∀ b ∈ T, (a : ℝ) - b ≤ Y) : (T.card : ℝ) ≤ Y + 1 := by
  by_cases he : T.Nonempty
  · let a := T.min' he
    let b := T.max' he
    have hab : a ≤ b := T.min'_le _ (T.max'_mem he)
    have hc := Finset.card_le_card (show T ⊆ Finset.Icc a b from
      fun i hi => Finset.mem_Icc.mpr ⟨T.min'_le _ hi, T.le_max' _ hi⟩)
    rw [Int.card_Icc] at hc
    have hz : (T.card : ℤ) ≤ b + 1 - a := by omega
    have hr : (T.card : ℝ) ≤ (b : ℝ) + 1 - a := by exact_mod_cast hz
    linarith [h b (T.max'_mem he) a (T.min'_mem he)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    linarith

lemma occupied_count (T : Finset RatEllipticCurve) (X Y : ℝ) (hy : 0 ≤ Y)
    (ha : ((T.image RatEllipticCurve.A).card : ℝ) ≤ 3 * X)
    (hb : ∀ E ∈ T, ∀ F ∈ T, E.A = F.A → |(E.B : ℝ)| - |(F.B : ℝ)| ≤ Y) :
    (T.card : ℝ) ≤ 6 * X * (Y + 1) := by
  classical
  let g : RatEllipticCurve → ℤ × Bool := fun E => (E.A, decide (0 ≤ E.B))
  let U := T.image RatEllipticCurve.A
  have hc : (U.card : ℝ) ≤ 3 * X := ha
  have bound : T.card ≤ ⌊Y+1⌋₊ * (U ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := g)
    · exact fun E hE => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hE, Finset.mem_univ _⟩
    intro b _
    let V := T.filter (fun E => g E = b)
    have same (E) (hE : E ∈ V) (F) (hF : F ∈ V) :
        E.A = F.A ∧ (0 ≤ E.B ↔ 0 ≤ F.B) := by
      have eq := (Finset.mem_filter.mp hE).2.trans (Finset.mem_filter.mp hF).2.symm
      simpa [g] using eq
    have hinj : Set.InjOn RatEllipticCurve.B ↑V := by
      intro E hE F hF heq
      have ha' := (same E hE F hF).1
      cases E
      cases F
      simp_all only
    apply Nat.le_floor
    change (V.card : ℝ) ≤ _
    rw [← Finset.card_image_of_injOn hinj]
    apply interval_count _ _ hy
    intro a hau c hcu
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hau
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hcu
    obtain ⟨e, hs⟩ := same E hE F hF
    have u := (Finset.mem_filter.mp hE).1
    have v := (Finset.mem_filter.mp hF).1
    by_cases hp : 0 ≤ E.B
    · simpa [abs_of_nonneg (show (0 : ℝ) ≤ E.B by exact_mod_cast hp),
        abs_of_nonneg (show (0 : ℝ) ≤ F.B by exact_mod_cast hs.mp hp)] using hb E u F v e
    · have hn : F.B < 0 := lt_of_not_ge (mt hs.mpr hp)
      have w := hb F v E u e.symm
      rw [abs_of_neg (show (F.B : ℝ) < 0 by exact_mod_cast hn),
        abs_of_neg (show (E.B : ℝ) < 0 by exact_mod_cast lt_of_not_ge hp)] at w
      linarith
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at bound
  calc
    _ ≤ (⌊Y+1⌋₊ : ℝ) * (U.card * (2 : ℝ)) := by exact_mod_cast bound
    _ ≤ (Y+1) * (3 * X * 2) := by
      gcongr
      · exact Nat.floor_le (by linarith)
    _ = _ := by ring

lemma strip_count (T : Finset RatEllipticCurve) (X Y : ℝ) (hx : 1 ≤ X) (hy : 0 ≤ Y)
    (ha : ∀ E ∈ T, |(E.A : ℝ)| ≤ X)
    (hb : ∀ E ∈ T, ∀ F ∈ T, E.A = F.A → |(E.B : ℝ)| - |(F.B : ℝ)| ≤ Y) :
    (T.card : ℝ) ≤ 6 * X * (Y + 1) := by
  apply occupied_count T X Y hy _ hb
  refine le_trans (b := 2 * X + 1) ?_ (by linarith)
  apply interval_count _ _ (by linarith)
  intro a haj b hbj
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp haj
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hbj
  linarith [(abs_le.mp (ha E hE)).2, (abs_le.mp (ha F hF)).1]

lemma square_spacing (E F : RatEllipticCurve) (D t : ℝ)
    (ht : 0 < t) (hd : 0 ≤ D) (hs : D ≤ t^6)
    (ha : t^2 ≤ |(E.A : ℝ)|) (e : E.A = F.A)
    (hE : |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2| ≤ D)
    (hF : |4 * (F.A : ℝ)^3 + 27 * (F.B : ℝ)^2| ≤ D) :
    |(E.B : ℝ)| - |(F.B : ℝ)| ≤ D / t^3 := by
  rw [← e] at hF
  have aux := pow_le_pow_left₀ (sq_nonneg t) ha 3
  have tri := abs_sub (4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2) (27 * (E.B : ℝ)^2)
  rw [add_sub_cancel_right, abs_mul, abs_pow, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 27)] at tri
  have lb : t^3 ≤ 3 * |(E.B : ℝ)| := by
    by_contra! hc
    have := pow_lt_pow_left₀ hc (by positivity) (by decide : (2 : ℕ) ≠ 0)
    nlinarith
  by_cases h : |(E.B : ℝ)| ≤ |(F.B : ℝ)|
  · exact le_trans (sub_nonpos.mpr h) (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < t^3)).mpr
  have gap := mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr (le_of_not_ge h))
  have sqdiff : 27 * (|(E.B : ℝ)|^2 - |(F.B : ℝ)|^2) ≤ 2 * D := by
    rw [sq_abs, sq_abs]
    linarith [(abs_le.mp hE).2, (abs_le.mp hF).1]
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (abs_nonneg (F.B : ℝ))]

/-- Sum the contributions from bands t² ≤ |A| < 4t². The term in D/t
halves at each step, while the endpoint error is charged to the A range. -/
lemma cusp_tail (D L : ℝ) (hd : 0 ≤ D) (n : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hs : D ≤ t^6) (hl : t^2 ≤ L) (hn : L < (2^n * t)^2)
    (T : Finset RatEllipticCurve)
    (ha : ∀ E ∈ T, t^2 ≤ |(E.A : ℝ)| ∧ |(E.A : ℝ)| ≤ L)
    (hb : ∀ E ∈ T, |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2| ≤ D) :
    (T.card : ℝ) ≤ 48 * (D / t) + 48 * L - 24 * t^2 := by
  classical
  induction n generalizing t T with
  | zero => simp only [pow_zero, one_mul] at hn; exact (not_lt.mpr hl hn).elim
  | succ n ih =>
    let P := fun E : RatEllipticCurve => |(E.A : ℝ)| < (2*t)^2
    have tp : 0 < t := by linarith
    have near : ((T.filter P).card : ℝ) ≤ 24 * (D / t) + 24 * t^2 := by
      calc
        _ ≤ 6 * (4 * t^2) * (D / t^3 + 1) := by
          apply strip_count _ _ _ (by nlinarith) (by positivity)
          · intro E hE
            have he : |(E.A : ℝ)| < (2*t)^2 := (Finset.mem_filter.mp hE).2
            linarith
          intro E hE F hF e
          have u := (Finset.mem_filter.mp hE).1
          have v := (Finset.mem_filter.mp hF).1
          exact square_spacing E F D t tp hd hs (ha E u).1 e (hb E u) (hb F v)
        _ = _ := by field_simp; ring
    have far : ((T.filter fun E => ¬ P E).card : ℝ) ≤
        24 * (D / t) + 48 * L - 48 * t^2 := by
      by_cases hh : (2*t)^2 ≤ L
      · have hh' : D ≤ (2*t)^6 := hs.trans (by gcongr; linarith)
        have hn' : L < (2^n * (2*t))^2 := by rwa [pow_succ (2 : ℝ) n, mul_assoc] at hn
        have step := ih (2*t) (by linarith) hh' hh hn' (T.filter fun E => ¬ P E)
          (fun E hE => ⟨le_of_not_gt (Finset.mem_filter.mp hE).2,
            (ha E (Finset.mem_filter.mp hE).1).2⟩)
          (fun E hE => hb E (Finset.mem_filter.mp hE).1)
        rw [show D / (2*t) = D / t / 2 by ring] at step
        linarith [sq_nonneg t]
      · have he : (T.filter fun E => ¬ P E) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro E hE
          exact (Finset.mem_filter.mp hE).2
            (lt_of_le_of_lt (ha E (Finset.mem_filter.mp hE).1).2 (lt_of_not_ge hh))
        rw [he, Finset.card_empty, Nat.cast_zero]
        linarith [div_nonneg hd tp.le]
    have sum := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_filter_add_card_filter_not (s := T) P)
    rw [Nat.cast_add] at sum
    linarith

theorem truncated_discriminant_count (S L : ℝ) (hs : 1 ≤ S) (hl : S^2 ≤ L)
    (T : Finset RatEllipticCurve) (ha : ∀ E ∈ T, |(E.A : ℝ)| ≤ L)
    (hb : ∀ E ∈ T, |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2| ≤ S^6) :
    (T.card : ℝ) ≤ 60 * S^5 + 48 * L := by
  classical
  have sp : 0 < S := by linarith
  let P := fun E : RatEllipticCurve => |(E.A : ℝ)| < S^2
  have core : ((T.filter P).card : ℝ) ≤ 12 * S^5 := by
    have h3 : 1 ≤ S^3 := one_le_pow₀ hs
    calc
      _ ≤ 6 * S^2 * (S^3 + 1) := by
        apply strip_count _ _ _ (one_le_pow₀ hs) (by positivity)
        · exact fun E hE => le_of_lt (Finset.mem_filter.mp hE).2
        intro E hE F _ _
        have h := (abs_le.mp (hb E (Finset.mem_filter.mp hE).1)).2
        have e : |(E.A : ℝ)| < S^2 := (Finset.mem_filter.mp hE).2
        have e3 := pow_le_pow_left₀ (abs_nonneg _) e.le 3
        rw [← abs_pow] at e3
        have b : |(E.B : ℝ)| ≤ S^3 := by
          by_contra! bad
          have hh := pow_lt_pow_left₀ bad (by positivity) (by decide : (2 : ℕ) ≠ 0)
          rw [sq_abs] at hh
          nlinarith [(abs_le.mp e3).1, sq_nonneg (E.B : ℝ)]
        exact (sub_le_self _ (abs_nonneg _)).trans b
      _ ≤ 6 * S^2 * (S^3 + S^3) := by gcongr
      _ = _ := by ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 2)
  have ht : 1 ≤ 2^n * S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hs
  have hlt : L < (2^n * S)^2 := by
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2^n)
    nlinarith
  have tail := cusp_tail (S^6) L (by positivity) n S hs le_rfl hl hlt
    (T.filter fun E => ¬ P E)
    (fun E hE => ⟨le_of_not_gt (Finset.mem_filter.mp hE).2, ha E (Finset.mem_filter.mp hE).1⟩)
    (fun E hE => hb E (Finset.mem_filter.mp hE).1)
  rw [show S^6 / S = S^5 by field_simp] at tail
  have sum := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_filter_add_card_filter_not (s := T) P)
  rw [Nat.cast_add] at sum
  linarith [sq_nonneg S]

/-- Only the large-discriminant subfamily needs rank information. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 20 → ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    ∀ T : Finset RatEllipticCurve, (∀ E ∈ T, E ∈ heightLE H ∧ r ≤ E.rank ∧
      (H : ℝ)^(((21 : ℝ) - r)/20) < |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2|) →
      (T.card : ℝ) ≤ (H : ℝ)^(((21 : ℝ) - r)/24 + ε)

/-- A rank-independent near-square problem for the outer cusp.
Only distinct first coordinates are counted. The puncture at zero is essential:
a = -3u², b = 2u³ would otherwise contribute order S^20. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ S : ℝ in atTop, ∀ U : Finset ℤ,
    (∀ a ∈ U, S^5 < |(a : ℝ)| ∧ |(a : ℝ)| ≤ S^40 ∧
      ∃ b : ℤ, 4 * a^3 + 27 * b^2 ≠ 0 ∧ |4 * (a : ℝ)^3 + 27 * (b : ℝ)^2| ≤ S^6) →
    (U.card : ℝ) ≤ S^5 * S^δ

lemma height_box (E : RatEllipticCurve) (H : ℕ) (he : E ∈ heightLE H) :
    4 * |(E.A : ℝ)|^3 ≤ H ∧ 27 * |(E.B : ℝ)|^2 ≤ H := by
  obtain ⟨ha, hb⟩ := max_le_iff.mp (show max (4 * E.A.natAbs^3) (27 * E.B.natAbs^2) ≤ H from he)
  have h : 4 * (E.A.natAbs : ℝ)^3 ≤ H ∧ 27 * (E.B.natAbs : ℝ)^2 ≤ H := by
    exact_mod_cast And.intro ha hb
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h

lemma height_range (E : RatEllipticCurve) (H : ℕ) (he : E ∈ heightLE H)
    (S : ℝ) (hs : 1 ≤ S) (m : ℕ) (hm : (H : ℝ) ≤ S^(m*3)) :
    |(E.A : ℝ)| ≤ S^m := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← pow_mul]
  linarith [(height_box E H he).1, pow_nonneg (abs_nonneg (E.A : ℝ)) 3]

lemma box_at_one (H : ℕ) (S : ℝ) (hs : 1 ≤ S) (heq : S^6 = H)
    (T : Finset RatEllipticCurve) (ht : ∀ E ∈ T, E ∈ heightLE H) :
    (T.card : ℝ) ≤ 12 * S^5 := by
  calc
    _ ≤ 6 * S^2 * (S^3 + 1) := by
      apply strip_count _ _ _ (one_le_pow₀ hs) (by positivity)
      · exact fun E hE => height_range E H (ht E hE) S hs 2 heq.ge
      intro E hE F _ _
      refine le_trans (sub_le_self _ (abs_nonneg _)) ?_
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
      nlinarith [(height_box E H (ht E hE)).2, sq_nonneg |(E.B : ℝ)|]
    _ ≤ 6 * S^2 * (S^3 + S^3) := by gcongr; exact one_le_pow₀ hs
    _ = _ := by ring

lemma outer_cusp (S Z : ℝ) (hs : 1 ≤ S) (hz : 1 ≤ Z) (T : Finset RatEllipticCurve)
    (ha : ∀ E ∈ T, S^5 < |(E.A : ℝ)|)
    (hb : ∀ E ∈ T, |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2| ≤ S^6)
    (hu : ((T.image RatEllipticCurve.A).card : ℝ) ≤ Z) :
    (T.card : ℝ) ≤ 12 * Z := by
  have sp : 0 < S := by linarith
  rw [show 12 * Z = 6 * Z * ((1 : ℝ) + 1) by ring]
  apply occupied_count _ _ _ zero_le_one (by linarith)
  intro E hE F hF e
  have low : (S^2)^2 ≤ |(E.A : ℝ)| := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hs (by decide : 2 * 2 ≤ 5)).trans (ha E hE).le
  have sc : S^6 ≤ (S^2)^6 := by rw [← pow_mul]; exact pow_le_pow_right₀ hs (by decide)
  apply le_trans (square_spacing E F (S^6) (S^2) (by positivity) (by positivity) sc low e
    (hb E hE) (hb F hF))
  rw [← pow_mul, show (2 : ℕ) * 3 = 6 by decide, div_self (by positivity)]

lemma finite_models (H : ℕ) : (heightLE H).Finite := by
  let f := fun E : RatEllipticCurve => (E.A, E.B)
  let I := Set.Icc (-(H : ℤ)) (H : ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  apply Set.Finite.of_finite_image (f := f) _ (by
    intro E _ F _ he
    cases E
    cases F
    simp [f] at he
    simp [he])
  apply (hI.prod hI).subset
  rintro _ ⟨E, hE, rfl⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp
    (show max (4 * E.A.natAbs^3) (27 * E.B.natAbs^2) ≤ H from hE)
  have a := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) E.A.natAbs
  have b := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) E.B.natAbs
  change E.A ∈ Set.Icc _ _ ∧ E.B ∈ Set.Icc _ _
  simp only [Set.mem_Icc]
  omega

set_option maxHeartbeats 1200000 in
theorem upper_at_rank (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 20)
    (hl : r = 1 ∨ H1) (ho : r ≤ 13 ∨ H2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      ({E ∈ heightLE H | r ≤ E.rank}.ncard : ℝ) ≤ (H : ℝ)^(((21 : ℝ) - r)/24 + ε) := by
  classical
  let a := ((21 : ℝ) - r)/120
  have r20 : (r : ℝ) ≤ 20 := by exact_mod_cast hr'
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ap : 0 < a := by unfold a; linarith
  let d := ε/2
  have dp : 0 < d := half_pos hε
  have large : ∀ᶠ H : ℕ in atTop, r = 1 ∨
      ∀ T : Finset RatEllipticCurve, (∀ E ∈ T, E ∈ heightLE H ∧ r ≤ E.rank ∧
        (H : ℝ)^(((21 : ℝ) - r)/20) < |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2|) →
        (T.card : ℝ) ≤ (H : ℝ)^(((21 : ℝ) - r)/24 + d) := by
    by_cases eq : r = 1
    · exact Eventually.of_forall fun _ => Or.inl eq
    exact ((hl.resolve_left eq) r (by omega) hr' d dp).mono fun _ h => Or.inr h
  have grow : Tendsto (fun H : ℕ => (H : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ap).comp tendsto_natCast_atTop_atTop
  have outer : ∀ᶠ H : ℕ in atTop, r ≤ 13 ∨
      ∀ U : Finset ℤ, (∀ x ∈ U, ((H : ℝ)^a)^5 < |(x : ℝ)| ∧
        |(x : ℝ)| ≤ ((H : ℝ)^a)^40 ∧
        ∃ b : ℤ, 4 * x^3 + 27 * b^2 ≠ 0 ∧ |4 * (x : ℝ)^3 + 27 * (b : ℝ)^2| ≤ ((H : ℝ)^a)^6) →
        (U.card : ℝ) ≤ ((H : ℝ)^a)^5 * ((H : ℝ)^a)^d := by
    rcases ho with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    exact (grow.eventually (h d dp)).mono fun _ w => Or.inr w
  have grow' : Tendsto (fun H : ℕ => (H : ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop dp).comp tendsto_natCast_atTop_atTop
  filter_upwards [large, outer, grow'.eventually (eventually_ge_atTop 121),
    eventually_ge_atTop 1] with H hlarge hout h121 hH
  have hx : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0 : ℝ) < H := by linarith
  let S := (H : ℝ)^a
  have hs : 1 ≤ S := Real.one_le_rpow hx ap.le
  have se (m : ℕ) : S^m = (H : ℝ)^(a*m) := (Real.rpow_mul_natCast hp.le a m).symm
  have h6 : S^6 = (H : ℝ)^(((21 : ℝ)-r)/20) := by rw [se]; congr 1; unfold a; ring
  have h5 : S^5 = (H : ℝ)^(((21 : ℝ)-r)/24) := by rw [se]; congr 1; unfold a; ring
  let Z := S^5 * (H : ℝ)^d
  have s5 : 1 ≤ S^5 := one_le_pow₀ hs
  have sz : S^5 ≤ Z := le_mul_of_one_le_right (by linarith) (by linarith)
  have hZ := s5.trans sz
  have fin : {E ∈ heightLE H | r ≤ E.rank}.Finite :=
    (finite_models H).subset fun _ h => h.1
  let T := fin.toFinset
  have mem : ∀ E ∈ T, E ∈ heightLE H ∧ r ≤ E.rank := fun _ h => fin.mem_toFinset.mp h
  rw [Set.ncard_eq_toFinset_card _ fin]
  change (T.card : ℝ) ≤ _
  have absorb : 121 * Z ≤ (H : ℝ)^(((21 : ℝ)-r)/24 + ε) := by
    rw [show ((21 : ℝ)-r)/24 + ε = (((21 : ℝ)-r)/24 + d) + d by unfold d; ring,
      Real.rpow_add hp, Real.rpow_add hp, ← h5, mul_comm 121]
    exact mul_le_mul_of_nonneg_left h121 (by linarith : 0 ≤ Z)
  apply le_trans _ absorb
  rcases hlarge with eq | hlarge
  · have heq : S^6 = H := by rw [h6, eq]; norm_num
    have := box_at_one H S hs heq T (fun E hE => (mem E hE).1)
    linarith
  let P := fun E : RatEllipticCurve => |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2| ≤ S^6
  let V := T.filter P
  let Q := fun E : RatEllipticCurve => |(E.A : ℝ)| ≤ S^5
  let W := V.filter (fun E => ¬ Q E)
  have big : ((T.filter fun E => ¬ P E).card : ℝ) ≤ Z := by
    unfold Z
    rw [h5, ← Real.rpow_add hp]
    apply hlarge
    intro E hE
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hE
    rw [← h6]
    exact ⟨(mem E u).1, (mem E u).2, lt_of_not_ge v⟩
  have core : ((V.filter Q).card : ℝ) ≤ 60 * S^5 + 48 * S^5 :=
    truncated_discriminant_count S (S^5) hs (pow_le_pow_right₀ hs (by decide)) _
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
  have wa (E) (h : E ∈ W) : S^5 < |(E.A : ℝ)| := lt_of_not_ge (Finset.mem_filter.mp h).2
  have wb (E) (h : E ∈ W) : P E := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have wh (E) (h : E ∈ W) : E ∈ heightLE H :=
    (mem E (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
  have power (m : ℕ) (hm : 1 ≤ a * ((m*3 : ℕ) : ℝ)) : (H : ℝ) ≤ S^(m*3) := by
    rw [se]
    exact (Real.rpow_one (H : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hx hm)
  have thin : (W.card : ℝ) ≤ 12 * Z := by
    apply outer_cusp S Z hs hZ W wa wb
    rcases hout with small | hout
    · have r13 : (r : ℝ) ≤ 13 := by exact_mod_cast small
      have eq : W = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro E hE
        exact not_lt_of_ge (height_range E H (wh E hE) S hs 5
          (power 5 (by unfold a; norm_num; linarith))) (wa E hE)
      simp only [eq, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
      linarith
    have sh : S ≤ H := (Real.rpow_le_rpow_of_exponent_le hx
      (show a ≤ 1 by unfold a; linarith)).trans_eq (Real.rpow_one _)
    refine le_trans (hout _ ?_) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith : 0 ≤ S) sh dp.le) (by linarith))
    intro x hx'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨wa E hE, height_range E H (wh E hE) S hs 40
      (power 40 (by unfold a; norm_num; linarith)), E.B, E.Δ_ne_zero, wb E hE⟩
  have s := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_filter_add_card_filter_not (s := T) P)
  have w := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_filter_add_card_filter_not (s := V) Q)
  rw [Nat.cast_add] at s w
  linarith

theorem rank_one_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ({E ∈ heightLE H | 1 ≤ E.rank}.ncard : ℝ) ≤
      (H : ℝ)^((5 : ℝ)/6 + ε) := by
  convert upper_at_rank 1 le_rfl (by decide) (Or.inl rfl) (Or.inl (by decide)) ε hε using 1
  norm_num

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1.H1 := by
  intro h1 h2 r hr hr'
  exact upper_at_rank r hr hr' (Or.inr h1) (Or.inr h2)

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2

