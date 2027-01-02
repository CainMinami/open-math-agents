import OMAStatements.S_mo_360524_c3

/-!
Direct construction of the complete ordered field of real numbers on two-sided Dedekind
sections of `ℚ` (reusing the `Cut` structure from `mo-360524-c2`), proving all claims of
`OMA.S_mo_360524_c3.main` directly over `ℚ` without referencing `ℝ` or Cauchy sequences.
-/

namespace OMA.P_mo_360524_c3

open OMA.S_mo_360524_c3

private lemma cut_L_mono {x : Cut} {a b : ℚ} (h : a < b) (hb : x.L b) : x.L a :=
  (x.left a).2 ⟨b, h, hb⟩

private lemma cut_R_mono {x : Cut} {a b : ℚ} (h : a < b) (ha : x.R a) : x.R b :=
  (x.right b).2 ⟨a, h, ha⟩

private lemma cut_nonempty (x : Cut) : ∃ a b : ℚ, x.L a ∧ x.R b := by
  obtain ⟨a, b, ha, hb, -⟩ := x.tight 1 one_pos
  exact ⟨a, b, ha, hb⟩

private lemma cut_L_max {x : Cut} {a b : ℚ} (ha : x.L a) (hb : x.L b) : x.L (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma cut_R_min {x : Cut} {a b : ℚ} (ha : x.R a) (hb : x.R b) : x.R (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private lemma cut_ext {x y : Cut} (hL : ∀ q, x.L q ↔ y.L q) (hR : ∀ q, x.R q ↔ y.R q) :
    x = y := by
  cases x
  cases y
  exact (Cut.mk.injEq ..).mpr ⟨funext fun q => propext (hL q), funext fun q => propext (hR q)⟩

private lemma cut_R_of_L_eq {x y : Cut} (hL : ∀ q, x.L q ↔ y.L q) {q : ℚ} (hq : x.R q) :
    y.R q := by
  obtain ⟨r, hrq, hxr⟩ := (x.right q).1 hq
  obtain ⟨a, b, hya, hyb, hba⟩ := y.tight (q - r) (sub_pos.2 hrq)
  have har : a < r := x.sep a r ((hL a).2 hya) hxr
  exact cut_R_mono (by linarith) hyb

private lemma cut_ext_L {x y : Cut} (hL : ∀ q, x.L q ↔ y.L q) : x = y :=
  cut_ext hL fun q => ⟨cut_R_of_L_eq hL, cut_R_of_L_eq fun r => (hL r).symm⟩

private lemma hasSections_iff {z w : Cut} {L R : ℚ → Prop} (hw : HasSections w L R) :
    HasSections z L R ↔ z = w :=
  ⟨fun hz => cut_ext (fun q => (hz.1 q).trans (hw.1 q).symm)
      (fun q => (hz.2 q).trans (hw.2 q).symm),
    fun h => h ▸ hw⟩

private lemma cut_le_refl (x : Cut) : le x x := fun _ h => h

private lemma cut_le_trans {x y z : Cut} (hxy : le x y) (hyz : le y z) : le x z :=
  fun q h => hyz q (hxy q h)

private lemma cut_le_antisymm {x y : Cut} (hxy : le x y) (hyx : le y x) : x = y :=
  cut_ext_L fun q => ⟨hxy q, hyx q⟩

private lemma cut_le_total (x y : Cut) : le x y ∨ le y x := by
  by_cases h : le x y
  · exact Or.inl h
  · right
    simp only [le, not_forall] at h
    obtain ⟨q, hxq, hyq⟩ := h
    intro r hyr
    by_contra hxr
    have hqr : q < r := by
      rcases lt_trichotomy q r with h1 | rfl | h1
      · exact h1
      · exact False.elim (hxr hxq)
      · exact False.elim (hxr (cut_L_mono h1 hxq))
    exact hyq (cut_L_mono hqr hyr)

private lemma cut_lt_iff (x y : Cut) : lt x y ↔ le x y ∧ ¬ le y x := by
  constructor
  · rintro ⟨q, hxq, hyq⟩
    refine ⟨fun r hxr => cut_L_mono (x.sep r q hxr hxq) hyq, fun hyx => ?_⟩
    exact lt_irrefl q (x.sep q q (hyx q hyq) hxq)
  · rintro ⟨hxy, hyx⟩
    simp only [le, not_forall] at hyx
    obtain ⟨r, hyr, hxr⟩ := hyx
    obtain ⟨q, hrq, hyq⟩ := (y.left r).1 hyr
    obtain ⟨a, b, hxa, hxb, hba⟩ := x.tight (q - r) (sub_pos.2 hrq)
    have har : a ≤ r := by
      by_contra h1
      exact hxr (cut_L_mono (not_le.1 h1) hxa)
    exact ⟨q, cut_R_mono (by linarith) hxb, hyq⟩

private lemma cut_le_R {x y : Cut} (hxy : le x y) {q : ℚ} (hq : y.R q) : x.R q := by
  obtain ⟨r, hrq, hyr⟩ := (y.right q).1 hq
  obtain ⟨a, b, hxa, hxb, hba⟩ := x.tight (q - r) (sub_pos.2 hrq)
  have har : a < r := y.sep a r (hxy a hxa) hyr
  exact cut_R_mono (by linarith) hxb

private def embedCut (a : ℚ) : Cut where
  L := EmbedL a
  R := EmbedR a
  sep _ _ h k := h.trans k
  left q := ⟨fun h => by
      change q < a at h
      exact ⟨(q + a) / 2, by linarith, by change _ < a; linarith⟩,
    fun ⟨_, h, k⟩ => h.trans k⟩
  right q := ⟨fun h => by
      change a < q at h
      exact ⟨(a + q) / 2, by linarith, by change a < _; linarith⟩,
    fun ⟨_, h, k⟩ => k.trans h⟩
  tight ε hε := ⟨a - ε / 3, a + ε / 3, by change _ < a; linarith,
    by change a < _; linarith, by linarith⟩

private lemma embed_lt_cut_iff (a : ℚ) (x : Cut) : lt (embedCut a) x ↔ x.L a := by
  constructor
  · rintro ⟨q, haq, hxq⟩
    exact cut_L_mono haq hxq
  · intro ha
    obtain ⟨q, haq, hxq⟩ := (x.left a).1 ha
    exact ⟨q, haq, hxq⟩

private lemma cut_lt_embed_iff (x : Cut) (a : ℚ) : lt x (embedCut a) ↔ x.R a := by
  constructor
  · rintro ⟨q, hxq, hqa⟩
    exact cut_R_mono hqa hxq
  · intro ha
    obtain ⟨q, hqa, hxq⟩ := (x.right a).1 ha
    exact ⟨q, hxq, hqa⟩

private def addCut (x y : Cut) : Cut where
  L := AddL x y
  R := AddR x y
  sep p q := by
    rintro ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    have h1 := x.sep a₁ a₂ ha₁ ha₂
    have h2 := y.sep b₁ b₂ hb₁ hb₂
    linarith
  left q := by
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a', haa', ha'⟩ := (x.left a).1 ha
      exact ⟨a' + b, by linarith, a', b, ha', hb, rfl⟩
    · rintro ⟨q', hqq', a, b, ha, hb, rfl⟩
      exact ⟨q - b, b, cut_L_mono (by linarith) ha, hb, by ring⟩
  right q := by
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a', ha'a, ha'⟩ := (x.right a).1 ha
      exact ⟨a' + b, by linarith, a', b, ha', hb, rfl⟩
    · rintro ⟨q', hq'q, a, b, ha, hb, rfl⟩
      exact ⟨q - b, b, cut_R_mono (by linarith) ha, hb, by ring⟩
  tight ε hε := by
    obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := x.tight (ε / 2) (by linarith)
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := y.tight (ε / 2) (by linarith)
    exact ⟨a₁ + b₁, a₂ + b₂, ⟨a₁, b₁, ha₁, hb₁, rfl⟩, ⟨a₂, b₂, ha₂, hb₂, rfl⟩, by linarith⟩

private lemma conwayAdd_sections (x y : Cut) :
    HasSections (addCut x y) (ConwayAddL embedCut addCut x y)
      (ConwayAddR embedCut addCut x y) := by
  constructor
  · intro q
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a', haa', ha'⟩ := (x.left a).1 ha
      exact Or.inl ⟨a', ha', a, b, haa', hb, rfl⟩
    · rintro (⟨a, ha, r, s, hra, hs, rfl⟩ | ⟨b, hb, r, s, hr, hsb, rfl⟩)
      · exact ⟨r, s, cut_L_mono hra ha, hs, rfl⟩
      · exact ⟨r, s, hr, cut_L_mono hsb hb, rfl⟩
  · intro q
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a', ha'a, ha'⟩ := (x.right a).1 ha
      exact Or.inl ⟨a', ha', a, b, ha'a, hb, rfl⟩
    · rintro (⟨a, ha, r, s, har, hs, rfl⟩ | ⟨b, hb, r, s, hr, hbs, rfl⟩)
      · exact ⟨r, s, cut_R_mono har ha, hs, rfl⟩
      · exact ⟨r, s, hr, cut_R_mono hbs hb, rfl⟩

private def negCut (x : Cut) : Cut where
  L := NegL x
  R := NegR x
  sep a b ha hb := by
    have h := x.sep (-b) (-a) hb ha
    linarith
  left a := by
    constructor
    · intro ha
      obtain ⟨r, hra, hr⟩ := (x.right (-a)).1 ha
      refine ⟨-r, by linarith, ?_⟩
      change x.R (- -r)
      simpa using hr
    · rintro ⟨b, hab, hb⟩
      exact cut_R_mono (by linarith) hb
  right b := by
    constructor
    · intro hb
      obtain ⟨r, hbr, hr⟩ := (x.left (-b)).1 hb
      refine ⟨-r, by linarith, ?_⟩
      change x.L (- -r)
      simpa using hr
    · rintro ⟨a, hab, ha⟩
      exact cut_L_mono (by linarith) ha
  tight ε hε := by
    obtain ⟨a, b, ha, hb, hba⟩ := x.tight ε hε
    refine ⟨-b, -a, ?_, ?_, by linarith⟩
    · change x.R (- -b); simpa using hb
    · change x.L (- -a); simpa using ha

private lemma addCut_comm (x y : Cut) : addCut x y = addCut y x :=
  cut_ext_L fun q =>
    ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, by linarith⟩,
     fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, by linarith⟩⟩

private lemma addCut_assoc (x y z : Cut) : addCut (addCut x y) z = addCut x (addCut y z) :=
  cut_ext_L fun q =>
    ⟨fun ⟨_, c, ⟨a, b, ha, hb, rfl⟩, hc, h⟩ => ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by linarith⟩,
     fun ⟨a, _, ha, ⟨b, c, hb, hc, rfl⟩, h⟩ => ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by linarith⟩⟩

private lemma zero_addCut (x : Cut) : addCut (embedCut 0) x = x :=
  cut_ext_L fun q => by
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact cut_L_mono (by linarith [show a < 0 from ha]) hb
    · intro hq
      obtain ⟨b, hqb, hb⟩ := (x.left q).1 hq
      exact ⟨q - b, b, by change q - b < 0; linarith, hb, by ring⟩

private lemma addCut_zero (x : Cut) : addCut x (embedCut 0) = x := by
  rw [addCut_comm, zero_addCut]

private lemma addCut_neg (x : Cut) : addCut x (negCut x) = embedCut 0 :=
  cut_ext_L fun q => by
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      have h := x.sep a (-b) ha hb
      change a + b < 0
      linarith
    · intro hq
      change q < 0 at hq
      obtain ⟨a, b, ha, hb, hba⟩ := x.tight (-q) (by linarith)
      refine ⟨q + b, -b, cut_L_mono (by linarith) ha, ?_, by ring⟩
      change x.R (- -b)
      simpa using hb

private lemma negCut_add (x : Cut) : addCut (negCut x) x = embedCut 0 := by
  rw [addCut_comm, addCut_neg]

private lemma negCut_neg (x : Cut) : negCut (negCut x) = x :=
  cut_ext_L fun q => by
    change x.L (- -q) ↔ x.L q
    simp

private lemma addCut_le_addCut_right {x y : Cut} (hxy : le x y) (z : Cut) :
    le (addCut x z) (addCut y z) :=
  fun _ ⟨a, b, ha, hb, h⟩ => ⟨a, b, hxy a ha, hb, h⟩

private lemma addCut_le_addCut_left {x y : Cut} (hxy : le x y) (z : Cut) :
    le (addCut z x) (addCut z y) := by
  rw [addCut_comm z x, addCut_comm z y]
  exact addCut_le_addCut_right hxy z

private lemma embedCut_add (a b : ℚ) : embedCut (a + b) = addCut (embedCut a) (embedCut b) :=
  cut_ext_L fun q => by
    constructor
    · intro hq
      change q < a + b at hq
      let δ := (a + b - q) / 2
      exact ⟨a - δ, b - δ, by change a - δ < a; dsimp [δ]; linarith,
        by change b - δ < b; dsimp [δ]; linarith, by dsimp [δ]; ring⟩
    · rintro ⟨r, s, hr, hs, rfl⟩
      change r < a at hr
      change s < b at hs
      change r + s < a + b
      linarith

private lemma embedCut_neg (a : ℚ) : embedCut (-a) = negCut (embedCut a) :=
  cut_ext_L fun q => by
    change q < -a ↔ a < -q
    constructor <;> intro h <;> linarith

private lemma linear_between {c a b u : ℚ} (ha : a ≤ u) (hb : u ≤ b) :
    min (c * a) (c * b) ≤ c * u ∧ c * u ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha hc),
      (mul_le_mul_of_nonneg_left hb hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb hc),
      (mul_le_mul_of_nonpos_left ha hc).trans (le_max_left _ _)⟩

private lemma bilinear_lower {a b c d u v q : ℚ}
    (ha : a ≤ u) (hb : u ≤ b) (hc : c ≤ v) (hd : v ≤ d)
    (h1 : q < a * c) (h2 : q < a * d) (h3 : q < b * c) (h4 : q < b * d) :
    q < u * v := by
  have hav : q < a * v := (lt_min h1 h2).trans_le (linear_between hc hd).1
  have hbv : q < b * v := (lt_min h3 h4).trans_le (linear_between hc hd).1
  have huv : q < v * u := (lt_min (by linarith) (by linarith)).trans_le (linear_between ha hb).1
  linarith

private lemma bilinear_upper {a b c d u v q : ℚ}
    (ha : a ≤ u) (hb : u ≤ b) (hc : c ≤ v) (hd : v ≤ d)
    (h1 : a * c < q) (h2 : a * d < q) (h3 : b * c < q) (h4 : b * d < q) :
    u * v < q := by
  have hav : a * v < q := (linear_between hc hd).2.trans_lt (max_lt h1 h2)
  have hbv : b * v < q := (linear_between hc hd).2.trans_lt (max_lt h3 h4)
  have huv : v * u < q := (linear_between ha hb).2.trans_lt (max_lt (by linarith) (by linarith))
  linarith

private def min4 (u₁ u₂ u₃ u₄ : ℚ) : ℚ := min (min u₁ u₂) (min u₃ u₄)
private def max4 (u₁ u₂ u₃ u₄ : ℚ) : ℚ := max (max u₁ u₂) (max u₃ u₄)

private lemma lt_min4_iff {q u₁ u₂ u₃ u₄ : ℚ} :
    q < min4 u₁ u₂ u₃ u₄ ↔ q < u₁ ∧ q < u₂ ∧ q < u₃ ∧ q < u₄ := by
  simp [min4, lt_min_iff, and_assoc]

private lemma max4_lt_iff {q u₁ u₂ u₃ u₄ : ℚ} :
    max4 u₁ u₂ u₃ u₄ < q ↔ u₁ < q ∧ u₂ < q ∧ u₃ < q ∧ u₄ < q := by
  simp [max4, max_lt_iff, and_assoc]

private lemma abs_le_of_mem_Icc {a b u M : ℚ} (hau : a ≤ u) (hub : u ≤ b)
    (ha : |a| ≤ M) (hb : |b| ≤ M) : |u| ≤ M := by
  rw [abs_le] at ha hb ⊢
  exact ⟨by linarith, by linarith⟩

private def scaleCut (c : ℚ) (x : Cut) : Cut where
  L := ScaleL c x
  R := ScaleR c x
  sep q₁ q₂ := by
    rintro ⟨a₁, b₁, ha₁, hb₁, h1a, h1b⟩ ⟨a₂, b₂, ha₂, hb₂, h2a, h2b⟩
    let u := max a₁ a₂
    have h1 : a₁ ≤ u := le_max_left _ _
    have h2 : u ≤ b₁ := max_le (x.sep a₁ b₁ ha₁ hb₁).le (x.sep a₂ b₁ ha₂ hb₁).le
    have h3 : a₂ ≤ u := le_max_right _ _
    have h4 : u ≤ b₂ := max_le (x.sep a₁ b₂ ha₁ hb₂).le (x.sep a₂ b₂ ha₂ hb₂).le
    have hlo : q₁ < c * u := (lt_min h1a h1b).trans_le (linear_between h1 h2).1
    have hhi : c * u < q₂ := (linear_between h3 h4).2.trans_lt (max_lt h2a h2b)
    exact hlo.trans hhi
  left q := by
    constructor
    · rintro ⟨a, b, ha, hb, hqa, hqb⟩
      let m := min (c * a) (c * b)
      have hqm : q < m := lt_min hqa hqb
      let q' := (q + m) / 2
      have hq'm : q' < m := by dsimp [q']; linarith
      exact ⟨q', by dsimp [q']; linarith, a, b, ha, hb,
        hq'm.trans_le (min_le_left _ _), hq'm.trans_le (min_le_right _ _)⟩
    · rintro ⟨q', hqq', a, b, ha, hb, h1, h2⟩
      exact ⟨a, b, ha, hb, hqq'.trans h1, hqq'.trans h2⟩
  right q := by
    constructor
    · rintro ⟨a, b, ha, hb, hqa, hqb⟩
      let m := max (c * a) (c * b)
      have hmq : m < q := max_lt hqa hqb
      let q' := (m + q) / 2
      have hmq' : m < q' := by dsimp [q']; linarith
      exact ⟨q', by dsimp [q']; linarith, a, b, ha, hb,
        (le_max_left _ _).trans_lt hmq', (le_max_right _ _).trans_lt hmq'⟩
    · rintro ⟨q', hq'q, a, b, ha, hb, h1, h2⟩
      exact ⟨a, b, ha, hb, h1.trans hq'q, h2.trans hq'q⟩
  tight ε hε := by
    have hden : (0 : ℚ) < 3 * (|c| + 1) := by positivity
    obtain ⟨a, b, ha, hb, hba⟩ := x.tight (ε / (3 * (|c| + 1))) (div_pos hε hden)
    have hab : a < b := x.sep a b ha hb
    have hdiff : |c * b - c * a| < ε / 3 := by
      have h1 : |c * b - c * a| = |c| * (b - a) := by
        rw [← mul_sub, abs_mul, abs_of_pos (sub_pos.2 hab)]
      rw [h1]
      have h2 : |c| * (b - a) ≤ |c| * (ε / (3 * (|c| + 1))) :=
        mul_le_mul_of_nonneg_left hba.le (abs_nonneg c)
      have h3 : |c| * (ε / (3 * (|c| + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℚ) < 3)]
        nlinarith [abs_nonneg c]
      exact h2.trans_lt h3
    have hspan : max (c * a) (c * b) - min (c * a) (c * b) < ε / 3 := by
      rw [abs_lt] at hdiff
      rcases le_total (c * a) (c * b) with h | h
      · rw [max_eq_right h, min_eq_left h]; linarith
      · rw [max_eq_left h, min_eq_right h]; linarith
    let q₁ := min (c * a) (c * b) - ε / 3
    let q₂ := max (c * a) (c * b) + ε / 3
    refine ⟨q₁, q₂, ⟨a, b, ha, hb, ?_, ?_⟩, ⟨a, b, ha, hb, ?_, ?_⟩, by dsimp [q₁, q₂]; linarith⟩
    · exact (by dsimp [q₁]; linarith : q₁ < min (c * a) (c * b)).trans_le (min_le_left _ _)
    · exact (by dsimp [q₁]; linarith : q₁ < min (c * a) (c * b)).trans_le (min_le_right _ _)
    · exact (le_max_left (c * a) (c * b)).trans_lt (by dsimp [q₂]; linarith)
    · exact (le_max_right (c * a) (c * b)).trans_lt (by dsimp [q₂]; linarith)

private lemma box_corners_close {a b c d M δ : ℚ}
    (hab : a < b) (hcd : c < d) (hba : b - a < δ) (hdc : d - c < δ)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hM : 0 < M) :
    max4 (a * c) (a * d) (b * c) (b * d) - min4 (a * c) (a * d) (b * c) (b * d) < 2 * M * δ := by
  have hbound : ∀ u₁ u₂ v₁ v₂ : ℚ,
      (u₁ = a ∨ u₁ = b) → (u₂ = a ∨ u₂ = b) → (v₁ = c ∨ v₁ = d) → (v₂ = c ∨ v₂ = d) →
      u₁ * v₁ - u₂ * v₂ < 2 * M * δ := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
    have hdu : |u₁ - u₂| < δ := by
      rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
      · simp; linarith
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hab)]; exact hba
      · rw [abs_of_pos (sub_pos.2 hab)]; exact hba
      · simp; linarith
    have hdv : |v₁ - v₂| < δ := by
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · simp; linarith
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hcd)]; exact hdc
      · rw [abs_of_pos (sub_pos.2 hcd)]; exact hdc
      · simp; linarith
    have hu₂M : |u₂| ≤ M := by rcases hu₂ with rfl | rfl <;> assumption
    have hv₁M : |v₁| ≤ M := by rcases hv₁ with rfl | rfl <;> assumption
    have h1 : u₁ * v₁ - u₂ * v₂ = (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) := by ring
    have h2 : |(u₁ - u₂) * v₁| ≤ |u₁ - u₂| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv₁M (abs_nonneg _)
    have h3 : |u₂ * (v₁ - v₂)| ≤ M * |v₁ - v₂| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu₂M (abs_nonneg _)
    have h4 : |u₁ - u₂| * M < δ * M := mul_lt_mul_of_pos_right hdu hM
    have h5 : M * |v₁ - v₂| < M * δ := mul_lt_mul_of_pos_left hdv hM
    have h6 : (u₁ - u₂) * v₁ ≤ |(u₁ - u₂) * v₁| := le_abs_self _
    have h7 : u₂ * (v₁ - v₂) ≤ |u₂ * (v₁ - v₂)| := le_abs_self _
    linarith
  have hmax : ∀ q : ℚ, (a * c < q ∧ a * d < q ∧ b * c < q ∧ b * d < q) →
      max4 (a * c) (a * d) (b * c) (b * d) < q := fun _ h => max4_lt_iff.2 h
  have hlt : ∀ u₁ v₁ : ℚ, (u₁ = a ∨ u₁ = b) → (v₁ = c ∨ v₁ = d) →
      u₁ * v₁ < min4 (a * c) (a * d) (b * c) (b * d) + 2 * M * δ := by
    intro u₁ v₁ hu₁ hv₁
    have : u₁ * v₁ - 2 * M * δ < min4 (a * c) (a * d) (b * c) (b * d) := by
      rw [lt_min4_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [hbound u₁ a v₁ c hu₁ (Or.inl rfl) hv₁ (Or.inl rfl)]
      · linarith [hbound u₁ a v₁ d hu₁ (Or.inl rfl) hv₁ (Or.inr rfl)]
      · linarith [hbound u₁ b v₁ c hu₁ (Or.inr rfl) hv₁ (Or.inl rfl)]
      · linarith [hbound u₁ b v₁ d hu₁ (Or.inr rfl) hv₁ (Or.inr rfl)]
    linarith
  have htot : max4 (a * c) (a * d) (b * c) (b * d) <
      min4 (a * c) (a * d) (b * c) (b * d) + 2 * M * δ :=
    hmax _ ⟨hlt a c (Or.inl rfl) (Or.inl rfl), hlt a d (Or.inl rfl) (Or.inr rfl),
      hlt b c (Or.inr rfl) (Or.inl rfl), hlt b d (Or.inr rfl) (Or.inr rfl)⟩
  linarith

private lemma tight_in_bracket {x : Cut} {a₀ b₀ δ : ℚ}
    (ha₀ : x.L a₀) (hb₀ : x.R b₀) (hδ : 0 < δ) :
    ∃ a b : ℚ, x.L a ∧ x.R b ∧ a₀ ≤ a ∧ b ≤ b₀ ∧ b - a < δ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hba⟩ := x.tight δ hδ
  refine ⟨max a₀ a₁, min b₀ b₁, cut_L_max ha₀ ha₁, cut_R_min hb₀ hb₁,
    le_max_left _ _, min_le_left _ _, ?_⟩
  have h1 : a₁ ≤ max a₀ a₁ := le_max_right _ _
  have h2 : min b₀ b₁ ≤ b₁ := min_le_right _ _
  linarith

private def directMul (x y : Cut) : Cut where
  L := DirectMulL x y
  R := DirectMulR x y
  sep q₁ q₂ := by
    rintro ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁, h11, h12, h13, h14⟩
      ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂, h21, h22, h23, h24⟩
    let u := max a₁ a₂
    let v := max c₁ c₂
    have hu1 : a₁ ≤ u := le_max_left _ _
    have hu2 : u ≤ b₁ := max_le (x.sep a₁ b₁ ha₁ hb₁).le (x.sep a₂ b₁ ha₂ hb₁).le
    have hu3 : a₂ ≤ u := le_max_right _ _
    have hu4 : u ≤ b₂ := max_le (x.sep a₁ b₂ ha₁ hb₂).le (x.sep a₂ b₂ ha₂ hb₂).le
    have hv1 : c₁ ≤ v := le_max_left _ _
    have hv2 : v ≤ d₁ := max_le (y.sep c₁ d₁ hc₁ hd₁).le (y.sep c₂ d₁ hc₂ hd₁).le
    have hv3 : c₂ ≤ v := le_max_right _ _
    have hv4 : v ≤ d₂ := max_le (y.sep c₁ d₂ hc₁ hd₂).le (y.sep c₂ d₂ hc₂ hd₂).le
    exact (bilinear_lower hu1 hu2 hv1 hv2 h11 h12 h13 h14).trans
      (bilinear_upper hu3 hu4 hv3 hv4 h21 h22 h23 h24)
  left q := by
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩
      let m := min4 (a * c) (a * d) (b * c) (b * d)
      have hqm : q < m := lt_min4_iff.2 ⟨h1, h2, h3, h4⟩
      let q' := (q + m) / 2
      have hq'm : q' < m := by dsimp [q']; linarith
      obtain ⟨k1, k2, k3, k4⟩ := lt_min4_iff.1 hq'm
      exact ⟨q', by dsimp [q']; linarith, a, b, c, d, ha, hb, hc, hd, k1, k2, k3, k4⟩
    · rintro ⟨q', hqq', a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩
      exact ⟨a, b, c, d, ha, hb, hc, hd,
        hqq'.trans h1, hqq'.trans h2, hqq'.trans h3, hqq'.trans h4⟩
  right q := by
    constructor
    · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩
      let m := max4 (a * c) (a * d) (b * c) (b * d)
      have hmq : m < q := max4_lt_iff.2 ⟨h1, h2, h3, h4⟩
      let q' := (m + q) / 2
      have hmq' : m < q' := by dsimp [q']; linarith
      obtain ⟨k1, k2, k3, k4⟩ := max4_lt_iff.1 hmq'
      exact ⟨q', by dsimp [q']; linarith, a, b, c, d, ha, hb, hc, hd, k1, k2, k3, k4⟩
    · rintro ⟨q', hq'q, a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩
      exact ⟨a, b, c, d, ha, hb, hc, hd,
        h1.trans hq'q, h2.trans hq'q, h3.trans hq'q, h4.trans hq'q⟩
  tight ε hε := by
    obtain ⟨a₀, b₀, ha₀, hb₀⟩ := cut_nonempty x
    obtain ⟨c₀, d₀, hc₀, hd₀⟩ := cut_nonempty y
    let M : ℚ := max |a₀| |b₀| + max |c₀| |d₀| + 1
    have hM : 0 < M := by
      have : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
      have : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
      dsimp [M]; linarith
    let δ : ℚ := ε / (6 * M)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨a, b, ha, hb, ha₀a, hbb₀, hba⟩ := tight_in_bracket ha₀ hb₀ hδ
    obtain ⟨c, d, hc, hd, hc₀c, hdd₀, hdc⟩ := tight_in_bracket hc₀ hd₀ hδ
    have hab : a < b := x.sep a b ha hb
    have hcd : c < d := y.sep c d hc hd
    have haM : |a| ≤ M := abs_le_of_mem_Icc ha₀a (hab.le.trans hbb₀)
      (by have : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |a₀| ≤ max |a₀| |b₀| := le_max_left _ _
          dsimp [M]; linarith)
      (by have : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |b₀| ≤ max |a₀| |b₀| := le_max_right _ _
          dsimp [M]; linarith)
    have hbM : |b| ≤ M := abs_le_of_mem_Icc (ha₀a.trans hab.le) hbb₀
      (by have : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |a₀| ≤ max |a₀| |b₀| := le_max_left _ _
          dsimp [M]; linarith)
      (by have : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |b₀| ≤ max |a₀| |b₀| := le_max_right _ _
          dsimp [M]; linarith)
    have hcM : |c| ≤ M := abs_le_of_mem_Icc hc₀c (hcd.le.trans hdd₀)
      (by have : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |c₀| ≤ max |c₀| |d₀| := le_max_left _ _
          dsimp [M]; linarith)
      (by have : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |d₀| ≤ max |c₀| |d₀| := le_max_right _ _
          dsimp [M]; linarith)
    have hdM : |d| ≤ M := abs_le_of_mem_Icc (hc₀c.trans hcd.le) hdd₀
      (by have : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |c₀| ≤ max |c₀| |d₀| := le_max_left _ _
          dsimp [M]; linarith)
      (by have : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
          have : |d₀| ≤ max |c₀| |d₀| := le_max_right _ _
          dsimp [M]; linarith)
    have hspan : max4 (a * c) (a * d) (b * c) (b * d) -
        min4 (a * c) (a * d) (b * c) (b * d) < ε / 3 := by
      have h := box_corners_close hab hcd hba hdc haM hbM hcM hdM hM
      have h2M : 2 * M * δ = ε / 3 := by
        dsimp [δ]
        field_simp [hM.ne']
        ring
      linarith
    let q₁ := min4 (a * c) (a * d) (b * c) (b * d) - ε / 3
    let q₂ := max4 (a * c) (a * d) (b * c) (b * d) + ε / 3
    have hq₁ : q₁ < min4 (a * c) (a * d) (b * c) (b * d) := by dsimp [q₁]; linarith
    have hq₂ : max4 (a * c) (a * d) (b * c) (b * d) < q₂ := by dsimp [q₂]; linarith
    obtain ⟨k1, k2, k3, k4⟩ := lt_min4_iff.1 hq₁
    obtain ⟨l1, l2, l3, l4⟩ := max4_lt_iff.1 hq₂
    exact ⟨q₁, q₂, ⟨a, b, c, d, ha, hb, hc, hd, k1, k2, k3, k4⟩,
      ⟨a, b, c, d, ha, hb, hc, hd, l1, l2, l3, l4⟩, by dsimp [q₁, q₂]; linarith⟩

private lemma directMul_embed_eq_scale (c : ℚ) (x : Cut) :
    directMul (embedCut c) x = scaleCut c x :=
  cut_ext_L fun q => by
    constructor
    · rintro ⟨a, b, u, v, ha, hb, hu, hv, h1, h2, h3, h4⟩
      change a < c at ha
      change c < b at hb
      have hcu : q < c * u := by
        have h := (lt_min (by linarith : q < u * a) (by linarith : q < u * b)).trans_le
          (linear_between ha.le hb.le).1
        linarith
      have hcv : q < c * v := by
        have h := (lt_min (by linarith : q < v * a) (by linarith : q < v * b)).trans_le
          (linear_between ha.le hb.le).1
        linarith
      exact ⟨u, v, hu, hv, hcu, hcv⟩
    · rintro ⟨u, v, hu, hv, hcu, hcv⟩
      let η : ℚ := (min (c * u) (c * v) - q) / 2
      have hη : 0 < η := by
        have := lt_min hcu hcv
        dsimp [η]; linarith
      let M : ℚ := max |u| |v| + 1
      have hM : 0 < M := by
        have : 0 ≤ max |u| |v| := le_trans (abs_nonneg _) (le_max_left _ _)
        dsimp [M]; linarith
      let δ : ℚ := η / M
      have hδ : 0 < δ := div_pos hη hM
      have hδu : δ * |u| < η := by
        have : |u| < M := by
          have : |u| ≤ max |u| |v| := le_max_left _ _
          dsimp [M]; linarith
        calc δ * |u| < δ * M := mul_lt_mul_of_pos_left this hδ
          _ = η := by dsimp [δ]; field_simp [hM.ne']
      have hδv : δ * |v| < η := by
        have : |v| < M := by
          have : |v| ≤ max |u| |v| := le_max_right _ _
          dsimp [M]; linarith
        calc δ * |v| < δ * M := mul_lt_mul_of_pos_left this hδ
          _ = η := by dsimp [δ]; field_simp [hM.ne']
      have hqcu : q + η < c * u := by
        have : min (c * u) (c * v) ≤ c * u := min_le_left _ _
        dsimp [η]; linarith
      have hqcv : q + η < c * v := by
        have : min (c * u) (c * v) ≤ c * v := min_le_right _ _
        dsimp [η]; linarith
      have hu_abs : -(δ * |u|) ≤ δ * u ∧ δ * u ≤ δ * |u| := by
        constructor
        · have := neg_abs_le u; nlinarith
        · have := le_abs_self u; nlinarith
      have hv_abs : -(δ * |v|) ≤ δ * v ∧ δ * v ≤ δ * |v| := by
        constructor
        · have := neg_abs_le v; nlinarith
        · have := le_abs_self v; nlinarith
      refine ⟨c - δ, c + δ, u, v, by change c - δ < c; linarith,
        by change c < c + δ; linarith, hu, hv, ?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma directMul_comm (x y : Cut) : directMul x y = directMul y x :=
  cut_ext_L fun q =>
    ⟨fun ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩ =>
      ⟨c, d, a, b, hc, hd, ha, hb, by linarith, by linarith, by linarith, by linarith⟩,
     fun ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3, h4⟩ =>
      ⟨c, d, a, b, hc, hd, ha, hb, by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma one_directMul (x : Cut) : directMul (embedCut 1) x = x := by
  rw [directMul_embed_eq_scale]
  apply cut_ext_L
  intro q
  constructor
  · rintro ⟨a, b, ha, hb, h1, h2⟩
    exact cut_L_mono (by linarith) ha
  · intro hq
    obtain ⟨a, hqa, ha⟩ := (x.left q).1 hq
    obtain ⟨_, b, _, hb⟩ := cut_nonempty x
    have hab := x.sep a b ha hb
    exact ⟨a, b, ha, hb, by linarith, by linarith⟩

private def TripleL (x y z : Cut) (q : ℚ) : Prop :=
  ∃ a b c d e f : ℚ, x.L a ∧ x.R b ∧ y.L c ∧ y.R d ∧ z.L e ∧ z.R f ∧
    q < a * c * e ∧ q < a * c * f ∧ q < a * d * e ∧ q < a * d * f ∧
    q < b * c * e ∧ q < b * c * f ∧ q < b * d * e ∧ q < b * d * f

private lemma directMul_assoc_left (x y z : Cut) (q : ℚ) :
    (directMul (directMul x y) z).L q ↔ TripleL x y z q := by
  constructor
  · rintro ⟨u, v, e, f, hu, hv, he, hf, h1, h2, h3, h4⟩
    obtain ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁, l1, l2, l3, l4⟩ := hu
    obtain ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂, r1, r2, r3, r4⟩ := hv
    let a := max a₁ a₂
    let b := min b₁ b₂
    let c := max c₁ c₂
    let d := min d₁ d₂
    have ha : x.L a := cut_L_max ha₁ ha₂
    have hb : x.R b := cut_R_min hb₁ hb₂
    have hc : y.L c := cut_L_max hc₁ hc₂
    have hd : y.R d := cut_R_min hd₁ hd₂
    have hab : a < b := x.sep a b ha hb
    have hcd : c < d := y.sep c d hc hd
    have hcorner : ∀ p₁ p₂ : ℚ, (p₁ = a ∨ p₁ = b) → (p₂ = c ∨ p₂ = d) →
        q < p₁ * p₂ * e ∧ q < p₁ * p₂ * f := by
      intro p₁ p₂ hp₁ hp₂
      have hp1_lo : a₁ ≤ p₁ := by
        rcases hp₁ with rfl | rfl
        · exact le_max_left _ _
        · exact (le_max_left a₁ a₂).trans hab.le
      have hp1_hi : p₁ ≤ b₁ := by
        rcases hp₁ with rfl | rfl
        · exact hab.le.trans (min_le_left _ _)
        · exact min_le_left _ _
      have hp1_lo2 : a₂ ≤ p₁ := by
        rcases hp₁ with rfl | rfl
        · exact le_max_right _ _
        · exact (le_max_right a₁ a₂).trans hab.le
      have hp1_hi2 : p₁ ≤ b₂ := by
        rcases hp₁ with rfl | rfl
        · exact hab.le.trans (min_le_right _ _)
        · exact min_le_right _ _
      have hp2_lo : c₁ ≤ p₂ := by
        rcases hp₂ with rfl | rfl
        · exact le_max_left _ _
        · exact (le_max_left c₁ c₂).trans hcd.le
      have hp2_hi : p₂ ≤ d₁ := by
        rcases hp₂ with rfl | rfl
        · exact hcd.le.trans (min_le_left _ _)
        · exact min_le_left _ _
      have hp2_lo2 : c₂ ≤ p₂ := by
        rcases hp₂ with rfl | rfl
        · exact le_max_right _ _
        · exact (le_max_right c₁ c₂).trans hcd.le
      have hp2_hi2 : p₂ ≤ d₂ := by
        rcases hp₂ with rfl | rfl
        · exact hcd.le.trans (min_le_right _ _)
        · exact min_le_right _ _
      have hup : u < p₁ * p₂ := bilinear_lower hp1_lo hp1_hi hp2_lo hp2_hi l1 l2 l3 l4
      have hpv : p₁ * p₂ < v := bilinear_upper hp1_lo2 hp1_hi2 hp2_lo2 hp2_hi2 r1 r2 r3 r4
      have hpe : q < p₁ * p₂ * e := by
        have h := (lt_min (by linarith : q < e * u) (by linarith : q < e * v)).trans_le
          (linear_between hup.le hpv.le).1
        linarith
      have hpf : q < p₁ * p₂ * f := by
        have h := (lt_min (by linarith : q < f * u) (by linarith : q < f * v)).trans_le
          (linear_between hup.le hpv.le).1
        linarith
      exact ⟨hpe, hpf⟩
    obtain ⟨k1, k2⟩ := hcorner a c (Or.inl rfl) (Or.inl rfl)
    obtain ⟨k3, k4⟩ := hcorner a d (Or.inl rfl) (Or.inr rfl)
    obtain ⟨k5, k6⟩ := hcorner b c (Or.inr rfl) (Or.inl rfl)
    obtain ⟨k7, k8⟩ := hcorner b d (Or.inr rfl) (Or.inr rfl)
    exact ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, k1, k2, k3, k4, k5, k6, k7, k8⟩
  · rintro ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, k1, k2, k3, k4, k5, k6, k7, k8⟩
    let m₁ := min4 (a * c) (a * d) (b * c) (b * d)
    let m₂ := max4 (a * c) (a * d) (b * c) (b * d)
    have hm_mem : ∀ m : ℚ, (m = a * c ∨ m = a * d ∨ m = b * c ∨ m = b * d) →
        q < m * e ∧ q < m * f := by
      rintro m (rfl | rfl | rfl | rfl)
      · exact ⟨k1, k2⟩
      · exact ⟨k3, k4⟩
      · exact ⟨k5, k6⟩
      · exact ⟨k7, k8⟩
    have hm1_mem : m₁ = a * c ∨ m₁ = a * d ∨ m₁ = b * c ∨ m₁ = b * d := by
      dsimp [m₁, min4]
      rcases min_choice (min (a * c) (a * d)) (min (b * c) (b * d)) with h | h <;> rw [h]
      · rcases min_choice (a * c) (a * d) with h' | h' <;> simp [h']
      · rcases min_choice (b * c) (b * d) with h' | h' <;> simp [h']
    have hm2_mem : m₂ = a * c ∨ m₂ = a * d ∨ m₂ = b * c ∨ m₂ = b * d := by
      dsimp [m₂, max4]
      rcases max_choice (max (a * c) (a * d)) (max (b * c) (b * d)) with h | h <;> rw [h]
      · rcases max_choice (a * c) (a * d) with h' | h' <;> simp [h']
      · rcases max_choice (b * c) (b * d) with h' | h' <;> simp [h']
    obtain ⟨hm1e, hm1f⟩ := hm_mem m₁ hm1_mem
    obtain ⟨hm2e, hm2f⟩ := hm_mem m₂ hm2_mem
    let η₁ : ℚ := (min4 (m₁ * e) (m₁ * f) (m₂ * e) (m₂ * f) - q) / 2
    have hη₁ : 0 < η₁ := by
      have : q < min4 (m₁ * e) (m₁ * f) (m₂ * e) (m₂ * f) :=
        lt_min4_iff.2 ⟨hm1e, hm1f, hm2e, hm2f⟩
      dsimp [η₁]; linarith
    let M : ℚ := max |e| |f| + 1
    have hM : 0 < M := by
      have : 0 ≤ max |e| |f| := le_trans (abs_nonneg _) (le_max_left _ _)
      dsimp [M]; linarith
    let η : ℚ := η₁ / M
    have hη : 0 < η := div_pos hη₁ hM
    have hηe : η * |e| < η₁ := by
      have : |e| < M := by
        have : |e| ≤ max |e| |f| := le_max_left _ _
        dsimp [M]; linarith
      calc η * |e| < η * M := mul_lt_mul_of_pos_left this hη
        _ = η₁ := by dsimp [η]; field_simp [hM.ne']
    have hηf : η * |f| < η₁ := by
      have : |f| < M := by
        have : |f| ≤ max |e| |f| := le_max_right _ _
        dsimp [M]; linarith
      calc η * |f| < η * M := mul_lt_mul_of_pos_left this hη
        _ = η₁ := by dsimp [η]; field_simp [hM.ne']
    have huL : (directMul x y).L (m₁ - η) := by
      have h : m₁ - η < min4 (a * c) (a * d) (b * c) (b * d) := by dsimp [m₁]; linarith
      obtain ⟨j1, j2, j3, j4⟩ := lt_min4_iff.1 h
      exact ⟨a, b, c, d, ha, hb, hc, hd, j1, j2, j3, j4⟩
    have hvR : (directMul x y).R (m₂ + η) := by
      have h : max4 (a * c) (a * d) (b * c) (b * d) < m₂ + η := by dsimp [m₂]; linarith
      obtain ⟨j1, j2, j3, j4⟩ := max4_lt_iff.1 h
      exact ⟨a, b, c, d, ha, hb, hc, hd, j1, j2, j3, j4⟩
    have hmin_le : q + η₁ < min4 (m₁ * e) (m₁ * f) (m₂ * e) (m₂ * f) := by
      have : q < min4 (m₁ * e) (m₁ * f) (m₂ * e) (m₂ * f) :=
        lt_min4_iff.2 ⟨hm1e, hm1f, hm2e, hm2f⟩
      dsimp [η₁]; linarith
    obtain ⟨g1, g2, g3, g4⟩ := lt_min4_iff.1 hmin_le
    have he_abs : -(η * |e|) ≤ η * e ∧ η * e ≤ η * |e| :=
      ⟨by have := neg_abs_le e; nlinarith, by have := le_abs_self e; nlinarith⟩
    have hf_abs : -(η * |f|) ≤ η * f ∧ η * f ≤ η * |f| :=
      ⟨by have := neg_abs_le f; nlinarith, by have := le_abs_self f; nlinarith⟩
    exact ⟨m₁ - η, m₂ + η, e, f, huL, hvR, he, hf,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma directMul_assoc (x y z : Cut) :
    directMul (directMul x y) z = directMul x (directMul y z) := by
  apply cut_ext_L
  intro q
  rw [directMul_comm x (directMul y z), directMul_assoc_left x y z,
    directMul_assoc_left y z x]
  constructor
  · rintro ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, k1, k2, k3, k4, k5, k6, k7, k8⟩
    exact ⟨c, d, e, f, a, b, hc, hd, he, hf, ha, hb,
      by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨c, d, e, f, a, b, hc, hd, he, hf, ha, hb, k1, k2, k3, k4, k5, k6, k7, k8⟩
    exact ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf,
      by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

private lemma directMul_left_distrib (x y z : Cut) :
    directMul x (addCut y z) = addCut (directMul x y) (directMul x z) :=
  cut_ext_L fun q => by
    constructor
    · rintro ⟨a₀, b₀, s, t, ha₀, hb₀, ⟨c₀, e₀, hc₀, he₀, rfl⟩, ⟨d₀, f₀, hd₀, hf₀, rfl⟩,
        h1, h2, h3, h4⟩
      let m₀ := min4 (a₀ * (c₀ + e₀)) (a₀ * (d₀ + f₀)) (b₀ * (c₀ + e₀)) (b₀ * (d₀ + f₀))
      have hqm₀ : q < m₀ := lt_min4_iff.2 ⟨h1, h2, h3, h4⟩
      let η : ℚ := (m₀ - q) / 4
      have hη : 0 < η := by dsimp [η]; linarith
      let M : ℚ := max |a₀| |b₀| + max |c₀| |d₀| + max |e₀| |f₀| + 1
      have hM : 0 < M := by
        have : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
        have : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
        have : 0 ≤ max |e₀| |f₀| := le_trans (abs_nonneg _) (le_max_left _ _)
        dsimp [M]; linarith
      let δ : ℚ := η / (2 * M)
      have hδ : 0 < δ := div_pos hη (by linarith)
      obtain ⟨a, b, ha, hb, ha₀a, hbb₀, hba⟩ := tight_in_bracket ha₀ hb₀ hδ
      obtain ⟨c, d, hc, hd, hc₀c, hdd₀, hdc⟩ := tight_in_bracket hc₀ hd₀ hδ
      obtain ⟨e, f, he, hf, he₀e, hff₀, hfe⟩ := tight_in_bracket he₀ hf₀ hδ
      have hab : a < b := x.sep a b ha hb
      have hcd : c < d := y.sep c d hc hd
      have hef : e < f := z.sep e f he hf
      have h0a : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg _) (le_max_left _ _)
      have h0c : 0 ≤ max |c₀| |d₀| := le_trans (abs_nonneg _) (le_max_left _ _)
      have h0e : 0 ≤ max |e₀| |f₀| := le_trans (abs_nonneg _) (le_max_left _ _)
      have haM : |a| ≤ M := abs_le_of_mem_Icc ha₀a (hab.le.trans hbb₀)
        (by have := le_max_left |a₀| |b₀|; dsimp [M]; linarith)
        (by have := le_max_right |a₀| |b₀|; dsimp [M]; linarith)
      have hbM : |b| ≤ M := abs_le_of_mem_Icc (ha₀a.trans hab.le) hbb₀
        (by have := le_max_left |a₀| |b₀|; dsimp [M]; linarith)
        (by have := le_max_right |a₀| |b₀|; dsimp [M]; linarith)
      have hcM : |c| ≤ M := abs_le_of_mem_Icc hc₀c (hcd.le.trans hdd₀)
        (by have := le_max_left |c₀| |d₀|; dsimp [M]; linarith)
        (by have := le_max_right |c₀| |d₀|; dsimp [M]; linarith)
      have hdM : |d| ≤ M := abs_le_of_mem_Icc (hc₀c.trans hcd.le) hdd₀
        (by have := le_max_left |c₀| |d₀|; dsimp [M]; linarith)
        (by have := le_max_right |c₀| |d₀|; dsimp [M]; linarith)
      have heM : |e| ≤ M := abs_le_of_mem_Icc he₀e (hef.le.trans hff₀)
        (by have := le_max_left |e₀| |f₀|; dsimp [M]; linarith)
        (by have := le_max_right |e₀| |f₀|; dsimp [M]; linarith)
      have hfM : |f| ≤ M := abs_le_of_mem_Icc (he₀e.trans hef.le) hff₀
        (by have := le_max_left |e₀| |f₀|; dsimp [M]; linarith)
        (by have := le_max_right |e₀| |f₀|; dsimp [M]; linarith)
      have h2Mδ : 2 * M * δ = η := by
        dsimp [δ]; field_simp [hM.ne']
      have hspan1 : max4 (a * c) (a * d) (b * c) (b * d) -
          min4 (a * c) (a * d) (b * c) (b * d) < η := by
        have := box_corners_close hab hcd hba hdc haM hbM hcM hdM hM
        linarith
      have hspan2 : max4 (a * e) (a * f) (b * e) (b * f) -
          min4 (a * e) (a * f) (b * e) (b * f) < η := by
        have := box_corners_close hab hef hba hfe haM hbM heM hfM hM
        linarith
      have hmid : m₀ - η / 2 < a * (c + e) := by
        have hm0' : m₀ - η / 2 < m₀ := by linarith
        obtain ⟨j1, j2, j3, j4⟩ := lt_min4_iff.1 hm0'
        exact bilinear_lower ha₀a (hab.le.trans hbb₀) (by linarith) (by linarith) j1 j2 j3 j4
      have hac_le : a * c ≤ max4 (a * c) (a * d) (b * c) (b * d) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hae_le : a * e ≤ max4 (a * e) (a * f) (b * e) (b * f) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      let r₁ := min4 (a * c) (a * d) (b * c) (b * d) - η / 2
      have hr₁_lt : r₁ < min4 (a * c) (a * d) (b * c) (b * d) := by dsimp [r₁]; linarith
      have hr₂_lt : q - r₁ < min4 (a * e) (a * f) (b * e) (b * f) := by
        dsimp [r₁, η] at *; linarith
      obtain ⟨u1, u2, u3, u4⟩ := lt_min4_iff.1 hr₁_lt
      obtain ⟨v1, v2, v3, v4⟩ := lt_min4_iff.1 hr₂_lt
      exact ⟨r₁, q - r₁, ⟨a, b, c, d, ha, hb, hc, hd, u1, u2, u3, u4⟩,
        ⟨a, b, e, f, ha, hb, he, hf, v1, v2, v3, v4⟩, by ring⟩
    · rintro ⟨r₁, r₂, ⟨a₁, b₁, c, d, ha₁, hb₁, hc, hd, l1, l2, l3, l4⟩,
        ⟨a₂, b₂, e, f, ha₂, hb₂, he, hf, k1, k2, k3, k4⟩, rfl⟩
      let a := max a₁ a₂
      let b := min b₁ b₂
      have ha : x.L a := cut_L_max ha₁ ha₂
      have hb : x.R b := cut_R_min hb₁ hb₂
      have hab : a < b := x.sep a b ha hb
      have h1a : a₁ ≤ a := le_max_left _ _
      have h1b : b ≤ b₁ := min_le_left _ _
      have h2a : a₂ ≤ a := le_max_right _ _
      have h2b : b ≤ b₂ := min_le_right _ _
      have hac : r₁ < a * c := by
        have h := (lt_min (by linarith : r₁ < c * a₁) (by linarith : r₁ < c * b₁)).trans_le
          (linear_between h1a (hab.le.trans h1b)).1
        linarith
      have had : r₁ < a * d := by
        have h := (lt_min (by linarith : r₁ < d * a₁) (by linarith : r₁ < d * b₁)).trans_le
          (linear_between h1a (hab.le.trans h1b)).1
        linarith
      have hbc : r₁ < b * c := by
        have h := (lt_min (by linarith : r₁ < c * a₁) (by linarith : r₁ < c * b₁)).trans_le
          (linear_between (h1a.trans hab.le) h1b).1
        linarith
      have hbd : r₁ < b * d := by
        have h := (lt_min (by linarith : r₁ < d * a₁) (by linarith : r₁ < d * b₁)).trans_le
          (linear_between (h1a.trans hab.le) h1b).1
        linarith
      have hae : r₂ < a * e := by
        have h := (lt_min (by linarith : r₂ < e * a₂) (by linarith : r₂ < e * b₂)).trans_le
          (linear_between h2a (hab.le.trans h2b)).1
        linarith
      have haf : r₂ < a * f := by
        have h := (lt_min (by linarith : r₂ < f * a₂) (by linarith : r₂ < f * b₂)).trans_le
          (linear_between h2a (hab.le.trans h2b)).1
        linarith
      have hbe : r₂ < b * e := by
        have h := (lt_min (by linarith : r₂ < e * a₂) (by linarith : r₂ < e * b₂)).trans_le
          (linear_between (h2a.trans hab.le) h2b).1
        linarith
      have hbf : r₂ < b * f := by
        have h := (lt_min (by linarith : r₂ < f * a₂) (by linarith : r₂ < f * b₂)).trans_le
          (linear_between (h2a.trans hab.le) h2b).1
        linarith
      exact ⟨a, b, c + e, d + f, ha, hb, ⟨c, e, hc, he, rfl⟩, ⟨d, f, hd, hf, rfl⟩,
        by linarith, by linarith, by linarith, by linarith⟩

private lemma embedCut_mul (a b : ℚ) : embedCut (a * b) = directMul (embedCut a) (embedCut b) := by
  rw [directMul_embed_eq_scale]
  apply cut_ext_L
  intro q
  constructor
  · intro hq
    change q < a * b at hq
    let δ : ℚ := (a * b - q) / (2 * (|a| + 1))
    have hden : (0 : ℚ) < 2 * (|a| + 1) := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.2 hq) hden
    have hδa : |a| * δ < (a * b - q) / 2 := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℚ) < 2)]
      nlinarith [abs_nonneg a]
    have ha_abs : -(|a| * δ) ≤ a * δ ∧ a * δ ≤ |a| * δ :=
      ⟨by have := neg_abs_le a; nlinarith, by have := le_abs_self a; nlinarith⟩
    refine ⟨b - δ, b + δ, by change b - δ < b; linarith, by change b < b + δ; linarith,
      by nlinarith, by nlinarith⟩
  · rintro ⟨u, v, hu, hv, h1, h2⟩
    change u < b at hu
    change b < v at hv
    change q < a * b
    exact (lt_min h1 h2).trans_le (linear_between hu.le hv.le).1

private lemma directMul_zero (x : Cut) : directMul x (embedCut 0) = embedCut 0 := by
  rw [directMul_comm, directMul_embed_eq_scale]
  apply cut_ext_L
  intro q
  constructor
  · rintro ⟨a, b, _, _, h1, _⟩
    change q < 0
    linarith
  · intro hq
    change q < 0 at hq
    obtain ⟨a, b, ha, hb⟩ := cut_nonempty x
    exact ⟨a, b, ha, hb, by linarith, by linarith⟩

private lemma directMul_neg_right (x y : Cut) :
    directMul x (negCut y) = negCut (directMul x y) := by
  have h1 : addCut (directMul x y) (directMul x (negCut y)) = embedCut 0 := by
    rw [← directMul_left_distrib, addCut_neg, directMul_zero]
  have h2 := congrArg (addCut (negCut (directMul x y))) h1
  rw [← addCut_assoc, negCut_add, zero_addCut, addCut_zero] at h2
  exact h2

private lemma directMul_neg_left (x y : Cut) :
    directMul (negCut x) y = negCut (directMul x y) := by
  rw [directMul_comm, directMul_neg_right, directMul_comm]

private lemma directMul_nonneg {x y : Cut} (hx : le (embedCut 0) x) (hy : le (embedCut 0) y) :
    le (embedCut 0) (directMul x y) := by
  intro q hq
  change q < 0 at hq
  obtain ⟨_, b₀, _, hb₀⟩ := cut_nonempty x
  obtain ⟨_, d₀, _, hd₀⟩ := cut_nonempty y
  have hR_pos : ∀ {z : Cut} {r : ℚ}, le (embedCut 0) z → z.R r → 0 < r := by
    intro z r hz hr
    by_contra h
    have hr0 : r ≤ 0 := not_lt.1 h
    obtain ⟨r', hr'r, hzr'⟩ := (z.right r).1 hr
    have hzl : z.L r' := hz r' (by change r' < 0; linarith)
    exact lt_irrefl r' (z.sep r' r' hzl hzr')
  have hb₀p : 0 < b₀ := hR_pos hx hb₀
  have hd₀p : 0 < d₀ := hR_pos hy hd₀
  let M : ℚ := b₀ + d₀ + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let δ : ℚ := min 1 ((-q) / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hδM : δ * M ≤ (-q) / 2 := by
    have h1 : δ ≤ (-q) / (2 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hM.le
    have h3 : (-q) / (2 * M) * M = (-q) / 2 := by field_simp [hM.ne']
    linarith
  obtain ⟨a, b, ha, hb, hba⟩ := x.tight δ hδ
  obtain ⟨c, d, hc, hd, hdc⟩ := y.tight δ hδ
  let b' := min b b₀
  let d' := min d d₀
  have hb' : x.R b' := cut_R_min hb hb₀
  have hd' : y.R d' := cut_R_min hd hd₀
  have hb'p : 0 < b' := hR_pos hx hb'
  have hd'p : 0 < d' := hR_pos hy hd'
  have hb'le : b' ≤ b₀ := min_le_right _ _
  have hd'le : d' ≤ d₀ := min_le_right _ _
  have hba' : b' - a < δ := by have : b' ≤ b := min_le_left _ _; linarith
  have hdc' : d' - c < δ := by have : d' ≤ d := min_le_left _ _; linarith
  have ha_gt : -δ < a := by linarith
  have hc_gt : -δ < c := by linarith
  have hab' : a < b' := x.sep a b' ha hb'
  have hcd' : c < d' := y.sep c d' hc hd'
  have hac : q < a * c := by
    rcases le_total 0 a with ha0 | ha0 <;> rcases le_total 0 c with hc0 | hc0
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  exact ⟨a, b', c, d', ha, hb', hc, hd', hac, by nlinarith, by nlinarith, by nlinarith⟩

private lemma pos_of_ne_zero_bracket {x : Cut} (hx : x ≠ embedCut 0) :
    ∃ a b : ℚ, x.L a ∧ x.R b ∧ 0 < a * b := by
  rcases cut_le_total (embedCut 0) x with h | h
  · have hlt : lt (embedCut 0) x := (cut_lt_iff _ _).2 ⟨h, fun h' => hx (cut_le_antisymm h' h)⟩
    obtain ⟨a, ha0, hxa⟩ := hlt
    change 0 < a at ha0
    obtain ⟨_, b, _, hxb⟩ := cut_nonempty x
    have hab := x.sep a b hxa hxb
    exact ⟨a, b, hxa, hxb, mul_pos ha0 (ha0.trans hab)⟩
  · have hlt : lt x (embedCut 0) := (cut_lt_iff _ _).2 ⟨h, fun h' => hx (cut_le_antisymm h h')⟩
    obtain ⟨b, hxb, hb0⟩ := hlt
    change b < 0 at hb0
    obtain ⟨a, _, hxa, _⟩ := cut_nonempty x
    have hab := x.sep a b hxa hxb
    exact ⟨a, b, hxa, hxb, mul_pos_of_neg_of_neg (hab.trans hb0) hb0⟩

private def invCut (x : Cut) (hx : ∃ a b : ℚ, x.L a ∧ x.R b ∧ 0 < a * b) : Cut where
  L q := ∃ a b : ℚ, x.L a ∧ x.R b ∧ 0 < a * b ∧ q < b⁻¹
  R q := ∃ a b : ℚ, x.L a ∧ x.R b ∧ 0 < a * b ∧ a⁻¹ < q
  sep q₁ q₂ := by
    rintro ⟨a₁, b₁, ha₁, hb₁, hab₁, h1⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, h2⟩
    have ha₂b₁ : a₂ < b₁ := x.sep a₂ b₁ ha₂ hb₁
    have hprod : 0 < a₂ * b₁ := by
      have ha₁b₂ : a₁ < b₂ := x.sep a₁ b₂ ha₁ hb₂
      have ha₁b₁ : a₁ < b₁ := x.sep a₁ b₁ ha₁ hb₁
      have ha₂b₂ : a₂ < b₂ := x.sep a₂ b₂ ha₂ hb₂
      rcases lt_trichotomy 0 a₁ with h | rfl | h
      · have hb₁p : 0 < b₁ := h.trans ha₁b₁
        have hb₂p : 0 < b₂ := h.trans ha₁b₂
        have ha₂p : 0 < a₂ := by nlinarith
        exact mul_pos ha₂p hb₁p
      · linarith [zero_mul b₁]
      · have hb₁n : b₁ < 0 := by nlinarith
        have ha₂n : a₂ < 0 := ha₂b₁.trans hb₁n
        exact mul_pos_of_neg_of_neg ha₂n hb₁n
    have hinv : b₁⁻¹ < a₂⁻¹ := by
      have ha₂ne : a₂ ≠ 0 := by intro h; simp [h] at hprod
      have hb₁ne : b₁ ≠ 0 := by intro h; simp [h] at hprod
      have hsub : a₂⁻¹ - b₁⁻¹ = (b₁ - a₂) / (a₂ * b₁) := by
        field_simp [ha₂ne, hb₁ne]
      have hpos : 0 < (b₁ - a₂) / (a₂ * b₁) := div_pos (sub_pos.2 ha₂b₁) hprod
      linarith
    linarith
  left q := by
    constructor
    · rintro ⟨a, b, ha, hb, hab, hq⟩
      exact ⟨(q + b⁻¹) / 2, by linarith, a, b, ha, hb, hab, by linarith⟩
    · rintro ⟨q', hqq', a, b, ha, hb, hab, hq'⟩
      exact ⟨a, b, ha, hb, hab, hqq'.trans hq'⟩
  right q := by
    constructor
    · rintro ⟨a, b, ha, hb, hab, hq⟩
      exact ⟨(a⁻¹ + q) / 2, by linarith, a, b, ha, hb, hab, by linarith⟩
    · rintro ⟨q', hq'q, a, b, ha, hb, hab, hq'⟩
      exact ⟨a, b, ha, hb, hab, hq'.trans hq'q⟩
  tight ε hε := by
    have ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hx
    have ha₀b₀ : a₀ < b₀ := x.sep a₀ b₀ ha₀ hb₀
    have ha₀ne : a₀ ≠ 0 := by intro h; simp [h] at hab₀
    have hb₀ne : b₀ ≠ 0 := by intro h; simp [h] at hab₀
    let m : ℚ := min |a₀| |b₀|
    have hm : 0 < m := lt_min (abs_pos.2 ha₀ne) (abs_pos.2 hb₀ne)
    let δ : ℚ := ε * (m * m) / 3
    have hδ : 0 < δ := by positivity
    obtain ⟨a, b, ha, hb, ha₀a, hbb₀, hba⟩ := tight_in_bracket ha₀ hb₀ hδ
    have hab : a < b := x.sep a b ha hb
    have hprod : m * m ≤ a * b := by
      rcases lt_trichotomy 0 a₀ with h | rfl | h
      · have hm_le : m ≤ a₀ := (min_le_left _ _).trans (by rw [abs_of_pos h])
        nlinarith
      · exact False.elim (ha₀ne rfl)
      · have hb₀n : b₀ < 0 := by nlinarith
        have hm_le : m ≤ -b₀ := (min_le_right _ _).trans (by rw [abs_of_neg hb₀n])
        nlinarith
    have habp : 0 < a * b := lt_of_lt_of_le (mul_pos hm hm) hprod
    have hane : a ≠ 0 := by intro h; simp [h] at habp
    have hbne : b ≠ 0 := by intro h; simp [h] at habp
    have hdiff : a⁻¹ - b⁻¹ < ε / 3 := by
      have hsub : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp [hane, hbne]
      rw [hsub, div_lt_iff₀ habp]
      have : ε / 3 * (m * m) ≤ ε / 3 * (a * b) :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      dsimp [δ] at hba
      linarith
    exact ⟨b⁻¹ - ε / 3, a⁻¹ + ε / 3, ⟨a, b, ha, hb, habp, by linarith⟩,
      ⟨a, b, ha, hb, habp, by linarith⟩, by linarith⟩

private lemma directMul_invCut (x : Cut) (hx : ∃ a b : ℚ, x.L a ∧ x.R b ∧ 0 < a * b) :
    directMul x (invCut x hx) = embedCut 1 := by
  apply cut_ext_L
  intro q
  constructor
  · rintro ⟨a₁, b₁, c, d, ha₁, hb₁, ⟨a₂, b₂, ha₂, hb₂, hab₂, hc⟩,
      ⟨a₃, b₃, ha₃, hb₃, hab₃, hd⟩, h1, h2, h3, h4⟩
    let u := max (max a₁ a₂) a₃
    let v := min (min b₁ b₂) b₃
    have hu : x.L u := cut_L_max (cut_L_max ha₁ ha₂) ha₃
    have hv : x.R v := cut_R_min (cut_R_min hb₁ hb₂) hb₃
    have huv : u < v := x.sep u v hu hv
    have hu_ge1 : a₁ ≤ u := (le_max_left _ _).trans (le_max_left _ _)
    have hu_ge2 : a₂ ≤ u := (le_max_right _ _).trans (le_max_left _ _)
    have hu_ge3 : a₃ ≤ u := le_max_right _ _
    have hv_le1 : v ≤ b₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hv_le2 : v ≤ b₂ := (min_le_left (min b₁ b₂) b₃).trans (min_le_right b₁ b₂)
    have hv_le3 : v ≤ b₃ := min_le_right _ _
    have huv_pos : 0 < u * b₂ := by
      have ha₂b₂ : a₂ < b₂ := x.sep a₂ b₂ ha₂ hb₂
      rcases lt_trichotomy 0 a₂ with h | rfl | h
      · exact mul_pos (h.trans_le hu_ge2) (h.trans ha₂b₂)
      · linarith [zero_mul b₂]
      · have hb₂n : b₂ < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg (huv.trans_le hv_le2 |>.trans hb₂n) hb₂n
    have hua₃_pos : 0 < a₃ * u := by
      have ha₃b₃ : a₃ < b₃ := x.sep a₃ b₃ ha₃ hb₃
      rcases lt_trichotomy 0 a₃ with h | rfl | h
      · exact mul_pos h (h.trans_le hu_ge3)
      · linarith [zero_mul b₃]
      · have hb₃n : b₃ < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg h (huv.trans_le hv_le3 |>.trans hb₃n)
    have hune : u ≠ 0 := by intro h; simp [h] at huv_pos
    have hb₂ne : b₂ ≠ 0 := by intro h; simp [h] at huv_pos
    have ha₃ne : a₃ ≠ 0 := by intro h; simp [h] at hua₃_pos
    have hb₂_le_u : b₂⁻¹ ≤ u⁻¹ := by
      have hsub : u⁻¹ - b₂⁻¹ = (b₂ - u) / (u * b₂) := by field_simp [hune, hb₂ne]
      have hge : 0 ≤ (b₂ - u) / (u * b₂) := div_nonneg (by linarith) huv_pos.le
      linarith
    have hu_le_a₃ : u⁻¹ ≤ a₃⁻¹ := by
      have hsub : a₃⁻¹ - u⁻¹ = (u - a₃) / (a₃ * u) := by field_simp [ha₃ne, hune]
      have hge : 0 ≤ (u - a₃) / (a₃ * u) := div_nonneg (by linarith) hua₃_pos.le
      linarith
    have hcu : c ≤ u⁻¹ := hc.le.trans hb₂_le_u
    have hud : u⁻¹ ≤ d := hu_le_a₃.trans hd.le
    have hres : q < u * u⁻¹ :=
      bilinear_lower hu_ge1 (huv.le.trans hv_le1) hcu hud h1 h2 h3 h4
    change q < 1
    rwa [mul_inv_cancel₀ hune] at hres
  · intro hq
    change q < 1 at hq
    have ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hx
    have ha₀b₀ : a₀ < b₀ := x.sep a₀ b₀ ha₀ hb₀
    have ha₀ne : a₀ ≠ 0 := by intro h; simp [h] at hab₀
    have hb₀ne : b₀ ≠ 0 := by intro h; simp [h] at hab₀
    let m : ℚ := min |a₀| |b₀|
    let M : ℚ := max |a₀| |b₀|
    have hm : 0 < m := lt_min (abs_pos.2 ha₀ne) (abs_pos.2 hb₀ne)
    have hM : 0 < M := lt_of_lt_of_le hm (le_trans (min_le_left _ _) (le_max_left _ _))
    let η : ℚ := (1 - q) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    let δ : ℚ := η * m / 2
    have hδ : 0 < δ := by positivity
    obtain ⟨a, b, ha, hb, ha₀a, hbb₀, hba⟩ := tight_in_bracket ha₀ hb₀ hδ
    have hab : a < b := x.sep a b ha hb
    have hm_le_a : m ≤ |a| := by
      rcases lt_trichotomy 0 a₀ with h | rfl | h
      · rw [abs_of_pos (h.trans_le ha₀a)]
        exact (min_le_left _ _).trans (by rw [abs_of_pos h]; exact ha₀a)
      · exact False.elim (ha₀ne rfl)
      · have hb₀n : b₀ < 0 := by nlinarith
        have han : a < 0 := hab.trans (hbb₀.trans_lt hb₀n)
        rw [abs_of_neg han]
        have : m ≤ -b₀ := (min_le_right _ _).trans (by rw [abs_of_neg hb₀n])
        linarith
    have hm_le_b : m ≤ |b| := by
      rcases lt_trichotomy 0 a₀ with h | rfl | h
      · rw [abs_of_pos (h.trans (ha₀a.trans_lt hab))]
        exact (min_le_left _ _).trans (by rw [abs_of_pos h]; linarith)
      · exact False.elim (ha₀ne rfl)
      · have hb₀n : b₀ < 0 := by nlinarith
        rw [abs_of_neg (hbb₀.trans_lt hb₀n)]
        have : m ≤ -b₀ := (min_le_right _ _).trans (by rw [abs_of_neg hb₀n])
        linarith
    have haM : |a| ≤ M := abs_le_of_mem_Icc ha₀a (hab.le.trans hbb₀)
      (le_max_left _ _) (le_max_right _ _)
    have hbM : |b| ≤ M := abs_le_of_mem_Icc (ha₀a.trans hab.le) hbb₀
      (le_max_left _ _) (le_max_right _ _)
    have hprod : 0 < a * b := by
      rcases lt_trichotomy 0 a₀ with h | rfl | h
      · exact mul_pos (h.trans_le ha₀a) (h.trans (ha₀a.trans_lt hab))
      · exact False.elim (ha₀ne rfl)
      · have hb₀n : b₀ < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg (hab.trans (hbb₀.trans_lt hb₀n)) (hbb₀.trans_lt hb₀n)
    have hane : a ≠ 0 := by intro h; simp [h] at hprod
    have hbne : b ≠ 0 := by intro h; simp [h] at hprod
    have hba_div_a : (b - a) / |a| < η / 2 := by
      rw [div_lt_iff₀ (abs_pos.2 hane)]
      have : η / 2 * m ≤ η / 2 * |a| := mul_le_mul_of_nonneg_left hm_le_a (by linarith)
      dsimp [δ] at hba
      linarith
    have hba_div_b : (b - a) / |b| < η / 2 := by
      rw [div_lt_iff₀ (abs_pos.2 hbne)]
      have : η / 2 * m ≤ η / 2 * |b| := mul_le_mul_of_nonneg_left hm_le_b (by linarith)
      dsimp [δ] at hba
      linarith
    let τ : ℚ := η / (4 * M)
    have hτ : 0 < τ := by positivity
    have hτa : |a| * τ ≤ η / 4 := by
      have : |a| * τ ≤ M * τ := mul_le_mul_of_nonneg_right haM hτ.le
      have hMt : M * τ = η / 4 := by dsimp [τ]; field_simp [hM.ne']
      linarith
    have hτb : |b| * τ ≤ η / 4 := by
      have : |b| * τ ≤ M * τ := mul_le_mul_of_nonneg_right hbM hτ.le
      have hMt : M * τ = η / 4 := by dsimp [τ]; field_simp [hM.ne']
      linarith
    have hab_inv : |a * b⁻¹ - 1| < η / 2 := by
      have h1 : a * b⁻¹ - 1 = -(b - a) / b := by field_simp [hbne]; ring
      rw [h1, abs_div, abs_neg, abs_of_pos (sub_pos.2 hab)]
      exact hba_div_b
    have hba_inv : |b * a⁻¹ - 1| < η / 2 := by
      have h1 : b * a⁻¹ - 1 = (b - a) / a := by field_simp [hane]
      rw [h1, abs_div, abs_of_pos (sub_pos.2 hab)]
      exact hba_div_a
    have hc : (invCut x hx).L (b⁻¹ - τ) := ⟨a, b, ha, hb, hprod, by linarith⟩
    have hd : (invCut x hx).R (a⁻¹ + τ) := ⟨a, b, ha, hb, hprod, by linarith⟩
    have ha_t : -(|a| * τ) ≤ a * τ ∧ a * τ ≤ |a| * τ :=
      ⟨by have := neg_abs_le a; nlinarith, by have := le_abs_self a; nlinarith⟩
    have hb_t : -(|b| * τ) ≤ b * τ ∧ b * τ ≤ |b| * τ :=
      ⟨by have := neg_abs_le b; nlinarith, by have := le_abs_self b; nlinarith⟩
    rw [abs_lt] at hab_inv hba_inv
    refine ⟨a, b, b⁻¹ - τ, a⁻¹ + τ, ha, hb, hc, hd, ?_, ?_, ?_, ?_⟩
    · have : a * (b⁻¹ - τ) = a * b⁻¹ - a * τ := by ring
      dsimp [η] at *; linarith
    · have : a * (a⁻¹ + τ) = 1 + a * τ := by rw [mul_add, mul_inv_cancel₀ hane]
      dsimp [η] at *; linarith
    · have : b * (b⁻¹ - τ) = 1 - b * τ := by rw [mul_sub, mul_inv_cancel₀ hbne]
      dsimp [η] at *; linarith
    · have : b * (a⁻¹ + τ) = b * a⁻¹ + b * τ := by ring
      dsimp [η] at *; linarith

private lemma lt_addCut_iff_lt_sub {x y z : Cut} :
    lt x (addCut y z) ↔ lt (addCut x (negCut z)) y := by
  have h1 : ∀ u v w : Cut, lt u v → lt (addCut u w) (addCut v w) := by
    intro u v w huv
    rw [cut_lt_iff] at huv ⊢
    refine ⟨addCut_le_addCut_right huv.1 w, fun h => huv.2 ?_⟩
    have h' := addCut_le_addCut_right h (negCut w)
    rw [addCut_assoc, addCut_assoc, addCut_neg, addCut_zero, addCut_zero] at h'
    exact h'
  constructor
  · intro h
    have h' := h1 _ _ (negCut z) h
    rwa [addCut_assoc, addCut_neg, addCut_zero] at h'
  · intro h
    have h' := h1 _ _ z h
    rwa [addCut_assoc, negCut_add, addCut_zero] at h'

private lemma directMul_pos_pos {u v : Cut}
    (hu : lt (embedCut 0) u) (hv : lt (embedCut 0) v) :
    lt (embedCut 0) (directMul u v) := by
  obtain ⟨a, ha0, hua⟩ := hu
  obtain ⟨c, hc0, hvc⟩ := hv
  change 0 < a at ha0
  change 0 < c at hc0
  obtain ⟨_, b, _, hub⟩ := cut_nonempty u
  obtain ⟨_, d, _, hvd⟩ := cut_nonempty v
  have hab := u.sep a b hua hub
  have hcd := v.sep c d hvc hvd
  refine (embed_lt_cut_iff 0 (directMul u v)).2 ?_
  exact ⟨a, b, c, d, hua, hub, hvc, hvd,
    mul_pos ha0 hc0, mul_pos ha0 (hc0.trans hcd),
    mul_pos (ha0.trans hab) hc0, mul_pos (ha0.trans hab) (hc0.trans hcd)⟩

private lemma lt_negCut_iff {u v : Cut} : lt (negCut u) (negCut v) ↔ lt v u := by
  constructor
  · rintro ⟨q, huq, hvq⟩
    exact ⟨-q, hvq, huq⟩
  · rintro ⟨q, hvq, huq⟩
    refine ⟨-q, ?_, ?_⟩
    · change u.L (- -q); simpa using huq
    · change v.R (- -q); simpa using hvq

private lemma negCut_addCut (u v : Cut) : negCut (addCut u v) = addCut (negCut u) (negCut v) := by
  have h1 : addCut (addCut u v) (addCut (negCut u) (negCut v)) = embedCut 0 := by
    calc addCut (addCut u v) (addCut (negCut u) (negCut v))
        = addCut (addCut u (negCut u)) (addCut v (negCut v)) := by
          rw [addCut_assoc, ← addCut_assoc v, addCut_comm v (negCut u),
            addCut_assoc (negCut u), ← addCut_assoc]
      _ = addCut (embedCut 0) (embedCut 0) := by rw [addCut_neg, addCut_neg]
      _ = embedCut 0 := zero_addCut _
  have h2 := congrArg (addCut (negCut (addCut u v))) h1
  rw [← addCut_assoc, negCut_add, zero_addCut, addCut_zero] at h2
  exact h2.symm

private lemma conwayOpt_diff (x y : Cut) (a b : ℚ) :
    addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b)) =
      directMul (addCut x (negCut (embedCut a))) (addCut y (negCut (embedCut b))) := by
  have hright_distrib : ∀ u v w : Cut,
      directMul (addCut u v) w = addCut (directMul u w) (directMul v w) := by
    intro u v w
    rw [directMul_comm, directMul_left_distrib, directMul_comm w u, directMul_comm w v]
  unfold ConwayOpt
  rw [← directMul_embed_eq_scale, ← directMul_embed_eq_scale, embedCut_mul]
  rw [negCut_addCut, negCut_addCut, negCut_neg]
  rw [hright_distrib, directMul_left_distrib, directMul_left_distrib]
  rw [directMul_neg_right, directMul_neg_left, directMul_neg_left, directMul_neg_right, negCut_neg]
  rw [directMul_comm (embedCut b) x]
  rw [addCut_assoc, addCut_assoc]
  congr 1
  rw [← addCut_assoc (negCut (directMul (embedCut a) y)),
    addCut_comm (negCut (directMul (embedCut a) y)) (negCut (directMul x (embedCut b))),
    addCut_assoc]

private lemma directMul_lt_of_lt {u v : Cut} {a b : ℚ}
    (hu0 : lt (embedCut 0) u) (hu : lt u (embedCut a))
    (hv0 : lt (embedCut 0) v) (hv : lt v (embedCut b)) :
    lt (directMul u v) (embedCut (a * b)) := by
  have hua : u.R a := (cut_lt_embed_iff u a).1 hu
  have hvb : v.R b := (cut_lt_embed_iff v b).1 hv
  obtain ⟨a', ha'0, hua'⟩ := hu0
  obtain ⟨c', hc'0, hvc'⟩ := hv0
  change 0 < a' at ha'0
  change 0 < c' at hc'0
  obtain ⟨a₁, ha₁a, hua₁⟩ := (u.right a).1 hua
  obtain ⟨b₁, hb₁b, hvb₁⟩ := (v.right b).1 hvb
  have ha'a₁ : a' < a₁ := u.sep a' a₁ hua' hua₁
  have hc'b₁ : c' < b₁ := v.sep c' b₁ hvc' hvb₁
  refine (cut_lt_embed_iff (directMul u v) (a * b)).2 ?_
  exact ⟨a', a₁, c', b₁, hua', hua₁, hvc', hvb₁,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma negCut_zero : negCut (embedCut 0) = embedCut 0 := by
  simpa using (embedCut_neg 0).symm

private lemma conwayMul_sections (x y : Cut) :
    HasSections (directMul x y)
      (ConwayMulL embedCut addCut negCut scaleCut x y)
      (ConwayMulR embedCut addCut negCut scaleCut x y) := by
  have hsub_pos_of_L : ∀ (z : Cut) (a : ℚ), z.L a → lt (embedCut 0) (addCut z (negCut (embedCut a))) := by
    intro z a ha
    have h1 : lt (embedCut a) z := (embed_lt_cut_iff a z).2 ha
    have h2 : lt (addCut (embedCut a) (negCut (embedCut a))) (addCut z (negCut (embedCut a))) := by
      rw [← lt_addCut_iff_lt_sub, addCut_assoc, negCut_add, addCut_zero]
      exact h1
    rwa [addCut_neg] at h2
  have hsub_neg_of_R : ∀ (z : Cut) (a : ℚ), z.R a → lt (addCut z (negCut (embedCut a))) (embedCut 0) := by
    intro z a ha
    rw [← lt_addCut_iff_lt_sub, zero_addCut]
    exact (cut_lt_embed_iff z a).2 ha
  have hsub_lt_eps : ∀ (z : Cut) (a b : ℚ), z.R b →
      lt (addCut z (negCut (embedCut a))) (embedCut (b - a)) := by
    intro z a b hb
    have h1 : lt z (embedCut b) := (cut_lt_embed_iff z b).2 hb
    have h2 : embedCut (b - a) = addCut (embedCut b) (negCut (embedCut a)) := by
      rw [sub_eq_add_neg, embedCut_add, embedCut_neg]
    rw [h2, ← lt_addCut_iff_lt_sub, addCut_assoc, negCut_add, addCut_zero]
    exact h1
  have hneg_sub_lt_eps : ∀ (z : Cut) (a b : ℚ), z.L a →
      lt (negCut (addCut z (negCut (embedCut b)))) (embedCut (b - a)) := by
    intro z a b ha
    have h1 : lt (embedCut a) z := (embed_lt_cut_iff a z).2 ha
    have h2 : embedCut (b - a) = addCut (embedCut b) (negCut (embedCut a)) := by
      rw [sub_eq_add_neg, embedCut_add, embedCut_neg]
    rw [negCut_addCut, negCut_neg, h2, addCut_comm (embedCut b) (negCut (embedCut a)),
      lt_addCut_iff_lt_sub, addCut_assoc, addCut_neg, addCut_zero]
    exact lt_negCut_iff.2 h1
  constructor
  · intro q
    constructor
    · intro hq
      obtain ⟨q', hqq', hq'⟩ := ((directMul x y).left q).1 hq
      have hε : 0 < q' - q := sub_pos.2 hqq'
      obtain ⟨a, a', ha, ha', haa'⟩ := x.tight 1 one_pos
      obtain ⟨b, b', hb, hb', hbb'⟩ := y.tight (q' - q) hε
      have hu0 := hsub_pos_of_L x a ha
      have hv0 := hsub_pos_of_L y b hb
      have hu1 : lt (addCut x (negCut (embedCut a))) (embedCut 1) := by
        have h1 := hsub_lt_eps x a a' ha'
        have h2 : lt (embedCut (a' - a)) (embedCut 1) :=
          ⟨(a' - a + 1) / 2, by change a' - a < _; linarith, by change _ < 1; linarith⟩
        exact (cut_lt_iff _ _).2 ⟨cut_le_trans ((cut_lt_iff _ _).1 h1).1 ((cut_lt_iff _ _).1 h2).1,
          fun h => ((cut_lt_iff _ _).1 h1).2 (cut_le_trans ((cut_lt_iff _ _).1 h2).1 h)⟩
      have hv1 : lt (addCut y (negCut (embedCut b))) (embedCut (q' - q)) := by
        have h1 := hsub_lt_eps y b b' hb'
        have h2 : lt (embedCut (b' - b)) (embedCut (q' - q)) :=
          ⟨(b' - b + (q' - q)) / 2, by change b' - b < _; linarith, by change _ < q' - q; linarith⟩
        exact (cut_lt_iff _ _).2 ⟨cut_le_trans ((cut_lt_iff _ _).1 h1).1 ((cut_lt_iff _ _).1 h2).1,
          fun h => ((cut_lt_iff _ _).1 h1).2 (cut_le_trans ((cut_lt_iff _ _).1 h2).1 h)⟩
      have hprod_lt : lt (addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b)))
          (embedCut (q' - q)) := by
        rw [conwayOpt_diff]
        simpa [one_mul] using directMul_lt_of_lt hu0 hu1 hv0 hv1
      have hxy_gt : lt (embedCut q') (directMul x y) := (embed_lt_cut_iff q' _).2 hq'
      have hopt_gt : lt (embedCut q) (ConwayOpt embedCut addCut negCut scaleCut x y a b) := by
        have h1 : lt (directMul x y)
            (addCut (embedCut (q' - q)) (ConwayOpt embedCut addCut negCut scaleCut x y a b)) :=
          lt_addCut_iff_lt_sub.2 hprod_lt
        have h2 : lt (embedCut q')
            (addCut (embedCut (q' - q)) (ConwayOpt embedCut addCut negCut scaleCut x y a b)) :=
          (cut_lt_iff _ _).2 ⟨cut_le_trans ((cut_lt_iff _ _).1 hxy_gt).1 ((cut_lt_iff _ _).1 h1).1,
            fun h => ((cut_lt_iff _ _).1 hxy_gt).2 (cut_le_trans ((cut_lt_iff _ _).1 h1).1 h)⟩
        have h3 : embedCut q' = addCut (embedCut q) (embedCut (q' - q)) := by
          rw [← embedCut_add]; congr 1; ring
        rw [h3, addCut_comm (embedCut (q' - q)), lt_addCut_iff_lt_sub, addCut_assoc,
          addCut_neg, addCut_zero] at h2
        exact h2
      exact ⟨a, b, Or.inl ⟨ha, hb⟩, (embed_lt_cut_iff q _).1 hopt_gt⟩
    · rintro ⟨a, b, (⟨ha, hb⟩ | ⟨ha, hb⟩), hopt⟩
      · have hpos : lt (embedCut 0)
            (addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b))) := by
          rw [conwayOpt_diff]
          exact directMul_pos_pos (hsub_pos_of_L x a ha) (hsub_pos_of_L y b hb)
        have hlt : lt (ConwayOpt embedCut addCut negCut scaleCut x y a b) (directMul x y) := by
          simpa [zero_addCut, negCut_neg] using lt_addCut_iff_lt_sub.1 hpos
        exact ((cut_lt_iff _ _).1 hlt).1 q hopt
      · have hpos : lt (embedCut 0)
            (addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b))) := by
          rw [conwayOpt_diff]
          have h1 : lt (embedCut 0) (negCut (addCut x (negCut (embedCut a)))) := by
            have := hsub_neg_of_R x a ha
            rw [← lt_negCut_iff, negCut_zero] at this
            exact this
          have h2 : lt (embedCut 0) (negCut (addCut y (negCut (embedCut b)))) := by
            have := hsub_neg_of_R y b hb
            rw [← lt_negCut_iff, negCut_zero] at this
            exact this
          have h3 := directMul_pos_pos h1 h2
          rwa [directMul_neg_left, directMul_neg_right, negCut_neg] at h3
        have hlt : lt (ConwayOpt embedCut addCut negCut scaleCut x y a b) (directMul x y) := by
          simpa [zero_addCut, negCut_neg] using lt_addCut_iff_lt_sub.1 hpos
        exact ((cut_lt_iff _ _).1 hlt).1 q hopt
  · intro q
    constructor
    · intro hq
      obtain ⟨q', hq'q, hq'⟩ := ((directMul x y).right q).1 hq
      have hε : 0 < q - q' := sub_pos.2 hq'q
      obtain ⟨a, a', ha, ha', haa'⟩ := x.tight 1 one_pos
      obtain ⟨b', b, hb', hb, hb'b⟩ := y.tight (q - q') hε
      have hu0 := hsub_pos_of_L x a ha
      have hv0 : lt (embedCut 0) (negCut (addCut y (negCut (embedCut b)))) := by
        have := hsub_neg_of_R y b hb
        rw [← lt_negCut_iff, negCut_zero] at this
        exact this
      have hu1 : lt (addCut x (negCut (embedCut a))) (embedCut 1) := by
        have h1 := hsub_lt_eps x a a' ha'
        have h2 : lt (embedCut (a' - a)) (embedCut 1) :=
          ⟨(a' - a + 1) / 2, by change a' - a < _; linarith, by change _ < 1; linarith⟩
        exact (cut_lt_iff _ _).2 ⟨cut_le_trans ((cut_lt_iff _ _).1 h1).1 ((cut_lt_iff _ _).1 h2).1,
          fun h => ((cut_lt_iff _ _).1 h1).2 (cut_le_trans ((cut_lt_iff _ _).1 h2).1 h)⟩
      have hv1 : lt (negCut (addCut y (negCut (embedCut b)))) (embedCut (q - q')) := by
        have h1 := hneg_sub_lt_eps y b' b hb'
        have h2 : lt (embedCut (b - b')) (embedCut (q - q')) :=
          ⟨(b - b' + (q - q')) / 2, by change b - b' < _; linarith, by change _ < q - q'; linarith⟩
        exact (cut_lt_iff _ _).2 ⟨cut_le_trans ((cut_lt_iff _ _).1 h1).1 ((cut_lt_iff _ _).1 h2).1,
          fun h => ((cut_lt_iff _ _).1 h1).2 (cut_le_trans ((cut_lt_iff _ _).1 h2).1 h)⟩
      have hprod_lt : lt (negCut (addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b))))
          (embedCut (q - q')) := by
        rw [conwayOpt_diff, ← directMul_neg_right]
        simpa [one_mul] using directMul_lt_of_lt hu0 hu1 hv0 hv1
      rw [negCut_addCut, negCut_neg, addCut_comm] at hprod_lt
      have hxy_lt : lt (directMul x y) (embedCut q') := (cut_lt_embed_iff _ q').2 hq'
      have h1 : lt (ConwayOpt embedCut addCut negCut scaleCut x y a b)
          (addCut (embedCut (q - q')) (directMul x y)) := lt_addCut_iff_lt_sub.2 hprod_lt
      have h2 : lt (addCut (embedCut (q - q')) (directMul x y))
          (addCut (embedCut (q - q')) (embedCut q')) := by
        rw [addCut_comm (embedCut (q - q')), addCut_comm (embedCut (q - q')),
          lt_addCut_iff_lt_sub, addCut_assoc, addCut_neg, addCut_zero]
        exact hxy_lt
      have h3 : addCut (embedCut (q - q')) (embedCut q') = embedCut q := by
        rw [← embedCut_add]; congr 1; ring
      rw [h3] at h2
      have hopt_lt : lt (ConwayOpt embedCut addCut negCut scaleCut x y a b) (embedCut q) :=
        (cut_lt_iff _ _).2 ⟨cut_le_trans ((cut_lt_iff _ _).1 h1).1 ((cut_lt_iff _ _).1 h2).1,
          fun h => ((cut_lt_iff _ _).1 h1).2 (cut_le_trans ((cut_lt_iff _ _).1 h2).1 h)⟩
      exact ⟨a, b, Or.inl ⟨ha, hb⟩, (cut_lt_embed_iff _ q).1 hopt_lt⟩
    · rintro ⟨a, b, (⟨ha, hb⟩ | ⟨ha, hb⟩), hopt⟩
      · have hneg : lt (addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b)))
            (embedCut 0) := by
          rw [conwayOpt_diff]
          have h1 := hsub_pos_of_L x a ha
          have h2 : lt (embedCut 0) (negCut (addCut y (negCut (embedCut b)))) := by
            have := hsub_neg_of_R y b hb
            rw [← lt_negCut_iff, negCut_zero] at this
            exact this
          have h3 := directMul_pos_pos h1 h2
          rw [directMul_neg_right, ← lt_negCut_iff, negCut_neg, negCut_zero] at h3
          exact h3
        have hlt : lt (directMul x y) (ConwayOpt embedCut addCut negCut scaleCut x y a b) := by
          have := lt_addCut_iff_lt_sub.2 hneg
          rwa [zero_addCut] at this
        exact cut_le_R ((cut_lt_iff _ _).1 hlt).1 hopt
      · have hneg : lt (addCut (directMul x y) (negCut (ConwayOpt embedCut addCut negCut scaleCut x y a b)))
            (embedCut 0) := by
          rw [conwayOpt_diff]
          have h1 : lt (embedCut 0) (negCut (addCut x (negCut (embedCut a)))) := by
            have := hsub_neg_of_R x a ha
            rw [← lt_negCut_iff, negCut_zero] at this
            exact this
          have h2 := hsub_pos_of_L y b hb
          have h3 := directMul_pos_pos h1 h2
          rw [directMul_neg_left, ← lt_negCut_iff, negCut_neg, negCut_zero] at h3
          exact h3
        have hlt : lt (directMul x y) (ConwayOpt embedCut addCut negCut scaleCut x y a b) := by
          have := lt_addCut_iff_lt_sub.2 hneg
          rwa [zero_addCut] at this
        exact cut_le_R ((cut_lt_iff _ _).1 hlt).1 hopt

private lemma dedekind_complete (S : Set Cut) (hne : S.Nonempty)
    (hbdd : ∃ u : Cut, ∀ x ∈ S, le x u) :
    ∃ s : Cut, (∀ x ∈ S, le x s) ∧ (∀ u : Cut, (∀ x ∈ S, le x u) → le s u) := by
  let SL : ℚ → Prop := fun q => ∃ x ∈ S, x.L q
  let SR : ℚ → Prop := fun q => ∃ r : ℚ, r < q ∧ ∀ x ∈ S, x.R r
  have hsep : ∀ a b, SL a → SR b → a < b := by
    rintro a b ⟨x, hxS, hxa⟩ ⟨r, hrb, hr⟩
    exact (x.sep a r hxa (hr x hxS)).trans hrb
  have hleft : ∀ a, SL a ↔ ∃ b, a < b ∧ SL b := by
    intro a
    constructor
    · rintro ⟨x, hxS, hxa⟩
      obtain ⟨b, hab, hxb⟩ := (x.left a).1 hxa
      exact ⟨b, hab, x, hxS, hxb⟩
    · rintro ⟨b, hab, x, hxS, hxb⟩
      exact ⟨x, hxS, cut_L_mono hab hxb⟩
  have hright : ∀ b, SR b ↔ ∃ a, a < b ∧ SR a := by
    intro b
    constructor
    · rintro ⟨r, hrb, hr⟩
      exact ⟨(r + b) / 2, by linarith, r, by linarith, hr⟩
    · rintro ⟨a, hab, r, hra, hr⟩
      exact ⟨r, hra.trans hab, hr⟩
  have htight : ∀ ε : ℚ, 0 < ε → ∃ a b, SL a ∧ SR b ∧ b - a < ε := by
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨u, hu⟩ := hbdd
    obtain ⟨a₀, _, ha₀, _⟩ := cut_nonempty x₀
    obtain ⟨_, b₀, _, hb₀⟩ := cut_nonempty u
    have hSL0 : SL a₀ := ⟨x₀, hx₀, ha₀⟩
    have hSR_top : ∀ x ∈ S, x.R (b₀ + 1) := by
      intro x hxS
      exact cut_le_R (hu x hxS) (cut_R_mono (by linarith) hb₀)
    have hSR2 : SR (b₀ + 2) := ⟨b₀ + 1, by linarith, hSR_top⟩
    let step : ℚ := ε / 3
    have hstep : 0 < step := by dsimp [step]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((b₀ + 2 - a₀) / step)
    have hN_gt : b₀ + 2 < a₀ + (N : ℚ) * step := by
      have h1 := (div_lt_iff₀ hstep).1 hN
      linarith
    have hnotN : ¬ SL (a₀ + (N : ℚ) * step) := by
      intro hSLN
      have := hsep (a₀ + (N : ℚ) * step) (b₀ + 2) hSLN hSR2
      linarith
    have hex : ∃ k : ℕ, ¬ SL (a₀ + (k : ℚ) * step) := ⟨N, hnotN⟩
    classical
    let k := Nat.find hex
    have hk_not : ¬ SL (a₀ + (k : ℚ) * step) := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0] at hk_not
      simp only [Nat.cast_zero, zero_mul, add_zero] at hk_not
      exact hk_not hSL0
    let m := k - 1
    have hkm : k = m + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hm_in : SL (a₀ + (m : ℚ) * step) := by
      by_contra h
      exact Nat.find_min hex (by omega : m < k) h
    let a := a₀ + (m : ℚ) * step
    have ha_not : ¬ SL (a + step) := by
      have : a + step = a₀ + (k : ℚ) * step := by
        dsimp [a]; rw [hkm]; push_cast; ring
      rwa [this]
    have hR_all : ∀ x ∈ S, x.R (a + 2 * step) := by
      intro x hxS
      obtain ⟨p, q, hxp, hxq, hqp⟩ := x.tight step hstep
      have hp_le : p ≤ a + step := by
        by_contra hgt
        exact ha_not ⟨x, hxS, cut_L_mono (not_le.1 hgt) hxp⟩
      exact cut_R_mono (by linarith) hxq
    refine ⟨a, a + 5 / 2 * step, hm_in, ⟨a + 2 * step, by linarith, hR_all⟩, ?_⟩
    dsimp [step]
    linarith
  let s : Cut := ⟨SL, SR, hsep, hleft, hright, htight⟩
  refine ⟨s, fun x hxS q hq => ⟨x, hxS, hq⟩, fun u hu q ⟨x, hxS, hxq⟩ => hu x hxS q hxq⟩

end OMA.P_mo_360524_c3

open OMA.S_mo_360524_c3 OMA.P_mo_360524_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_360524_c3.main := by
  refine ⟨embedCut, addCut, negCut, scaleCut, directMul,
    fun a z => hasSections_iff ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun x y z => hasSections_iff ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun x y z => hasSections_iff (conwayAdd_sections x y),
    fun x z => hasSections_iff ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun c x z => hasSections_iff ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    fun x y z => hasSections_iff (conwayMul_sections x y),
    fun x y z => hasSections_iff ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    directMul_embed_eq_scale,
    addCut_comm, addCut_assoc, zero_addCut, addCut_neg,
    directMul_comm, directMul_assoc, one_directMul, directMul_left_distrib,
    ?_,
    fun x hx => ⟨invCut x (pos_of_ne_zero_bracket hx), directMul_invCut x (pos_of_ne_zero_bracket hx)⟩,
    cut_le_refl, fun _ _ _ => cut_le_trans, fun _ _ => cut_le_antisymm, cut_le_total,
    cut_lt_iff, fun _ _ z h => addCut_le_addCut_right h z, fun _ _ => directMul_nonneg,
    embedCut_add, embedCut_mul, ?_,
    dedekind_complete⟩
  · intro h
    have h1 : (embedCut 1).L 0 := by change (0 : ℚ) < 1; norm_num
    rw [← h] at h1
    exact lt_irrefl (0 : ℚ) h1
  · intro a b
    constructor
    · rintro ⟨q, haq, hqb⟩
      exact haq.trans hqb
    · intro hab
      exact ⟨(a + b) / 2, by change a < _; linarith, by change _ < b; linarith⟩
