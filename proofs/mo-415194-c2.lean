import OMAStatements.S_mo_415194_c2
import Mathlib

namespace MO415194P

open Set Filter Topology OMA.S_mo_415194_c2

lemma rmem (K : Subfield ℝ) (q : ℚ) : (q : ℝ) ∈ K := SubfieldClass.ratCast_mem K q

lemma zmem (K : Subfield ℝ) (z : ℤ) : (z : ℝ) ∈ K := intCast_mem K z

lemma dmem (K : Subfield ℝ) (z : ℤ) (n : ℕ) : (z : ℝ) / 2 ^ n ∈ K := by
  have h : (z : ℝ) / 2 ^ n = (((z : ℚ) / 2 ^ n : ℚ) : ℝ) := by push_cast; ring
  rw [h]; exact rmem K _

lemma realizes_iff_top {A : Type} {R : A → ℝ → Prop} (hR : Presents R) (K : Subfield ℝ) :
    Realizes K R ↔ K = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc⟩ := hR.2 x
    obtain ⟨y, hyK, hy⟩ := h c
    have hxy : x = y := (hR.1 c).unique hc hy
    rw [hxy]; exact hyK
  · rintro rfl c
    obtain ⟨x, hx, -⟩ := hR.1 c
    exact ⟨x, Subfield.mem_top x, hx⟩

lemma floor_two_mul (y : ℝ) : ⌊2 * y⌋ = 2 * ⌊y⌋ ∨ ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 := by
  have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h2 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  have h3 : 2 * ⌊y⌋ ≤ ⌊2 * y⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  have h4 : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 := by
    rw [Int.floor_lt]; push_cast; linarith
  omega

noncomputable def dy (x : ℝ) (n : ℕ) : ℤ := ⌊(2:ℝ) ^ n * x⌋

lemma dy_succ (x : ℝ) (n : ℕ) : dy x (n+1) = 2 * dy x n ∨ dy x (n+1) = 2 * dy x n + 1 := by
  unfold dy
  have h : (2:ℝ) ^ (n+1) * x = 2 * ((2:ℝ) ^ n * x) := by ring
  rw [h]; exact floor_two_mul _

lemma dy_bounds (x : ℝ) (n : ℕ) :
    (dy x n : ℝ) / 2 ^ n ≤ x ∧ x ≤ ((dy x n : ℝ) + 1) / 2 ^ n := by
  unfold dy
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have h1 := Int.floor_le ((2:ℝ) ^ n * x)
  have h2 := Int.lt_floor_add_one ((2:ℝ) ^ n * x)
  constructor
  · rw [div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith

lemma inv_pow_le_one' (n : ℕ) : (1:ℝ) / 2 ^ n ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

lemma dy_near (x : ℝ) (n : ℕ) :
    x - 1 / 2 ^ n ≤ (dy x n : ℝ) / 2 ^ n ∧ (dy x n : ℝ) / 2 ^ n ≤ x := by
  obtain ⟨h1, h2⟩ := dy_bounds x n
  have : ((dy x n : ℝ) + 1) / 2 ^ n = (dy x n : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
  constructor <;> linarith

lemma dy_tendsto (x : ℝ) : Tendsto (fun n => (dy x n : ℝ) / 2 ^ n) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => x - ((1:ℝ)/2) ^ n) atTop (𝓝 x) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    simpa using (tendsto_const_nhds (x := x)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_)
    (fun n => (dy_near x n).2)
  show x - ((1:ℝ)/2) ^ n ≤ (dy x n : ℝ) / 2 ^ n
  rw [one_div_pow]
  exact (dy_near x n).1

lemma eq_of_le_inv_pow (x y : ℝ) (h : ∀ n : ℕ, |x - y| ≤ 1 / 2 ^ n) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x - y|)
  have h2 : (n:ℝ) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self
  have h3 := h n
  rw [le_div_iff₀ (by positivity)] at h3
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

lemma bisect_top : bisection ⊤ := by
  intro l r _ _ h0 hstep
  have hle : ∀ n, l n ≤ r n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rcases hstep n with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; linarith
      · rw [h1, h2]; linarith
  have hl : Monotone l := by
    apply monotone_nat_of_le_succ
    intro n
    rcases hstep n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [h1]; linarith [hle n]
  have hr : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    rcases hstep n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; linarith [hle n]
    · rw [h2]
  have hlr : ∀ m n, l m ≤ r n := fun m n =>
    (hl (le_max_left m n)).trans ((hle _).trans (hr (le_max_right m n)))
  have hbdd : BddAbove (range l) := ⟨r 0, by rintro _ ⟨m, rfl⟩; exact hlr m 0⟩
  exact ⟨⨆ n, l n, Subfield.mem_top _, fun n => ⟨le_ciSup hbdd n, ciSup_le fun m => hlr m n⟩⟩

lemma binary_interval (p : {p : ℕ → ℤ // ∀ n, p (n+1) = 2 * p n ∨ p (n+1) = 2 * p n + 1})
    (n : ℕ) :
    ((p.val (n+1) : ℝ) / 2^(n+1) = (p.val n : ℝ) / 2^n ∧
      ((p.val (n+1) : ℝ) + 1) / 2^(n+1) = ((p.val n : ℝ) / 2^n + ((p.val n : ℝ) + 1) / 2^n) / 2) ∨
    ((p.val (n+1) : ℝ) / 2^(n+1) = ((p.val n : ℝ) / 2^n + ((p.val n : ℝ) + 1) / 2^n) / 2 ∧
      ((p.val (n+1) : ℝ) + 1) / 2^(n+1) = ((p.val n : ℝ) + 1) / 2^n) := by
  rcases p.2 n with h | h
  · left; rw [h]; push_cast; constructor <;> ring
  · right; rw [h]; push_cast; constructor <;> ring

lemma presents_binary : Presents binaryValue := by
  refine ⟨fun p => ?_, fun x => ⟨⟨dy x, dy_succ x⟩, fun n => dy_bounds x n⟩⟩
  obtain ⟨x, -, hx⟩ := bisect_top (fun n => (p.val n : ℝ) / 2^n)
    (fun n => ((p.val n : ℝ) + 1) / 2^n)
    (Subfield.mem_top _) (Subfield.mem_top _) (by simp) (binary_interval p)
  refine ⟨x, hx, fun y hy => ?_⟩
  apply eq_of_le_inv_pow
  intro n
  have h1 : (p.val n : ℝ) / 2^n ≤ x ∧ x ≤ ((p.val n : ℝ) + 1) / 2^n := hx n
  have h2 := hy n
  have : ((p.val n : ℝ) + 1) / 2 ^ n = (p.val n : ℝ) / 2 ^ n + 1 / 2 ^ n := by ring
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma bisect_realizes (K : Subfield ℝ) (h : bisection K) : Realizes K binaryValue := by
  intro p
  have hr0 : ((p.val 0 : ℝ) + 1) / 2 ^ 0 ∈ K := by
    have := dmem K (p.val 0 + 1) 0
    push_cast at this; exact this
  obtain ⟨x, hxK, hx⟩ := h (fun n => (p.val n : ℝ) / 2^n) (fun n => ((p.val n : ℝ) + 1) / 2^n)
    (dmem K _ _) hr0 (by simp) (binary_interval p)
  exact ⟨x, hxK, hx⟩

noncomputable def dq (x : ℝ) (n : ℕ) : ℚ := (dy x n : ℚ) / 2 ^ n

lemma presents_cauchy : Presents cauchyValue := by
  refine ⟨fun u => ?_, fun x => ?_⟩
  · have hc : CauchySeq (fun n => (u.val n : ℝ)) :=
      Rat.uniformContinuous_coe_real.comp_cauchySeq u.2
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x, hx, fun y hy => tendsto_nhds_unique hy hx⟩
  · have hq : ∀ n, ((dq x n : ℚ) : ℝ) = (dy x n : ℝ) / 2 ^ n := by
      intro n; unfold dq; push_cast; ring
    have ht : Tendsto (fun n => ((dq x n : ℚ) : ℝ)) atTop (𝓝 x) := by
      simp only [hq]; exact dy_tendsto x
    have hcq : CauchySeq (dq x) := by
      have h1 : CauchySeq (fun n => ((dq x n : ℚ) : ℝ)) := ht.cauchySeq
      rw [Metric.cauchySeq_iff] at h1 ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h1 ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m hm n hn
      rw [Real.dist_eq] at this
      rw [Rat.dist_eq]; exact this
    exact ⟨⟨dq x, hcq⟩, ht⟩

lemma bw_top : bolzanoWeierstrass ⊤ := by
  rintro u - ⟨C, hC⟩
  have hb : Bornology.IsBounded (Metric.closedBall (0:ℝ) C) := Metric.isBounded_closedBall
  obtain ⟨a, -, φ, hφ, ht⟩ := tendsto_subseq_of_bounded hb (x := u) (fun n => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hC n)
  exact ⟨a, Subfield.mem_top a, φ, hφ, ht⟩

lemma bw_imp (K : Subfield ℝ) (h : bolzanoWeierstrass K) : K = ⊤ := by
  rw [eq_top_iff]
  intro x₀ _
  obtain ⟨x, hxK, φ, hφ, ht⟩ := h (fun n => (dy x₀ n : ℝ) / 2^n) (fun n => dmem K _ _)
    ⟨|x₀| + 1, fun n => by
      show |(dy x₀ n : ℝ) / 2^n| ≤ |x₀| + 1
      obtain ⟨h1, h2⟩ := dy_near x₀ n
      have h3 := inv_pow_le_one' n
      rw [abs_le]; constructor <;> linarith [neg_abs_le x₀, le_abs_self x₀]⟩
  have h2 : Tendsto ((fun n => (dy x₀ n : ℝ) / 2^n) ∘ φ) atTop (𝓝 x₀) :=
    (dy_tendsto x₀).comp hφ.tendsto_atTop
  have : x = x₀ := tendsto_nhds_unique ht h2
  rw [← this]; exact hxK

lemma presents_cut : Presents cutValue := by
  refine ⟨fun L => ?_, fun x => ?_⟩
  · obtain ⟨⟨q0, hq0⟩, hne, hlow, hmax⟩ := L.2
    obtain ⟨r0, hr0⟩ : ∃ r, r ∉ L.val := by
      by_contra h; push_neg at h; exact hne (Set.eq_univ_iff_forall.mpr h)
    have hlt : ∀ q ∈ L.val, q < r0 := by
      intro q hq
      by_contra h; push_neg at h
      exact hr0 (hlow h hq)
    set T : Set ℝ := (fun q : ℚ => (q : ℝ)) '' L.val with hT
    have hTne : T.Nonempty := ⟨q0, q0, hq0, rfl⟩
    have hTbdd : BddAbove T := ⟨r0, by rintro _ ⟨q, hq, rfl⟩; show (q:ℝ) ≤ r0; exact_mod_cast (hlt q hq).le⟩
    have hval : ∀ q : ℚ, q ∈ L.val ↔ (q : ℝ) < sSup T := by
      intro q
      constructor
      · intro hq
        obtain ⟨r, hr, hqr⟩ := hmax q hq
        have h1 : (r:ℝ) ≤ sSup T := le_csSup hTbdd ⟨r, hr, rfl⟩
        have h2 : (q:ℝ) < r := by exact_mod_cast hqr
        linarith
      · intro hq
        obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := exists_lt_of_lt_csSup hTne hq
        have hqr' : (q:ℝ) < r := hqr
        exact hlow (show q ≤ r by exact_mod_cast hqr'.le) hr
    refine ⟨sSup T, hval, fun y hy => ?_⟩
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have := (hy q).mp ((hval q).mpr hq2)
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have := (hval q).mp ((hy q).mpr hq2)
      linarith
  · refine ⟨⟨{q : ℚ | (q : ℝ) < x}, ?_, ?_, ?_, ?_⟩, fun q => Iff.rfl⟩
    · obtain ⟨q, hq⟩ := exists_rat_lt x
      exact ⟨q, hq⟩
    · intro h
      obtain ⟨q, hq⟩ := exists_rat_gt x
      rw [Set.eq_univ_iff_forall] at h
      have := h q
      simp only [Set.mem_setOf_eq] at this
      linarith
    · intro a b hba ha
      simp only [Set.mem_setOf_eq] at ha ⊢
      have : (b:ℝ) ≤ a := by exact_mod_cast hba
      linarith
    · intro q hq
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (q:ℝ) < x from hq)
      exact ⟨r, hr2, by exact_mod_cast hr1⟩

lemma ci_top : continuousInduction ⊤ := by
  intro a _ b _ hab P hPa h2 h3 y _ hay hyb
  by_contra hPy
  set S := {t : ℝ | a ≤ t ∧ t ≤ b ∧ ¬ P t} with hS
  have hSne : S.Nonempty := ⟨y, hay, hyb, hPy⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1⟩
  set c := sInf S with hc
  have hcy : c ≤ y := csInf_le hSbdd ⟨hay, hyb, hPy⟩
  have hac : a ≤ c := le_csInf hSne (fun t ht => ht.1)
  have hbelow : ∀ t, a ≤ t → t < c → P t := by
    intro t hat htc
    by_contra hPt
    have : c ≤ t := csInf_le hSbdd ⟨hat, by linarith, hPt⟩
    linarith
  have hPc : P c := by
    rcases eq_or_lt_of_le hac with h | h
    · rw [← h]; exact hPa
    · exact h2 c (Subfield.mem_top c) h (by linarith) (fun t _ hat htc => hbelow t hat htc)
  have hcb : c < b := by
    by_contra hcb
    push_neg at hcb
    have : y = c := by linarith
    rw [this] at hPy
    exact hPy hPc
  obtain ⟨z, _, hcz, hz⟩ := h3 c (Subfield.mem_top c) hac hcb hPc
  have : z ≤ c := le_csInf hSne (fun t ht => by
    by_contra hzt
    push_neg at hzt
    have hct : c ≤ t := csInf_le hSbdd ht
    exact ht.2.2 (hz t (Subfield.mem_top t) hct hzt.le))
  linarith

lemma ci_imp (K : Subfield ℝ) (h : continuousInduction K) : K = ⊤ := by
  rw [eq_top_iff]
  intro x₀ _
  by_contra hx₀
  have hne : ∀ x ∈ K, x ≠ x₀ := fun x hx hxe => hx₀ (hxe ▸ hx)
  have ha : (⌊x₀⌋ : ℝ) < x₀ := lt_of_le_of_ne (Int.floor_le x₀) (hne _ (zmem K _))
  have hb : x₀ < ((⌊x₀⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one x₀
  have key : ((⌊x₀⌋ + 1 : ℤ) : ℝ) < x₀ :=
    h (⌊x₀⌋ : ℝ) (zmem K _) ((⌊x₀⌋ + 1 : ℤ) : ℝ) (zmem K _) (by push_cast; linarith)
    (fun y => y < x₀) ha
    (fun x hxK hax hxb hbelow => by
      show x < x₀
      by_contra hx
      push_neg at hx
      have hlt : x₀ < x := lt_of_le_of_ne hx (fun e => hne x hxK e.symm)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have : (q:ℝ) < x₀ := hbelow q (rmem K q) (by linarith) hq2
      linarith)
    (fun x hxK _ _ hx => by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x₀ from hx)
      exact ⟨q, rmem K q, hq1, fun y _ _ hy => lt_of_le_of_lt hy hq2⟩)
    ((⌊x₀⌋ + 1 : ℤ) : ℝ) (zmem K _) (by push_cast; linarith) le_rfl
  linarith

lemma homog_mul (f : ℕ → ℝ) (D : ℝ) (hf : ∀ m n, |f (m+n) - f m - f n| ≤ D) :
    ∀ m n : ℕ, |f ((m+1) * n) - ((m:ℝ)+1) * f n| ≤ m * D := by
  intro m n
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hf ((m+1) * n) n
    have e : (m + 1 + 1) * n = (m+1) * n + n := by ring
    rw [e]
    push_cast
    rw [abs_le] at h ih ⊢
    constructor <;> linarith [h.1, h.2, ih.1, ih.2]

lemma homog_real (f : ℕ → ℝ) (D : ℝ) (hf : ∀ m n, |f (m+n) - f m - f n| ≤ D) :
    ∃ x : ℝ, ∀ n : ℕ, |f n - n * x| ≤ D := by
  have hf0 : |f 0| ≤ D := by
    have := hf 0 0
    rw [add_zero, sub_self, zero_sub, abs_neg] at this
    exact this
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hf0
  have hM := homog_mul f D hf
  have key : ∀ m n : ℕ, (f (m+1) - D) / ((m:ℝ)+1) ≤ (f (n+1) + D) / ((n:ℝ)+1) := by
    intro m n
    have h1 := hM n (m+1)
    have h2 := hM m (n+1)
    have e : (n+1) * (m+1) = (m+1) * (n+1) := by ring
    rw [e] at h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [abs_le] at h1 h2
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  set s := Set.range (fun m : ℕ => (f (m+1) - D) / ((m:ℝ)+1)) with hs
  have hbdd : BddAbove s := ⟨(f (0+1) + D) / (((0:ℕ):ℝ)+1), by
    rintro _ ⟨m, rfl⟩; exact key m 0⟩
  refine ⟨sSup s, fun n => ?_⟩
  rcases n with _ | n
  · simpa using hf0
  · have hlo : (f (n+1) - D) / ((n:ℝ)+1) ≤ sSup s := le_csSup hbdd ⟨n, rfl⟩
    have hhi : sSup s ≤ (f (n+1) + D) / ((n:ℝ)+1) :=
      csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨m, rfl⟩; exact key m n)
    have hp : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [div_le_iff₀ hp] at hlo
    rw [le_div_iff₀ hp] at hhi
    push_cast
    rw [abs_le]; constructor <;> nlinarith

lemma eud_extend (f : ℤ → ℤ) (D : ℝ) (hD : ∀ m n : ℤ, |(f (m+n) : ℝ) - f m - f n| ≤ D)
    (x : ℝ) (hx : ∀ k : ℕ, |(f k : ℝ) - k * x| ≤ D) : ∀ n : ℤ, |(f n : ℝ) - n * x| ≤ 3 * D := by
  have h00 := hD 0 0
  rw [add_zero] at h00
  have hDnn : 0 ≤ D := le_trans (abs_nonneg _) h00
  intro n
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have := hx k
    push_cast
    linarith
  · have h1 := hD k (-k)
    rw [add_neg_cancel] at h1
    have h2 := hx k
    rw [abs_le] at h00 h1 h2 ⊢
    push_cast
    constructor <;> linarith [h00.1, h00.2, h1.1, h1.2, h2.1, h2.2]

lemma eud_unique (x y : ℝ) (C : ℝ) (h : ∀ n : ℕ, |(n:ℝ) * (x - y)| ≤ C) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / |x - y|)
  have h1 := h n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma near3 (a b c x y z C : ℝ) (ha : |a - x| ≤ C) (hb : |b - y| ≤ C) (hc : |c - z| ≤ C)
    (hz : z = x + y) : |c - a - b| ≤ 3 * C := by
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

lemma floor_near (t : ℝ) : |(⌊t⌋ : ℝ) - t| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]

lemma presents_eudoxus : Presents eudoxusValue := by
  refine ⟨fun f => ?_, fun x => ?_⟩
  · obtain ⟨D, hD⟩ := f.2
    obtain ⟨x, hx⟩ := homog_real (fun n : ℕ => (f.val n : ℝ)) D (fun m n => by
      have := hD m n; push_cast; exact this)
    refine ⟨x, ⟨3 * D, eud_extend f.val D hD x hx⟩, fun y hy => ?_⟩
    obtain ⟨C, hC⟩ := hy
    apply eud_unique y x (C + 3 * D)
    intro n
    have h1 := hC n
    have h2 := eud_extend f.val D hD x hx n
    push_cast at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · refine ⟨⟨fun n => ⌊(n:ℝ) * x⌋, 3, fun m n => ?_⟩, 1, fun n => floor_near _⟩
    have h := near3 _ _ _ _ _ (((m+n:ℤ):ℝ) * x) 1 (floor_near ((m:ℝ) * x))
      (floor_near ((n:ℝ) * x)) (floor_near (((m+n:ℤ):ℝ) * x)) (by push_cast; ring)
    simpa using h

lemma homog_top : homogenization ⊤ := by
  intro f _ D hf
  obtain ⟨x, hx⟩ := homog_real f D hf
  exact ⟨x, Subfield.mem_top x, hx⟩

lemma homog_imp (K : Subfield ℝ) (h : homogenization K) : K = ⊤ := by
  rw [eq_top_iff]
  intro x₀ _
  obtain ⟨x, hxK, hx⟩ := h (fun n : ℕ => (⌊(n:ℝ) * x₀⌋ : ℝ)) (fun n => zmem K _) 3
    (fun m n => by
      have h := near3 _ _ _ _ _ (((m+n:ℕ):ℝ) * x₀) 1 (floor_near ((m:ℝ) * x₀))
        (floor_near ((n:ℝ) * x₀)) (floor_near (((m+n:ℕ):ℝ) * x₀)) (by push_cast; ring)
      simpa using h)
  have : x₀ = x := eud_unique x₀ x 4 (fun n => by
    have h1 : |(⌊(n:ℝ) * x₀⌋ : ℝ) - n * x| ≤ 3 := hx n
    have h2 := floor_near ((n:ℝ) * x₀)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2])
  rw [this]; exact hxK

lemma grid_imp (K : Subfield ℝ) (h : gridSupremum K) : K = ⊤ := by
  rw [eq_top_iff]
  intro x₀ _
  by_contra hx₀
  have hne : ∀ x ∈ K, x ≠ x₀ := fun x hx hxe => hx₀ (hxe ▸ hx)
  have ha : (⌊x₀⌋ : ℝ) < x₀ := lt_of_le_of_ne (Int.floor_le x₀) (hne _ (zmem K _))
  set S : Set ℝ := {y | y ∈ K ∧ y < x₀} with hS
  obtain ⟨g, ⟨x, hxK, -, hlub⟩, -⟩ := h S (fun y hy => hy.1) ⟨(⌊x₀⌋ : ℝ), ⟨zmem K _, ha⟩⟩
    ⟨x₀, fun y hy => hy.2.le⟩
  have hlub0 : IsLUB S x₀ := by
    refine ⟨fun y hy => hy.2.le, fun u hu => ?_⟩
    by_contra hux
    push_neg at hux
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hux
    have : (q:ℝ) ≤ u := hu (show (q:ℝ) ∈ S from ⟨rmem K q, hq2⟩)
    linarith
  exact hne x hxK (hlub.unique hlub0)

lemma grid_top : gridSupremum ⊤ := by
  intro S _ hne hbdd
  set x := sSup S with hx
  have hlub : IsLUB S x := isLUB_csSup hne hbdd
  have hTbdd : ∀ t : ℝ, 0 ≤ t → BddAbove ((fun y : ℝ => ⌊t * y⌋) '' S) := by
    intro t ht
    refine ⟨⌊t * x⌋, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    apply Int.floor_mono
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) ht
  have hTne : ∀ t : ℝ, ((fun y : ℝ => ⌊t * y⌋) '' S).Nonempty := fun t => hne.image _
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ → ℤ, ∀ n, g n =
      if 0 ≤ n then sSup ((fun y : ℝ => ⌊(n:ℝ) * y⌋) '' S) else ⌊(n:ℝ) * x⌋ :=
    ⟨_, fun n => rfl⟩
  have hg : ∀ n : ℤ, |(g n : ℝ) - n * x| ≤ 2 := by
    intro n
    by_cases hn : 0 ≤ n
    · have e : g n = sSup ((fun y : ℝ => ⌊(n:ℝ) * y⌋) '' S) := by rw [hgdef, if_pos hn]
      have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn
      have hup : g n ≤ ⌊(n:ℝ) * x⌋ := by
        rw [e]; apply csSup_le (hTne _); rintro _ ⟨y, hy, rfl⟩
        apply Int.floor_mono
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hn'
      have hlow : ⌊(n:ℝ) * x⌋ - 1 ≤ g n := by
        have hε : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
        obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne (show x - 1 / ((n:ℝ)+1) < x by linarith)
        have hyx : y ≤ x := le_csSup hbdd hyS
        have h3 : x - y < 1 / ((n:ℝ)+1) := by linarith
        rw [lt_div_iff₀ (by linarith)] at h3
        have h1 : (n:ℝ) * (x - y) < 1 := by nlinarith
        have h4 : ⌊(n:ℝ) * x⌋ - 1 ≤ ⌊(n:ℝ) * y⌋ := by
          rw [Int.le_floor]; push_cast
          have := Int.floor_le ((n:ℝ) * x)
          nlinarith
        rw [e]
        exact h4.trans (le_csSup (hTbdd _ hn') ⟨y, hyS, rfl⟩)
      have hup' : (g n : ℝ) ≤ ⌊(n:ℝ) * x⌋ := by exact_mod_cast hup
      have hlow' : (⌊(n:ℝ) * x⌋ : ℝ) - 1 ≤ g n := by exact_mod_cast hlow
      have h5 := Int.floor_le ((n:ℝ) * x)
      have h6 := Int.lt_floor_add_one ((n:ℝ) * x)
      rw [abs_le]; constructor <;> linarith
    · have e : g n = ⌊(n:ℝ) * x⌋ := by rw [hgdef, if_neg hn]
      rw [e]; exact (floor_near _).trans (by norm_num)
  refine ⟨⟨g, 6, fun m n => ?_⟩, ⟨x, Subfield.mem_top x, ⟨2, hg⟩, hlub⟩, fun n => ?_⟩
  · have := near3 _ _ _ _ _ (((m+n:ℤ):ℝ) * x) 2 (hg m) (hg n) (hg (m+n)) (by push_cast; ring)
    linarith
  · have hn : (0:ℤ) ≤ n := by positivity
    have e : g (n:ℤ) = sSup ((fun y : ℝ => ⌊(n:ℝ) * y⌋) '' S) := by
      rw [hgdef, if_pos hn]; simp only [Int.cast_natCast]
    show IsGreatest _ (g n)
    rw [e]
    exact ⟨Int.csSup_mem (hTne _) (hTbdd _ (Nat.cast_nonneg n)),
      fun _ hz => le_csSup (hTbdd _ (Nat.cast_nonneg n)) hz⟩

lemma ivt_top : intermediateValue ⊤ := by
  intro a _ b _ hab f hf _ ha hb
  rw [Subfield.coe_top, Set.inter_univ] at hf
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf ⟨ha, hb⟩
  exact ⟨x, Subfield.mem_top x, hx, hfx⟩

noncomputable def stepF (x₀ : ℝ) (y : ℝ) : ℝ := if y < x₀ then -1 else 1

lemma ivt_imp (K : Subfield ℝ) (h : intermediateValue K) : K = ⊤ := by
  rw [eq_top_iff]
  intro x₀ _
  by_contra hx₀
  have hne : ∀ x ∈ K, x ≠ x₀ := fun x hx hxe => hx₀ (hxe ▸ hx)
  have ha : (⌊x₀⌋ : ℝ) < x₀ := lt_of_le_of_ne (Int.floor_le x₀) (hne _ (zmem K _))
  have hb : x₀ < ((⌊x₀⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one x₀
  have hcont : ContinuousOn (stepF x₀)
      (Icc (⌊x₀⌋ : ℝ) ((⌊x₀⌋ + 1 : ℤ) : ℝ) ∩ (K : Set ℝ)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (hne x hx.2) with hlt | hgt
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (-1:ℝ)) x).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt)
          (fun y hy => by simp [stepF, show y < x₀ from hy]))
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x).congr
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt)
          (fun y hy => by simp [stepF, not_lt.mpr (le_of_lt (show x₀ < y from hy))]))
  have hmaps : MapsTo (stepF x₀) (Icc (⌊x₀⌋ : ℝ) ((⌊x₀⌋ + 1 : ℤ) : ℝ) ∩ (K : Set ℝ)) K := by
    intro y _
    by_cases hy : y < x₀
    · simp only [stepF, if_pos hy]; exact neg_mem (one_mem K)
    · simp only [stepF, if_neg hy]; exact one_mem K
  obtain ⟨x, _, _, hfx⟩ := h _ (zmem K _) _ (zmem K _) (by push_cast; linarith) (stepF x₀)
    hcont hmaps (by simp only [stepF, if_pos ha]; norm_num)
    (by simp only [stepF, if_neg (not_lt.mpr hb.le)]; norm_num)
  by_cases hx : x < x₀
  · simp only [stepF, if_pos hx] at hfx; norm_num at hfx
  · simp only [stepF, if_neg hx] at hfx; norm_num at hfx

end MO415194P

open MO415194P OMA.S_mo_415194_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_415194_c2.main := by
  refine ⟨presents_cauchy, presents_cut, presents_binary, presents_eudoxus, fun K => ?_⟩
  have hBW : bolzanoWeierstrass K ↔ K = ⊤ := ⟨bw_imp K, by rintro rfl; exact bw_top⟩
  have hCI : continuousInduction K ↔ K = ⊤ := ⟨ci_imp K, by rintro rfl; exact ci_top⟩
  have hBi : bisection K ↔ K = ⊤ :=
    ⟨fun h => (realizes_iff_top presents_binary K).mp (bisect_realizes K h),
      by rintro rfl; exact bisect_top⟩
  have hHo : homogenization K ↔ K = ⊤ := ⟨homog_imp K, by rintro rfl; exact homog_top⟩
  have hGr : gridSupremum K ↔ K = ⊤ := ⟨grid_imp K, by rintro rfl; exact grid_top⟩
  have hIV : intermediateValue K ↔ K = ⊤ := ⟨ivt_imp K, by rintro rfl; exact ivt_top⟩
  refine ⟨?_, ?_, ?_, ?_, fun A R hR => ?_⟩
  · rw [realizes_iff_top presents_cauchy K, hBW]
  · rw [realizes_iff_top presents_cut K, hCI]
  · rw [realizes_iff_top presents_binary K, hBi]
  · rw [realizes_iff_top presents_eudoxus K, hHo]
  · rw [realizes_iff_top hR K, hBW, hCI, hBi, hHo, hGr, hIV]
    exact List.tfae_of_forall (K = ⊤) _ (fun a ha => by simp at ha; rw [ha])
