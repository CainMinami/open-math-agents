import OMAStatements.S_mo_360481_c2
open Filter OMA.S_mo_360481_c2

namespace AGMProof

variable {x y : ℝ}

lemma advance {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    u ≤ Real.sqrt (u*v) ∧ Real.sqrt (u*v) ≤ (u+v)/2 ∧ (u+v)/2 ≤ v := by
  have hv := hu.trans h
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_, by linarith⟩
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_nonneg (u-v)]

lemma ordered (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ (step x y n).1 ∧ (step x y n).1 ≤ (step x y n).2 := by
  induction n with
  | zero => exact ⟨le_min hx hy, min_le_max⟩
  | succ n ih => exact ⟨Real.sqrt_nonneg _, (advance ih.1 ih.2).2.1⟩

lemma bounds (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (step x y n).1 ≤ agm x y ∧ agm x y ≤ (step x y n).2 := by
  have lo : Monotone (fun i => (step x y i).1) := by
    apply monotone_nat_of_le_succ
    intro i
    exact (advance (ordered hx hy i).1 (ordered hx hy i).2).1
  have hi : Antitone (fun i => (step x y i).2) := by
    apply antitone_nat_of_succ_le
    intro i
    exact (advance (ordered hx hy i).1 (ordered hx hy i).2).2.2
  have ub : ∀ t ∈ Set.range (fun i => (step x y i).1), t ≤ (step x y n).2 := by
    rintro _ ⟨i, rfl⟩
    rcases le_total i n with h|h
    · exact (lo h).trans (ordered hx hy n).2
    · exact (ordered hx hy i).2.trans (hi h)
  exact ⟨le_csSup ⟨_, ub⟩ (Set.mem_range_self n), csSup_le (Set.range_nonempty _) ub⟩

lemma basic (hx : 0 ≤ x) (h : x ≤ y) : x ≤ agm x y ∧ agm x y ≤ y := by
  simpa [step, min_eq_left h, max_eq_right h] using bounds hx (hx.trans h) 0

lemma frac {a d : ℕ} {H : ℝ} (hd : 0 < d) (ha : (a:ℝ) < H) :
    (a:ℝ) / d < H := by
  exact lt_of_le_of_lt (div_le_self (by positivity) (by exact_mod_cast hd)) ha

lemma err {H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ax : x < H) (ay : y < H) (n : ℕ) :
    |agm x y - (step x y n).1| ≤ H / 2^n := by
  rw [abs_of_nonneg (sub_nonneg.mpr (bounds hx hy n).1)]
  refine le_trans (sub_le_sub (bounds hx hy n).2 (le_refl _)) ?_
  induction n with
  | zero =>
    simp only [step, pow_zero, div_one]
    exact (sub_le_self _ (le_min hx hy)).trans (max_le ax.le ay.le)
  | succ n ih =>
    have h := (advance (ordered hx hy n).1 (ordered hx hy n).2).1
    rw [pow_succ, ← div_div]
    simp only [step]
    linarith

lemma search (H r ε : ℝ) :
    hit H r ε ↔ ∃ n a d c e : ℕ, allowed H a d c e ∧
      |r - (step (a / (d:ℝ)) (c / (e:ℝ)) n).1| + H / 2^n < ε := by
  have aux : ∀ a d c e : ℕ, allowed H a d c e → ∀ n : ℕ,
      |agm (a / (d:ℝ)) (c / (e:ℝ)) - (step (a / (d:ℝ)) (c / (e:ℝ)) n).1| ≤ H / 2^n := by
    rintro a d c e ⟨hd, he, ha, _, hc, _⟩ n
    exact err (by positivity) (by positivity) (frac hd ha) (frac he hc) n
  constructor
  · rintro ⟨a,d,c,e,h,hr⟩
    let m := agm (a / (d:ℝ)) (c / (e:ℝ))
    have ht : Tendsto (fun n : ℕ => H / 2^n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show 0 < (ε - |r-m|)/2 by
      change |r-m| < ε at hr
      linarith))).exists
    refine ⟨n,a,d,c,e,h,?_⟩
    apply lt_of_le_of_lt (add_le_add (abs_sub_le r m _) (le_refl _))
    dsimp [m] at *
    linarith [aux a d c e h n]
  · rintro ⟨n,a,d,c,e,h,hr⟩
    refine ⟨a,d,c,e,h,?_⟩
    have he := aux a d c e h n
    rw [abs_sub_comm] at he
    exact lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add (le_refl _) he)) hr

lemma size {f : ℝ → ℝ} (hf : growth f) (M : ℝ) :
    ∀ᶠ b in atTop, M < f b ∧ 2 * f b ≤ b := by
  obtain ⟨c,C,hc,hC,h⟩ := hf
  have ht := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
  filter_upwards [h, ht.eventually (eventually_gt_atTop M),
    Real.isLittleO_log_id_atTop.bound (show 0 < 1 / (2*C) by positivity),
    eventually_gt_atTop (0:ℝ)] with b hb hm hl hp
  refine ⟨lt_of_lt_of_le hm hb.1, ?_⟩
  simp only [Real.norm_eq_abs, id_eq, abs_of_pos hp] at hl
  have hlog := (le_abs_self (Real.log b)).trans hl
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hlog
  nlinarith [hb.2]

lemma cover {H r ε : ℝ} {D : ℕ} (hd : 0 < D) (hε : 2 < ε * D)
    (hD : (D:ℝ) < H) (hh : 4 < H) (hr : 0 ≤ r) (hs : r ≤ H / (2 * D)) :
    let k := ⌊r * D⌋₊
    allowed H (k+1) D (k+2) D ∧
    |r - agm ((k+1:ℕ) / (D:ℝ)) ((k+2:ℕ) / (D:ℝ))| < ε := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  rw [le_div_iff₀ (by positivity)] at hs
  have hl := Nat.floor_le (show 0 ≤ r * D by positivity)
  have hu := Nat.lt_floor_add_one (r * D)
  dsimp only
  push_cast
  constructor
  · refine ⟨hd,hd,?_,hD,?_,hD⟩ <;> push_cast <;> linarith
  · have ha := basic (show 0 ≤ ((⌊r * D⌋₊:ℝ)+1) / D by positivity)
      (div_le_div_of_nonneg_right (show (⌊r * D⌋₊:ℝ)+1 ≤ (⌊r * D⌋₊:ℝ)+2 by linarith) hp.le)
    have h1 := (lt_div_iff₀ hp).mpr hu
    have h2 : ((⌊r * D⌋₊:ℝ)+2) / D < r + ε := (div_lt_iff₀ hp).mpr (by linarith)
    rw [abs_of_neg (sub_neg.mpr (h1.trans_le ha.1))]
    linarith [ha.2]

lemma consecutive {H t : ℝ} (ht : 0 ≤ t) (hh : 0 < H) (h : H < 2*t) :
    |(2*t+1)/2 - agm t (t+1)| < 1 / (4*H) := by
  have hs : t ≤ t+1 := by linarith
  have ha := bounds ht (ht.trans hs) 1
  simp only [step, min_eq_left hs, max_eq_right hs] at ha
  let s := Real.sqrt (t*(t+1))
  have hlo : t ≤ s := (advance ht hs).1
  have heq : s^2 = t*(t+1) := Real.sq_sqrt (by positivity)
  have hm : agm t (t+1) ≤ (2*t+1)/2 := by linarith [ha.2]
  have he : (2*t+1)/2 - agm t (t+1) ≤ (2*t+1)/2 - s := by
    have : s ≤ agm t (t+1) := ha.1
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  apply lt_of_le_of_lt he
  rw [lt_div_iff₀ (by positivity)]
  have hd : 0 < (2*t+1)/2 - s := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ s - (2*t+1)/2 by linarith)
      (show 0 ≤ s + (2*t+1)/2 by linarith)]
  nlinarith [mul_pos hd (show 0 < (2*t+1)/2 + s - H by linarith)]

lemma separated {n a d : ℕ} {H : ℝ} (h : H < 2*(n:ℝ))
    (ha : allowed H a d a d) :
    (1:ℝ)/2 ≤ |↑(2*n+1 : ℕ) / (2:ℝ) - agm (a / (d:ℝ)) (a / (d:ℝ))| := by
  have hr := basic (show 0 ≤ (a:ℝ) / d by positivity) le_rfl
  rw [le_antisymm hr.2 hr.1]
  push_cast
  have hd := ha.1
  rcases eq_or_lt_of_le (show 1 ≤ d from hd) with he|he
  · subst d
    simp only [Nat.cast_one, div_one]
    rcases le_or_gt a n with hl|hl
    · have : (a:ℝ) ≤ n := by exact_mod_cast hl
      exact le_trans (by linarith) (le_abs_self _)
    · have : (n:ℝ)+1 ≤ a := by exact_mod_cast hl
      exact le_trans (by linarith) (neg_le_abs _)
  · have hd2 : (2:ℝ) ≤ d := by exact_mod_cast he
    have hl : (a:ℝ) / d ≤ n := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [ha.2.2.1, Nat.cast_nonneg (α := ℝ) n]
    exact le_trans (by linarith) (le_abs_self _)

end AGMProof
open AGMProof

theorem OMA.solution : type_of% @OMA.S_mo_360481_c2.main := by
  intro f hf
  refine ⟨?_, ?_, ?_⟩
  · intro b ε p q _ _ _ _ _ _
    exact search _ _ _
  · intro ε hε
    obtain ⟨D,hD⟩ := exists_nat_gt (2 / ε)
    have hd : 0 < D := by exact_mod_cast (lt_trans (by positivity) hD : (0:ℝ) < D)
    rw [div_lt_iff₀ hε, mul_comm] at hD
    refine ⟨D,hd,?_⟩
    filter_upwards [size hf (max D 4)] with b hb
    intro p q _ _ _ _
    dsimp only
    intro hs
    exact cover hd hD (lt_of_le_of_lt (le_max_left _ _) hb.1)
      (lt_of_le_of_lt (le_max_right _ _) hb.1) (by positivity) hs
  · filter_upwards [size hf 8] with b hb
    obtain ⟨hh,hu⟩ := hb
    have hp : 0 < f b := by linarith
    have hl := Nat.floor_le hp.le
    have hr := Nat.lt_floor_add_one (f b)
    have hm : 2 ≤ ⌊f b⌋₊ := by
      exact_mod_cast (show (2:ℝ) ≤ ⌊f b⌋₊ by linarith)
    let n := ⌊f b⌋₊ - 2
    have hn : (n:ℝ) = (⌊f b⌋₊:ℝ) - 2 := by
      simp [n, Nat.cast_sub hm]
    have h : f b < 2*(n:ℝ) := by linarith
    refine ⟨n, ?_, ?_, ?_, by linarith, ?_, ?_, fun a d => separated h⟩
    · exact_mod_cast (show (0:ℝ) < n by linarith)
    · push_cast
      linarith
    · push_cast
      linarith
    · refine ⟨by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> linarith
    · push_cast
      exact consecutive (by positivity) hp h
