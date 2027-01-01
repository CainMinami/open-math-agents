import OMAReductions.R_rock_salt_densest_packing_of_two_sphere_sizes_R1

-- Reduction rock-salt-densest-packing-of-two-sphere-sizes.R1.H3.R1 of step rock-salt-densest-packing-of-two-sphere-sizes.R1.H3
-- Credit: @bigdog69-lab
-- Parent by @derek1403: https://github.com/lefttosolve2/open-math-agents/pull/374030
-- Adapted the finite-net step from @longvvy's pure large-sphere proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5634b701bd30b02a9c1adf0b29d54a4628642323/proofs/rock-salt-densest-packing-of-two-sphere-sizes.R1.H1.lean

/-!
Two integer grid estimates suffice for the exact rock-salt bound.
For each positive n all coordinates range from 0 to n(n+8). Repeating
a grid at physical spacing 1/n with period n+10 in every direction
leaves a gap of at least 2 between centers from different copies.
H1 is the finite one-size Kepler inequality. It also controls any box
with at least as many large centers as small ones. H2 concerns only the
other composition range and uses integer comparisons even for contacts
between small balls. If L and S count large and small centers and
V = (n+10)^3, its conclusion is the squared form of
4 (L + (5 sqrt 2 - 7) S) ≤ (5 - 3 sqrt 2) V.

The proof rounds arbitrary centers after a small expansion and checks
the separation loss. Integrating over translated windows avoids any
stationarity hypothesis or boundary regularity of the packing.
-/

open OMA.S_rock_salt_densest_packing_of_two_sphere_sizes
open OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1
open MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1_H3_R1

/-- The one-size finite grid bound. Periodising with an empty margin
of total width 2 reduces this to the Kepler inequality for a periodic
packing. Squaring removes sqrt 2. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Finset (Fin 3 → ℤ),
    (∀ x ∈ A, ∀ i, 0 ≤ x i ∧ x i ≤ (n : ℤ) * (n + 8)) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      4 * (n : ℤ)^2 < ∑ i, (x i - y i)^2) →
    32 * (A.card : ℤ)^2 ≤ ((n : ℤ) + 10)^6

/-- The excess-small case, a finite integer inequality for each n.
A and C give the large and small centers respectively at mesh 1/n.
The last distance test squares only a nonnegative difference. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A C : Finset (Fin 3 → ℤ), A.card < C.card →
    (∀ x ∈ A, ∀ i, 0 ≤ x i ∧ x i ≤ (n : ℤ) * (n + 8)) →
    (∀ x ∈ C, ∀ i, 0 ≤ x i ∧ x i ≤ (n : ℤ) * (n + 8)) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      4 * (n : ℤ)^2 < ∑ i, (x i - y i)^2) →
    (∀ x ∈ A, ∀ y ∈ C, 2 * (n : ℤ)^2 < ∑ i, (x i - y i)^2) →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      let t := 12 * (n : ℤ)^2 - ∑ i, (x i - y i)^2
      t < 0 ∨ t^2 < 128 * (n : ℤ)^4) →
    let v := ((n : ℤ) + 10)^3
    2 * (3 * v + 20 * (C.card : ℤ))^2 ≤
      (5 * v + 28 * (C.card : ℤ) - 4 * (A.card : ℤ))^2

theorem small_lower : 3/8 < smallRadius := by
  unfold smallRadius
  have h : 11/8 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

theorem radius_range {P : Set (E3 × ℝ)} (hp : IsPacking P) {p} (h : p ∈ P) :
    3/8 < p.2 ∧ p.2 ≤ 1 := by
  rcases hp.1 _ h with h' | h'
  · rw [h']
    norm_num
  · rw [h']
    exact ⟨small_lower, smallRadius_bounds.2.le⟩

theorem cube_small : smallRadius^3 = 5 * Real.sqrt 2 - 7 := by
  unfold smallRadius
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 2 - 3) * h

theorem area_pos : 0 < 5 - 3 * Real.sqrt 2 := by
  have : Real.sqrt 2 < 5 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem large_majority {n a c : ℕ} (hc : c ≤ a)
    (h : 32 * (a : ℤ)^2 ≤ ((n : ℤ) + 10)^6) :
    4 * ((a : ℝ) + c * smallRadius^3) ≤
      (5 - 3 * Real.sqrt 2) * ((n : ℝ)+10)^3 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk : 4 * Real.sqrt 2 * a ≤ ((n : ℝ)+10)^3 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, hsq, ← pow_mul]
    have h' : 32 * (a : ℝ)^2 ≤ ((n : ℝ) + 10)^6 := by exact_mod_cast h
    norm_num
    exact h'
  have hc' : (c : ℝ) ≤ a := by exact_mod_cast hc
  calc
    _ ≤ 4 * ((a : ℝ) + a * smallRadius^3) := by
      have h0 := smallRadius_bounds.1
      gcongr
    _ = (5 - 3 * Real.sqrt 2) * (4 * Real.sqrt 2 * a) := by
      rw [cube_small]
      linear_combination 12 * (a : ℝ) * hsq
    _ ≤ _ := mul_le_mul_of_nonneg_left hk area_pos.le

theorem small_majority {n a c : ℕ} (hc : a < c)
    (h : 2 * (3 * ((n : ℤ)+10)^3 + 20 * (c : ℤ))^2 ≤
        (5 * ((n : ℤ)+10)^3 + 28 * (c : ℤ) - 4 * (a : ℤ))^2) :
    4 * ((a : ℝ) + c * smallRadius^3) ≤
      (5 - 3 * Real.sqrt 2) * ((n : ℝ)+10)^3 := by
  have hc' : (a : ℝ) < c := by exact_mod_cast hc
  have h0 : 0 ≤ 5 * ((n : ℝ)+10)^3 + 28 * (c : ℝ) - 4 * (a : ℝ) := by
    linarith [show (0:ℝ) ≤ a by positivity, show (0:ℝ) < ((n : ℝ)+10)^3 by positivity]
  have h1 : Real.sqrt 2 * (3 * ((n : ℝ)+10)^3 + 20 * (c : ℝ)) ≤
      5 * ((n : ℝ)+10)^3 + 28 * (c : ℝ) - 4 * (a : ℝ) := by
    rw [← sq_le_sq₀ (by positivity) h0, mul_pow, Real.sq_sqrt (by norm_num)]
    exact_mod_cast h
  rw [cube_small]
  linarith

theorem grid_move (n : ℕ) (y : E3) :
    ∃ F : E3 × ℝ → Fin 3 → ℤ,
    (∀ p : E3 × ℝ, (∀ i, 0 ≤ y i - p.1 i ∧ y i - p.1 i ≤ (n : ℝ)) →
      ∀ i, 0 ≤ F p i ∧ F p i ≤ (n : ℤ) * (n + 8)) ∧
    (∀ p q : E3 × ℝ, 3/8 < p.2 → 3/8 < q.2 →
      p.2 + q.2 ≤ dist p.1 q.1 →
      ((n : ℝ) * (p.2 + q.2))^2 < ((∑ i, (F p i - F q i)^2 : ℤ) : ℝ)) := by
  let G : E3 × ℝ → E3 := fun p => ((n : ℝ)+8) • (y - p.1)
  let F : E3 × ℝ → Fin 3 → ℤ := fun p i => ⌊G p i⌋
  let E : E3 × ℝ → E3 := fun p => WithLp.toLp 2 fun i => (F p i : ℝ)
  have err (p : E3 × ℝ) : dist (G p) (E p) ≤ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have bound (i : Fin 3) : dist (G p i) (E p i) ^ 2 ≤ 1 := by
      rw [Real.dist_eq, sq_abs]
      change (G p i - (⌊G p i⌋ : ℝ)) ^ 2 ≤ 1
      have a := Int.floor_le (G p i)
      have b := Int.lt_floor_add_one (G p i)
      nlinarith
    calc
      _ ≤ ∑ _i : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => bound i
      _ ≤ _ := by norm_num
  refine ⟨F, ?_, ?_⟩
  · intro p hp i
    change 0 ≤ ⌊G p i⌋ ∧ ⌊G p i⌋ ≤ _
    have eq : G p i = ((n : ℝ)+8) * (y i - p.1 i) := rfl
    rw [eq]
    constructor
    · apply Int.floor_nonneg.mpr
      exact mul_nonneg (by positivity) (hp i).1
    · have h : ((n : ℝ)+8) * (y i - p.1 i) ≤ (↑((n : ℤ) * (n+8)) : ℝ) := by
        push_cast
        rw [mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonneg_left (hp i).2 (by positivity)
      exact (Int.floor_mono h).trans_eq (Int.floor_intCast _)
  · intro p q hp hq hsep
    have deq : dist (G p) (G q) = ((n : ℝ)+8) * dist p.1 q.1 := by
      dsimp [G]
      rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
      congr 1
      rw [dist_eq_norm, dist_eq_norm, show y - p.1 - (y - q.1) = -(p.1 - q.1) by abel, norm_neg]
    have hd : (n : ℝ) * (p.2 + q.2) < dist (E p) (E q) := by
      have h := mul_le_mul_of_nonneg_left hsep (show 0 ≤ (n : ℝ)+8 by positivity)
      rw [← deq] at h
      linarith [dist_triangle (G p) (E p) (G q), dist_triangle (E p) (E q) (G q),
        err p, err q, dist_comm (E q) (G q)]
    have hpq : 0 < p.2 + q.2 := by linarith
    have hs := (sq_lt_sq₀ (mul_nonneg (Nat.cast_nonneg n) hpq.le) dist_nonneg).mpr hd
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hs
    simp only [Real.dist_eq, sq_abs] at hs
    push_cast
    exact hs

theorem large_gap {n : ℕ} {d : ℤ} (h : ((n : ℝ) * (1 + 1))^2 < d) :
    4 * (n : ℤ)^2 < d := by
  have h' : 4 * (n : ℝ)^2 < d := by linarith
  exact_mod_cast h'

theorem mixed_gap {n : ℕ} {d : ℤ} (h : ((n : ℝ) * (1 + smallRadius))^2 < d) :
    2 * (n : ℤ)^2 < d := by
  have hh : (1 + smallRadius)^2 = 2 := by
    rw [smallRadius, add_sub_cancel, Real.sq_sqrt (by norm_num)]
  rw [mul_pow, hh, mul_comm] at h
  exact_mod_cast h

theorem small_gap {n : ℕ} {d : ℤ}
    (h : ((n : ℝ) * (smallRadius + smallRadius))^2 < d) :
    12 * (n : ℤ)^2 - d < 0 ∨ (12 * (n : ℤ)^2 - d)^2 < 128 * (n : ℤ)^4 := by
  have hh : (smallRadius + smallRadius)^2 = 12 - 8 * Real.sqrt 2 := by
    unfold smallRadius
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [mul_pow, hh] at h
  by_cases h0 : 12 * (n : ℤ)^2 - d < 0
  · exact Or.inl h0
  right
  have h1 : 0 ≤ 12 * (n : ℝ)^2 - d := by exact_mod_cast le_of_not_gt h0
  have h2 : 12 * (n : ℝ)^2 - d < 8 * Real.sqrt 2 * n^2 := by linarith
  have h3 := (sq_lt_sq₀ h1 (by positivity)).mpr h2
  have he : (8 * Real.sqrt 2 * (n : ℝ)^2)^2 = 128 * (n : ℝ)^4 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [he] at h3
  exact_mod_cast h3

theorem cube_count (hK : H1) (hM : H2) {P : Set (E3 × ℝ)}
    (hp : IsPacking P) {n : ℕ} (hn : 0 < n) (y : E3) (t : Finset (E3 × ℝ))
    (ht : ∀ p ∈ t, p ∈ P)
    (hy : ∀ p ∈ t, ∀ i, 0 ≤ y i - p.1 i ∧ y i - p.1 i ≤ (n : ℝ)) :
    4 * (∑ p ∈ t, p.2^3) ≤ (5 - 3 * Real.sqrt 2) * ((n : ℝ)+10)^3 := by
  classical
  obtain ⟨F, hb, hd⟩ := grid_move n y
  have pair (p : E3 × ℝ) (h : p ∈ t) (q : E3 × ℝ) (k : q ∈ t) (hne : p ≠ q) :
      ((n : ℝ) * (p.2 + q.2))^2 < ((∑ i, (F p i - F q i)^2 : ℤ) : ℝ) :=
    hd p q (radius_range hp (ht p h)).1 (radius_range hp (ht q k)).1
      (hp.2 p (ht p h) q (ht q k) hne)
  have inj : Set.InjOn F (↑t : Set (E3 × ℝ)) := by
    intro p h q k eq
    by_contra ne
    have c := pair p h q k ne
    rw [eq] at c
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Int.cast_zero] at c
    exact (sq_nonneg _).not_gt c
  let big : E3 × ℝ → Prop := fun p => p.2 = 1
  let l := t.filter big
  let s := t.filter fun p => ¬ big p
  let A := l.image F
  let C := s.image F
  have lt' : l ⊆ t := Finset.filter_subset _ _
  have st' : s ⊆ t := Finset.filter_subset _ _
  have lb (p) (h : p ∈ l) : p.2 = 1 := (Finset.mem_filter.mp h).2
  have sb (p) (h : p ∈ s) : p.2 = smallRadius :=
    (hp.1 p (ht p (st' h))).resolve_left (Finset.mem_filter.mp h).2
  have sumEq : ∑ p ∈ t, p.2^3 = (A.card : ℝ) + C.card * smallRadius^3 := by
    have hl : A.card = l.card := Finset.card_image_of_injOn (inj.mono (by exact_mod_cast lt'))
    have hs : C.card = s.card := Finset.card_image_of_injOn (inj.mono (by exact_mod_cast st'))
    have ha : ∑ p ∈ l, p.2^3 = ∑ _p ∈ l, (1:ℝ) :=
      Finset.sum_congr rfl fun p h => by rw [lb p h, one_pow]
    have hc : ∑ p ∈ s, p.2^3 = ∑ _p ∈ s, smallRadius^3 :=
      Finset.sum_congr rfl fun p h => by rw [sb p h]
    have he : (∑ p ∈ l, p.2^3) + (∑ p ∈ s, p.2^3) = ∑ p ∈ t, p.2^3 :=
      Finset.sum_filter_add_sum_filter_not t big fun p => p.2^3
    rw [← he, ha, hc, hl, hs]
    simp
  rw [sumEq]
  have inside (u : Finset (E3 × ℝ)) (hu : u ⊆ t) :
      ∀ x ∈ u.image F, ∀ i, 0 ≤ x i ∧ x i ≤ (n : ℤ) * (n + 8) := by
    intro x hx
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    exact hb p (hy p (hu hp'))
  have ll : ∀ x ∈ A, ∀ z ∈ A, x ≠ z → 4 * (n : ℤ)^2 < ∑ i, (x i - z i)^2 := by
    intro x hx z hz hne
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp hz
    have a := pair p (lt' h) q (lt' k) (fun e => hne (congrArg F e))
    rw [lb p h, lb q k] at a
    exact large_gap a
  by_cases majority : C.card ≤ A.card
  · exact large_majority majority (hK n hn A (inside l lt') ll)
  have minority := lt_of_not_ge majority
  apply small_majority minority
  refine hM n hn A C minority (inside l lt') (inside s st') ll ?_ ?_
  · intro x hx z hz
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp hz
    have ne : p ≠ q := by
      intro eq
      subst q
      exact (Finset.mem_filter.mp k).2 (lb p h)
    have a := pair p (lt' h) q (st' k) ne
    rw [lb p h, sb q k] at a
    exact mixed_gap a
  · intro x hx z hz hne
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp hz
    have a := pair p (st' h) q (st' k) (fun e => hne (congrArg F e))
    rw [sb p h, sb q k] at a
    exact small_gap a

theorem windows (n : ℕ) :
    ∃ W : E3 → Set E3, (∀ p, MeasurableSet (W p)) ∧
      (∀ p, volume (W p) = ENNReal.ofReal ((n : ℝ)^3)) ∧
      (∀ p, ∀ y ∈ W p, (∀ i, 0 ≤ y i - p i ∧ y i - p i ≤ (n : ℝ)) ∧
        dist y p ≤ 3 * (n : ℝ)) := by
  let c : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 (n : ℝ))
  let q : Set E3 := WithLp.ofLp ⁻¹' c
  have hm : MeasurableSet c := by
    apply MeasurableSet.univ_pi
    exact fun _ => measurableSet_Icc
  have hp := PiLp.volume_preserving_ofLp (Fin 3)
  have mq : MeasurableSet q := hp.measurable hm
  have vq : volume q = ENNReal.ofReal ((n : ℝ)^3) := by
    rw [show q = WithLp.ofLp ⁻¹' c from rfl, hp.measure_preimage hm.nullMeasurableSet]
    dsimp only [c]
    rw [volume_pi_pi]
    simp [Real.volume_Icc, ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  refine ⟨fun p => (fun y => y-p) ⁻¹' q, ?_, ?_, ?_⟩
  · exact fun p => (measurePreserving_sub_right volume p).measurable mq
  · intro p
    exact ((measurePreserving_sub_right volume p).measure_preimage mq.nullMeasurableSet).trans vq
  · intro p y h
    have hc (i : Fin 3) : 0 ≤ y i-p i ∧ y i-p i ≤ (n : ℝ) :=
      (show (y-p).ofLp ∈ c from h) i (Set.mem_univ i)
    refine ⟨hc, ?_⟩
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : Fin 3, (n : ℝ)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.dist_eq, sq_abs]
        exact (sq_le_sq₀ (hc i).1 (Nat.cast_nonneg _)).mpr (hc i).2
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [sq_nonneg (n : ℝ)]

/-- Finitely many balls cover the part in a bounded observation window.
Adapted from the finite-net argument of @longvvy for the pure case.
We keep the radius as a coordinate and allow either species. -/
theorem finite_window {P : Set (E3 × ℝ)} (hp : IsPacking P)
    {R : ℝ} (hr : 0 < R) :
    ∃ t : Finset (E3 × ℝ), (∀ p ∈ t, p ∈ P) ∧ (∀ p ∈ t, dist p.1 0 ≤ R + 1) ∧
      ball (0 : E3) R ∩ (⋃ p ∈ P, closedBall p.1 p.2) ⊆
        ⋃ p ∈ t, closedBall p.1 p.2 := by
  classical
  let S := {p ∈ P | dist p.1 0 ≤ R + 1}
  have hb : S ⊆ closedBall (0 : E3 × ℝ) (R+1) := by
    intro p h
    have hh := radius_range hp h.1
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨h.2, ?_⟩
    change dist p.2 0 ≤ R + 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hh.1] : 0 ≤ p.2)]
    linarith [hh.2]
  obtain ⟨u, hu, hf, hnet⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall (0 : E3 × ℝ) (R+1)).totallyBounded.subset hb)
    (1/2) (by norm_num)
  refine ⟨hf.toFinset, fun _ h => (hu (hf.mem_toFinset.mp h)).1,
    fun _ h => (hu (hf.mem_toFinset.mp h)).2, ?_⟩
  intro x hx
  obtain ⟨p,h⟩ := Set.mem_iUnion.mp hx.2
  obtain ⟨hP,hx'⟩ := Set.mem_iUnion.mp h
  have d := mem_closedBall.mp hx'
  have ph : p ∈ S := by
    refine ⟨hP, ?_⟩
    linarith [dist_triangle p.1 x 0, dist_comm p.1 x, mem_ball.mp hx.1,
      (radius_range hp hP).2]
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hnet ph)
  obtain ⟨hq',hnear⟩ := Set.mem_iUnion.mp hq
  have he : p = q := by
    by_contra hne
    have hh := hp.2 p hP q (hu hq').1 hne
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hnear
    linarith [(radius_range hp hP).1, (radius_range hp (hu hq').1).1, hnear.1]
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
    ⟨hf.mem_toFinset.mpr (he.symm ▸ hq'), hx'⟩⟩

/-- Average the discrete bound over translates of a cube. Its position
may be arbitrary, so every center contributes exactly n³ times. -/
theorem average_count (hK : H1) (hM : H2) {P : Set (E3 × ℝ)} (hp : IsPacking P)
    {n : ℕ} (hn : 0 < n) {R : ℝ} (hr : 0 < R) (t : Finset (E3 × ℝ))
    (ht : ∀ p ∈ t, p ∈ P) (hR : ∀ p ∈ t, dist p.1 0 ≤ R+1) :
    (∑ p ∈ t, p.2^3) * (n : ℝ)^3 ≤
      ((5 - 3 * Real.sqrt 2) * ((n : ℝ)+10)^3 / 4) *
      ((R+1+3*n)^3 * (Real.pi * 4/3)) := by
  classical
  let C := (5 - 3 * Real.sqrt 2) * ((n : ℝ)+10)^3 / 4
  let r := R + 1 + 3*(n : ℝ)
  let B := closedBall (0 : E3) r
  have hC : 0 < C := by
    have ha := area_pos
    unfold C
    positivity
  have hrad : 0 < r := by unfold r; positivity
  have hvol : volume B = ENNReal.ofReal (r^3 * (Real.pi * 4/3)) := by
    rw [show B = closedBall (0 : E3) r from rfl, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hrad.le]
  have hnon (p : E3 × ℝ) (h : p ∈ t) : 0 ≤ p.2^3 := by
    have a := (radius_range hp (ht p h)).1
    exact pow_nonneg (by linarith) _
  obtain ⟨W, hm, hv, hw⟩ := windows n
  let f : E3 × ℝ → E3 → ℝ≥0∞ := fun p =>
    (W p.1).indicator (fun _ => ENNReal.ofReal (p.2^3))
  have mf (p : E3 × ℝ) : Measurable (f p) :=
    measurable_const.indicator (hm _)
  have hle : (fun y => ∑ p ∈ t, f p y) ≤
      B.indicator (fun _ => ENNReal.ofReal C) := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      let u := t.filter fun p => y ∈ W p.1
      have hu : u ⊆ t := Finset.filter_subset _ _
      have he : ∑ p ∈ t, f p y = ENNReal.ofReal (∑ p ∈ u, p.2^3) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun p h => hnon p (hu h))]
        simp only [u, Finset.sum_filter, f, Set.indicator]
      have hbound := cube_count hK hM hp hn y u (fun p h => ht p (hu h))
        (fun p h => (hw _ _ (Finset.mem_filter.mp h).2).1)
      exact he.le.trans (ENNReal.ofReal_le_ofReal (by unfold C; linarith))
    · rw [Set.indicator_of_notMem hy]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p h
      have hh : y ∉ W p.1 := by
        intro ha
        apply hy
        exact mem_closedBall.mpr ((dist_triangle y p.1 0).trans
          (by unfold r; linarith [(hw _ _ ha).2, hR p h]))
      exact Set.indicator_of_notMem hh _
  have h := lintegral_mono (μ := volume) hle
  rw [lintegral_finsetSum t (fun p _ => mf p),
    lintegral_indicator_const (show MeasurableSet B from measurableSet_closedBall), hvol] at h
  have hf (p : E3 × ℝ) :
      ∫⁻ y, f p y = ENNReal.ofReal (p.2^3) * ENNReal.ofReal ((n : ℝ)^3) := by
    unfold f
    rw [lintegral_indicator_const (hm _), hv]
  simp_rw [hf] at h
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hnon,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg hnon), ← ENNReal.ofReal_mul hC.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

theorem proportion_bound {a R N : ℝ} (hr : 0 < R) (hn : 0 < N)
    (h : a * N^3 ≤ ((5 - 3 * Real.sqrt 2) * (N+10)^3 / 4) *
      ((R+1+3*N)^3 * (Real.pi * 4/3))) :
    (a * (Real.pi * 4/3)) / (R^3 * (Real.pi * 4/3)) ≤
      ((5/3 - Real.sqrt 2)*Real.pi * (1 + 10/N)^3) * (1 + (1+3*N)/R)^3 := by
  calc
    _ = (a*N^3) / (R^3 * N^3) := by field_simp
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ R^3 * N^3)).trans ?_
      apply le_of_eq
      field_simp
      ring

theorem fraction (hK : H1) (hM : H2) {P : Set (E3 × ℝ)} (hp : IsPacking P)
    {n : ℕ} (hn : 0 < n) {R : ℝ} (hr : 0 < R) :
    volume (ball (0 : E3) R ∩ (⋃ p ∈ P, closedBall p.1 p.2)) /
      volume (ball (0 : E3) R) ≤
      ENNReal.ofReal (((5/3 - Real.sqrt 2)*Real.pi * (1 + 10/(n:ℝ))^3) *
        (1 + (1+3*(n:ℝ))/R)^3) := by
  obtain ⟨t, ht, hR, hc⟩ := finite_window hp hr
  have h := average_count hK hM hp hn hr t ht hR
  have v : volume (ball (0 : E3) R) = ENNReal.ofReal (R^3 * (Real.pi * 4/3)) := by
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr.le]
  have hnon (p : E3 × ℝ) (k : p ∈ t) : 0 ≤ p.2 :=
    le_trans (by norm_num) (radius_range hp (ht p k)).1.le
  have vm : (∑ p ∈ t, volume (closedBall p.1 p.2)) =
      ENNReal.ofReal ((∑ p ∈ t, p.2^3) * (Real.pi * 4/3)) := by
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun p k => pow_nonneg (hnon p k) _),
      ENNReal.ofReal_sum_of_nonneg (fun p k => pow_nonneg (hnon p k) _), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p k
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_pow (hnon p k)]
  have hu := (measure_mono (μ := volume) hc).trans
    (measure_biUnion_finset_le t (fun p => closedBall p.1 p.2))
  rw [vm] at hu
  refine (ENNReal.div_le_div_right hu _).trans ?_
  rw [v, ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (proportion_bound hr (by exact_mod_cast hn) h)

/-- First let the observation radius grow, keeping the grid fixed.
Then take the mesh to zero and the side length to infinity together. -/
theorem density_bound (hK : H1) (hM : H2)
    (P : Set (E3 × ℝ)) (hp : IsPacking P) :
    density (⋃ p ∈ P, closedBall p.1 p.2) ≤
      ENNReal.ofReal ((5/3 - Real.sqrt 2) * Real.pi) := by
  let b := (5/3 - Real.sqrt 2) * Real.pi
  have e : Tendsto (fun n : ℕ => 10/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => b * (1 + 10/(n : ℝ))^3) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add e).pow 3)
  apply ge_of_tendsto (ENNReal.tendsto_ofReal lim)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let c := b * (1 + 10/(n : ℝ))^3
  have e' : Tendsto (fun R : ℝ => (1+3*(n:ℝ))/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim' : Tendsto (fun R : ℝ => c * (1 + (1+3*(n:ℝ))/R)^3) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add e').pow 3)
  apply le_trans _ (ENNReal.tendsto_ofReal lim').limsup_eq.le
  unfold density
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  exact fraction hK hM hp hn hr

theorem main : H1 → H2 → OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1.H3 := by
  intro hK hM P hp _ _
  exact density_bound hK hM P hp

end OMA.R_rock_salt_densest_packing_of_two_sphere_sizes_R1_H3_R1
