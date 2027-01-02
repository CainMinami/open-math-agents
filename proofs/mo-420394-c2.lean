import OMAStatements.S_mo_420394_c2

open OMA.S_mo_420394_c2 Filter Topology

namespace Separation

abbrev V := Fin 3 → ℝ

def line (b t s : ℝ) : Set V :=
  {x | x 1 = b + t * x 0 ∧ x 2 = s * t * x 0}

noncomputable def pt (b t s r : ℝ) : V := ![r, b + t * r, s * t * r]

lemma onLine (b t s r : ℝ) : pt b t s r ∈ line b t s := ⟨rfl, rfl⟩

lemma closedLine (b t s : ℝ) : IsClosed (line b t s) := by
  change IsClosed ({x : V | x 1 = b + t * x 0} ∩ {x : V | x 2 = s * t * x 0})
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

lemma convexLine (b t s : ℝ) : Convex ℝ (line b t s) := by
  rintro x ⟨h, k⟩ y ⟨l, m⟩ a c _ _ hac
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, l]
    linear_combination b * hac
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, k, m]
    ring

lemma separateLines (t s : ℝ) (hs : s ≠ 0) :
    Disjoint (line 0 0 0) (line 1 t s) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨h, k⟩ := hx
  obtain ⟨l, m⟩ := hy
  simp only [zero_mul, add_zero] at h k
  rw [mul_assoc, k, eq_comm] at m
  linarith [ (mul_eq_zero.mp m).resolve_left hs ]

noncomputable def foot (b s : ℝ) (q : Query 3) (t : ℝ) : ℝ :=
  ((q.2 0 : ℝ) + t * ((q.2 1 : ℝ) - b) + s * t * (q.2 2 : ℝ)) /
    (1 + t ^ 2 + (s * t) ^ 2)

noncomputable def proj (b s : ℝ) (q : Query 3) (t : ℝ) : V :=
  pt b t s (foot b s q t)

lemma contProj (b s : ℝ) (q : Query 3) (i : Fin 3) :
    Continuous (fun t => proj b s q t i) := by
  have hf : Continuous (foot b s q) := by
    unfold foot
    fun_prop (disch := intros; positivity)
  fin_cases i <;> simp [proj, pt] <;> fun_prop

lemma projection (b s : ℝ) (q : Query 3) (t : ℝ) (y : V) (hy : y ∈ line b t s) :
    dotProduct ((fun i => (q.2 i : ℝ)) - proj b s q t) (y - proj b s q t) ≤ 0 := by
  have he : foot b s q t * (1 + t ^ 2 + (s * t) ^ 2) =
      (q.2 0 : ℝ) + t * ((q.2 1 : ℝ) - b) + s * t * (q.2 2 : ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨hy1, hy2⟩ := hy
  apply le_of_eq
  simp [dotProduct, Fin.sum_univ_three, proj, pt, hy1, hy2]
  linear_combination (foot b s q t - y 0) * he

def answer (b : ℚ) (q : Query 3) : Fin 3 → ℚ := ![q.2 0, b, 0]

def base (b : ℚ) : Oracle 3 := fun q => some (answer b q)

def Good (b s t : ℝ) (q : Query 3) (p : Fin 3 → ℚ) : Prop :=
  ∀ i, |(p i : ℝ) - proj b s q t i| < 1 / ((q.1 : ℝ) + 1)

lemma goodZero (b : ℚ) (s : ℝ) (q : Query 3) : Good b s 0 q (answer b q) := by
  intro i
  fin_cases i <;> simp [answer, proj, pt, foot] <;> positivity

lemma represents (b s t : ℝ) (w : Query 3 → Fin 3 → ℚ)
    (hw : ∀ q, Good b s t q (w q)) :
    Presents (fun q => some (w q)) (line b t s) := by
  intro q
  exact ⟨proj b s q t, onLine _ _ _ _, projection b s q t, hw q⟩

lemma presentsBase (b : ℚ) : Presents (base b) (line b 0 0) :=
  represents b 0 0 _ (goodZero b 0)

lemma nearby (s : ℝ) (S : Finset (Query 3)) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ v : Oracle 3, Presents v (line 1 t s) ∧
      ∀ q ∈ S, v q = base 1 q := by
  have stable : ∀ᶠ t : ℝ in 𝓝 0, ∀ q ∈ S, Good 1 s t q (answer 1 q) := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro q _
    apply eventually_all.mpr
    intro i
    have h := goodZero 1 s q i
    rw [Rat.cast_one] at h
    exact (isOpen_lt (continuous_const.sub (contProj 1 s q i)).abs
      continuous_const).mem_nhds h
  have right : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hs⟩ := (right.and (stable.filter_mono nhdsWithin_le_nhds)).exists
  have approx : ∀ q : Query 3, ∃ p, Good 1 s t q p := by
    intro q
    have h : ∀ i, ∃ r : ℚ, |(r : ℝ) - proj 1 s q t i| < 1 / ((q.1 : ℝ) + 1) := by
      intro i
      let x := proj 1 s q t i
      let e := 1 / ((q.1 : ℝ) + 1)
      have he : 0 < e := by unfold e; positivity
      obtain ⟨r, ha, hb⟩ := exists_rat_btwn (show x - e < x + e by linarith)
      exact ⟨r, abs_lt.mpr ⟨by change -e < (r : ℝ) - x; linarith,
        by change (r : ℝ) - x < e; linarith⟩⟩
    choose p hp using h
    exact ⟨p, hp⟩
  choose p hp using approx
  let w := fun q => if q ∈ S then answer 1 q else p q
  refine ⟨t, ht.ne', fun q => some (w q), represents 1 s t w ?_, ?_⟩
  · intro q
    unfold w
    split
    · exact hs q ‹_›
    · exact hp q
  · intro q hq
    simp [w, hq, base]

def Separates (a : V) (t s : ℝ) : Prop :=
  ∀ c ∈ line 0 0 0, ∀ d ∈ line 1 t s, dotProduct a d ≤ dotProduct a c

lemma firstZero {a : V} {t s : ℝ} (h : Separates a t s) : a 0 = 0 := by
  by_contra hn
  have hi := h _ (onLine 0 0 0 ((a 1 - 1) / a 0)) _ (onLine 1 t s 0)
  simp [dotProduct, Fin.sum_univ_three, pt, mul_div_cancel₀ _ hn] at hi
  linarith

lemma slopeZero {a : V} {t s : ℝ} (ht : t ≠ 0) (h : Separates a t s) :
    a 1 + s * a 2 = 0 := by
  by_contra hn
  let r := (1 - a 1) / (t * (a 1 + s * a 2))
  have he : r * (t * (a 1 + s * a 2)) = 1 - a 1 :=
    div_mul_cancel₀ _ (mul_ne_zero ht hn)
  have hi := h _ (onLine 0 0 0 0) _ (onLine 1 t s r)
  simp [dotProduct, Fin.sum_univ_three, pt, firstZero h] at hi
  linarith

end Separation

open Separation

/- The two lines are the first coordinate axis and (r, 1 + tr, str).
At t = 0 both signs s give the same input. For t ≠ 0, orthogonality to
both directions forces a₁ + s a₂ = 0. Every finite piece of the input
at zero can be preserved on either branch, forcing both equations. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420394_c2.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 3 (by decide)
  have disj : Disjoint (line 0 0 0) (line 1 0 0) := by
    simpa [line] using separateLines 0 1 one_ne_zero
  have hbase : InstanceData (base 0) (base 1) (line 0 0 0) (line 1 0 0) :=
    ⟨closedLine _ _ _, closedLine _ _ _, convexLine _ _ _, convexLine _ _ _, disj,
      by simpa using presentsBase 0, by simpa using presentsBase 1⟩
  obtain ⟨⟨hne, hsep⟩, hcont⟩ := hF _ _ _ _ hbase
  let a := F (base 0) (base 1)
  have h0 : a 0 = 0 := firstZero (t := 0) (s := 0) hsep
  have branch : ∀ s : ℝ, s ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ z : V, z 1 + s * z 2 = 0 ∧ ∀ i, |z i - a i| < ε := by
    intro s hs ε he
    obtain ⟨S, hS⟩ := hcont ε he
    obtain ⟨t, ht, v, hv, heq⟩ := nearby s S
    have inst : InstanceData (base 0) v (line 0 0 0) (line 1 t s) :=
      ⟨closedLine _ _ _, closedLine _ _ _, convexLine _ _ _, convexLine _ _ _,
        separateLines t s hs, hbase.2.2.2.2.2.1, hv⟩
    exact ⟨F (base 0) v, slopeZero (s := s) ht (hF _ _ _ _ inst).1.2,
      hS _ _ _ _ inst (fun q hq => ⟨rfl, heq q hq⟩)⟩
  have vanish (i : Fin 3) (hi : i = 1 ∨ i = 2) : a i = 0 := by
    by_contra hn
    have hp := half_pos (abs_pos.mpr hn)
    obtain ⟨z, hz, ez⟩ := branch 1 one_ne_zero _ hp
    obtain ⟨w, hw, ew⟩ := branch (-1) (by norm_num) _ hp
    have hz1 := abs_lt.mp (ez 1)
    have hz2 := abs_lt.mp (ez 2)
    have hw1 := abs_lt.mp (ew 1)
    have hw2 := abs_lt.mp (ew 2)
    rcases abs_cases (a i) with hsign | hsign <;> rcases hi with rfl | rfl <;> linarith
  apply hne
  change a = 0
  funext i
  fin_cases i
  · exact h0
  · exact vanish 1 (Or.inl rfl)
  · exact vanish 2 (Or.inr rfl)
