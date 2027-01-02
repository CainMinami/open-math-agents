import FormalConjectures.Wikipedia.GapConjecture

-- Reduction GapConjecture.gap_conjecture.R3 of Gap conjecture
-- Credit: @MonMothma1ABY

/-!
A reduction to two classes of groups with restrictions on generation by conjugates.

The finite residual argument follows R. Grigorchuk, arXiv:2611.16279, §3. The weak
polynomial growth input is motivated by Wilkie and van den Dries, as in B. Kleiner,
A new proof of Gromov's theorem on groups of polynomial growth, Theorem 1.4.
Failure of superpolynomial growth gives a polynomial bound on an unbounded sequence
of radii by taking the scaling constant one. Virtual nilpotence would give H1.

We first pass to a quotient minimal for superpolynomial growth. Finite presentation
of every slow quotient makes the chain argument work even at a limit. Two estimates
then constrain a potential counterexample. Expansion up to volume 2 ^ k gives the
required bound by iterating a block estimate. Delayed generation of a normal closure
gives 2 ^ k distinct products by adjoining one new conjugate at each step.

In the remaining case every normal subgroup of the minimal quotient is finitely
generated. If the finite residual is nontrivial, maps from it to finite groups must
be trivial. A maximal proper normal subgroup of the residual now yields an infinite
simple section. All word ball comparisons are proved below for the given markings.
-/

namespace OMA.R_GapConjecture_gap_conjecture_R3

open GromovPolynomialGrowth Filter

/-- The classical weak polynomial growth input, with its standard consequences. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G], ¬ HasSuperPolynomialGrowth G →
    Group.IsFinitelyPresented G ∧ Group.ResiduallyFinite G ∧ HasPolynomialGrowth G

/-- Residually finite case with finitely generated normal subgroups and polynomial
proper quotients. Only markings with small ball boundaries and the specified
uniform generation by conjugates at arbitrarily large scales are needed. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.ResiduallyFinite G] (S : Set G),
    S.Finite → Subgroup.closure S = ⊤ → HasSuperPolynomialGrowth G →
    (∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → N.FG ∧ HasPolynomialGrowth (G ⧸ N)) →
    (∀ D : ℕ, 0 < D → ∃ j : ℕ,
      D * (GrowthFunction S (j + 1) - GrowthFunction S j) < GrowthFunction S j) →
    (∀ D : ℕ, ∃ᶠ n : ℕ in atTop, ∀ T : Set G, T ⊆ CayleyBall S (D * n) →
      Subgroup.closure {x | ∃ g ∈ CayleyBall S n, ∃ t ∈ T, g * t * g⁻¹ = x} =
        Subgroup.normalClosure T) →
    ∃ K : ℕ, ∀ᶠ i : ℕ in atTop, 2 ^ i ≤ GrowthFunction S (K * i ^ 2)

/-- Infinite simple case. At the indicated scales the short conjugates of each
nonidentity element in the larger ball must generate the whole group. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] [IsSimpleGroup G] (S : Set G),
    S.Finite → Subgroup.closure S = ⊤ →
    (∀ D : ℕ, 0 < D → ∃ j : ℕ,
      D * (GrowthFunction S (j + 1) - GrowthFunction S j) < GrowthFunction S j) →
    (∀ D : ℕ, ∃ᶠ n : ℕ in atTop, ∀ x ∈ CayleyBall S (D * n), x ≠ 1 →
      Subgroup.closure ((fun g : G => g * x * g⁻¹) '' CayleyBall S n) = ⊤) →
    ∃ K : ℕ, ∀ᶠ i : ℕ in atTop, 2 ^ i ≤ GrowthFunction S (K * i ^ 2)

variable {G : Type} [Group G] {S : Set G}

lemma ball_radius (hgen : Subgroup.closure S = ⊤) {T : Set G} (hT : T.Finite) :
    ∃ k : ℕ, T ⊆ CayleyBall S k := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert x U _ _ ih =>
    obtain ⟨a, ha⟩ := exists_cayleyBall_mem_of_closure_eq_top hgen x
    obtain ⟨b, hb⟩ := ih
    exact ⟨max a b, Set.insert_subset (cayleyBall_monotone S (le_max_left _ _) ha)
      (hb.trans (cayleyBall_monotone S (le_max_right _ _)))⟩

/-- Interpolate between square radii, absorbing both the base change and rounding. -/
lemma lower_of_squares (hS : S.Finite) (K : ℕ)
    (h : ∀ᶠ i : ℕ in atTop, 2 ^ i ≤ GrowthFunction S (K * i ^ 2)) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  refine ⟨16 * K + 1, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (a ^ 2)] with n hn1 hn
  let m := n.sqrt + 1
  have hm : n ≤ m ^ 2 := by
    simpa [m, pow_two] using (Nat.lt_succ_sqrt n).le
  have hm' : m ^ 2 ≤ 4 * n := by
    dsimp [m]
    nlinarith [Nat.sqrt_le n, Nat.sqrt_le_self n]
  have hbig : a ≤ 2 * m := by nlinarith
  have hl : K * (2 * m) ^ 2 ≤ (16 * K + 1) * n := by nlinarith [Nat.mul_le_mul_left K hm']
  have hlarge : 2 ^ (2 * m) ≤ GrowthFunction S ((16 * K + 1) * n) :=
    (ha _ hbig).trans
      (Set.ncard_le_ncard (cayleyBall_monotone S hl) (cayleyBall_finite hS _))
  calc
    _ ≤ Real.exp (m * (1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [mul_one]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hm⟩
    _ = Real.exp 1 ^ m := Real.exp_nat_mul 1 m
    _ ≤ ((2 : ℝ) ^ 2) ^ m :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (2 : ℝ) ^ (2 * m) := (pow_mul ..).symm
    _ ≤ _ := by exact_mod_cast hlarge

/-- A lower bound of 1/t on the boundary fraction forces doubling in t steps
unless the volume has already reached N. -/
lemma block_double (v : ℕ → ℕ) (hv : Monotone v) {t r N : ℕ} (ht : 0 < t)
    (he : ∀ j : ℕ, v j < N → v j ≤ t * (v (j + 1) - v j)) :
    min N (2 * v r) ≤ v (r + t) := by
  by_cases h : N ≤ v (r + t)
  · exact (min_le_left _ _).trans h
  have aux (i) (hi : i ≤ t) : i * v r + t * v r ≤ t * v (r + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hu := he (r + i) (lt_of_le_of_lt (hv (by omega)) (lt_of_not_ge h))
      have hr := hv (Nat.le_add_right r i)
      have hj : v (r + i) ≤ v (r + i + 1) := hv (Nat.le_succ (r + i))
      have hstep : v r + t * v (r + i) ≤ t * v (r + i + 1) := by
        rw [Nat.mul_sub] at hu
        have hmul := Nat.mul_le_mul_left t hj
        omega
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have := ih (by omega)
      omega
  apply (min_le_right _ _).trans
  apply Nat.le_of_mul_le_mul_left _ ht
  nlinarith [aux t le_rfl]

lemma growth_of_expansion (hS : S.Finite) {D : ℕ} (hD : 0 < D)
    (he : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, GrowthFunction S j < 2 ^ k →
      GrowthFunction S j ≤ D * k * (GrowthFunction S (j + 1) - GrowthFunction S j)) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ) := by
  have hv : Monotone (GrowthFunction S) := fun i j h =>
    Set.ncard_le_ncard (cayleyBall_monotone S h) (cayleyBall_finite hS _)
  apply lower_of_squares hS D
  filter_upwards [he, eventually_ge_atTop 1] with k hk h1
  have hi (i : ℕ) (hil : i ≤ k) : 2 ^ i ≤ GrowthFunction S (i * (D * k)) := by
    induction i with
    | zero => simp [growthFunction_zero]
    | succ i ih =>
      rw [Nat.succ_mul, pow_succ]
      apply le_trans _ (block_double _ hv (by positivity : 0 < D * k) hk)
      exact le_min (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hil)
        (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (ih (by omega)))
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hi k le_rfl

/-- If one extra conjugating letter adds no generators, the subgroup is normal. -/
lemma full_if_stable (hgen : Subgroup.closure S = ⊤) (T : Set G)
    (A : ℕ → Set G)
    (hA : ∀ i x, x ∈ A i ↔ ∃ g ∈ CayleyBall S i, ∃ t ∈ T, g * t * g⁻¹ = x)
    {i : ℕ} (he : A (i + 1) ⊆ Subgroup.closure (A i)) :
    Subgroup.closure (A i) = Subgroup.normalClosure T := by
  let H := Subgroup.closure (A i)
  have aux (s : G) (hs : s ∈ CayleyBall S 1) (y : G) (hy : y ∈ H) :
      s * y * s⁻¹ ∈ H := by
    let f : G →* G := (MulAut.conj s).toMonoidHom
    have hf : H ≤ H.comap f := by
      apply (Subgroup.closure_le _).2
      intro z hz
      obtain ⟨g, hg, t, ht, rfl⟩ := (hA i z).mp hz
      change s * (g * t * g⁻¹) * s⁻¹ ∈ H
      apply he
      apply (hA _ _).mpr
      exact ⟨s * g, cayleyBall_monotone S (by omega) (cayleyBall_mul S hs hg), t, ht,
        by simp [mul_assoc]⟩
    exact hf hy
  have : H.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    rw [eq_top_iff, ← hgen]
    apply (Subgroup.closure_le _).2
    intro s hs
    have hs' : s ∈ CayleyBall S 1 := mem_cayleyBall_one_of_mem hs
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    refine ⟨aux s hs' x, fun hx => ?_⟩
    simpa [mul_assoc] using aux _ (cayleyBall_inv S hs') _ hx
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    intro x hx
    obtain ⟨g, _, t, ht, rfl⟩ := (hA _ _).mp hx
    exact (Subgroup.normalClosure_normal (s := T)).conj_mem _ (Subgroup.subset_normalClosure ht) g
  · change Subgroup.normalClosure T ≤ H
    apply Subgroup.normalClosure_le_normal
    intro t ht
    exact Subgroup.subset_closure ((hA i t).mpr ⟨1, one_mem_cayleyBall .., t, ht, by simp⟩)

/-- As long as the subgroups grow strictly, each new conjugate gives a disjoint
translate of all previous products. The ith new letter costs at most k + 2i. -/
lemma many_conjugates (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    {T : Set G} {k n : ℕ} (hk : T ⊆ CayleyBall S k)
    (hd : Subgroup.closure {x | ∃ g ∈ CayleyBall S n, ∃ t ∈ T, g * t * g⁻¹ = x} ≠
      Subgroup.normalClosure T) :
    2 ^ n ≤ GrowthFunction S (n * (k + n + 1)) := by
  let U : ℕ → Set G := fun i => {x | ∃ g ∈ CayleyBall S i, ∃ t ∈ T, g * t * g⁻¹ = x}
  let H := fun i => Subgroup.closure (U i)
  have mono : Monotone H := by
    intro i j hij
    apply Subgroup.closure_mono
    rintro _ ⟨g, hg, t, ht, rfl⟩
    exact ⟨g, cayleyBall_monotone S hij hg, t, ht, rfl⟩
  have escape (i : ℕ) (hi : i < n) : ∃ x ∈ U (i + 1), x ∉ H i := by
    by_contra! h
    have he := full_if_stable hgen T U (fun _ _ => Iff.rfl) (i := i) (fun x hx => h x hx)
    apply hd
    refine le_antisymm ?_ (he ▸ (show H i ≤ H n from mono hi.le))
    apply (Subgroup.closure_le _).2
    rintro _ ⟨g, _, t, ht, rfl⟩
    exact (Subgroup.normalClosure_normal (s := T)).conj_mem _ (Subgroup.subset_normalClosure ht) g
  suffices ∀ i : ℕ, i ≤ n → ∃ A : Set G, A.Finite ∧ A.ncard = 2 ^ i ∧ A ⊆ (H i : Set G) ∧
      A ⊆ CayleyBall S (i * (k + i + 1)) by
    obtain ⟨A, _, hcard, _, ha⟩ := this n le_rfl
    exact hcard ▸ Set.ncard_le_ncard ha (cayleyBall_finite hS _)
  intro i hi
  induction i with
  | zero =>
    exact ⟨{1}, Set.finite_singleton _, by simp, Set.singleton_subset_iff.mpr (H 0).one_mem,
      Set.singleton_subset_iff.mpr (one_mem_cayleyBall ..)⟩
  | succ i ih =>
    obtain ⟨A, hA, hcard, ha, hb⟩ := ih (by omega)
    obtain ⟨x, hx, hx'⟩ := escape i hi
    have hxH : x ∈ H (i + 1) := Subgroup.subset_closure hx
    have hxB : x ∈ CayleyBall S (k + 2 * i + 2) := by
      obtain ⟨g, hg, t, ht, rfl⟩ := hx
      exact cayleyBall_monotone S (by omega)
        (cayleyBall_mul S (cayleyBall_mul S hg (hk ht)) (cayleyBall_inv S hg))
    have hle := mono (Nat.le_succ i)
    let f := fun y : G => y * x
    have inj : Function.Injective f := fun _ _ h => mul_right_cancel h
    have hd : Disjoint A (f '' A) := by
      rw [Set.disjoint_left]
      rintro _ hax ⟨y, hy, rfl⟩
      exact hx' (by simpa [f] using (H i).mul_mem ((H i).inv_mem (ha hy)) (ha hax))
    refine ⟨A ∪ f '' A, hA.union (hA.image _), ?_, ?_, ?_⟩
    · rw [Set.ncard_union_eq hd hA (hA.image _), Set.ncard_image_of_injective A inj,
        hcard, pow_succ, Nat.mul_two]
    · rintro y (hy | ⟨z, hz, rfl⟩)
      · exact hle (ha hy)
      · exact (H (i + 1)).mul_mem (hle (ha hz)) hxH
    · rw [show (i + 1) * (k + (i + 1) + 1) = i * (k + i + 1) + (k + 2 * i + 2) by ring]
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact cayleyBall_monotone S (Nat.le_add_right _ _) (hb hy)
      · exact cayleyBall_mul S (hb hz) hxB

/-- The scale n can be chosen simultaneously for all subsets T of the larger ball.
Otherwise the counting estimate works for every sufficiently large n. -/
lemma fast_conjugation (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    (hbad : ¬ ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)) :
    ∀ D : ℕ, ∃ᶠ n : ℕ in atTop, ∀ T : Set G, T ⊆ CayleyBall S (D * n) →
      Subgroup.closure {x | ∃ g ∈ CayleyBall S n, ∃ t ∈ T, g * t * g⁻¹ = x} =
        Subgroup.normalClosure T := by
  intro D
  by_contra hf
  obtain ⟨a, ha⟩ := eventually_atTop.1 (not_frequently.mp hf)
  apply hbad
  apply lower_of_squares hS (D + 2)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 1] with n hn hn1
  have hh := ha n hn
  push Not at hh
  obtain ⟨T, ht, hd⟩ := hh
  have hl : n * (D * n + n + 1) ≤ (D + 2) * n ^ 2 := by nlinarith
  exact (many_conjugates hS hgen ht hd).trans
    (Set.ncard_le_ncard (cayleyBall_monotone S hl) (cayleyBall_finite hS _))

/-- Apply the uniform generation estimate to a fixed finite set of normal generators. -/
lemma fg_of_fast (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    (hfast : ∀ D : ℕ, ∃ᶠ n : ℕ in atTop, ∀ T : Set G, T ⊆ CayleyBall S (D * n) →
      Subgroup.closure {x | ∃ g ∈ CayleyBall S n, ∃ t ∈ T, g * t * g⁻¹ = x} =
        Subgroup.normalClosure T)
    (N : Subgroup G) (hn : N.IsFinitelyNormallyGenerated) : N.FG := by
  obtain ⟨T, ht, he⟩ := hn
  obtain ⟨k, hk⟩ := ball_radius hgen ht
  obtain ⟨n, hn, ha⟩ := frequently_atTop.mp (hfast 1) k
  have heq := ha T (hk.trans (cayleyBall_monotone S (by omega)))
  refine (Subgroup.fg_iff N).mpr ⟨_, heq.trans he, ?_⟩
  apply (cayleyBall_finite hS (n + k + n)).subset
  rintro _ ⟨g, hg, t, ht, rfl⟩
  exact cayleyBall_mul S (cayleyBall_mul S hg (hk ht)) (cayleyBall_inv S hg)

lemma small_boundary (hS : S.Finite)
    (hbad : ¬ ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ)) :
    ∀ D : ℕ, 0 < D → ∃ j : ℕ,
      D * (GrowthFunction S (j + 1) - GrowthFunction S j) < GrowthFunction S j := by
  intro D hD
  by_contra! h
  apply hbad
  apply growth_of_expansion hS hD
  filter_upwards [eventually_ge_atTop 1] with k hk
  intro j _
  exact (h j).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right D hk))

lemma simple_case (h : H3) [Infinite G] [IsSimpleGroup G]
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ) := by
  by_contra hb
  have aux : ∀ D : ℕ, ∃ᶠ n : ℕ in atTop, ∀ x ∈ CayleyBall S (D * n), x ≠ 1 →
      Subgroup.closure ((fun g : G => g * x * g⁻¹) '' CayleyBall S n) = ⊤ := by
    intro D
    apply (fast_conjugation hS hgen hb D).mono
    intro n hn x hx hx1
    have ht := hn {x} (Set.singleton_subset_iff.mpr hx)
    have heq : {y | ∃ g ∈ CayleyBall S n, ∃ t ∈ ({x} : Set G), g * t * g⁻¹ = y} =
        (fun g : G => g * x * g⁻¹) '' CayleyBall S n := by
      ext
      simp [Set.mem_image]
    rw [← heq, ht]
    rcases (Subgroup.normalClosure_normal (s := {x})).eq_bot_or_eq_top with he | he
    · have hm : x ∈ Subgroup.normalClosure ({x} : Set G) :=
        Subgroup.subset_normalClosure (Set.mem_singleton x)
      rw [he, Subgroup.mem_bot] at hm
      contradiction
    · exact he
  obtain ⟨K, hK⟩ := h G S hS hgen (small_boundary hS hb) aux
  exact hb (lower_of_squares hS K hK)

/-- A homomorphism mapping generators into a ball of radius k scales radii by at most k. -/
lemma ball_map {B : Type} [Group B] (f : G →* B) {U : Set B} {k n : ℕ}
    (hk : ∀ s ∈ S, f s ∈ CayleyBall U k) {g : G} (hg : g ∈ CayleyBall S n) :
    f g ∈ CayleyBall U (k * n) := by
  obtain ⟨l, hl, hs, rfl⟩ := hg
  apply cayleyBall_monotone U (Nat.mul_le_mul_left k hl)
  clear hl
  induction l with
  | nil => simp [one_mem_cayleyBall]
  | cons x xs ih =>
    have hx : f x ∈ CayleyBall U k := by
      rcases hs x (by simp) with h | h
      · exact hk x h
      · simpa using cayleyBall_inv U (hk _ h)
    rw [List.prod_cons, map_mul, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact cayleyBall_mul U hx (ih (fun s h => hs s (List.mem_cons_of_mem _ h)))

/-- Every word in the image generators lifts without increasing its length. -/
lemma ball_lift {B : Type} [Group B] (f : G →* B) (S : Set G) (n : ℕ) :
    CayleyBall (f '' S) n ⊆ f '' CayleyBall S n := by
  rintro _ ⟨l, hl, hs, rfl⟩
  apply Set.image_mono (cayleyBall_monotone S hl)
  clear hl
  induction l with
  | nil => exact ⟨1, one_mem_cayleyBall .., by simp⟩
  | cons x xs ih =>
    have hx : x ∈ f '' CayleyBall S 1 := by
      rcases hs x (by simp) with ⟨y, hy, hy'⟩ | ⟨y, hy, hy'⟩
      · exact ⟨y, mem_cayleyBall_one_of_mem hy, hy'⟩
      · exact ⟨y⁻¹, cayleyBall_inv S (mem_cayleyBall_one_of_mem hy), by simp [hy']⟩
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
    rw [List.length_cons, Nat.add_comm]
    exact ⟨a * b, cayleyBall_mul S ha hb, by simp [ea, eb]⟩

lemma gen_image {B : Type} [Group B] (f : G →* B) (hf : Function.Surjective f)
    (hs : Subgroup.closure S = ⊤) : Subgroup.closure (f '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf]

lemma quotient_bound {B : Type} [Group B] (f : G →* B) (hS : S.Finite) (n : ℕ) :
    GrowthFunction (f '' S) n ≤ GrowthFunction S n :=
  (Set.ncard_le_ncard (ball_lift f S n) ((cayleyBall_finite hS n).image _)).trans
    (Set.ncard_image_le (cayleyBall_finite hS n))

lemma subgroup_bound (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    {N : Subgroup G} {T : Set N} (hT : T.Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ n, GrowthFunction T n ≤ GrowthFunction S (k * n) := by
  obtain ⟨k, hk⟩ := ball_radius hgen (hT.image N.subtype)
  refine ⟨k + 1, Nat.succ_pos _, fun n =>
    Set.ncard_le_ncard_of_injOn N.subtype ?_ N.subtype_injective.injOn (cayleyBall_finite hS _)⟩
  intro g hg
  exact ball_map N.subtype (fun s hs =>
    cayleyBall_monotone S (Nat.le_succ k) (hk ⟨s, hs, rfl⟩)) hg

/-- Record the image and the discrepancy from one chosen lift of that image. -/
lemma finite_kernel_bound {B : Type} [Group B] (f : G →* B) (hk : (f.ker : Set G).Finite)
    (hS : S.Finite) (n : ℕ) :
    GrowthFunction S n ≤ GrowthFunction (f '' S) n * (f.ker : Set G).ncard := by
  classical
  let r : B → G := Function.invFun f
  let u : G → B × G := fun x => (f x, (r (f x))⁻¹ * x)
  have hi : Function.Injective u := by
    intro x y he
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    rw [e₁] at e₂
    exact mul_left_cancel e₂
  unfold GrowthFunction
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn u _ hi.injOn ((cayleyBall_finite (hS.image f) _).prod hk)
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using
      (ball_map f (U := f '' S) (k := 1)
        (fun s hs => mem_cayleyBall_one_of_mem (Set.mem_image_of_mem f hs)) hx)
  · change f ((r (f x))⁻¹ * x) = 1
    have he : f (r (f x)) = f x := Function.invFun_eq ⟨x, rfl⟩
    rw [map_mul, map_inv, he, inv_mul_cancel]

/-- The extra power of n absorbs the constant size of the kernel. -/
lemma super_image {B : Type} [Group B] (f : G →* B) (hf : Function.Surjective f)
    (hk : (f.ker : Set G).Finite) (h : HasSuperPolynomialGrowth G) :
    HasSuperPolynomialGrowth B := by
  obtain ⟨T, ht, hg, hd⟩ := h
  refine ⟨f '' T, ht.image _, gen_image f hf hg, fun d => ?_⟩
  obtain ⟨C, hc, hC⟩ := hd (d + 1)
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (f.ker : Set G).ncard,
    eventually_ge_atTop 1] with n hn hk' hn1
  have he := finite_kernel_bound f hk ht (C * n)
  have he' : (GrowthFunction T (C * n) : ℝ) ≤
      (GrowthFunction (f '' T) (C * n) : ℝ) * n := by
    exact_mod_cast he.trans (Nat.mul_le_mul_left _ hk')
  rw [pow_succ] at hn
  exact le_of_mul_le_mul_right (hn.trans he') (by positivity : (0:ℝ) < n)

lemma killed_by_finite {B : Type} [Group B] [Finite B] (f : G →* B)
    {x : G} (hx : x ∈ ⨅ N : FiniteIndexNormalSubgroup G, N.toSubgroup) :
    f x = 1 := by
  have h : x ∈ f.ker := Subgroup.mem_iInf.mp hx
    (⟨f.ker, by infer_instance, by infer_instance⟩ : FiniteIndexNormalSubgroup G)
  exact h

lemma residual_le_kernel {B : Type} [Group B] [Group.ResiduallyFinite B]
    (f : G →* B) : (⨅ N : FiniteIndexNormalSubgroup G, N.toSubgroup) ≤ f.ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mp ‹_›
  intro N
  have : Finite (B ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  exact (QuotientGroup.eq_one_iff (f x)).mp
    (killed_by_finite ((QuotientGroup.mk' N.toSubgroup).comp f) hx)

/-- A homomorphism to a finite group is determined by a finite tuple of images. -/
lemma hom_finite [Group.FG G] (B : Type) [Group B] [Finite B] : Finite (G →* B) := by
  obtain ⟨T, ht, hf⟩ := Group.fg_iff.mp ‹_›
  have : Finite T := hf
  apply Finite.of_injective (fun f : G →* B => fun x : T => f x)
  intro f g e
  apply MonoidHom.eq_of_eqOn_dense ht
  intro x hx
  exact congrFun e ⟨x, hx⟩

/-- Intersecting the kernels of all maps to a fixed group gives an invariant subgroup. -/
lemma core_normal (R : Subgroup G) [R.Normal] (F : Type) [Group F] :
    ((⨅ f : R →* F, f.ker).map R.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
  simp only [SetLike.mem_coe, Subgroup.mem_iInf] at hx ⊢
  intro f
  exact hx (f.comp (MulAut.conjNormal g).toMonoidHom)

/-- Passing from the quotient by R to the quotient by K adds a finite kernel. -/
lemma finite_step (R : Subgroup G) [R.Normal] (K : Subgroup R) [K.Normal] [K.FiniteIndex]
    [hn : (K.map R.subtype).Normal] :
    ∃ f : G ⧸ K.map R.subtype →* G ⧸ R,
      Function.Surjective f ∧ (f.ker : Set (G ⧸ K.map R.subtype)).Finite := by
  let C := K.map R.subtype
  let q := QuotientGroup.mk' R
  let p := QuotientGroup.mk' C
  have hC : C ≤ q.ker := by
    rw [QuotientGroup.ker_mk']
    exact Subgroup.map_subtype_le K
  let f := QuotientGroup.lift C q hC
  refine ⟨f, ?_, ?_⟩
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R x
    exact ⟨p g, rfl⟩
  · have hK : K ≤ (p.comp R.subtype).ker := by
      intro x hx
      exact (QuotientGroup.eq_one_iff (N := C) (x : G)).mpr ⟨x, hx, rfl⟩
    let u := QuotientGroup.lift K (p.comp R.subtype) hK
    have : Finite (R ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    apply (Set.finite_range u).subset
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C x
    have hg : g ∈ R := (QuotientGroup.eq_one_iff g).mp (show q g = 1 from hx)
    exact ⟨QuotientGroup.mk' K (⟨g, hg⟩ : R), rfl⟩

/-- If a finite image of R were nontrivial, the common kernel K would be proper.
The quotient by its image C would still have slow growth and hence would be
residually finite, forcing the entire finite residual into C. -/
lemma no_finite_image [Group.FG G] (R : Subgroup G) [R.Normal] [Group.FG R]
    (hr : R = ⨅ N : FiniteIndexNormalSubgroup G, N.toSubgroup)
    (hslow : ¬ HasSuperPolynomialGrowth (G ⧸ R))
    (hRF : ∀ (B : Type) [Group B] [Group.FG B], ¬ HasSuperPolynomialGrowth B →
      Group.ResiduallyFinite B)
    {F : Type} [Group F] [Finite F] (f : R →* F) (x : R) : f x = 1 := by
  have : Finite (R →* F) := hom_finite F
  let K : Subgroup R := ⨅ p : R →* F, p.ker
  have : K.Normal := Subgroup.normal_iInf_normal fun _ => by infer_instance
  have : K.FiniteIndex := Subgroup.finiteIndex_iInf fun _ => by infer_instance
  let C := K.map R.subtype
  have : C.Normal := core_normal R F
  obtain ⟨u, hu, huf⟩ := finite_step R K
  have hsmall : ¬ HasSuperPolynomialGrowth (G ⧸ C) := fun h => hslow (super_image u hu huf h)
  have : Group.FG (G ⧸ C) := Group.fg_of_surjective (QuotientGroup.mk'_surjective C)
  have : Group.ResiduallyFinite (G ⧸ C) := hRF _ hsmall
  have hle : R ≤ C := by
    have h := residual_le_kernel (QuotientGroup.mk' C)
    rwa [QuotientGroup.ker_mk', ← hr] at h
  have hx : x ∈ K := by
    obtain ⟨y, hy, he⟩ := hle x.property
    exact (Subtype.ext he : y = x) ▸ hy
  exact Subgroup.mem_iInf.mp hx f

/-- A finite set in the union of a nonempty chain lies in a single member. -/
lemma chain_captures {c : Set (Subgroup G)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {T : Set G} (hT : T.Finite) (h : T ⊆ (sSup c : Subgroup G)) : ∃ H ∈ c, T ⊆ H := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    obtain ⟨H, hH⟩ := hne
    exact ⟨H, hH, Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨hx, hT⟩ := Set.insert_subset_iff.mp h
    obtain ⟨L, hl, hx'⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp hx
    obtain ⟨H, hH, ht⟩ := ih hT
    obtain ⟨M, hm, hlm, hhm⟩ := hc.directedOn L hl H hH
    exact ⟨M, hm, Set.insert_subset (hlm hx') (fun _ h => hhm (ht h))⟩

lemma chain_proper [Group.FG G] {c : Set (Subgroup G)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (hp : ∀ H ∈ c, H ≠ ⊤) :
    sSup c ≠ ⊤ := by
  intro he
  obtain ⟨T, hg, ht⟩ := Group.fg_iff.mp ‹_›
  obtain ⟨H, hh, hsub⟩ := chain_captures hc hne ht
    (by rw [he]; exact fun x _ => Subgroup.mem_top x)
  apply hp H hh
  rw [eq_top_iff, ← hg]
  exact (Subgroup.closure_le _).mpr hsub

/-- Finite generation keeps the union of a chain of proper normal subgroups proper. -/
lemma simple_quotient [Group.FG G] [Nontrivial G] :
    ∃ M : Subgroup G, ∃ _ : M.Normal, IsSimpleGroup (G ⧸ M) := by
  let p := {N : Subgroup G | N.Normal ∧ N ≠ ⊤}
  have aux : ∀ c ⊆ p, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ z ∈ p, ∀ x ∈ c, x ≤ z := by
    intro c hp hc y hy
    exact ⟨sSup c, ⟨Subgroup.sSup_normal c (fun N h => (hp h).1),
      chain_proper hc ⟨y, hy⟩ (fun N h => (hp h).2)⟩, fun _ hx => le_sSup hx⟩
  obtain ⟨M, _, hm⟩ := zorn_le_nonempty₀ p aux ⊥ ⟨by infer_instance, bot_ne_top⟩
  have hM : M.Normal := hm.1.1
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hm.1.2
  refine ⟨M, hM, IsSimpleGroup.mk ?_⟩
  intro H hH
  let q := QuotientGroup.mk' M
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective M
  have hle : M ≤ H.comap q := by
    intro x hx
    change q x ∈ H
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hqx]
    exact H.one_mem
  rw [← Subgroup.map_comap_eq_self_of_surjective hs H]
  by_cases h : H.comap q = ⊤
  · right
    exact (congrArg (Subgroup.map q) h).trans (Subgroup.map_top_of_surjective q hs)
  · left
    have hle' : H.comap q ≤ M := hm.2 ⟨by infer_instance, h⟩ hle
    apply eq_bot_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hle' hx))

/-- Lift the finitely many defining relations of the target, then add one relation
for each generator of the source comparing it with a lift of its image. -/
lemma fg_kernel [Group.FG G] {B : Type} [Group B] [hB : Group.IsFinitelyPresented B]
    (f : G →* B) (hf : Function.Surjective f) : f.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, p, hp, T, ht, he⟩ := hB.out
  choose a ha using fun i : Fin n => hf (p (FreeGroup.of i))
  let u : FreeGroup (Fin n) →* G := FreeGroup.lift a
  have heq : f.comp u = p := by
    apply FreeGroup.ext_hom
    intro i
    simpa [u] using ha i
  have hu (w) : f (u w) = p w := DFunLike.congr_fun heq w
  obtain ⟨S, hs, hS⟩ := Group.fg_iff.mp ‹_›
  choose b hb using fun x : G => hp (f x)
  let v := fun x => x * (u (b x))⁻¹
  let C := Subgroup.normalClosure (u '' T ∪ v '' S)
  refine ⟨_, (ht.image u).union (hS.image v), le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨w, hw, rfl⟩ | ⟨x, _, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, hu, ← MonoidHom.mem_ker, ← he]
      exact Subgroup.subset_normalClosure hw
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp [v, hu, hb]
  · let q := QuotientGroup.mk' C
    have hr : p.ker ≤ (q.comp u).ker := by
      rw [← he]
      apply Subgroup.normalClosure_le_normal
      intro w hw
      exact (QuotientGroup.eq_one_iff (N := C) (u w)).mpr
        (Subgroup.subset_normalClosure (Or.inl ⟨w, hw, rfl⟩))
    have rep (x : G) : ∃ w, f x = p w ∧ q x = q (u w) := by
      have hx : x ∈ Subgroup.closure S := by rw [hs]; exact Subgroup.mem_top _
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        have h : q (v x) = 1 := (QuotientGroup.eq_one_iff (N := C) (v x)).mpr
          (Subgroup.subset_normalClosure (Or.inr ⟨x, hx, rfl⟩))
        exact ⟨b x, (hb x).symm, by simpa [v, mul_inv_eq_one] using h⟩
      | one => exact ⟨1, by simp⟩
      | mul x y _ _ ih jh =>
        obtain ⟨w, hw, hw'⟩ := ih
        obtain ⟨z, hz, hz'⟩ := jh
        exact ⟨w * z, by simp [hw, hz, hw', hz']⟩
      | inv x _ ih =>
        obtain ⟨w, hw, hw'⟩ := ih
        exact ⟨w⁻¹, by simp [hw, hw']⟩
    intro x hx
    obtain ⟨w, hw, hw'⟩ := rep x
    have hwk : w ∈ p.ker := MonoidHom.mem_ker.mpr (hw.symm.trans (MonoidHom.mem_ker.mp hx))
    exact (QuotientGroup.eq_one_iff (N := C) x).mp (hw'.trans (MonoidHom.mem_ker.mp (hr hwk)))

lemma super_equiv {B : Type} [Group B] (e : G ≃* B) (hg : HasSuperPolynomialGrowth G) :
    HasSuperPolynomialGrowth B := by
  apply super_image e.toMonoidHom e.surjective _ hg
  rw [MonoidHom.ker_eq_bot _ e.injective]
  exact Set.finite_singleton _

/-- A chain of kernels with superpolynomial quotients cannot have a slow limit.
Such a limit kernel would be finitely normally generated and hence already in the chain. -/
lemma minimal_super [Group.FG G] (hg : HasSuperPolynomialGrowth G)
    (fp : ∀ (B : Type) [Group B] [Group.FG B], ¬ HasSuperPolynomialGrowth B →
      Group.IsFinitelyPresented B) :
    ∃ M : Subgroup G, ∃ _ : M.Normal, HasSuperPolynomialGrowth (G ⧸ M) ∧
      ∀ (N : Subgroup (G ⧸ M)) [N.Normal], N ≠ ⊥ →
        ¬ HasSuperPolynomialGrowth ((G ⧸ M) ⧸ N) := by
  let p := {N : Subgroup G | ∃ _ : N.Normal, HasSuperPolynomialGrowth (G ⧸ N)}
  have hbot : (⊥ : Subgroup G) ∈ p :=
    ⟨by infer_instance, super_equiv QuotientGroup.quotientBot.symm hg⟩
  have aux : ∀ c ⊆ p, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ z ∈ p, ∀ x ∈ c, x ≤ z := by
    intro c hp hc y hy
    have hn (H) (hh : H ∈ c) : H.Normal := (hp hh).choose
    have hsup := Subgroup.sSup_normal c hn
    refine ⟨sSup c, ⟨hsup, ?_⟩, fun _ hx => le_sSup hx⟩
    by_contra h
    have : Group.FG (G ⧸ sSup c) := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
    have := fp _ h
    have hfg := fg_kernel (QuotientGroup.mk' (sSup c)) (QuotientGroup.mk'_surjective _)
    rw [QuotientGroup.ker_mk'] at hfg
    obtain ⟨T, ht, he⟩ := hfg
    have hsub : T ⊆ (sSup c : Subgroup G) := by rw [← he]; exact Subgroup.subset_normalClosure
    obtain ⟨H, hh, hH⟩ := chain_captures hc ⟨y, hy⟩ ht hsub
    have := hn H hh
    have heq : sSup c = H := le_antisymm
      (he ▸ Subgroup.normalClosure_le_normal hH) (le_sSup hh)
    have hm : sSup c ∈ p := heq.symm ▸ hp hh
    exact h hm.choose_spec
  obtain ⟨M, _, hm⟩ := zorn_le_nonempty₀ p aux ⊥ hbot
  obtain ⟨hM, hq⟩ := hm.1
  refine ⟨M, hM, hq, ?_⟩
  intro N hN hne hs
  let q := QuotientGroup.mk' M
  let f := (QuotientGroup.mk' N).comp q
  have hsur : Function.Surjective f :=
    (QuotientGroup.mk'_surjective N).comp (QuotientGroup.mk'_surjective M)
  have hk : f.ker ∈ p :=
    ⟨by infer_instance, super_equiv (QuotientGroup.quotientKerEquivOfSurjective f hsur).symm hs⟩
  have hl : M ≤ f.ker := by
    intro x hx
    have hx' : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hx', map_one]
  have he := hm.2 hk hl
  apply hne
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M z
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr
    (he (show x ∈ f.ker from (QuotientGroup.eq_one_iff (q x)).mpr hz)))

/-- Pass to the finite residual only in the non-residually-finite case. -/
lemma minimal_case (h1 : H1) (h2 : H2) (h3 : H3)
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) (hsp : HasSuperPolynomialGrowth G)
    (hmin : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ¬ HasSuperPolynomialGrowth (G ⧸ N)) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (Real.sqrt (n : ℝ)) ≤ (GrowthFunction S (C * n) : ℝ) := by
  have : Group.FG G := Group.fg_iff.mpr ⟨S, hgen, hS⟩
  by_contra hb
  have hfast := fast_conjugation hS hgen hb
  have hprop (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) :
      N.FG ∧ HasPolynomialGrowth (G ⧸ N) := by
    have : Group.FG (G ⧸ N) := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
    obtain ⟨hp, _, hg⟩ := h1 _ (hmin N hne)
    have hk := fg_kernel (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    rw [QuotientGroup.ker_mk'] at hk
    exact ⟨fg_of_fast hS hgen hfast N hk, hg⟩
  by_cases hr : Group.ResiduallyFinite G
  · obtain ⟨K, hK⟩ := h2 G S hS hgen hsp hprop (small_boundary hS hb) hfast
    exact hb (lower_of_squares hS K hK)
  let R := ⨅ N : FiniteIndexNormalSubgroup G, N.toSubgroup
  have hn : R.Normal := Subgroup.normal_iInf_normal fun N => by infer_instance
  have hne : R ≠ ⊥ := by
    intro he
    apply hr
    apply Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr
    intro g hg
    have hx : g ∈ R := Subgroup.mem_iInf.mpr hg
    rwa [he, Subgroup.mem_bot] at hx
  have : Nontrivial R := R.nontrivial_iff_ne_bot.mpr hne
  have hfg : Group.FG R := (Group.fg_iff_subgroup_fg R).mpr (hprop R hne).1
  obtain ⟨M, hM, hsimple⟩ := simple_quotient (G := R)
  let p := QuotientGroup.mk' M
  have hsur : Function.Surjective p := QuotientGroup.mk'_surjective M
  have : Infinite (R ⧸ M) := by
    constructor
    intro hfin
    obtain ⟨y, hy⟩ := exists_ne (1 : R ⧸ M)
    obtain ⟨x, rfl⟩ := hsur y
    exact hy (no_finite_image R rfl (hmin R hne) (fun B _ _ h => (h1 B h).2.1) p x)
  obtain ⟨T, ht, hf⟩ := Group.fg_iff.mp hfg
  obtain ⟨k, hk, hle⟩ := subgroup_bound hS hgen hf
  obtain ⟨C, hc, he⟩ := simple_case h3 (hf.image p) (gen_image p hsur ht)
  apply hb
  refine ⟨k * C, Nat.mul_pos hk hc, ?_⟩
  filter_upwards [he] with n hn
  refine hn.trans ?_
  rw [Nat.mul_assoc]
  exact_mod_cast (quotient_bound p hf (C * n)).trans (hle (C * n))

theorem main : H1 → H2 → H3 → type_of% @GapConjecture.gap_conjecture := by
  intro h1 h2 h3 G _ S hS hgen hsp
  have : Group.FG G := Group.fg_iff.mpr ⟨S, hgen, hS⟩
  obtain ⟨M, hM, hq, hmin⟩ := minimal_super hsp (fun B _ _ h => (h1 B h).1)
  let q := QuotientGroup.mk' M
  have hqgen := gen_image q (QuotientGroup.mk'_surjective M) hgen
  obtain ⟨C, hc, he⟩ := minimal_case h1 h2 h3 (hS.image q) hqgen hq hmin
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with n hn
  exact hn.trans (by exact_mod_cast quotient_bound q hS (C * n))

end OMA.R_GapConjecture_gap_conjecture_R3
