import OMAStatements.S_mo_452806_c2

open OMA.S_mo_452806_c2
open Polynomial

namespace WordCriterion

variable {K : Type} [Field K] {f p : NCPoly K} {m n d : ℕ}

def ys (k : ℕ) : Word := List.replicate k true

lemma cat (u v : Word) : mon K (u ++ v) = mon K u * mon K v := by
  rw [mon, FreeMonoid.ofList_append, map_mul]
  rfl

lemma emptyWord : mon K [] = 1 := by
  rw [mon, FreeMonoid.ofList_nil, map_one]

lemma coord (w : Word) : (mon K w).coeff = Finsupp.single (FreeMonoid.ofList w) 1 := rfl

lemma ofWords {P : NCPoly K → Prop} (h : ∀ w : Word, P (mon K w))
    (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (c : K) a, P a → P (c • a)) (q : NCPoly K) : P q :=
  MonoidAlgebra.induction_on q (fun w => h w.toList) ha hs

lemma word_mem (w : Word) (h : m ≤ w.length) : mon K w ∈ Jpow K m := by
  intro u hu
  have hne : w ≠ u := by rintro rfl; omega
  simp [coord, hne]

lemma gen (f : NCPoly K) : f ∈ I f :=
  TwoSidedIdeal.subset_span (s := relations f) (by simp [relations])

lemma xx (f : NCPoly K) : mon K [false, false] ∈ I f :=
  TwoSidedIdeal.subset_span (s := relations f) (by simp [relations])

lemma context {w : Word} (h : mon K w ∈ I f) (a b : Word) :
    mon K (a ++ w ++ b) ∈ I f := by
  rw [cat, cat]
  exact (I f).mul_mem_right _ _ ((I f).mul_mem_left _ _ h)

lemma scalar {c : K} (h : p ∈ I f) : c • p ∈ I f := by
  rw [Algebra.smul_def]
  exact (I f).mul_mem_left _ _ h

lemma pure_or_mixed (w : Word) :
    w = ys w.length ∨ ∃ u v : Word, w = u ++ false :: v := by
  by_cases h : false ∈ w
  · exact Or.inr (List.append_of_mem h)
  left
  exact List.eq_replicate_iff.mpr ⟨rfl, by intro b he; cases b; exact (h he).elim; rfl⟩

/-- Setting x to zero retains exactly the pure y coefficients. -/
noncomputable def proj (K : Type) [Field K] : NCPoly K →ₐ[K] K[X] :=
  MonoidAlgebra.lift K K[X] (FreeMonoid Bool)
    (FreeMonoid.lift (fun b : Bool => if b then X else 0))

lemma proj_x : proj K (mon K [false]) = 0 := by
  simp [proj, mon]

lemma proj_y (k : ℕ) : proj K (mon K (ys k)) = X ^ k := by
  induction k with
  | zero => simp [ys, emptyWord]
  | succ k ih =>
    have he : ys (k+1) = [true] ++ ys k := List.replicate_succ
    rw [he, cat, map_mul, ih, pow_succ']
    have ht : proj K (mon K [true]) = X := by
      simp [proj, mon]
    rw [ht]

lemma proj_coeff (k : ℕ) (p : NCPoly K) :
    (proj K p).coeff k = p.coeff (FreeMonoid.ofList (ys k)) := by
  induction p using ofWords with
  | h w =>
    rcases pure_or_mixed w with h | ⟨a, b, rfl⟩
    · generalize w.length = j at h
      subst w
      have he : ys j = ys k ↔ j = k :=
        ⟨fun hh => by simpa [ys] using congrArg List.length hh, by rintro rfl; rfl⟩
      rw [proj_y, coeff_X_pow, coord]
      by_cases hj : k = j
      · subst k; simp
      · rw [if_neg hj, Finsupp.single_eq_of_ne]
        exact fun e => hj (he.mp (FreeMonoid.ofList.injective e.symm)).symm
    · have hn : a ++ false :: b ≠ ys k := by
        intro he
        have hx : false ∈ ys k := he ▸ (show false ∈ a ++ false :: b by simp)
        simp [ys] at hx
      rw [show a ++ false :: b = a ++ [false] ++ b by simp, cat, cat, map_mul, map_mul,
        proj_x, mul_zero, zero_mul, coeff_zero, ← cat, ← cat]
      rw [coord, Finsupp.single_eq_of_ne]
      exact fun e => hn (by simpa using (FreeMonoid.ofList.injective e.symm))
  | ha a b ha hb => simp [ha, hb]
  | hs c a ha => simp [ha]

lemma pure_part (hf : f ∈ Jpow K 2) (hm : Jpow K m ⊆ (I f : Set (NCPoly K))) :
    ∃ (c : K) (k : ℕ), c ≠ 0 ∧ 2 ≤ k ∧ proj K f = c • (X : K[X]) ^ k := by
  have div : ∀ p ∈ I f, proj K f ∣ proj K p := by
    intro p hp
    change p ∈ TwoSidedIdeal.span (relations f) at hp
    induction hp using TwoSidedIdeal.span_induction with
    | mem p hp =>
      rcases (show p = mon K [false,false] ∨ p = f from hp) with rfl | rfl
      · rw [show [false,false] = [false] ++ [false] from rfl, cat, map_mul, proj_x, zero_mul]
        exact dvd_zero _
      · exact dvd_refl _
    | zero => rw [map_zero]; exact dvd_zero _
    | add a b _ _ ha hb => rw [map_add]; exact dvd_add ha hb
    | neg a _ ha => rw [map_neg]; exact dvd_neg.mpr ha
    | left_absorb a b _ hb => rw [map_mul]; exact dvd_mul_of_dvd_right hb _
    | right_absorb a b _ hb => rw [map_mul]; exact dvd_mul_of_dvd_left hb _
  have hd := div _ (hm (word_mem (ys m) (by simp [ys])))
  rw [proj_y] at hd
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow prime_X m).mp hd
  obtain ⟨u, hu⟩ := hk.symm
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hp : proj K f = c • (X : K[X]) ^ k := by
    rw [← hu, ← he, mul_comm, Polynomial.C_mul']
  refine ⟨c, k, hc.ne_zero, ?_, hp⟩
  by_contra! hs
  have hz := hf (ys k) (by simpa [ys] using hs)
  rw [← proj_coeff, hp] at hz
  exact hc.ne_zero (by simpa [coeff_X_pow] using hz)

lemma bounded_mixed (p : NCPoly K) (h : proj K p = 0) (k : ℕ) :
    ∃ d : ℕ, k ≤ d + 1 ∧ ∀ w : Word, p.coeff (FreeMonoid.ofList w) ≠ 0 →
      ∃ u v : Word, w = u ++ false :: v ∧ u.length ≤ d := by
  obtain ⟨B, hB⟩ := (p.coeff.support.finite_toSet.image FreeMonoid.length).exists_le
  refine ⟨B+k, by omega, ?_⟩
  intro w hw
  have hwB : w.length ≤ B :=
    hB _ ⟨FreeMonoid.ofList w, Finsupp.mem_support_iff.mpr hw, rfl⟩
  rcases pure_or_mixed w with he | ⟨a,b,rfl⟩
  · apply False.elim
    apply hw
    rw [he, ← proj_coeff, h, coeff_zero]
  · simp only [List.length_append, List.length_cons] at hwB
    exact ⟨a,b,rfl, by omega⟩

/-- A finite span of translates, filtered by the total length of the two contexts. -/
noncomputable def V (f : NCPoly K) (b : ℕ) := Submodule.span K (columns f b)

lemma increase {a b : ℕ} (h : a ≤ b) : V f a ≤ V f b := by
  apply Submodule.span_mono
  rintro p ⟨u,v,hv,r,hr,hp⟩
  exact ⟨u,v,hv.trans h,r,hr,hp⟩

lemma sandwich {b : ℕ} (hp : p ∈ V f b) (a z : Word) :
    mon K a * p * mon K z ∈ V f (b + a.length + z.length) := by
  unfold V at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨u,v,hv,r,hr,rfl⟩ := hq
    apply Submodule.subset_span
    exact ⟨a ++ u, v ++ z, by simp only [List.length_append]; omega,
      r, hr, by simp only [cat, mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

lemma finite_certificate (hp : p ∈ I f) : ∃ b, p ∈ V f b := by
  change p ∈ TwoSidedIdeal.span (relations f) at hp
  have plus : ∀ x y : NCPoly K, (∃ b, x ∈ V f b) → (∃ b, y ∈ V f b) → ∃ b, x + y ∈ V f b := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b, Submodule.add_mem _ (increase (le_max_left _ _) ha)
      (increase (le_max_right _ _) hb)⟩
  have scale : ∀ (c : K) (x : NCPoly K), (∃ b, x ∈ V f b) → ∃ b, c • x ∈ V f b := by
    rintro c x ⟨b,hb⟩
    exact ⟨b, Submodule.smul_mem _ _ hb⟩
  induction hp using TwoSidedIdeal.span_induction with
  | mem p hp =>
    exact ⟨0, Submodule.subset_span ⟨[], [], le_rfl, p, hp, by simp [emptyWord]⟩⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy => exact plus _ _ hx hy
  | neg x _ hx => obtain ⟨b,hb⟩ := hx; exact ⟨b, Submodule.neg_mem _ hb⟩
  | left_absorb a x _ hx =>
    obtain ⟨b,hb⟩ := hx
    induction a using ofWords with
    | h w => exact ⟨b+w.length, by simpa [emptyWord] using sandwich hb w []⟩
    | ha a c ha hc => rw [add_mul]; exact plus _ _ ha hc
    | hs r a ha => rw [smul_mul_assoc]; exact scale _ _ ha
  | right_absorb a x _ hx =>
    obtain ⟨b,hb⟩ := hx
    induction a using ofWords with
    | h w => exact ⟨b+w.length, by simpa [emptyWord] using sandwich hb [] w⟩
    | ha a c ha hc => rw [mul_add]; exact plus _ _ ha hc
    | hs r a ha => rw [mul_smul_comm]; exact scale _ _ ha

/-- All words of length m have certificates with some common bound B.
At n = B + m we can append each remaining suffix within the stated budget. -/
lemma rank_necessary (hm : Jpow K m ⊆ (I f : Set (NCPoly K))) (d : ℕ) :
    ∃ n : ℕ, colRank (columns f (2*n+d+2)) =
      colRank (columns f (2*n+d+2) ∪ probes K n d) := by
  let T := {w : Word // w.length = m}
  have : Finite T := List.finite_length_eq Bool m
  have cert : ∀ w : T, ∃ b, mon K w.val ∈ V f b :=
    fun w => finite_certificate (hm (word_mem w.val w.property.ge))
  choose bound hbound using cert
  obtain ⟨B,hB⟩ := (Set.finite_range bound).exists_le
  let n := B + m
  refine ⟨n, ?_⟩
  have incl : probes K n d ⊆ V f (2*n+d+2) := by
    rintro p ⟨w, hw, hw', _, rfl⟩
    let t := false :: w ++ [false]
    have ht : t.length = w.length + 2 := by simp [t]
    have ht' : m ≤ t.length := by unfold n at hw; omega
    let q : T := ⟨t.take m, by simp [List.length_take, ht']⟩
    have hb := hB _ (Set.mem_range_self q)
    have hs := sandwich (hbound q) [] (t.drop m)
    have hle : bound q + ([] : Word).length + (t.drop m).length ≤ 2*n+d+2 := by
      simp only [List.length_nil, List.length_drop]
      unfold n at *
      omega
    have hh := increase hle hs
    change mon K t ∈ V f (2*n+d+2)
    simpa only [q, emptyWord, one_mul, ← cat, List.take_append_drop] using hh
  unfold colRank
  have he : Submodule.span K (columns f (2*n+d+2) ∪ probes K n d) =
      Submodule.span K (columns f (2*n+d+2)) :=
    le_antisymm (Submodule.span_le.mpr (Set.union_subset Submodule.subset_span incl))
      (Submodule.span_mono Set.subset_union_left)
  rw [he]

lemma finite_columns (f : NCPoly K) (b : ℕ) : (columns f b).Finite := by
  have h := List.finite_length_le Bool b
  have hr : (relations f).Finite := by simp [relations]
  refine (((h.prod h).prod hr).image
    (fun t : (Word × Word) × NCPoly K => mon K t.1.1 * t.2 * mon K t.1.2)).subset ?_
  rintro p ⟨u,v,hv,r,hr',rfl⟩
  exact ⟨((u,v),r), ⟨⟨show u.length ≤ b by omega, show v.length ≤ b by omega⟩,hr'⟩,rfl⟩

lemma finite_probes (K : Type) [Field K] (n d : ℕ) : (probes K n d).Finite := by
  refine ((List.finite_length_le Bool (n+d)).image
    (fun w => mon K (false :: w ++ [false]))).subset ?_
  rintro p ⟨w, _, hw, _, rfl⟩
  exact ⟨w,hw,rfl⟩

lemma strips {b : ℕ} (h : colRank (columns f b) =
    colRank (columns f b ∪ probes K n d)) (w : Word) (hw : n ≤ w.length)
    (hw' : w.length ≤ n + d) : mon K (false :: w ++ [false]) ∈ I f := by
  by_cases hx : ∃ a z : Word, false :: w ++ [false] = a ++ false :: false :: z
  · obtain ⟨a,z,he⟩ := hx
    rw [he]
    simpa using context (xx f) a z
  have := FiniteDimensional.span_of_finite K ((finite_columns f b).union (finite_probes K n d))
  have he := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_mono (R := K) (Set.subset_union_left (s := columns f b)
      (t := probes K n d))) h
  have hp : mon K (false :: w ++ [false]) ∈ Submodule.span K (columns f b) := by
    rw [he]
    exact Submodule.subset_span (Or.inr ⟨w,hw,hw',hx,rfl⟩)
  generalize mon K (false :: w ++ [false]) = q at hp ⊢
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u,v,_,r,hr,rfl⟩ := hp
    have hr' : r ∈ I f := TwoSidedIdeal.subset_span hr
    exact (I f).mul_mem_right _ _ ((I f).mul_mem_left _ _ hr')
  | zero => exact zero_mem _
  | add a c _ _ ha hc => exact add_mem ha hc
  | smul c p _ hp => exact scalar hp

/-- Extend any monomial identity to a polynomial on the same support. -/
lemma on_support (p a b : NCPoly K)
    (h : ∀ w : Word, p.coeff (FreeMonoid.ofList w) ≠ 0 → a * mon K w * b ∈ I f) :
    a * p * b ∈ I f := by
  have he : p = ∑ w ∈ p.coeff.support, p.coeff w • mon K w.toList := by
    nth_rw 1 [← MonoidAlgebra.sum_coeff_single p]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro w _
    change MonoidAlgebra.single w (p.coeff w) = p.coeff w • MonoidAlgebra.single w 1
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [he, Finset.mul_sum, Finset.sum_mul]
  apply sum_mem
  intro w hw
  rw [mul_smul_comm, smul_mul_assoc]
  exact scalar (h w.toList (Finsupp.mem_support_iff.mp hw))

lemma replace_y {k : ℕ} {c : K} (hc : c ≠ 0)
    (mix : ∀ w : Word, (f - c • mon K (ys k)).coeff (FreeMonoid.ofList w) ≠ 0 →
      ∃ u v : Word, w = u ++ false :: v ∧ u.length ≤ d)
    (a b : Word)
    (h : ∀ u v : Word, u.length ≤ d → mon K (a ++ (u ++ false :: v) ++ b) ∈ I f) :
    mon K (a ++ ys k ++ b) ∈ I f := by
  have hm : mon K a * (f - c • mon K (ys k)) * mon K b ∈ I f := by
    apply on_support
    intro w hw
    obtain ⟨u,v,rfl,hu⟩ := mix w hw
    rw [← cat, ← cat]
    exact h u v hu
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at hm
  have hf := (I f).mul_mem_right _ (mon K b) ((I f).mul_mem_left (mon K a) _ (gen f))
  have hc' := sub_mem hf hm
  rw [sub_sub_cancel] at hc'
  rw [cat, cat]
  simpa [smul_smul, hc] using (scalar (c := c⁻¹) hc')

lemma split_first (w : Word) (k : ℕ) (h : k ≤ w.length) :
    (∃ v : Word, w = ys k ++ v) ∨
    ∃ u v : Word, w = u ++ false :: v ∧ u.length < k := by
  have ht : (w.take k).length = k := by simp [h]
  rcases pure_or_mixed (w.take k) with he | ⟨a,b,he⟩
  · rw [ht] at he
    exact Or.inl ⟨w.drop k, by rw [← he, List.take_append_drop]⟩
  · rw [he, List.length_append, List.length_cons] at ht
    exact Or.inr ⟨a, b ++ w.drop k, by
      simpa [he] using (List.take_append_drop k w).symm, by omega⟩

/-- The tested strip kills every x followed by n+k or more letters.
The first k letters after the gap of n either include an x or form y^k. -/
lemma kill_x {k : ℕ} {c : K} (hc : c ≠ 0) (hkd : k ≤ d + 1)
    (mix : ∀ w : Word, (f - c • mon K (ys k)).coeff (FreeMonoid.ofList w) ≠ 0 →
      ∃ u v : Word, w = u ++ false :: v ∧ u.length ≤ d)
    (hs : ∀ w : Word, n ≤ w.length → w.length ≤ n + d →
      mon K (false :: w ++ [false]) ∈ I f)
    (w : Word) (hw : n + k ≤ w.length) : mon K (false :: w) ∈ I f := by
  let t := w.take n
  have ht : t.length = n := by simp [t, List.length_take, show n ≤ w.length by omega]
  have hx : ∀ u v : Word, u.length ≤ d → mon K (false :: t ++ u ++ false :: v) ∈ I f := by
    intro u v hu
    have he := hs (t ++ u) (by simp [ht]) (by simp [ht,hu])
    simpa using context he [] v
  have hd : k ≤ (w.drop n).length := by rw [List.length_drop]; omega
  have he : w = t ++ w.drop n := (List.take_append_drop n w).symm
  rcases split_first (w.drop n) k hd with ⟨v,hv⟩ | ⟨u,v,hv,hu⟩
  · rw [he, hv]
    have hy : mon K ((false :: t) ++ ys k ++ v) ∈ I f := by
      apply replace_y hc mix
      intro a b ha
      simpa using hx a (b ++ v) ha
    simpa using hy
  · rw [he, hv]
    simpa using hx u v (by omega)

/-- One more block of k letters removes the initial x requirement. -/
lemma kill_long {k : ℕ} {c : K} (hc : c ≠ 0) (hkd : k ≤ d + 1)
    (mix : ∀ w : Word, (f - c • mon K (ys k)).coeff (FreeMonoid.ofList w) ≠ 0 →
      ∃ u v : Word, w = u ++ false :: v ∧ u.length ≤ d)
    (hs : ∀ w : Word, n ≤ w.length → w.length ≤ n + d →
      mon K (false :: w ++ [false]) ∈ I f)
    (w : Word) (hw : n + 2*k ≤ w.length) : mon K w ∈ I f := by
  have hx := kill_x hc hkd mix hs
  rcases split_first w k (by omega) with ⟨v,rfl⟩ | ⟨u,v,rfl,hu⟩
  · simp only [List.length_append, ys, List.length_replicate] at hw
    have hy := replace_y hc mix [] v (by
      intro a b _
      simpa using context (hx (b ++ v) (by rw [List.length_append]; omega)) a [])
    simpa using hy
  · simp only [List.length_append, List.length_cons] at hw
    simpa using context (hx v (by omega)) u []

lemma lower (hw : ∀ w : Word, m ≤ w.length → mon K w ∈ I f) :
    Jpow K m ⊆ (I f : Set (NCPoly K)) := by
  intro p hp
  have he : (1 : NCPoly K) * p * 1 ∈ I f := by
    apply on_support
    intro w h
    simpa using hw w (le_of_not_gt fun hlt => h (hp w hlt))
  simpa using he

lemma high_mul {a b : NCPoly K} (h : a ∈ Jpow K m ∨ b ∈ Jpow K m) :
    a * b ∈ Jpow K m := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro v hv
  split_ifs with he
  · have hl := congrArg FreeMonoid.length he
    rw [FreeMonoid.length_mul] at hl
    change u.toList.length + v.toList.length = w.length at hl
    rcases h with ha | hb
    · exact (Finsupp.mem_support_iff.mp hu (ha u.toList (by omega))).elim
    · exact (Finsupp.mem_support_iff.mp hv (hb v.toList (by omega))).elim
  · rfl

lemma upper (hf : f ∈ Jpow K 2) : (I f : Set (NCPoly K)) ⊆ Jpow K 2 := by
  intro p hp
  change p ∈ TwoSidedIdeal.span (relations f) at hp
  induction hp using TwoSidedIdeal.span_induction with
  | mem p hp =>
    rcases (show p = mon K [false,false] ∨ p = f from hp) with rfl | rfl
    · exact word_mem _ le_rfl
    · exact hf
  | zero => intro w _; simp
  | add a b _ _ ha hb => intro w hw; simp [ha w hw, hb w hw]
  | neg a _ ha => intro w hw; simp [ha w hw]
  | left_absorb a x _ hx => exact high_mul (Or.inr hx)
  | right_absorb a x _ hx => exact high_mul (Or.inl hx)

lemma finite_quotient (hw : ∀ w : Word, m ≤ w.length → mon K w ∈ I f) :
    FiniteDimensional K (NCPoly K ⧸ (I f).asIdeal) := by
  let q := Ideal.Quotient.mkₐ K (I f).asIdeal
  let S := (fun w => q (mon K w)) '' {w : Word | w.length < m}
  refine ⟨Submodule.fg_def.mpr ⟨S, (List.finite_length_lt Bool m).image _, ?_⟩⟩
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (I f).asIdeal x
  change q p ∈ Submodule.span K S
  induction p using ofWords with
  | h w =>
    by_cases h : w.length < m
    · exact Submodule.subset_span ⟨w,h,rfl⟩
    have hz : q (mon K w) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mpr (hw w (le_of_not_gt h)))
    rw [hz]
    exact Submodule.zero_mem _
  | ha a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hs c a ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end WordCriterion

open WordCriterion

theorem OMA.solution : type_of% @OMA.S_mo_452806_c2.main := by
  intro K _ f
  constructor
  · rintro ⟨_, m, _, hm, h₂⟩
    have hf := h₂ (gen f)
    obtain ⟨c,k,hc,hk,he⟩ := pure_part hf hm
    have hz : proj K (f - c • mon K (ys k)) = 0 := by
      rw [map_sub, map_smul, proj_y, he, sub_self]
    obtain ⟨d,hd,mix⟩ := bounded_mixed _ hz k
    exact ⟨hf,c,k,d,hc,hk,hd,mix,rank_necessary hm d⟩
  · rintro ⟨hf,c,k,d,hc,hk,hd,mix,n,hr⟩
    have hw := kill_long hc hd mix (strips hr)
    exact ⟨finite_quotient hw, n+2*k, by omega, lower hw, upper hf⟩
