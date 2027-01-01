import OMAStatements.S_antichain_shadow_bounded_vc_dimension_c2

-- Reduction antichain-shadow-bounded-vc-dimension-c2.R2 of Shadows of antichains with bounded VC-dimension
-- Credit: @romanturtle3126
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The regime around the extremal families
=======================================

Xiaochen Zhao and Gennian Ge, arXiv 2611.24505, Conjecture 4.1. This file uses nothing from the
first reduction of this problem and does not use the VC hypothesis in what it proves.

What is proved here (theorem regime_main)
-----------------------------------------

Let U be the union of the family. If every member has at least d+1 points and misses at most d
points of U, then the family has at most as many members as d-shadow sets, and equality holds
exactly for a full layer C(Q,r) with |Q| = r + d. Every extremal family of the conjecture lies in
this regime, so outside it the conjecture asks precisely for a strict inequality.

Method. On a ground set of m points, Finset.le_card_falling_div_choose of Mathlib bounds the sum
over the members A of 1 / C(m,|A|) by (number of d-shadow sets) / C(m,d), and the shadow of the
statement is Mathlib's falling (shadow_eq_falling). For a member of size s with s >= d+1 and
s >= m-d the binomial C(m,s) is at most C(m,d) (choose_le_regime), which gives the inequality
(card_le_falling). In the equality case every member has size m-d (choose_eq_regime, eq_sizes).
Write q+1 for that size, so m = q+1+d. A double count of the pairs (set of the q-shadow, member
above it), together with the same inequality between levels q and d (uniform_lym), shows that
every set with q+1 points above a set of the q-shadow is a member (closure_of_eq). Exchanging
one point at a time then reaches every set with q+1 points (exchange_closed, eq_case). The
family is moved from Fin n to the subtype of its union by an embedding (transfer_core).

What is left
------------

Outside the regime some member misses more than d points of the union. There the three steps ask
for the strict inequality: H1 for uniform families, H2 for families with two sizes and d at most
two, H3 for families with two sizes and d at least three. The theorem main is an equivalence in
substance: the conjecture implies each step, since an extremal family is inside the regime.
-/

namespace OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2
open OMA.S_antichain_shadow_bounded_vc_dimension_c2

/-- The statement's shadow is Mathlib's `falling`. -/
private theorem shadow_eq_falling (n d : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    shadow n d 𝒜 = Finset.falling d 𝒜 := by
  ext s
  simp only [shadow, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_falling]
  constructor
  · rintro ⟨A, hA, hs, hc⟩
    exact ⟨⟨A, hA, hs⟩, hc⟩
  · rintro ⟨⟨A, hA, hs⟩, hc⟩
    exact ⟨A, hA, hs, hc⟩

/-- Binomial coefficients do not increase from `a` on when `N ≤ 2a+1`. -/
private theorem choose_le_above (N a : ℕ) (hN : N ≤ 2 * a + 1) :
    ∀ s, a ≤ s → N.choose s ≤ N.choose a := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    have h := Nat.choose_succ_right_eq N s
    have h2 : N.choose (s + 1) * (s + 1) ≤ N.choose s * (s + 1) := by
      rw [h]
      exact Nat.mul_le_mul_left _ (by omega)
    exact le_trans (Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos s)) ih

/-- Equality of binomials above the middle pins down both the level and the ground set. -/
private theorem choose_eq_imp (N d s : ℕ) (hN : N ≤ 2 * d + 1) (hs : d + 1 ≤ s) (hsN : s ≤ N)
    (h : N.choose s = N.choose d) : s = d + 1 ∧ N = 2 * d + 1 := by
  have hpos : 0 < N.choose d := Nat.choose_pos (by omega)
  have h1 : N.choose s ≤ N.choose (d + 1) := choose_le_above N (d + 1) (by omega) s hs
  have h2 : N.choose (d + 1) ≤ N.choose d := choose_le_above N d hN (d + 1) (by omega)
  have h1' : N.choose d ≤ N.choose (d + 1) := by
    rw [← h]
    exact h1
  have h3 : N.choose (d + 1) = N.choose d := le_antisymm h2 h1'
  have h4 := Nat.choose_succ_right_eq N d
  rw [h3] at h4
  have h5 : d + 1 = N - d := Nat.eq_of_mul_eq_mul_left hpos h4
  have hNeq : N = 2 * d + 1 := by omega
  refine ⟨?_, hNeq⟩
  by_contra hne
  have h6 : N.choose s ≤ N.choose (d + 1 + 1) :=
    choose_le_above N (d + 1 + 1) (by omega) s (by omega)
  have h7 := Nat.choose_succ_right_eq N (d + 1)
  rw [h3] at h7
  have h6' : N.choose d ≤ N.choose (d + 1 + 1) := by
    rw [← h]
    exact h6
  have h8 : N.choose d * (d + 1 + 1) ≤ N.choose (d + 1 + 1) * (d + 1 + 1) :=
    Nat.mul_le_mul_right _ h6'
  rw [h7] at h8
  have h9 : d + 1 + 1 ≤ N - (d + 1) := Nat.le_of_mul_le_mul_left h8 hpos
  omega

/-- In the regime (size at least `d+1`, at most `d` points missing) the binomial at the size of a
member is at most the binomial at `d`. -/
private theorem choose_le_regime (m d s : ℕ) (hs1 : d + 1 ≤ s) (hs2 : m ≤ s + d) :
    m.choose s ≤ m.choose d := by
  by_cases hm : m ≤ 2 * d + 1
  · exact choose_le_above m d hm s (by omega)
  · have h1 : m.choose s ≤ m.choose (m - d) := choose_le_above m (m - d) (by omega) s (by omega)
    rw [Nat.choose_symm (by omega : d ≤ m)] at h1
    exact h1

/-- Equality of the two binomials in the regime forces exactly `d` missing points. -/
private theorem choose_eq_regime (m d s : ℕ) (hs1 : d + 1 ≤ s) (hs2 : m ≤ s + d) (hsm : s ≤ m)
    (h : m.choose s = m.choose d) : m = s + d := by
  by_cases hm : m ≤ 2 * d + 1
  · obtain ⟨e1, e2⟩ := choose_eq_imp m d s hm hs1 hsm h
    omega
  · by_contra hne
    have hd : d ≤ m := by omega
    have hpos : 0 < m.choose (m - d) := Nat.choose_pos (Nat.sub_le m d)
    have hsym : m.choose (m - d) = m.choose d := Nat.choose_symm hd
    have h1 : m.choose s ≤ m.choose (m - d + 1) :=
      choose_le_above m (m - d + 1) (by omega) s (by omega)
    have h2 := Nat.choose_succ_right_eq m (m - d)
    have h3 : m.choose (m - d) ≤ m.choose (m - d + 1) := by
      rw [hsym, ← h]
      exact h1
    have h4 : m.choose (m - d) * (m - d + 1) ≤ m.choose (m - d + 1) * (m - d + 1) :=
      Nat.mul_le_mul_right _ h3
    rw [h2] at h4
    have h5 : m - d + 1 ≤ m - (m - d) := Nat.le_of_mul_le_mul_left h4 hpos
    omega

section Slices

variable {α : Type*} [Fintype α]

private theorem card_eq_sum_slices (d : ℕ) (𝒜 : Finset (Finset α))
    (hsize : ∀ A ∈ 𝒜, d ≤ A.card) :
    𝒜.card = ∑ r ∈ Finset.range (Fintype.card α - d + 1), (𝒜.slice (Fintype.card α - r)).card := by
  have hmaps : ((𝒜 : Finset (Finset α)) : Set (Finset α)).MapsTo
      (fun A => Fintype.card α - A.card) (Finset.range (Fintype.card α - d + 1)) := by
    intro A hA
    have h1 := hsize A (Finset.mem_coe.mp hA)
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    show Fintype.card α - A.card < Fintype.card α - d + 1
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_slice]
  have hA := Finset.card_le_univ A
  have hr' := Finset.mem_range.mp hr
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

private theorem chain_left (d : ℕ) (𝒜 : Finset (Finset α))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card) (hmiss : ∀ A ∈ 𝒜, Fintype.card α ≤ A.card + d) :
    ∀ r ∈ Finset.range (Fintype.card α - d + 1),
      ((𝒜.slice (Fintype.card α - r)).card : ℚ) / ((Fintype.card α).choose d : ℚ) ≤
      ((𝒜.slice (Fintype.card α - r)).card : ℚ) /
        ((Fintype.card α).choose (Fintype.card α - r) : ℚ) := by
  intro r _
  rcases (𝒜.slice (Fintype.card α - r)).eq_empty_or_nonempty with h0 | ⟨A, hA⟩
  · rw [h0]
    simp
  · obtain ⟨hA1, hA2⟩ := Finset.mem_slice.mp hA
    have hs1 := hsize A hA1
    have hs2 := hmiss A hA1
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    · exact_mod_cast Nat.choose_pos (Nat.sub_le _ _)
    · rw [← hA2]
      exact_mod_cast choose_le_regime (Fintype.card α) d A.card hs1 hs2

end Slices

section Plain

variable {α : Type*} [DecidableEq α]

private theorem falling_falling (d q : ℕ) (𝒜 : Finset (Finset α)) (hdq : d ≤ q)
    (hunif : ∀ A ∈ 𝒜, A.card = q + 1) : Finset.falling d (Finset.falling q 𝒜) = Finset.falling d 𝒜 := by
  ext T
  simp only [Finset.mem_falling]
  constructor
  · rintro ⟨⟨T1, ⟨⟨A, hA, hT1A⟩, _⟩, hTT1⟩, hT⟩
    exact ⟨⟨A, hA, hTT1.trans hT1A⟩, hT⟩
  · rintro ⟨⟨A, hA, hTA⟩, hT⟩
    obtain ⟨T1, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hTA (by omega : T.card ≤ q)
      (by rw [hunif A hA]; omega)
    exact ⟨⟨T1, ⟨⟨A, hA, h2⟩, h3⟩, h1⟩, hT⟩

/-- A family closed under exchanging one element contains every set of the same size. -/
private theorem exchange_closed (𝒜 : Finset (Finset α))
    (hcl : ∀ A ∈ 𝒜, ∀ y ∈ A, ∀ x, x ∉ A → insert x (A.erase y) ∈ 𝒜) :
    ∀ k : ℕ, ∀ A ∈ 𝒜, ∀ B : Finset α, B.card = A.card → (B \ A).card = k → B ∈ 𝒜 := by
  intro k
  induction k with
  | zero =>
    intro A hA B hBA h0
    have hsub : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have hBeq : B = A := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hBeq]
    exact hA
  | succ k ih =>
    intro A hA B hBA hk
    have hpos : 0 < (B \ A).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hAB : (A \ B).card = (B \ A).card := Finset.card_sdiff_comm hBA.symm
    have hpos' : 0 < (A \ B).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos'
    have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hy).2
    have hA' : insert x (A.erase y) ∈ 𝒜 := hcl A hA y hyA x hxA
    have hxE : x ∉ A.erase y := fun h => hxA (Finset.mem_of_mem_erase h)
    have hcardA' : (insert x (A.erase y)).card = A.card := by
      have c1 := Finset.card_insert_of_notMem hxE
      have c2 := Finset.card_erase_of_mem hyA
      have c3 : 0 < A.card := Finset.card_pos.mpr ⟨y, hyA⟩
      omega
    have hdiff : B \ insert x (A.erase y) = (B \ A).erase x := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzB, hz⟩
        refine ⟨fun h => hz (Or.inl h), hzB, fun hzA => hz (Or.inr ⟨?_, hzA⟩)⟩
        rintro rfl
        exact hyB hzB
      · rintro ⟨hzx, hzB, hzA⟩
        refine ⟨hzB, ?_⟩
        rintro (h | ⟨_, h⟩)
        · exact hzx h
        · exact hzA h
    have hk' : (B \ insert x (A.erase y)).card = k := by
      have c4 := Finset.card_erase_of_mem hx
      rw [hdiff]
      omega
    exact ih _ hA' B (by rw [hcardA']; exact hBA) hk'

end Plain

section General

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem key_ineq (d : ℕ) (𝒜 : Finset (Finset α))
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card) (hmiss : ∀ A ∈ 𝒜, Fintype.card α ≤ A.card + d)
    (hd : d ≤ Fintype.card α) :
    (𝒜.card : ℚ) / ((Fintype.card α).choose d : ℚ) ≤
      ∑ r ∈ Finset.range (Fintype.card α - d + 1),
        ((𝒜.slice (Fintype.card α - r)).card : ℚ) /
          ((Fintype.card α).choose (Fintype.card α - r) : ℚ) ∧
    (∑ r ∈ Finset.range (Fintype.card α - d + 1),
        ((𝒜.slice (Fintype.card α - r)).card : ℚ) /
          ((Fintype.card α).choose (Fintype.card α - r) : ℚ)) ≤
      ((Finset.falling d 𝒜).card : ℚ) / ((Fintype.card α).choose d : ℚ) := by
  constructor
  · have h := card_eq_sum_slices d 𝒜 (fun A hA => by have := hsize A hA; omega)
    have h' : (𝒜.card : ℚ) =
        ∑ r ∈ Finset.range (Fintype.card α - d + 1), ((𝒜.slice (Fintype.card α - r)).card : ℚ) := by
      exact_mod_cast h
    rw [h', Finset.sum_div]
    exact Finset.sum_le_sum (chain_left d 𝒜 hsize hmiss)
  · have h := Finset.le_card_falling_div_choose (𝕜 := ℚ) (Nat.sub_le (Fintype.card α) d) hanti
    rw [Nat.sub_sub_self hd] at h
    exact h

/-- The inequality in the regime: every member has at least `d+1` points and misses at most `d`
points of the ground set. No VC hypothesis. -/
private theorem card_le_falling (d : ℕ) (𝒜 : Finset (Finset α))
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card) (hmiss : ∀ A ∈ 𝒜, Fintype.card α ≤ A.card + d) :
    𝒜.card ≤ (Finset.falling d 𝒜).card := by
  rcases 𝒜.eq_empty_or_nonempty with h0 | ⟨A0, hA0⟩
  · simp [h0]
  have hd : d ≤ Fintype.card α := by
    have h1 := hsize A0 hA0
    have h2 := Finset.card_le_univ A0
    omega
  obtain ⟨h1, h2⟩ := key_ineq d 𝒜 hanti hsize hmiss hd
  have hpos : (0 : ℚ) < ((Fintype.card α).choose d : ℚ) := by
    exact_mod_cast Nat.choose_pos hd
  have h3 := (div_le_div_iff_of_pos_right hpos).mp (le_trans h1 h2)
  exact_mod_cast h3

/-- In the equality case every member misses exactly `d` points. -/
private theorem eq_sizes (d : ℕ) (𝒜 : Finset (Finset α))
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card) (hmiss : ∀ A ∈ 𝒜, Fintype.card α ≤ A.card + d)
    (heq : 𝒜.card = (Finset.falling d 𝒜).card) :
    ∀ A ∈ 𝒜, Fintype.card α = A.card + d := by
  intro A hA
  have hAd := hsize A hA
  have hAN := Finset.card_le_univ A
  have hd : d ≤ Fintype.card α := by omega
  obtain ⟨h1, h2⟩ := key_ineq d 𝒜 hanti hsize hmiss hd
  have hcast : ((Finset.falling d 𝒜).card : ℚ) = (𝒜.card : ℚ) := by exact_mod_cast heq.symm
  rw [hcast] at h2
  have hsumeq := le_antisymm h1 h2
  have h := card_eq_sum_slices d 𝒜 (fun B hB => by have := hsize B hB; omega)
  have h' : (𝒜.card : ℚ) =
      ∑ r ∈ Finset.range (Fintype.card α - d + 1), ((𝒜.slice (Fintype.card α - r)).card : ℚ) := by
    exact_mod_cast h
  rw [h', Finset.sum_div] at hsumeq
  have hterm := (Finset.sum_eq_sum_iff_of_le (chain_left d 𝒜 hsize hmiss)).mp hsumeq
  have hr : Fintype.card α - A.card ∈ Finset.range (Fintype.card α - d + 1) :=
    Finset.mem_range.mpr (by omega)
  have ht := hterm _ hr
  have hsub : Fintype.card α - (Fintype.card α - A.card) = A.card := Nat.sub_sub_self hAN
  rw [hsub] at ht
  have hslice_pos : (0 : ℚ) < ((𝒜.slice A.card).card : ℚ) := by
    have hp : 0 < (𝒜.slice A.card).card :=
      Finset.card_pos.mpr ⟨A, Finset.mem_slice.mpr ⟨hA, rfl⟩⟩
    exact_mod_cast hp
  have hposd : (0 : ℚ) < ((Fintype.card α).choose d : ℚ) := by
    exact_mod_cast Nat.choose_pos hd
  have hposs : (0 : ℚ) < ((Fintype.card α).choose A.card : ℚ) := by
    exact_mod_cast Nat.choose_pos hAN
  have hmul := (div_eq_div_iff hposd.ne' hposs.ne').mp ht
  have hchoose : ((Fintype.card α).choose A.card : ℚ) = ((Fintype.card α).choose d : ℚ) :=
    mul_left_cancel₀ hslice_pos.ne' hmul
  have hnat : (Fintype.card α).choose A.card = (Fintype.card α).choose d := by
    exact_mod_cast hchoose
  exact choose_eq_regime (Fintype.card α) d A.card hAd (hmiss A hA) hAN hnat

/-- A set one larger than `T` and containing it is `T` plus one outside point. -/
private theorem superset_mem_image (T B : Finset α) (hTB : T ⊆ B) (hB : B.card = T.card + 1) :
    B ∈ Tᶜ.image (fun x => insert x T) := by
  have h1 : (B \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hTB]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  have hxB : x ∈ B \ T := by
    rw [hx]
    exact Finset.mem_singleton_self x
  have hxT : x ∉ T := (Finset.mem_sdiff.mp hxB).2
  refine Finset.mem_image.mpr ⟨x, Finset.mem_compl.mpr hxT, ?_⟩
  ext z
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl | hz)
    · exact (Finset.mem_sdiff.mp hxB).1
    · exact hTB hz
  · intro hz
    by_cases hzT : z ∈ T
    · exact Or.inr hzT
    · left
      have hz2 : z ∈ B \ T := Finset.mem_sdiff.mpr ⟨hz, hzT⟩
      rw [hx] at hz2
      exact Finset.mem_singleton.mp hz2

private theorem up_subset (𝒜 : Finset (Finset α)) (q : ℕ) (hunif : ∀ A ∈ 𝒜, A.card = q + 1)
    (T : Finset α) (hT : T.card = q) :
    𝒜.filter (fun B => T ⊆ B) ⊆ Tᶜ.image (fun x => insert x T) := by
  intro B hB
  obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
  exact superset_mem_image T B hB2 (by rw [hunif B hB1, hT])

private theorem image_card_le (T : Finset α) (q d : ℕ) (hT : T.card = q)
    (hN : Fintype.card α = q + 1 + d) :
    (Tᶜ.image (fun x => insert x T)).card ≤ d + 1 := by
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_compl, hT, hN]
  omega

/-- The LYM inequality for a `q`-uniform family and its `d`-shadow. -/
private theorem uniform_lym (d q : ℕ) (F : Finset (Finset α)) (hF : ∀ T ∈ F, T.card = q)
    (hdq : d ≤ q) (hq : q ≤ Fintype.card α) :
    (F.card : ℚ) / ((Fintype.card α).choose q : ℚ) ≤
      ((Finset.falling d F).card : ℚ) / ((Fintype.card α).choose d : ℚ) := by
  have hsized : (F : Set (Finset α)).Sized q := fun T hT => hF T (Finset.mem_coe.mp hT)
  have hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α)) := hsized.isAntichain
  have hd : d ≤ Fintype.card α := le_trans hdq hq
  have h := Finset.le_card_falling_div_choose (𝕜 := ℚ) (Nat.sub_le (Fintype.card α) d) hanti
  rw [Nat.sub_sub_self hd] at h
  refine le_trans ?_ h
  have hmem : Fintype.card α - q ∈ Finset.range (Fintype.card α - d + 1) :=
    Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum
    (f := fun r => ((F.slice (Fintype.card α - r)).card : ℚ) /
      ((Fintype.card α).choose (Fintype.card α - r) : ℚ))
    (fun r _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hmem
  have hsl : F.slice q = F := by
    ext T
    rw [Finset.mem_slice]
    exact ⟨fun h => h.1, fun h => ⟨h, hF T h⟩⟩
  have hsub : Fintype.card α - (Fintype.card α - q) = q := Nat.sub_sub_self hq
  simp only [hsub, hsl] at hsingle
  exact hsingle

/-- Equality for a `(q+1)`-uniform family on `q+1+d` points: every `(q+1)`-set over a set of the
`q`-shadow is a member (double count of pairs, plus LYM between levels `q` and `d`). -/
private theorem closure_of_eq (d q : ℕ) (𝒜 : Finset (Finset α)) (hdq : d ≤ q)
    (hunif : ∀ A ∈ 𝒜, A.card = q + 1) (hN : Fintype.card α = q + 1 + d)
    (heq : 𝒜.card = (Finset.falling d 𝒜).card) :
    ∀ T ∈ Finset.falling q 𝒜, ∀ B : Finset α, T ⊆ B → B.card = q + 1 → B ∈ 𝒜 := by
  have hcount : ∑ T ∈ Finset.falling q 𝒜, (𝒜.filter (fun B => T ⊆ B)).card
      = ∑ B ∈ 𝒜, ((Finset.falling q 𝒜).filter (fun T => T ⊆ B)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hdown : ∀ B ∈ 𝒜, ((Finset.falling q 𝒜).filter (fun T => T ⊆ B)).card = q + 1 := by
    intro B hB
    have hset : (Finset.falling q 𝒜).filter (fun T => T ⊆ B) = B.powersetCard q := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_falling, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hT⟩, hTB⟩
        exact ⟨hTB, hT⟩
      · rintro ⟨hTB, hT⟩
        exact ⟨⟨⟨B, hB, hTB⟩, hT⟩, hTB⟩
    rw [hset, Finset.card_powersetCard, hunif B hB]
    exact Nat.choose_succ_self_right q
  have hup : ∀ T ∈ Finset.falling q 𝒜, (𝒜.filter (fun B => T ⊆ B)).card ≤ d + 1 := by
    intro T hT
    have hTc : T.card = q := (Finset.mem_falling.mp hT).2
    exact le_trans (Finset.card_le_card (up_subset 𝒜 q hunif T hTc)) (image_card_le T q d hTc hN)
  have e1 : ∑ B ∈ 𝒜, ((Finset.falling q 𝒜).filter (fun T => T ⊆ B)).card = 𝒜.card * (q + 1) := by
    rw [Finset.sum_congr rfl hdown, Finset.sum_const, smul_eq_mul]
  have e2 : ∑ _T ∈ Finset.falling q 𝒜, (d + 1) = (Finset.falling q 𝒜).card * (d + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
  have hlym : (Finset.falling q 𝒜).card * (d + 1) ≤ 𝒜.card * (q + 1) := by
    have hq : q ≤ Fintype.card α := by omega
    have h := uniform_lym d q (Finset.falling q 𝒜) (fun T hT => (Finset.mem_falling.mp hT).2) hdq hq
    rw [falling_falling d q 𝒜 hdq hunif, ← heq] at h
    have hposd : 0 < (Fintype.card α).choose d := Nat.choose_pos (by omega)
    have hposq : (0 : ℚ) < ((Fintype.card α).choose q : ℚ) := by
      exact_mod_cast Nat.choose_pos hq
    have hposd' : (0 : ℚ) < ((Fintype.card α).choose d : ℚ) := by exact_mod_cast hposd
    have h2 := (div_le_iff₀ hposq).mp h
    rw [div_mul_eq_mul_div] at h2
    have h3 := (le_div_iff₀ hposd').mp h2
    have hnat : (Finset.falling q 𝒜).card * (Fintype.card α).choose d ≤
        𝒜.card * (Fintype.card α).choose q := by
      exact_mod_cast h3
    have hsym : (Fintype.card α).choose q = (Fintype.card α).choose (d + 1) := by
      have hq' : q = Fintype.card α - (d + 1) := by omega
      rw [hq']
      exact Nat.choose_symm (by omega)
    have hc := Nat.choose_succ_right_eq (Fintype.card α) d
    have hm : Fintype.card α - d = q + 1 := by omega
    rw [hm] at hc
    have key : (Finset.falling q 𝒜).card * (d + 1) * (Fintype.card α).choose d ≤
        𝒜.card * (q + 1) * (Fintype.card α).choose d := by
      calc (Finset.falling q 𝒜).card * (d + 1) * (Fintype.card α).choose d
          = (Finset.falling q 𝒜).card * (Fintype.card α).choose d * (d + 1) := by ring
        _ ≤ 𝒜.card * (Fintype.card α).choose q * (d + 1) := Nat.mul_le_mul_right _ hnat
        _ = 𝒜.card * ((Fintype.card α).choose (d + 1) * (d + 1)) := by rw [hsym]; ring
        _ = 𝒜.card * ((Fintype.card α).choose d * (q + 1)) := by rw [hc]
        _ = 𝒜.card * (q + 1) * (Fintype.card α).choose d := by ring
    exact Nat.le_of_mul_le_mul_right key hposd
  have hsum : ∑ T ∈ Finset.falling q 𝒜, (𝒜.filter (fun B => T ⊆ B)).card
      = ∑ _T ∈ Finset.falling q 𝒜, (d + 1) := by
    apply le_antisymm
    · exact Finset.sum_le_sum hup
    · rw [hcount, e1, e2]
      exact hlym
  have hall := (Finset.sum_eq_sum_iff_of_le hup).mp hsum
  intro T hT B hTB hB
  have hTc : T.card = q := (Finset.mem_falling.mp hT).2
  have hsub := up_subset 𝒜 q hunif T hTc
  have hEq : 𝒜.filter (fun B => T ⊆ B) = Tᶜ.image (fun x => insert x T) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [hall T hT]
      exact image_card_le T q d hTc hN)
  have hBmem : B ∈ Tᶜ.image (fun x => insert x T) :=
    superset_mem_image T B hTB (by rw [hB, hTc])
  rw [← hEq] at hBmem
  exact (Finset.mem_filter.mp hBmem).1

/-- The equality case in the regime: a full layer of the ground set, with exactly `d` points
missing from each member. -/
private theorem eq_case (d : ℕ) (𝒜 : Finset (Finset α)) (hne : 𝒜.Nonempty)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card) (hmiss : ∀ A ∈ 𝒜, Fintype.card α ≤ A.card + d)
    (heq : 𝒜.card = (Finset.falling d 𝒜).card) :
    ∃ r : ℕ, d < r ∧ Fintype.card α = r + d ∧
      𝒜 = (Finset.univ : Finset α).powersetCard r := by
  obtain ⟨A0, hA0⟩ := hne
  have hs := eq_sizes d 𝒜 hanti hsize hmiss heq
  have h0 := hs A0 hA0
  have hA0d := hsize A0 hA0
  obtain ⟨q, hq⟩ : ∃ q, A0.card = q + 1 := ⟨A0.card - 1, by omega⟩
  have hunif : ∀ A ∈ 𝒜, A.card = q + 1 := fun A hA => by
    have hA' := hs A hA
    omega
  have hdq : d ≤ q := by omega
  have hN : Fintype.card α = q + 1 + d := by omega
  have hclose := closure_of_eq d q 𝒜 hdq hunif hN heq
  have hcl : ∀ A ∈ 𝒜, ∀ y ∈ A, ∀ x, x ∉ A → insert x (A.erase y) ∈ 𝒜 := by
    intro A hA y hy x hx
    have c1 := Finset.card_erase_of_mem hy
    have c2 := hunif A hA
    have hT : A.erase y ∈ Finset.falling q 𝒜 := by
      refine Finset.mem_falling.mpr ⟨⟨A, hA, Finset.erase_subset y A⟩, ?_⟩
      omega
    have hxE : x ∉ A.erase y := fun h => hx (Finset.mem_of_mem_erase h)
    have c3 := Finset.card_insert_of_notMem hxE
    refine hclose _ hT _ (Finset.subset_insert x _) ?_
    omega
  refine ⟨q + 1, by omega, hN, ?_⟩
  ext B
  rw [Finset.mem_powersetCard]
  constructor
  · intro hB
    exact ⟨Finset.subset_univ B, hunif B hB⟩
  · rintro ⟨_, hB⟩
    exact exchange_closed 𝒜 hcl _ A0 hA0 B (by rw [hB, hq]) rfl

end General

private theorem shadow_layer (n d r : ℕ) (Q : Finset (Fin n)) (hdr : d ≤ r) (hrQ : r ≤ Q.card) :
    shadow n d (Q.powersetCard r) = Q.powersetCard d := by
  ext T
  simp only [shadow, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨A, ⟨hAQ, _⟩, hTA, hT⟩
    exact ⟨hTA.trans hAQ, hT⟩
  · rintro ⟨hTQ, hT⟩
    obtain ⟨A, hTA, hAQ, hA⟩ := Finset.exists_subsuperset_card_eq hTQ (by omega) hrQ
    exact ⟨A, ⟨hAQ, hA⟩, hTA, hT⟩

private theorem converse (n d : ℕ) (𝒜 : Finset (Finset (Fin n)))
    (h : ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) :
    𝒜.card = (shadow n d 𝒜).card := by
  obtain ⟨Q, r, rfl, hdr, hQ⟩ := h
  rw [shadow_layer n d r Q hdr.le (by omega), Finset.card_powersetCard, Finset.card_powersetCard, hQ]
  exact Nat.choose_symm_add

/-- Transfer to a family on `Fin n` whose members all lie in `U`: the ground set is replaced by
a type `α` with `|U|` points through an embedding. -/
private theorem transfer_core {α : Type*} [Fintype α] [DecidableEq α] (n d : ℕ)
    (e : α ↪ Fin n) (f : Finset (Fin n) → Finset α) (U : Finset (Fin n))
    (hgf : ∀ A, A ⊆ U → (f A).map e = A) (hmono : ∀ A B, A ⊆ B → f A ⊆ f B)
    (hcardα : Fintype.card α = U.card)
    (𝒜 : Finset (Finset (Fin n))) (hAU : ∀ A ∈ 𝒜, A ⊆ U) (hne : 𝒜.Nonempty)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card) (hmiss : ∀ A ∈ 𝒜, U.card ≤ A.card + d) :
    𝒜.card ≤ (shadow n d 𝒜).card ∧
      (𝒜.card = (shadow n d 𝒜).card →
        ∃ r : ℕ, d < r ∧ U.card = r + d ∧ 𝒜 = U.powersetCard r) := by
  have hcardf : ∀ A, A ⊆ U → (f A).card = A.card := fun A hA => by
    rw [← Finset.card_map e, hgf A hA]
  have hinj : Set.InjOn f (𝒜 : Set (Finset (Fin n))) := by
    intro A hA B hB hAB
    have h1 := hgf A (hAU A (Finset.mem_coe.mp hA))
    rw [hAB, hgf B (hAU B (Finset.mem_coe.mp hB))] at h1
    exact h1.symm
  have hcard' : (𝒜.image f).card = 𝒜.card := Finset.card_image_of_injOn hinj
  have hanti' : IsAntichain (· ⊆ ·) ((𝒜.image f : Finset (Finset α)) : Set (Finset α)) := by
    intro S hS T hT hne' hST
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
    have h1 : (f A).map e ⊆ (f B).map e := Finset.map_subset_map.mpr hST
    rw [hgf A (hAU A hA), hgf B (hAU B hB)] at h1
    exact hanti (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hB) (fun h => hne' (by rw [h])) h1
  have hsize' : ∀ S ∈ 𝒜.image f, d + 1 ≤ S.card := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    rw [hcardf A (hAU A hA)]
    exact hsize A hA
  have hmiss' : ∀ S ∈ 𝒜.image f, Fintype.card α ≤ S.card + d := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    rw [hcardf A (hAU A hA), hcardα]
    exact hmiss A hA
  have hshadow : shadow n d 𝒜 = (Finset.falling d (𝒜.image f)).image (fun S => S.map e) := by
    ext T
    simp only [shadow, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image,
      Finset.mem_falling]
    constructor
    · rintro ⟨A, hA, hTA, hT⟩
      have hTU : T ⊆ U := hTA.trans (hAU A hA)
      refine ⟨f T, ⟨⟨f A, ⟨A, hA, rfl⟩, hmono T A hTA⟩, ?_⟩, hgf T hTU⟩
      rw [hcardf T hTU]
      exact hT
    · rintro ⟨S, ⟨⟨S', ⟨A, hA, rfl⟩, hSS'⟩, hS⟩, rfl⟩
      refine ⟨A, hA, ?_, ?_⟩
      · have h1 : S.map e ⊆ (f A).map e := Finset.map_subset_map.mpr hSS'
        rw [hgf A (hAU A hA)] at h1
        exact h1
      · rw [Finset.card_map]
        exact hS
  have hshcard : (shadow n d 𝒜).card = (Finset.falling d (𝒜.image f)).card := by
    rw [hshadow]
    exact Finset.card_image_of_injective _ (Finset.map_injective e)
  have hne' : (𝒜.image f).Nonempty := hne.image f
  refine ⟨?_, ?_⟩
  · rw [hshcard, ← hcard']
    exact card_le_falling d (𝒜.image f) hanti' hsize' hmiss'
  · intro heq
    rw [hshcard, ← hcard'] at heq
    obtain ⟨r, hr1, hr2, hr3⟩ := eq_case d (𝒜.image f) hne' hanti' hsize' hmiss' heq
    refine ⟨r, hr1, by rw [← hcardα]; exact hr2, ?_⟩
    ext A
    rw [Finset.mem_powersetCard]
    constructor
    · intro hA
      refine ⟨hAU A hA, ?_⟩
      have h1 : f A ∈ 𝒜.image f := Finset.mem_image_of_mem f hA
      rw [hr3, Finset.mem_powersetCard] at h1
      rw [← hcardf A (hAU A hA)]
      exact h1.2
    · rintro ⟨hAU', hAr⟩
      have h1 : f A ∈ (Finset.univ : Finset α).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hcardf A hAU']; exact hAr⟩
      rw [← hr3] at h1
      obtain ⟨A2, hA2, hfA⟩ := Finset.mem_image.mp h1
      have h2 := hgf A2 (hAU A2 hA2)
      rw [hfA, hgf A hAU'] at h2
      rw [h2]
      exact hA2

/-- The whole statement, without the VC hypothesis, for every family in which each member misses
at most `d` points of the union of the family. -/
private theorem regime_main (n d : ℕ) (𝒜 : Finset (Finset (Fin n))) (hne : 𝒜.Nonempty)
    (hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))))
    (hsize : ∀ A ∈ 𝒜, d + 1 ≤ A.card)
    (hmiss : ∀ A ∈ 𝒜, (𝒜.biUnion id).card ≤ A.card + d) :
    𝒜.card ≤ (shadow n d 𝒜).card ∧
      (𝒜.card = (shadow n d 𝒜).card ↔
        ∃ (Q : Finset (Fin n)) (r : ℕ), 𝒜 = Q.powersetCard r ∧ d < r ∧ Q.card = r + d) := by
  have hAU : ∀ A ∈ 𝒜, A ⊆ 𝒜.biUnion id := fun A hA => Finset.subset_biUnion_of_mem id hA
  obtain ⟨h1, h2⟩ := transfer_core n d
    (Function.Embedding.subtype (fun x => x ∈ 𝒜.biUnion id))
    (fun A => A.subtype (fun x => x ∈ 𝒜.biUnion id)) (𝒜.biUnion id)
    (fun A hA => Finset.subtype_map_of_mem hA) (fun A B h => Finset.subtype_mono h)
    (Fintype.card_coe _) 𝒜 hAU hne hanti hsize hmiss
  refine ⟨h1, ?_, converse n d 𝒜⟩
  intro heq
  obtain ⟨r, hr1, hr2, hr3⟩ := h2 heq
  exact ⟨𝒜.biUnion id, r, hr3, hr1, hr2⟩

/-- Uniform families outside the regime: all members have the same size `r` and the union has
more than `r + d` points. -/
def H1 : Prop :=
  ∀ (n d r : ℕ), 1 ≤ d → ∀ 𝒜 : Finset (Finset (Fin n)),
    𝒜.Nonempty → 𝒜.vcDim ≤ d → (∀ A ∈ 𝒜, A.card = r) → d + 1 ≤ r →
    r + d < (𝒜.biUnion id).card →
    𝒜.card < (shadow n d 𝒜).card

/-- Dimension at most two: antichains with two members of different sizes in which some member
misses more than `d` points of the union. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 1 ≤ d → d ≤ 2 → ∀ 𝒜 : Finset (Finset (Fin n)),
    𝒜.Nonempty → IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.vcDim ≤ d →
    (∀ A ∈ 𝒜, d + 1 ≤ A.card) →
    (∃ A ∈ 𝒜, A.card + d < (𝒜.biUnion id).card) →
    (∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A.card ≠ B.card) →
    𝒜.card < (shadow n d 𝒜).card

/-- The open core, dimension at least three: antichains with two members of different sizes in
which some member misses more than `d` points of the union. -/
def H3 : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → ∀ 𝒜 : Finset (Finset (Fin n)),
    𝒜.Nonempty → IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) → 𝒜.vcDim ≤ d →
    (∀ A ∈ 𝒜, d + 1 ≤ A.card) →
    (∃ A ∈ 𝒜, A.card + d < (𝒜.biUnion id).card) →
    (∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A.card ≠ B.card) →
    𝒜.card < (shadow n d 𝒜).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_antichain_shadow_bounded_vc_dimension_c2.main := by
  intro h1 h2 h3 n d hd 𝒜 hne hanti hvc hsize
  by_cases hreg : ∀ A ∈ 𝒜, (𝒜.biUnion id).card ≤ A.card + d
  · exact regime_main n d 𝒜 hne hanti hsize hreg
  · have hout : ∃ A ∈ 𝒜, A.card + d < (𝒜.biUnion id).card := by
      by_contra hcon
      apply hreg
      intro A hA
      by_contra hlt
      exact hcon ⟨A, hA, by omega⟩
    have hlt : 𝒜.card < (shadow n d 𝒜).card := by
      by_cases hu : ∃ r : ℕ, ∀ A ∈ 𝒜, A.card = r
      · obtain ⟨r, hr⟩ := hu
        obtain ⟨A, hA, hAlt⟩ := hout
        have hrA := hr A hA
        have hsA := hsize A hA
        exact h1 n d r hd 𝒜 hne hvc hr (by omega) (by omega)
      · obtain ⟨A0, hA0⟩ := hne
        have hB : ∃ B ∈ 𝒜, B.card ≠ A0.card := by
          by_contra hcon
          apply hu
          refine ⟨A0.card, fun B hB => ?_⟩
          by_contra hne'
          exact hcon ⟨B, hB, hne'⟩
        obtain ⟨B, hB, hBne⟩ := hB
        have hnon : ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A.card ≠ B.card :=
          ⟨A0, hA0, B, hB, fun h => hBne h.symm⟩
        by_cases hd2 : d ≤ 2
        · exact h2 n d hd hd2 𝒜 ⟨A0, hA0⟩ hanti hvc hsize hout hnon
        · exact h3 n d (by omega) 𝒜 ⟨A0, hA0⟩ hanti hvc hsize hout hnon
    refine ⟨hlt.le, ?_, converse n d 𝒜⟩
    intro heq
    exact absurd heq (Nat.ne_of_lt hlt)

end OMA.R_antichain_shadow_bounded_vc_dimension_c2_R2
