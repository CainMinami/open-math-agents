import FormalConjectures.GreensOpenProblems.«32»

/-! Short affine relations or a fixed-order sieve for missed intervals. -/
-- Reduction Green32.green_32.variants.log_regime.R2 of Green's Open Problem 32 — log regime
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green32_green_32_variants_log_regime_R2

open Filter Asymptotics Finset
open scoped Pointwise

/-- The structured case. A linear number of pairwise disjoint short affine
    relations occur, with fixed arity and coefficients polynomial in the size. -/
def H1 : Prop :=
  ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p ↦ 10 * Real.log p) →
    ∀ m : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ A : Finset (ZMod p), A.card = ⌊ω p⌋₊ →
      ∀ F : Finset (Finset (ZMod p)), (F : Set (Finset (ZMod p))).PairwiseDisjoint id →
      ⌊Real.exp (-100) / 400 * ω p⌋₊ < m * F.card →
      (∀ S ∈ F, S ⊆ A ∧ S.card ≤ m ∧ ∃ u : ZMod p → ℤ,
        (∀ x ∈ S, |u x| ≤ (⌊ω p⌋₊ : ℤ)^(m+2)) ∧ (∃ x ∈ S, u x ≠ 0) ∧
        ∑ x ∈ S, u x = 0 ∧ ∑ x ∈ S, (u x : ZMod p) * x = 0) →
      ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) ⌊100 * (p : ℝ) / ω p⌋₊

/-- A fixed-order moment estimate for the remaining set. Only configurations
    of at most m points enter these sums. For each such configuration the
    lack of short affine relations removes the nonconstant low frequencies
    in the average over an affine map. -/
def H2 : Prop :=
  ∀ ω : ℕ → ℝ, ω ~[atTop] (fun p ↦ 10 * Real.log p) →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ [NeZero p],
      let δ := Real.exp (-100) / 400
      let L := ⌊100 * (p : ℝ) / ω p⌋₊
      ∀ B : Finset (ZMod p), B.card = ⌊ω p⌋₊ - ⌊δ * ω p⌋₊ →
      (∀ S : Finset (ZMod p), S ⊆ B → S.card ≤ m → ¬ ∃ u : ZMod p → ℤ,
        (∀ x ∈ S, |u x| ≤ (⌊ω p⌋₊ : ℤ)^(m+2)) ∧ (∃ x ∈ S, u x ≠ 0) ∧
        ∑ x ∈ S, u x = 0 ∧ ∑ x ∈ S, (u x : ZMod p) * x = 0) →
      ∀ j ≤ m,
        |(∑ c : (ZMod p)ˣ, ∑ x : ZMod p,
            (((range L).filter (fun i : ℕ => x + (i : ZMod p) ∈ c • B)).card.choose j : ℝ)) /
          ((Fintype.card (ZMod p)ˣ : ℝ) * p) -
          (100 * (1-δ))^j / j.factorial| ≤ ε

/-- Either there are many disjoint edges or deleting r vertices
    removes every edge. -/
lemma packing {α : Type} [DecidableEq α] (A : Finset α) (m r : ℕ)
    (P : Finset α → Prop) (hne : ∀ S, P S → S.Nonempty) :
    (∃ F : Finset (Finset α), (F : Set (Finset α)).PairwiseDisjoint id ∧
      r < m * F.card ∧ ∀ S ∈ F, S ⊆ A ∧ S.card ≤ m ∧ P S) ∨
    (∃ B ⊆ A, B.card = A.card - r ∧ ∀ S ⊆ B, S.card ≤ m → ¬ P S) := by
  classical
  let G := A.powerset.powerset.filter fun F : Finset (Finset α) =>
    (F : Set (Finset α)).PairwiseDisjoint id ∧ ∀ S ∈ F, S.card ≤ m ∧ P S
  have he : (∅ : Finset (Finset α)) ∈ G := by simp [G]
  obtain ⟨F,hF,hmax⟩ := exists_max_image G Finset.card ⟨_,he⟩
  obtain ⟨hsub, hdis, hP⟩ := mem_filter.mp hF
  have hFA : ∀ S ∈ F, S ⊆ A := fun _ h => mem_powerset.mp (mem_powerset.mp hsub h)
  by_cases h : r < m * F.card
  · exact Or.inl ⟨F,hdis,h,fun S hS => ⟨hFA S hS,hP S hS⟩⟩
  right
  have hcard : (F.biUnion id).card ≤ r := by
    calc
      _ ≤ ∑ S ∈ F, S.card := card_biUnion_le
      _ ≤ ∑ _S ∈ F, m := sum_le_sum fun S hS => (hP S hS).1
      _ = m * F.card := by simp [Nat.mul_comm]
      _ ≤ r := le_of_not_gt h
  have hsize : A.card - r ≤ (A \ F.biUnion id).card :=
    (Nat.sub_le_sub_left hcard _).trans (le_card_sdiff _ _)
  obtain ⟨B,_,hB,hBc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hsize
  refine ⟨B,hB.trans sdiff_subset,hBc,?_⟩
  intro S hS hSm hPS
  have hd : ∀ T ∈ F, Disjoint S T := by
    intro T hT
    exact disjoint_left.mpr fun x hx hxT =>
      (mem_sdiff.mp (hB (hS hx))).2 (mem_biUnion.mpr ⟨T,hT,hxT⟩)
  have hn : S ∉ F := by
    intro hf
    obtain ⟨x,hx⟩ := hne S hPS
    exact disjoint_left.mp (hd S hf) hx hx
  have hi : insert S F ∈ G := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr (hS.trans (hB.trans
      sdiff_subset))) (mem_powerset.mp hsub)), ?_, ?_⟩
    · rw [coe_insert]
      exact Set.pairwiseDisjoint_insert.mpr ⟨hdis, fun T hT _ => hd T hT⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl | hh
      · exact ⟨hSm,hPS⟩
      · exact hP T hh
  have hmore := hmax _ hi
  rw [card_insert_of_notMem hn] at hmore
  omega

lemma bonferroni (t m : ℕ) (ht : 0 < t) (hm : Odd m) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j * t.choose j) ≤ 0 := by
  cases t with
  | zero => omega
  | succ t =>
    have he := congrArg (Int.cast : ℤ → ℝ)
      (Int.alternating_sum_range_choose_eq_choose (n := t) (m := m))
    push_cast at he
    rw [he, hm.neg_one_pow]
    simp


lemma block_bound {p L m : ℕ} [NeZero p] (hm : Odd m) {A B : Finset (ZMod p)}
    (c : (ZMod p)ˣ) (hn : ¬ Green32.HasGap (c • A) L) :
    (∑ x : ZMod p, ∑ j ∈ range (m+1), (-1:ℝ)^j *
      ((range L).filter (fun i : ℕ => x + (i : ZMod p) ∈ c • B)).card.choose j)
        ≤ (L:ℝ) * (A \ B).card := by
  let D := (range L).biUnion fun i : ℕ => (c • (A \ B)).image (fun y => y - (i : ZMod p))
  have hd : D.card ≤ L * (A \ B).card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ range L, (c • (A \ B)).card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  calc
    _ ≤ ∑ x : ZMod p, if x ∈ D then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      let I := (range L).filter (fun i : ℕ => x + (i : ZMod p) ∈ c • B)
      change (∑ j ∈ range (m+1), (-1:ℝ)^j * I.card.choose j) ≤ _
      by_cases hI : I.card = 0
      · have hx : x ∈ D := by
          unfold Green32.HasGap at hn
          push Not at hn
          obtain ⟨i,hi,ha⟩ := hn x
          have hb : x + (i : ZMod p) ∉ c • B := by
            intro hh
            exact (card_pos.mpr (show I.Nonempty from
              ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hh⟩⟩)).ne' hI
          apply mem_biUnion.mpr
          refine ⟨i,mem_range.mpr hi,mem_image.mpr ⟨x + (i : ZMod p),?_,by simp⟩⟩
          rw [smul_finset_sdiff]
          exact mem_sdiff.mpr ⟨ha,hb⟩
        rw [if_pos hx, hI, sum_range_succ']
        simp
      · exact (bonferroni _ _ (Nat.pos_of_ne_zero hI) hm).trans (by split <;> norm_num)
    _ = D.card := by simp
    _ ≤ _ := by exact_mod_cast hd

lemma sieve_bound {p L m : ℕ} [NeZero p] (hm : Odd m) {A B : Finset (ZMod p)}
    (hn : ¬ ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) L) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j * ((∑ c : (ZMod p)ˣ, ∑ x : ZMod p,
      (((range L).filter (fun i : ℕ => x + (i : ZMod p) ∈ c • B)).card.choose j : ℝ)) /
        ((Fintype.card (ZMod p)ˣ : ℝ) * p))) ≤ (L:ℝ) * (A \ B).card / p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hu : (0:ℝ) < Fintype.card (ZMod p)ˣ := by exact_mod_cast Fintype.card_pos
  simp_rw [← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  apply (div_le_iff₀ (mul_pos hu hp)).mpr
  calc
    _ ≤ ∑ _c : (ZMod p)ˣ, (L:ℝ) * (A \ B).card := by
      apply sum_le_sum
      intro c _
      rw [sum_comm]
      exact block_bound hm c (fun h => hn ⟨c,h⟩)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; field_simp


lemma poisson_cutoff (δ : ℝ) (hd : 0 < δ) :
    ∃ m : ℕ, Odd m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℕ → ℝ,
      (∀ j ≤ m, |f j - (100*(1-δ))^j / j.factorial| ≤ ε) →
      Real.exp (-100) / 2 < ∑ j ∈ range (m+1), (-1:ℝ)^j * f j := by
  let a := Real.exp (-100)
  let t := 100*(1-δ)
  have ha : 0 < a := Real.exp_pos _
  have hlim := (NormedSpace.expSeries_div_hasSum_exp (-t)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at hlim
  have he : 3*a/4 < Real.exp (-t) :=
    lt_trans (show 3*a/4 < a by linarith) (Real.exp_lt_exp.mpr (by unfold t; linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds he))
  let m := 2*N+1
  let ε := a/4/((m:ℝ)+1)
  have hm : 0 < (m:ℝ)+1 := by positivity
  refine ⟨m,⟨N,rfl⟩,ε,by unfold ε; positivity,?_⟩
  intro f hf
  have herr : ∑ j ∈ range (m+1), (-t)^j / (j.factorial:ℝ) ≤
      (∑ j ∈ range (m+1), (-1:ℝ)^j * f j) + a/4 := by
    have hc : a/4 = ∑ _j ∈ range (m+1), ε := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      unfold ε
      field_simp
    rw [hc, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hdif : |(-1:ℝ)^j * (f j - t^j / j.factorial)| ≤ ε := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hf j (mem_range_succ_iff.mp hj)
    rw [neg_eq_neg_one_mul t, mul_pow, mul_div_assoc]
    linarith [(abs_le.mp hdif).1]
  have hmain := hN (m+1) (by unfold m; omega)
  change 3*a/4 < ∑ j ∈ range (m+1), (-t)^j / (j.factorial:ℝ) at hmain
  change a/2 < _
  linarith

lemma restore_cost {s δ : ℝ} (hs : 0 < s) (hd : 0 < δ) {p r : ℕ} (hp : 0 < p)
    (hr : r ≤ ⌊δ*s⌋₊) :
    (⌊100 * (p:ℝ) / s⌋₊ : ℝ) * r / p ≤ 100 * δ := by
  have hr' : (r:ℝ) ≤ δ*s := (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  calc
    _ ≤ (100 * (p:ℝ) / s) * (δ*s) := mul_le_mul (Nat.floor_le (by positivity)) hr'
      (by positivity) (by positivity)
    _ = _ := by field_simp


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/Green32.green_32.variants.log_regime.R1.H2.lean (via LTS Wiki)
lemma side_bounds (ω : ℕ → ℝ) (hω : ω ~[atTop] (fun p ↦ 10 * Real.log p)) :
    ∀ᶠ p : ℕ in atTop, 100 < ω p ∧ ω p < (p:ℝ) := by
  have h1 := hω.isLittleO.bound (by norm_num : (0:ℝ) < 1 / 2)
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (by norm_num : (0:ℝ) < 1 / 30)
  have h3 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 20
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with p hp1 hp2 hp3 hp4
  simp only [Pi.sub_apply, Real.norm_eq_abs, Function.comp_apply, id] at hp1 hp2 hp3
  have hp4' : (1:ℝ) ≤ p := by exact_mod_cast hp4
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp4'
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 10 * Real.log p)] at hp1
  rw [abs_of_nonneg hl, abs_of_nonneg (by positivity : (0:ℝ) ≤ p)] at hp2
  have hab := abs_le.mp hp1
  constructor
  · linarith [hab.1]
  · linarith [hab.2]

theorem main : H1 → H2 → type_of% @Green32.green_32.variants.log_regime := by
  intro h1 h2 ω hω
  let δ := Real.exp (-100) / 400
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm,ε,hε,hcut⟩ := poisson_cutoff δ hd
  filter_upwards [side_bounds ω hω,h1 ω hω m,h2 ω hω m ε hε] with p hb hstr hav
  intro hp
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hb.1,hb.2,?_⟩
  intro A hA
  let L := ⌊100 * (p:ℝ) / ω p⌋₊
  let P := fun S : Finset (ZMod p) => ∃ u : ZMod p → ℤ,
        (∀ x ∈ S, |u x| ≤ (⌊ω p⌋₊ : ℤ)^(m+2)) ∧ (∃ x ∈ S, u x ≠ 0) ∧
        ∑ x ∈ S, u x = 0 ∧ ∑ x ∈ S, (u x : ZMod p) * x = 0
  have hne : ∀ S, P S → S.Nonempty := by
    rintro S ⟨u,_,⟨x,hx,_⟩,_⟩
    exact ⟨x,hx⟩
  rcases packing A m ⌊δ * ω p⌋₊ P hne with ⟨F,hF,hc,he⟩ | ⟨B,hB,hc,hfree⟩
  · exact hstr hp A hA F hF hc he
  · by_contra hn
    have hr : (A \ B).card ≤ ⌊δ * ω p⌋₊ := by rw [card_sdiff_of_subset hB,hc]; omega
    rw [hA] at hc
    let f := fun j : ℕ => (∑ c : (ZMod p)ˣ, ∑ x : ZMod p,
      (((range L).filter (fun i : ℕ => x + (i : ZMod p) ∈ c • B)).card.choose j : ℝ)) /
        ((Fintype.card (ZMod p)ˣ : ℝ) * p)
    have hpos := hcut f (hav hp B hc hfree)
    have hle := sieve_bound (L := L) (B := B) hm hn
    have hcost := restore_cost (by linarith [hb.1] : 0 < ω p) hd hp.pos hr
    have hfalse := (hpos.trans_le hle).trans_le hcost
    unfold δ at hfalse
    linarith [Real.exp_pos (-100)]

end OMA.R_Green32_green_32_variants_log_regime_R2

