import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1
import Mathlib

/-! Exact overlap frequencies and the finite second-moment bound for friendly bisections.
Credit: @Stefan2git. The graph probability/counting bridge is from the merged
proof of Green91.green_91. The combinatorial argument uses the oriented
bisection counts in Minzer, Sah and Sawhney, Sections 3 and 7. -/

namespace Green91Proof
open Finset Green91
open scoped Classical
abbrev V (m : ℕ) := Fin (2*m)
abbrev Graph (m : ℕ) := SimpleGraph (V m)
abbrev cuts (m : ℕ) := (univ : Finset (V m)).powersetCard m

/- Exact overlap frequencies for oriented balanced bipartitions. -/
theorem overlap_count {m : ℕ} (s : Finset (V m)) (hs : s.card = m) (k : ℕ) :
    ((cuts m).filter fun t => (t ∩ s).card = k).card = (m.choose k)^2 := by
  have he : ((cuts m).filter fun t => (t ∩ s).card = k).card =
      (s.powersetCard k ×ˢ sᶜ.powersetCard (m-k)).card := by
    refine card_bij' (fun t _ => (t ∩ s, t \ s)) (fun p _ => p.1 ∪ p.2) (fun t ht => ?_) (fun p hp => ?_)
      (fun t _ => sup_inf_sdiff t s) (fun p hp => ?_)
    · obtain ⟨hb, hk⟩ := mem_filter.mp ht
      have := (mem_powersetCard.mp hb).2
      have := card_sdiff_add_card_inter t s
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hk⟩,
        mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, by dsimp; omega⟩⟩
    all_goals
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      obtain ⟨has, hak⟩ := mem_powersetCard.mp ha
      obtain ⟨hbs, hbk⟩ := mem_powersetCard.mp hb
      have hd := subset_compl_iff_disjoint_right.mp hbs
    · have := card_le_card has
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint (hd.symm.mono_left has), hak, hbk]; omega
      · simp [union_inter_distrib_right, inter_eq_left.mpr has, disjoint_iff_inter_eq_empty.mp hd, hak]
    · exact Prod.ext (by simp [union_inter_distrib_right, inter_eq_left.mpr has, disjoint_iff_inter_eq_empty.mp hd])
        (by simp [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr has, sdiff_eq_self_of_disjoint hd])
  rw [he,card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,hs,
    show 2*m-m = m by omega, pow_two]
  rcases le_or_gt k m with h | h <;> simp [h, Nat.choose_eq_zero_of_lt]

/- Relabeling two balanced subsets by matching their four membership regions. -/
private lemma cell_card {m : ℕ} (x y : Finset (V m)) (hx : x.card = m) (hy : y.card = m) (i j : Bool) :
    Fintype.card {v // (decide (v ∈ x), decide (v ∈ y)) = (i,j)} =
      if i = j then (x ∩ y).card else m - (x ∩ y).card := by
  have := card_union_add_card_inter x y
  have := card_sdiff_add_card_inter x y
  have := card_sdiff_add_card_inter y x
  rw [inter_comm y x] at this
  cases i <;> cases j
  · rw [Fintype.card_of_subtype (x ∪ y)ᶜ (by simp), card_compl, Fintype.card_fin]; simp; omega
  · rw [Fintype.card_of_subtype (y \ x) (by simp [and_comm])]; simp; omega
  · rw [Fintype.card_of_subtype (x \ y) (by simp)]; simp; omega
  · rw [Fintype.card_of_subtype (x ∩ y) (by simp)]; simp

theorem relabel_cuts {m : ℕ} (a b s t : Finset (V m))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) :
    ∃ e : Equiv.Perm (V m), (∀ v, v ∈ a ↔ e v ∈ s) ∧ (∀ v, v ∈ b ↔ e v ∈ t) := by
  let f (c : Bool × Bool) : {v // (decide (v ∈ a), decide (v ∈ b)) = c} ≃
      {v // (decide (v ∈ s), decide (v ∈ t)) = c} :=
    Fintype.equivOfCardEq (by rw [cell_card a b ha hb, cell_card s t hs ht, hk])
  have h := Equiv.ofFiberEquiv_map f
  simp only [Prod.mk.injEq, decide_eq_decide] at h
  exact ⟨_, fun v => (h v).1.symm, fun v => (h v).2.symm⟩

theorem friendliness_relabel {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (s t : Finset (Fin n)) (h : ∀ v, v ∈ s ↔ e v ∈ t) (v : Fin n) :
    friendliness G s v = friendliness (e.simpleGraph G) t (e v) := by
  unfold friendliness
  congr 2
  all_goals
    apply card_equiv e
    simp [h]

def qualifies {m : ℕ} (h : ℝ) (G : Graph m) (s : Finset (V m)) : Prop :=
  ∀ v, h ≤ (friendliness G s v : ℝ)

noncomputable def joint {m : ℕ} (h : ℝ) (s t : Finset (V m)) : ℕ :=
  (univ.filter fun G : Graph m => qualifies h G s ∧ qualifies h G t).card

theorem joint_count_congr {m : ℕ} (a b s t : Finset (V m))
    (ha : a.card = m) (hb : b.card = m) (hs : s.card = m) (ht : t.card = m)
    (hk : (a ∩ b).card = (s ∩ t).card) (h : ℝ) : joint h a b = joint h s t := by
  obtain ⟨e,ea,eb⟩ := relabel_cuts a b s t ha hb hs ht hk
  unfold joint qualifies
  refine card_equiv e.simpleGraph fun G => ?_
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr (e.forall_congr fun v => by rw [friendliness_relabel G e a s ea])
    (e.forall_congr fun v => by rw [friendliness_relabel G e b t eb])

/- Uniform graph probability formula from the merged Green91.green_91 proof. -/
lemma prob_eq_ofReal_card_div (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    prob n P = ENNReal.ofReal (((univ.filter P).card : ℝ) / 2 ^ n.choose 2) := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    simpa [Set.preimage, SimpleGraph.adj_injective.eq_iff] using
      SimpleGraph.measurable_adj (measurableSet_singleton G.Adj)⟩
  have single (G : SimpleGraph (Fin n)) :
      SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩ {G} = 2⁻¹ ^ n.choose 2 := by
    have hp : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = 2⁻¹ := by ext; norm_num
    have hq : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by norm_num⟩) = 2⁻¹ := by ext; norm_num
    rw [SimpleGraph.binomialRandom_singleton, hp, hq, ← pow_add, Nat.add_sub_of_le, Nat.card_fin,
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    simpa [Set.ncard_eq_toFinset_card',SimpleGraph.edgeFinset] using! G.card_edgeFinset_le_card_choose_two
  rw [prob, show {G | P G} = ((univ.filter P : Finset _) : Set (SimpleGraph (Fin n))) by simp,
    ← MeasureTheory.sum_measure_singleton, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]
  simp only [single]
  simp [div_eq_mul_inv, ENNReal.inv_pow]

/- Exact first and second moments for balanced cuts in uniform random graphs. -/
noncomputable def count {m : ℕ} (h : ℝ) (G : Graph m) : ℕ :=
  ((cuts m).filter (qualifies h G)).card

private theorem cuts_nonempty (m : ℕ) : (cuts m).Nonempty :=
  powersetCard_nonempty.mpr (by simp; omega)

noncomputable def base (m : ℕ) := (cuts_nonempty m).choose

theorem base_card (m : ℕ) : (base m).card = m := (mem_powersetCard.mp (cuts_nonempty m).choose_spec).2

noncomputable def mate (m k : ℕ) : Finset (V m) :=
  Classical.epsilon fun t => t.card = m ∧ (t ∩ base m).card = k

theorem mate_spec {m k : ℕ} (hk : k ≤ m) :
    (mate m k).card = m ∧ (mate m k ∩ base m).card = k := by
  apply Classical.epsilon_spec (p := fun t : Finset (V m) => t.card = m ∧ (t ∩ base m).card = k)
  obtain ⟨t,ht⟩ : ((cuts m).filter fun t => (t ∩ base m).card = k).Nonempty := by
    rw [← card_pos,overlap_count _ (base_card _)]
    exact pow_pos (Nat.choose_pos hk) _
  exact ⟨t, by simpa [cuts] using ht⟩

noncomputable def single (m : ℕ) (h : ℝ) := joint h (base m) (base m)
noncomputable def pair (m : ℕ) (h : ℝ) (k : ℕ) := joint h (mate m k) (base m)

theorem joint_eq_pair {m} (h : ℝ) {s t : Finset (V m)} (hs : s ∈ cuts m) (ht : t ∈ cuts m) :
    joint h s t = pair m h (t ∩ s).card := by
  have sm := (mem_powersetCard.mp hs).2
  have tm := (mem_powersetCard.mp ht).2
  obtain ⟨hm,hi⟩ := mate_spec ((card_le_card (inter_subset_right (s₁:=t))).trans_eq sm)
  exact joint_count_congr _ _ _ _ sm tm hm (base_card m) (by rw [hi,inter_comm]) h

theorem first_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)) = ((2*m).choose m : ℝ) * single m h := by
  simp only [count,card_filter,Nat.cast_sum]
  rw [sum_comm]
  have same (s : Finset (V m)) (hs : s ∈ cuts m) :
      (∑ G : Graph m, ((if qualifies h G s then 1 else 0 : ℕ) : ℝ)) = single m h := by
    have hc := (mem_powersetCard.mp hs).2
    rw [single,← joint_count_congr s s _ _ hc hc (base_card m) (base_card m) (by simp [hc,base_card]) h,
      joint,card_filter,Nat.cast_sum]
    simp only [and_self_iff]
  rw [sum_congr rfl same, sum_const,nsmul_eq_mul]
  simp [cuts]

noncomputable def overlapSum (m : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * pair m h k

theorem second_moment (m : ℕ) (h : ℝ) :
    (∑ G : Graph m, (count h G : ℝ)^2) = ((2*m).choose m : ℝ) * overlapSum m h := by
  simp only [count,card_filter,Nat.cast_sum,pow_two,sum_mul_sum]
  rw [sum_comm]
  have block (s : Finset (V m)) (hs : s ∈ cuts m) :
      (∑ G : Graph m, ∑ t ∈ cuts m, ((if qualifies h G s then 1 else 0 : ℕ) : ℝ) *
        ((if qualifies h G t then 1 else 0 : ℕ) : ℝ)) = overlapSum m h := by
    rw [sum_comm]
    have maps (t : Finset (V m)) (_ : t ∈ cuts m) : (t ∩ s).card ∈ range (m+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans_eq (mem_powersetCard.mp hs).2))
    calc
      _ = ∑ t ∈ cuts m, (pair m h (t ∩ s).card : ℝ) := by
        refine sum_congr rfl fun t ht => ?_
        rw [← joint_eq_pair h hs ht,joint,card_filter,Nat.cast_sum]
        refine sum_congr rfl fun G _ => ?_
        by_cases a : qualifies h G s <;> by_cases b : qualifies h G t <;> simp [a,b]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' maps fun k => (pair m h k : ℝ)]
        simp [overlap_count s (mem_powersetCard.mp hs).2,overlapSum]
  rw [sum_congr rfl block,sum_const,nsmul_eq_mul]
  simp [cuts]

noncomputable def hits (m : ℕ) (h : ℝ) : Finset (Graph m) :=
  univ.filter fun G => 0 < count h G

theorem finite_second_moment_bound (m : ℕ) (h : ℝ) :
    ((2*m).choose m : ℝ) * (single m h : ℝ)^2 ≤ ((hits m h).card : ℝ) * overlapSum m h := by
  have H := sq_sum_le_card_mul_sum_sq (s:=hits m h) (f:=fun G : Graph m => (count h G : ℝ))
  have key (f : ℕ → ℝ) (hf : f 0 = 0) : ∑ G ∈ hits m h, f (count h G) = ∑ G : Graph m, f (count h G) :=
    sum_filter_of_ne fun G _ nz => Nat.pos_of_ne_zero fun hn => nz (by rw [hn,hf])
  rw [key (fun n => n) Nat.cast_zero,key (fun n => (n : ℝ)^2) (by simp),first_moment,second_moment] at H
  have bpos : (0 : ℝ) < (2*m).choose m := by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  refine le_of_mul_le_mul_left ?_ bpos
  linarith

/- Finite lower bound for the overlap formulation. -/
theorem probability_of_strict_overlap_bound (m : ℕ) (h C : ℝ) (hc : 0 < C)
    (bound : (2 : ℝ)^((2*m).choose 2) * overlapSum m h <
      C * ((2*m).choose m : ℝ) * (single m h : ℝ)^2) :
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G =>
      ∃ s : Finset (V m), s.card = m ∧ ∀ v, h ≤ (friendliness G s v : ℝ)) := by
  have hp : 0 < single m h := by
    refine Nat.pos_of_ne_zero fun z => ?_
    have : 0 ≤ (2 : ℝ)^((2*m).choose 2) * overlapSum m h := by
      exact mul_nonneg (pow_nonneg zero_le_two _) (sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    rw [z] at bound
    simp at bound
    linarith
  have dp : (0 : ℝ) < 2^((2*m).choose 2) := by positivity
  have out : (2 : ℝ)^((2*m).choose 2) ≤ ((hits m h).card : ℝ) * C := by
    have ap : (0 : ℝ) < (2*m).choose m * (single m h : ℝ)^2 :=
      mul_pos (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))
        (pow_pos (by exact_mod_cast hp) _)
    refine le_of_mul_le_mul_right ?_ ap
    nlinarith [mul_le_mul_of_nonneg_left bound.le (Nat.cast_nonneg (α:=ℝ) (hits m h).card),
      mul_le_mul_of_nonneg_left (finite_second_moment_bound m h) dp.le]
  rw [prob_eq_ofReal_card_div]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ dp, inv_mul_le_iff₀ hc]
  refine out.trans_eq ((mul_comm _ _).trans ?_)
  congr 3
  ext G
  simp [hits,count,cuts,card_pos,Finset.Nonempty,qualifies]

end Green91Proof

open Green91Proof in
theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1.H1 := by
  intro m h
  refine ⟨base m,mate m,base_card m,fun k hk => mate_spec hk,?_⟩
  intro C hc hb
  apply probability_of_strict_overlap_bound m h C hc
  unfold overlapSum single pair joint qualifies
  simp only [and_self_iff]
  convert hb
