import OMAStatements.S_oeis_a259569_c2

open OMA.S_oeis_a259569_c2 Finset Polynomial Module
noncomputable section
namespace Geometry259569
variable {n : ℕ}
abbrev Box (a b : Finset (I n)) : Set (I n × I n) :=
  {p | p.1 ∈ a ∧ p.2 ∈ b}

lemma score (w : V n) (i j : I n) :
    w ⬝ᵥ vertex i j = w ⬝ᵥ 1 + w i - w j := by
  simp only [vertex, dotProduct_sub, dotProduct_add, dotProduct_single, mul_one]

lemma isFace {a b : Finset (I n)} (ha : a.Nonempty) (hb : b.Nonempty)
    (hd : Disjoint a b) : Face (Box a b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  let w : V n := fun t => if t ∈ a then 1 else if t ∈ b then -1 else 0
  have ub (t) : w t ≤ 1 := by unfold w; split_ifs <;> norm_num
  have lb (t) : -1 ≤ w t := by unfold w; split_ifs <;> norm_num
  refine ⟨⟨(i,j), hi, hj⟩, w, w ⬝ᵥ 1 + 2, ?_, ?_⟩
  · have hl : IsLinearMap ℝ (fun x : V n => w ⬝ᵥ x) :=
      ⟨fun x y => dotProduct_add w x y, fun c x => dotProduct_smul c w x⟩
    apply convexHull_min _ (convex_halfSpace_le hl _)
    rintro _ ⟨u,v,_,rfl⟩
    change w ⬝ᵥ vertex u v ≤ _
    rw [score]
    linarith [ub u, lb v]
  · intro u v
    rw [score]
    change u ∈ a ∧ v ∈ b ↔ _
    constructor
    · rintro ⟨hu,hv⟩
      have hn := disjoint_left.mp hd
      refine ⟨fun h => hn hu (h.symm ▸ hv), ?_⟩
      have wu : w u = 1 := if_pos hu
      have wv : w v = -1 := by simp [w, hv, show v ∉ a from fun h => hn h hv]
      rw [wu,wv]
      ring
    · rintro ⟨_,h⟩
      have hu : w u = 1 := by linarith [ub u, lb v]
      have hv : w v = -1 := by linarith [ub u, lb v]
      unfold w at hu hv
      constructor
      · split_ifs at hu <;> first | assumption | norm_num at hu
      · split_ifs at hv <;> first | assumption | norm_num at hv

lemma smallNormals {F : Set (I n × I n)} (hall : ∀ i j, i ≠ j → (i,j) ∈ F) :
    finrank ℝ (normals F) ≤ 1 := by
  let e : normals F →ₗ[ℝ] ℝ :=
    { toFun := fun w => w.val 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hc (w : normals F) (i : I n) : w.val i = w.val 0 := by
    by_cases h : i = 0
    · rw [h]
    have he := w.property (i,0) (hall i 0 h) (0,i) (hall 0 i (Ne.symm h))
    simp only [score] at he
    linarith
  have hinj : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    funext i
    rw [hc u, hc v]
    exact h
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

lemma classify {F : Set (I n × I n)} (hf : Face F) (hr : 1 < finrank ℝ (normals F)) :
    ∃ a b : Finset (I n), a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ F = Box a b := by
  obtain ⟨⟨⟨i,j⟩, hp⟩, w,c,hle,he⟩ := hf
  have eq := ((he i j).mp hp).2
  rw [score] at eq
  have bound (u v : I n) (h : u ≠ v) : w ⬝ᵥ 1 + w u - w v ≤ c := by
    rw [← score]
    exact hle _ (subset_convexHull ℝ _ ⟨u,v,h,rfl⟩)
  have h0 : w ⬝ᵥ 1 ≤ c := by
    linarith [bound j i ((he i j).mp hp).1.symm]
  have allB (u v : I n) : w ⬝ᵥ 1 + w u - w v ≤ c := by
    by_cases h : u = v
    · subst v; linarith
    exact bound u v h
  have pos : w ⬝ᵥ 1 < c := by
    by_contra! h
    apply (not_le.mpr hr)
    apply smallNormals
    intro u v huv
    rw [he, score]
    exact ⟨huv, by linarith [allB u v, allB v u]⟩
  refine ⟨univ.filter (fun t => w t = w i), univ.filter (fun t => w t = w j),
    ⟨i, by simp⟩, ⟨j, by simp⟩, ?_, ?_⟩
  · simp only [disjoint_left, mem_filter, mem_univ, true_and]
    intro t h1 h2
    linarith
  · ext ⟨u,v⟩
    simp only [Box, Set.mem_ofPred_eq, he, score, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_,h⟩
      constructor <;> linarith [allB u j, allB i v]
    · rintro ⟨hu,hv⟩
      exact ⟨by intro h; subst v; linarith, by linarith⟩


lemma rankBox {a b : Finset (I n)} (ha : a.Nonempty) (hb : b.Nonempty)
    (hd : Disjoint a b) :
    finrank ℝ (normals (Box a b)) = 2 + (n + 1 - (a ∪ b).card) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  let e : normals (Box a b) →ₗ[ℝ] (ℝ × ℝ) × ({t // t ∉ a ∪ b} → ℝ) :=
    { toFun := fun w => ((w.val i, w.val j), fun t => w.val t.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective e := by
    intro u v h
    have hi' : u.val i = v.val i := congrArg (fun z => z.1.1) h
    have hj' : u.val j = v.val j := congrArg (fun z => z.1.2) h
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ a ∪ b
    · rcases mem_union.mp ht with ht | ht
      · have hu := u.property (t,j) ⟨ht,hj⟩ (i,j) ⟨hi,hj⟩
        have hv := v.property (t,j) ⟨ht,hj⟩ (i,j) ⟨hi,hj⟩
        simp only [score] at hu hv
        linarith
      · have hu := u.property (i,t) ⟨hi,ht⟩ (i,j) ⟨hi,hj⟩
        have hv := v.property (i,t) ⟨hi,ht⟩ (i,j) ⟨hi,hj⟩
        simp only [score] at hu hv
        linarith
    exact congrArg (fun z => z.2 ⟨t,ht⟩) h
  have hsur : Function.Surjective e := by
    rintro ⟨⟨x,y⟩,f⟩
    let w : V n := fun t => if h : t ∉ a ∪ b then f ⟨t,h⟩ else if t ∈ a then x else y
    have wa (t) (ht : t ∈ a) : w t = x := by simp [w,ht]
    have wb (t) (ht : t ∈ b) : w t = y := by
      simp [w,ht, show t ∉ a from fun h => disjoint_left.mp hd h ht]
    have hw : w ∈ normals (Box a b) := by
      intro p hp q hq
      rw [score, score, wa _ hp.1, wa _ hq.1, wb _ hp.2, wb _ hq.2]
    refine ⟨⟨w,hw⟩, ?_⟩
    change ((w i,w j), fun t : {t // t ∉ a ∪ b} => w t.val) = _
    rw [wa i hi, wb j hj]
    congr 1
    funext t
    exact dif_pos t.property
  rw [(LinearEquiv.ofBijective e ⟨hinj,hsur⟩).finrank_eq, finrank_prod, finrank_prod,
    finrank_pi, Fintype.card_subtype_compl]
  rw [show Fintype.card {x // x ∈ a ∪ b} = (a ∪ b).card from Fintype.card_coe _]
  simp [I]

def parts (s : Finset (I n)) := (s.powerset.erase ∅).erase s

lemma parts_iff {s a : Finset (I n)} :
    a ∈ parts s ↔ a ⊆ s ∧ a.Nonempty ∧ (s \ a).Nonempty := by
  simp only [parts, mem_erase, mem_powerset, nonempty_iff_ne_empty]
  constructor
  · rintro ⟨h,ha,hs⟩
    exact ⟨hs,ha,fun he => h (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp he))⟩
  · rintro ⟨hs,ha,h⟩
    exact ⟨by rintro rfl; simp at h,ha,hs⟩

lemma parts_card (s : Finset (I n)) (hs : s.Nonempty) :
    (parts s).card = 2 ^ s.card - 2 := by
  have h : s ∈ s.powerset.erase ∅ := by simp [hs.ne_empty]
  rw [parts, card_erase_of_mem h, card_erase_of_mem (by simp), card_powerset]
  omega



lemma box_eq {a b c d : Finset (I n)} (ha : a.Nonempty) (hb : b.Nonempty)
    (hc : c.Nonempty) (hd : d.Nonempty) (h : Box a b = Box c d) : a = c ∧ b = d := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨u,hu⟩ := hc
  obtain ⟨v,hv⟩ := hd
  have eq (x y) : x ∈ a ∧ y ∈ b ↔ x ∈ c ∧ y ∈ d :=
    Set.ext_iff.mp h (x,y)
  constructor
  · ext t
    exact ⟨fun ht => ((eq t j).mp ⟨ht,hj⟩).1, fun ht => ((eq t v).mpr ⟨ht,hv⟩).1⟩
  · ext t
    exact ⟨fun ht => ((eq i t).mp ⟨hi,ht⟩).2, fun ht => ((eq u t).mpr ⟨hu,ht⟩).2⟩

lemma count {k : ℕ} (hk : k < n) :
    T n k = (n+1).choose (k+2) * (2^(k+2) - 2) := by
  classical
  let S := powersetCard (k+2) (univ : Finset (I n))
  have sizes (s : Finset (I n)) (hs : s ∈ S) : s.card = k+2 :=
    (mem_powersetCard.mp hs).2
  have total : (S.sigma parts).card = (n+1).choose (k+2) * (2^(k+2) - 2) := by
    rw [card_sigma]
    calc
      _ = ∑ _s ∈ S, (2^(k+2) - 2 : ℕ) := by
        apply sum_congr rfl
        intro s hs
        have h := sizes s hs
        rw [parts_card s (card_pos.mp (by omega)),h]
      _ = _ := by simp [S, card_powersetCard, I]
  rw [T, if_neg (by omega : n ≠ 0), Nat.card_eq_fintype_card, Fintype.card_subtype, ← total]
  symm
  apply card_bij (fun p _ => Box p.2 (p.1 \ p.2))
  · rintro ⟨s,a⟩ h
    obtain ⟨hs,ha⟩ := mem_sigma.mp h
    obtain ⟨has,h₁,h₂⟩ := parts_iff.mp ha
    refine mem_filter.mpr ⟨mem_univ _, isFace h₁ h₂ disjoint_sdiff, ?_⟩
    change n + 1 - finrank ℝ (normals (Box a (s \ a))) = k
    rw [rankBox h₁ h₂ disjoint_sdiff, union_sdiff_of_subset has, sizes s hs]
    omega
  · rintro ⟨s,a⟩ h ⟨t,c⟩ g he
    obtain ⟨has,h₁,h₂⟩ := parts_iff.mp (mem_sigma.mp h).2
    obtain ⟨hct,h₃,h₄⟩ := parts_iff.mp (mem_sigma.mp g).2
    obtain ⟨hac,hd⟩ := box_eq h₁ h₂ h₃ h₄ he
    change a = c at hac
    change s \ a = t \ c at hd
    have hst : s = t := by
      calc
        s = a ∪ (s \ a) := (union_sdiff_of_subset has).symm
        _ = c ∪ (t \ c) := congrArg₂ (· ∪ ·) hac hd
        _ = t := union_sdiff_of_subset hct
    subst t c
    rfl
  · intro F h
    obtain ⟨hf,hr⟩ := (mem_filter.mp h).2
    obtain ⟨a,b,ha,hb,hd,rfl⟩ := classify hf (by omega)
    rw [rankBox ha hb hd] at hr
    have hbound : (a ∪ b).card ≤ n + 1 := by
      simpa [I] using card_le_univ (a ∪ b)
    have hpos := card_pos.mpr ha
    have hpos' := card_pos.mpr hb
    have hu := card_union_of_disjoint hd
    have he : (a ∪ b) \ a = b := by
      ext t
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun ht => disjoint_left.mp hd ht h⟩⟩
    refine ⟨⟨a ∪ b,a⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      parts_iff.mpr ⟨subset_union_left,ha,?_⟩⟩, ?_⟩
    · change (a ∪ b).card = k+2
      omega
    · exact he.symm ▸ hb
    · exact congrArg (Box a) he


lemma expandRow (n : ℕ) (y : ℤ[X]) :
    (X + y)^(n+1) =
      (∑ k ∈ range n, y^(k+2) * X^(n-k-1) * ((n+1).choose (k+2) : ℤ[X])) +
        y * X^n * (↑(n+1) : ℤ[X]) + X^(n+1) := by
  rw [add_comm X y, add_pow, sum_range_succ', sum_range_succ']
  simp only [Nat.zero_add, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, Nat.sub_zero, Nat.add_sub_cancel, one_mul, mul_one,
    show ∀ k, n+1-(k+1+1) = n-k-1 by intro k; omega] <;> rfl

end Geometry259569
open Geometry259569

theorem OMA.solution : type_of% @OMA.S_oeis_a259569_c2.main := by
  intro n
  rw [expandRow n 1, expandRow n 2]
  let f (y : ℤ[X]) (k : ℕ) := y^(k+2) * X^(n-k-1) * ((n+1).choose (k+2) : ℤ[X])
  trans (∑ k ∈ range n, f 2 k) - 2 * (∑ k ∈ range n, f 1 k)
  · rw [Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have h : 2 ≤ (2:ℕ)^(k+2) := by
      exact le_self_pow₀ (by decide) (by omega)
    rw [count (mem_range.mp hk)]
    unfold f
    simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat,
      map_mul, map_sub, map_pow, map_ofNat, map_natCast, one_pow]
    ring
  · unfold f
    ring

