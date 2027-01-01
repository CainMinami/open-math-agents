import OMAStatements.S_mo_161824_c2

open scoped Classical
open Finset OMA.S_mo_161824_c2

namespace WalshCounterexample

variable {k m : ℕ}

private def plane (k m : ℕ) : Finset (Bits k × Bits m) :=
  univ ×ˢ {0}

private def perp (k m : ℕ) : Finset (Bits k × Bits m) :=
  {0} ×ˢ univ

private lemma flipSign (z : ZMod 2) :
    (-1 : ℝ) ^ (1 + z).val = -((-1 : ℝ) ^ z.val) := by
  have hz : z = 0 ∨ z = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z
  rcases hz with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 by decide, show (1 + 1 : ZMod 2) = 0 by decide]

/-- Translation in one active coordinate pairs opposite signs. -/
private lemma vanish (y : Bits k × Bits m) (hy : y ∉ perp k m) :
    ∑ x ∈ plane k m, walsh x y = 0 := by
  have hn : y.1 ≠ 0 := by
    intro he
    exact hy (mem_product.mpr ⟨mem_singleton.mpr he, mem_univ _⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hone : y.1 i = 1 := ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hi)
  rw [plane, sum_product]
  simp only [sum_singleton]
  let f := fun x : Bits k => walsh (x, (0 : Bits m)) y
  have h : ∑ x, f x = ∑ x, -f x := by
    refine Fintype.sum_equiv (Equiv.addLeft (Pi.single i (1 : ZMod 2) : Bits k)) _ _ ?_
    intro x
    simp only [f, walsh, Equiv.coe_addLeft, add_dotProduct, single_dotProduct, one_mul,
      hone, add_assoc, flipSign, neg_neg]
  rw [sum_neg_distrib] at h
  change ∑ x, f x = 0
  linarith

private lemma bad {R C : Finset (Bits k × Bits m)}
    (hr : plane k m ⊆ R) (hc : C ⊆ univ \ perp k m) : singular R C := by
  classical
  let w := fun i => if i ∈ plane k m then (1 : ℝ) else 0
  have h0 : (0, 0) ∈ plane k m := by simp [plane]
  refine ⟨w, ⟨(0, 0), hr h0, by simp [w, h0]⟩, ?_⟩
  intro j hj
  rw [← sum_subset hr (by intro i _ hi; simp [w, hi])]
  refine Eq.trans (sum_congr rfl ?_) (vanish j (mem_sdiff.mp (hc hj)).2)
  intro i hi
  simp [w, hi]

private lemma sizes (k m : ℕ) :
    (univ : Finset (Bits k × Bits m)).card = 2 ^ (k+m) ∧
    (plane k m).card = 2 ^ k ∧ (perp k m).card = 2 ^ m := by
  simp [plane, perp, Bits, ZMod.card, pow_add]

/-- Count pairs containing the plane on the row side and missing its
annihilator on the column side. -/
private lemma count_event (k m d : ℕ) (ht : 2 ^ k ≤ d) :
    let N := 2 ^ (k + m)
    let S := (univ : Finset (Bits k × Bits m)).powersetCard d
    (N - 2 ^ k).choose (d - 2 ^ k) * (N - 2 ^ m).choose d ≤
      ((S ×ˢ S).filter (fun p : Finset (Bits k × Bits m) × Finset (Bits k × Bits m) =>
        singular p.1 p.2)).card := by
  classical
  intro N S
  obtain ⟨hN, hT, hP⟩ := sizes k m
  let T := plane k m
  let A := (univ \ T).powersetCard (d - 2 ^ k)
  let B := (univ \ perp k m).powersetCard d
  have hcard : (A ×ˢ B).card = (N - 2 ^ k).choose (d - 2 ^ k) * (N - 2 ^ m).choose d := by
    simp only [A, B, T, N, card_product, card_powersetCard,
      card_sdiff_of_subset (subset_univ _), hN, hT, hP]
  rw [← hcard]
  let g := fun p : Finset (Bits k × Bits m) × Finset (Bits k × Bits m) => (T ∪ p.1, p.2)
  have drop : ∀ p ∈ A ×ˢ B, (g p).1 \ T = p.1 := by
    intro p hp
    have hs := (mem_powersetCard.mp (mem_product.mp hp).1).1
    ext x
    simp only [g, mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, (mem_sdiff.mp (hs h)).2⟩⟩
  refine card_le_card_of_injOn g ?_ ?_
  · intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp ha
    obtain ⟨hsub', hsize'⟩ := mem_powersetCard.mp hb
    have hd : Disjoint T p.1 := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hsub hy)).2 hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hsize'⟩⟩, bad subset_union_left hsub'⟩
    change (T ∪ p.1).card = d
    rw [card_union_of_disjoint hd, hsize, show T.card = 2 ^ k from hT, Nat.add_sub_of_le ht]
  · intro p hp q hq he
    have he2 := congrArg Prod.snd he
    exact Prod.ext ((drop p hp).symm.trans ((congrArg (fun r => r.1 \ T) he).trans
      (drop q hq))) he2

private lemma row_count {N t d : ℕ} (ht : t ≤ d) :
    (N.choose d : ℝ) ≤ (N : ℝ) ^ t * ((N - t).choose (d - t) : ℝ) := by
  have h : N.choose d ≤ N ^ t * (N - t).choose (d - t) := by
    calc
      _ ≤ N.choose d * d.choose t := Nat.le_mul_of_pos_right _ (Nat.choose_pos ht)
      _ = N.choose t * (N - t).choose (d - t) := Nat.choose_mul ht
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  exact_mod_cast h

private lemma col_count {N b d : ℕ} {a : ℝ} (ha : 0 < a)
    (hd : d ≤ b) (he : a * N = (N : ℝ) - 2 * b) :
    a ^ d * (N.choose d : ℝ) ≤ ((N - b).choose d : ℝ) := by
  have hb : a * N ≤ ((N - b + 1 - d : ℕ) : ℝ) := by
    rw [he]
    have h : N ≤ (N - b + 1 - d) + 2 * b := by omega
    have h' : (N : ℝ) ≤ ↑(N - b + 1 - d) + 2 * (b : ℝ) := by exact_mod_cast h
    linarith
  calc
    _ ≤ a ^ d * ((N : ℝ) ^ d / d.factorial) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div d N) (by positivity)
    _ = (a * N) ^ d / d.factorial := by rw [mul_pow, mul_div_assoc]
    _ ≤ ((N - b + 1 - d : ℕ) : ℝ) ^ d / d.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb d) (by positivity)
    _ ≤ _ := Nat.pow_le_choose _ _

private lemma lower_bound {d : ℕ} {a : ℝ} (ha : 0 < a)
    (he : a = 1 - 2 / (2 : ℝ) ^ k)
    (ht : 2 ^ k ≤ d) (hd : d ≤ 2 ^ m) :
    a ^ d ≤ ((2 : ℝ) ^ (k + m)) ^ (2 ^ k) * singularProb k m d := by
  let N := 2 ^ (k + m)
  let S := (univ : Finset (Bits k × Bits m)).powersetCard d
  let E := (S ×ˢ S).filter (fun p : Finset (Bits k × Bits m) × Finset (Bits k × Bits m) =>
    singular p.1 p.2)
  have hN : d ≤ N := hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hs : S.card = N.choose d := by simp only [S, N, card_powersetCard, (sizes k m).1]
  have hpos : 0 < ((S ×ˢ S).card : ℝ) := by
    rw [card_product, hs]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hN) (Nat.choose_pos hN)
  have heq : a * N = (N : ℝ) - 2 * ((2 ^ m : ℕ) : ℝ) := by
    simp only [N, he, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, pow_add]
    field_simp
  have hcount : (((N - 2 ^ k).choose (d - 2 ^ k)) : ℝ) * ((N - 2 ^ m).choose d : ℝ)
      ≤ (E.card : ℝ) := by exact_mod_cast count_event k m d ht
  change a ^ d ≤ _ * ((E.card : ℝ) / (S ×ˢ S).card)
  rw [← mul_div_assoc, le_div_iff₀ hpos, card_product, hs, Nat.cast_mul]
  have hn : (N : ℝ) = (2 : ℝ) ^ (k + m) := by simp [N]
  rw [← hn]
  calc
    _ = (N.choose d : ℝ) * (a ^ d * (N.choose d : ℝ)) := by ring
    _ ≤ _ := mul_le_mul (row_count (N := N) ht) (col_count ha hd heq) (by positivity)
      (by positivity)
    _ = (N : ℝ) ^ (2 ^ k) * (((N - 2 ^ k).choose (d - 2 ^ k) : ℝ) *
        ((N - 2 ^ m).choose d : ℝ)) := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)

open Filter

/-- With d = n², the upper cutoff holds eventually. The extra factor
2^t in the second inequality will pay for forcing all t rows. -/
private lemma parameters (t L r : ℕ) {c a : ℝ} (hc : 0 < c) (hca : c < a) :
    ∃ n : ℕ, L ≤ n ∧ (n ^ 2) ^ r ≤ 2 ^ n ∧
      ((2 : ℝ) ^ n) ^ t * c ^ (n ^ 2) < a ^ (n ^ 2) := by
  have ha := hc.trans hca
  have hsmall := (tendsto_pow_const_div_const_pow_of_one_lt (2 * r)
    (by norm_num : (1 : ℝ) < 2)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hratio := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos hc ha).le ((div_lt_one ha).mpr hca)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ t))
  obtain ⟨n, hn, hnL, hn1, hn2⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop L).and (hsmall.and hratio))).exists
  refine ⟨n, hnL, ?_, ?_⟩
  · change (n : ℝ) ^ (2 * r) / 2 ^ n < 1 at hn1
    rw [div_lt_one (by positivity)] at hn1
    have hn3 : n ^ (2 * r) ≤ 2 ^ n := by exact_mod_cast hn1.le
    exact (pow_mul n 2 r).symm.le.trans hn3
  · change (c / a) ^ n < 1 / 2 ^ t at hn2
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at hn2
    have hp := pow_lt_pow_left₀ hn2 (by positivity) hn.ne'
    rw [mul_pow, ← pow_mul, Nat.mul_comm t n, pow_mul, ← pow_mul c, ← pow_mul a] at hp
    simpa only [sq] using hp

private lemma cube_le (n r : ℕ) (hn : 0 < n) (hr : 3 ≤ 2 * r) :
    n ^ 3 ≤ (n ^ 2) ^ r :=
  (Nat.pow_le_pow_right hn hr).trans (pow_mul n 2 r).le

private lemma prob_le_one (k m d : ℕ) : singularProb k m d ≤ 1 := by
  unfold singularProb
  dsimp only
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast card_filter_le _ _

end WalshCounterexample

open WalshCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_161824_c2.main := by
  constructor
  · refine ⟨zero_lt_one, 0, ?_⟩
    intro k m d _ _ _
    rw [one_pow]
    exact prob_le_one k m d
  rintro c ⟨hc, N₀, h⟩
  by_contra! hc1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (1 - c)) (by norm_num : (1 : ℝ) < 2)
  let a := 1 - 2 / (2 : ℝ) ^ k
  have hca : c < a := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 - c), mul_comm] at hk
    exact lt_sub_comm.mp ((div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr hk)
  obtain ⟨n, hlarge, hcut, hgap⟩ := parameters (2 ^ k) (N₀ + k + 2 ^ k) 1000 hc hca
  have hsum : N₀ + k ≤ n := (Nat.le_add_right _ _).trans hlarge
  have ht : 2 ^ k ≤ n := (Nat.le_add_left _ _).trans hlarge
  have hn : 0 < n := lt_of_lt_of_le (by positivity) ht
  have hnd : n ≤ n ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right n hn
  let m := n - k
  have hkm : k + m = n := Nat.add_sub_of_le ((Nat.le_add_left _ _).trans hsum)
  have hd : n ^ 2 ≤ 2 ^ m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ k)
    rw [← pow_add, hkm]
    calc
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ ht
      _ = n ^ 3 := by ring
      _ ≤ (n ^ 2) ^ 1000 := cube_le n 1000 hn (by decide)
      _ ≤ _ := hcut
  have hb := lower_bound (k := k) (m := m) (hc.trans hca) rfl (ht.trans hnd) hd
  have hN : N₀ ≤ 2 ^ n := ((Nat.le_add_right _ _).trans hsum).trans Nat.lt_two_pow_self.le
  have hu := h k m (n ^ 2) (by rwa [hkm]) (by rwa [hkm]) (by rwa [hkm])
  rw [hkm] at hb
  exact hgap.not_ge (hb.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
