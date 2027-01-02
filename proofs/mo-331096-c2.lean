import OMAStatements.S_mo_331096_c2

namespace OMA.S_mo_331096_c2
open Finset

lemma wire_card (d : ℕ) : Fintype.card (Wire d) = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => exact Fintype.card_sum.trans (by rw [ih, pow_succ, mul_two])

lemma halves {d w : ℕ} (hw : w ≤ 2 ^ (d+1)) :
    (w+1)/2 ≤ 2^d ∧ w/2 ≤ 2^d := by
  rw [pow_succ] at hw
  omega

lemma prefix_card (d w : ℕ) (hw : w ≤ 2^d) : (prefixWord d w).card = w := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero] at hw
    interval_cases w <;> simp [prefixWord]
  | succ d ih =>
    obtain ⟨hl, hr⟩ := halves hw
    rw [prefixWord, card_disjSum, ih _ hl, ih _ hr]
    omega

lemma prefix_mono (d : ℕ) {v w : ℕ} (h : v ≤ w) : prefixWord d v ⊆ prefixWord d w := by
  induction d generalizing v w with
  | zero =>
    simp only [prefixWord]
    split_ifs <;> first | omega | simp
  | succ d ih => exact disjSum_mono (ih (by omega)) (ih (by omega))

variable {α : Type} [DecidableEq α]

lemma side_iff (m a b u v : Finset α) :
    (side m a b = u ∧ side m b a = v) ↔
    (a = side m u v ∧ b = side m v u) := by
  constructor <;> rintro ⟨rfl, rfl⟩ <;> grind [side]

lemma profile_card (a b : Finset α) :
    2 * (a ∩ b).card + (singles a b).card = a.card + b.card := by
  have := card_sdiff_add_card_eq_card (inter_subset_union : a ∩ b ⊆ a ∪ b)
  have := card_union_add_card_inter a b
  unfold singles
  omega

lemma split_cards {D S A : Finset α} (h : Disjoint D S) (ha : A ⊆ S) :
    (D ∪ (S \ A)).card = D.card + (S.card - A.card) ∧
    (D ∪ A).card = D.card + A.card :=
  ⟨card_sdiff_of_subset ha ▸ card_union_of_disjoint (h.mono_right sdiff_subset),
    card_union_of_disjoint (h.mono_right ha)⟩

/- 每个开关掩码唯一分解成同位线对上的自由掩码和分给右侧的异位线对。
用目标右侧原有的异位线对作对称差即可恢复交换掩码。 -/
lemma masks [Fintype α] (a b : Finset α) (f : Finset α → Finset α → ℕ) :
    (∑ m : Finset α, f (side m a b) (side m b a)) =
    2 ^ (Fintype.card α - (singles a b).card) *
      ∑ A ∈ (singles a b).powerset,
        f ((a ∩ b) ∪ (singles a b \ A)) ((a ∩ b) ∪ A) := by
  rw [← card_compl, ← card_powerset, ← smul_eq_mul, ← sum_const, ← sum_product']
  refine sum_nbij' (fun m => (m \ singles a b, side m b a \ (a ∩ b)))
    (fun p => p.1 ∪ singles p.2 (b \ a)) ?_ (fun _ _ => mem_univ _) ?_ ?_ ?_
  all_goals
    intros
    try congr 1
    all_goals (try ext) <;> grind [singles, side, mem_compl]

lemma count_step (d w : ℕ) (a b : Word d) :
    multiplicity (d+1) w (a.disjSum b) =
    2 ^ (2 ^ d - (singles a b).card) *
      ∑ A ∈ (singles a b).powerset,
        multiplicity d ((w+1)/2) ((a ∩ b) ∪ (singles a b \ A)) *
        multiplicity d (w/2) ((a ∩ b) ∪ A) := by
  rw [← wire_card d, ← masks a b (fun u v =>
    multiplicity d ((w+1)/2) u * multiplicity d (w/2) v)]
  change (∑ c : Word d × Settings d × Settings d,
    if run (d+1) c (prefixWord (d+1) w) = a.disjSum b then 1 else 0) = _
  refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun m _ => ?_)
  simp only [Fintype.sum_prod_type, multiplicity, sum_mul_sum, ite_zero_mul_ite_zero]
  simp [prefixWord, run, side_iff]

lemma decomp (d : ℕ) (y : Word (d+1)) :
    ∃ a b : Word d, y = a.disjSum b :=
  ⟨toLeft y, toRight y, toLeft_disjSum_toRight.symm⟩

lemma score_step (d : ℕ) (a b : Word d) :
    score (d+1) (a.disjSum b) =
      splitCount d (score d) (a ∩ b) (singles a b) := by
  simp [score]

lemma count_formula (d w : ℕ) (hw : w ≤ 2^d) (y : Word d) :
    multiplicity d w y = if y.card = w then score d y else 0 := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero] at hw
    interval_cases w <;> revert y <;> decide
  | succ d ih =>
    obtain ⟨a,b,rfl⟩ := decomp d y
    obtain ⟨hl, hr⟩ := halves hw
    have hc := profile_card a b
    rw [count_step, score_step, card_disjSum, splitCount, powersetCard_eq_filter, sum_filter,
      ← mul_ite_zero, ite_sum_zero]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    have hs := mem_powerset.mp hA
    have := card_le_card hs
    obtain ⟨hu,hv⟩ := split_cards (D := a ∩ b) (S := singles a b) disjoint_sdiff hs
    rw [ih _ hl, ih _ hr, hu, hv]
    split_ifs <;> omega

/- 异位线对数每增加一，中心二项式系数至多翻倍，而自由开关数减少一。 -/
lemma middle_step (s : ℕ) :
    (s+1).choose ((s+1)/2) ≤ 2 * s.choose (s/2) := by
  rw [two_mul]
  cases (s+1)/2 with
  | zero =>
    have := Nat.choose_pos (Nat.div_le_self s 2)
    rw [Nat.choose_zero_right]
    omega
  | succ k => exact Nat.add_le_add (Nat.choose_le_middle k s) (Nat.choose_le_middle (k+1) s)

lemma factor_anti {n s t : ℕ} (h : s ≤ t) (ht : t ≤ n) :
    2 ^ (n-t) * t.choose (t/2) ≤ 2 ^ (n-s) * s.choose (s/2) := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    refine (Nat.mul_le_mul_left _ (middle_step t)).trans (le_of_eq_of_le ?_ (ih (by omega)))
    rw [← mul_assoc, ← pow_succ, show n-(t+1)+1 = n-t by omega]

lemma lower_pos (d w : ℕ) : 0 < lower d w := by
  induction d generalizing w <;> simp [lower, Nat.choose_pos (Nat.div_le_self _ 2), *]

lemma split_upper (d w : ℕ) (D S : Word d)
    (hd : Disjoint D S) (hw : 2 * D.card + S.card = w)
    (ih : ∀ z : Word d, score d z ≤ 2 ^ peakExp d z.card) :
    splitCount d (score d) D S ≤ 2 ^ (2^d - S.card) * S.card.choose (S.card/2) *
      (2 ^ peakExp d ((w+1)/2) * 2 ^ peakExp d (w/2)) := by
  rw [splitCount, mul_assoc]
  refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun A hA => ?_).trans_eq
    (by rw [card_powersetCard, smul_eq_mul]))
  obtain ⟨ha,he⟩ := mem_powersetCard.mp hA
  obtain ⟨hu,hv⟩ := split_cards hd ha
  exact Nat.mul_le_mul ((ih _).trans_eq (by congr 2; omega)) ((ih _).trans_eq (by congr 2; omega))

lemma score_bounds (d w : ℕ) (y : Word d) (hy : y.card = w) :
    lower d w ≤ score d y ∧ score d y ≤ 2 ^ peakExp d w := by
  induction d generalizing w with
  | zero => simp [score, lower, peakExp]
  | succ d ih =>
    obtain ⟨a,b,rfl⟩ := decomp d y
    rw [card_disjSum] at hy
    let D := a ∩ b
    let S := singles a b
    have hw : 2 * D.card + S.card = w := (profile_card a b).trans hy
    have hd : Disjoint D S := disjoint_sdiff
    have hn : D.card + S.card ≤ 2^d := by
      rw [← card_union_of_disjoint hd, ← wire_card d]
      exact card_le_univ _
    have hhi : S.card ≤ min w (2^(d+1) - w) := by rw [pow_succ]; omega
    have ht : min w (2^(d+1) - w) ≤ 2^d := by rw [pow_succ]; omega
    rw [score_step, peakExp, pow_add, pow_add, lower]
    constructor
    · refine (Nat.mul_le_mul_right _ (factor_anti hhi ht)).trans ?_
      rw [splitCount, mul_assoc]
      refine Nat.mul_le_mul_left _ (le_of_eq_of_le ?_ (card_nsmul_le_sum (S.powersetCard (S.card/2)) _
        (lower d ((w+1)/2) * lower d (w/2)) fun A hA => ?_))
      · rw [card_powersetCard, smul_eq_mul]
      obtain ⟨ha,he⟩ := mem_powersetCard.mp hA
      obtain ⟨hu,hv⟩ := split_cards hd ha
      exact Nat.mul_le_mul (ih _ (D ∪ (S \ A)) (by omega)).1 (ih _ (D ∪ A) (by omega)).1
    · have hfac := factor_anti (show w % 2 ≤ S.card by omega) (hhi.trans ht)
      rw [show w%2/2 = 0 by omega, Nat.choose_zero_right, mul_one] at hfac
      refine (split_upper d w D S hd hw fun z => (ih _ z rfl).2).trans ?_
      rw [mul_assoc (2 ^ (2^d - w%2))]
      exact Nat.mul_le_mul_right _ hfac

/- 前缀的两个子字互相嵌套，只有零个或一个异位线对，分配唯一。 -/
lemma prefix_peak (d w : ℕ) (hw : w ≤ 2^d) :
    score d (prefixWord d w) = 2 ^ peakExp d w := by
  induction d generalizing w with
  | zero => simp [score, peakExp]
  | succ d ih =>
    obtain ⟨hl,hr⟩ := halves hw
    have h : prefixWord d (w/2) ⊆ prefixWord d ((w+1)/2) := prefix_mono d (by omega)
    have hs : (prefixWord d ((w+1)/2) \ prefixWord d (w/2)).card = w%2 := by
      rw [card_sdiff_of_subset h, prefix_card _ _ hl, prefix_card _ _ hr]
      omega
    rw [prefixWord, score_step, singles, union_eq_left.mpr h, inter_eq_right.mpr h,
      splitCount, hs, show w%2/2 = 0 by omega, powersetCard_zero, sum_singleton,
      sdiff_empty, union_sdiff_of_subset h, union_empty, ih _ hl, ih _ hr, peakExp,
      pow_add, pow_add, mul_assoc]

/- 把前缀中的一对 11 和一对 00 改成两对 10。
偶重量时末层的计数因子至多为峰值因子的 1/2，奇重量时至多为 3/4。 -/
lemma gap_factor (n s p : ℕ) (hs : s = p+2) (hp : p ≤ 1) (hn : s ≤ n) :
    4 * (2^(n-s) * s.choose (s/2)) = (2+p) * 2^(n-p) := by
  rw [show n-p = n-s+2 by omega, pow_add, mul_left_comm, mul_left_comm (2+p)]
  subst s
  interval_cases p <;> rfl

lemma gap_witness (d w : ℕ) (hw : 2 ≤ w) (hn : w+2 ≤ 2^d) :
    ∃ y : Word d, y.card = w ∧ 4 * score d y ≤ (2+w%2) * 2 ^ peakExp d w := by
  cases d with
  | zero => rw [pow_zero] at hn; omega
  | succ d =>
    rw [pow_succ] at hn
    let a := prefixWord d ((w+1)/2+1)
    let b := prefixWord d (w/2-1)
    have ha : a.card = (w+1)/2+1 := prefix_card _ _ (by omega)
    have hb : b.card = w/2-1 := prefix_card _ _ (by omega)
    have h : b ⊆ a := prefix_mono d (by omega)
    have hs : (a \ b).card = w%2+2 := by rw [card_sdiff_of_subset h]; omega
    have hu := split_upper d w b (a \ b) disjoint_sdiff (by omega)
      fun z => (score_bounds d _ z rfl).2
    refine ⟨a.disjSum b, by rw [card_disjSum]; omega, ?_⟩
    rw [score_step, singles, union_eq_left.mpr h, inter_eq_right.mpr h]
    apply (Nat.mul_le_mul_left 4 hu).trans
    rw [← mul_assoc, gap_factor (2^d) _ (w%2) hs (by omega) (by omega), peakExp, pow_add, pow_add]
    exact le_of_eq (by ring)

/- 重量至多一时上下界一致，因此重量二时上面的例子也达到下界。 -/
lemma thin (d w : ℕ) (hw : w ≤ 1) : lower d w = 2 ^ peakExp d w := by
  induction d generalizing w with
  | zero => simp [lower, peakExp]
  | succ d ih =>
    have := @Nat.one_le_two_pow d
    have ht : min w (2^(d+1) - w) = w := by rw [pow_succ]; omega
    rw [peakExp, pow_add, pow_add, lower, ht, show w%2 = w by omega, show w/2 = 0 by omega,
      Nat.choose_zero_right, mul_one, ih _ (by omega), ih _ (by omega), mul_assoc]

lemma two_lower (d : ℕ) (hn : 4 ≤ 2^d) : 2 * lower d 2 = 2 ^ peakExp d 2 := by
  cases d with
  | zero => rw [pow_zero] at hn; omega
  | succ d =>
    have ht : min 2 (2^(d+1) - 2) = 2 := by omega
    rw [pow_succ] at hn
    rw [peakExp, pow_add, pow_add, lower, ht, thin d 1 le_rfl,
      show 2^d-2%2 = 2^d-2+2 by omega, pow_add, show Nat.choose 2 (2/2) = 2 by rfl]
    ring

lemma profile_mem (d w : ℕ) (y : Word d) (hy : y.card = w) :
    score d y ∈ profileValues d w := by
  cases d with
  | zero => simp [score, profileValues]
  | succ d =>
    obtain ⟨a,b,rfl⟩ := decomp d y
    rw [card_disjSum] at hy
    rw [profileValues, score_step]
    exact mem_biUnion.mpr ⟨a ∩ b, mem_univ _, mem_image.mpr ⟨singles a b, mem_filter.mpr
      ⟨mem_powerset.mpr (subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff.symm⟩),
        (profile_card a b).trans hy⟩, rfl⟩⟩

/- 每个压缩状态都有一个具体输出，可把其中所有的异位线对朝左摆放。 -/
lemma profile_realized (d w m : ℕ) (hw : w ≤ 2^d) (hm : m ∈ profileValues d w) :
    ∃ y : Word d, y.card = w ∧ score d y = m := by
  cases d with
  | zero =>
    rw [profileValues, mem_singleton] at hm
    exact ⟨_, prefix_card 0 w hw, hm.symm⟩
  | succ d =>
    simp only [profileValues, mem_biUnion, mem_image, mem_filter, mem_powerset, subset_sdiff] at hm
    obtain ⟨D, _, S, ⟨⟨_, hd⟩, hc⟩, rfl⟩ := hm
    refine ⟨(D ∪ S).disjSum D, ?_, ?_⟩
    · rw [card_disjSum, card_union_of_disjoint hd.symm]
      omega
    · rw [score_step, singles, union_eq_left.mpr subset_union_left,
        inter_eq_right.mpr subset_union_left, union_sdiff_cancel_left hd.symm]

end OMA.S_mo_331096_c2

open OMA.S_mo_331096_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_331096_c2.main := by
  intro d w hw
  have hc := prefix_card d w hw
  have he (y : Word d) (hy : y.card = w) : multiplicity d w y = score d y := by
    rw [count_formula d w hw, if_pos hy]
  refine ⟨count_formula d w hw, hc, (he _ hc).trans (prefix_peak _ _ hw), ?_⟩
  have hn : (profileValues d w).Nonempty := ⟨_, profile_mem d w _ hc⟩
  let m := (profileValues d w).min' hn
  obtain ⟨z,hz,hzm⟩ := profile_realized d w m hw (min'_mem _ hn)
  have hm (y : Word d) (hy : y.card = w) : m ≤ score d y :=
    min'_le _ _ (profile_mem d w y hy)
  have hg (hw' : 2 ≤ w) (hn' : w+2 ≤ 2^d) : 4*m ≤ (2+w%2) * 2 ^ peakExp d w := by
    obtain ⟨y,hy,hu⟩ := gap_witness d w hw' hn'
    exact (Nat.mul_le_mul_left _ (hm y hy)).trans hu
  have hl := (score_bounds d w z hz).1.trans_eq hzm
  refine ⟨m, (coe_min' hn).symm, ⟨z, hz, (he z hz).trans hzm⟩, lower_pos d w,
    hl, hg, ?_, fun y hy => he y hy ▸ ⟨hm y hy, (score_bounds d w y hy).2⟩⟩
  rintro rfl hn'
  have := hg le_rfl hn'
  have := two_lower d hn'
  omega
