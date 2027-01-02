import OMAStatements.S_oeis_a299037

-- Problem: A299037: a(n) is the number of rooted binary trees with minimal Sackin index and n leaves.
-- Upstream: formal-conjectures statements/oeis-a299037.lean:0 (declaration OMA.S_oeis_a299037.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- AI-assisted (Claude).
--
-- Credit for the mathematics: the characterisation of the trees with minimal Sackin index (for
-- n = 2^d + j leaves, 0 <= j <= 2^d, they are exactly the trees whose leaves all have depth d or
-- d + 1) is due to Mareike Fischer, Extremal Values of the Sackin Tree Balance Index, Ann. Comb. 25
-- (2021) 515-541, Theorems 3 and 8 (arXiv:1801.10418). It is proved here (`key`, `isMin_iff`) by a
-- linearised Kraft inequality: n (d + 2) <= S + 2^(d+1) for every tree and every d, with equality
-- exactly for those trees.
--
-- Outline. `G d` is the finite set of trees with leaves at depths d and d + 1, `F d` the set of
-- their isomorphism classes and `c d j` counts the classes with 2^d + j leaves, so
-- a(2^d + j) = c d j (`a_eq`). A class of level d + 1 is an unordered pair of classes of level d,
-- which gives
--   2 c(d+1, j) = sum_{i <= j} c(d, i) c(d, j - i) + [j even] c(d, j/2)        (`rec`)
-- and 2 |F (d+1)| = |F d|^2 + |F d|. The columns j = 0, ..., 5 and the row sums follow by induction.

namespace OMA.P299037
open OMA.S_oeis_a299037

/-- All trees whose leaves are at depth `d` or `d + 1`. -/
def G : ℕ → Finset BT
  | 0 => {.leaf, .node .leaf .leaf}
  | d + 1 => Finset.image₂ .node (G d) (G d)

theorem leaves_le : ∀ t, leaves t ≤ sackin t + 1
  | .leaf => le_rfl
  | .node l r => by simp only [leaves, sackin]; omega

theorem leaves_eq_iff (t : BT) : leaves t = sackin t + 1 ↔ t = .leaf := by
  cases t <;> simp [leaves, sackin]; omega

/-- Linearised Kraft inequality: for every `d`, `n (d + 2) ≤ S + 2^(d+1)`, with equality exactly
for the trees whose leaves all have depth `d` or `d + 1`. -/
theorem key : ∀ d t, leaves t * (d + 2) ≤ sackin t + 2 ^ (d + 1) ∧
    (leaves t * (d + 2) = sackin t + 2 ^ (d + 1) ↔ t ∈ G d)
  | 0, .leaf => by simp [leaves, sackin, G]
  | 0, .node l r => by
    have := leaves_le l
    have := leaves_le r
    simp only [leaves, sackin, G, Finset.mem_insert, Finset.mem_singleton, BT.node.injEq,
      ← leaves_eq_iff]
    omega
  | d + 1, .leaf => by
    have := Nat.lt_two_pow_self (n := d)
    simp [leaves, sackin, G, pow_succ]
    omega
  | d + 1, .node l r => by
    obtain ⟨a, a'⟩ := key d l
    obtain ⟨b, b'⟩ := key d r
    have h : l.node r ∈ G (d + 1) ↔ l ∈ G d ∧ r ∈ G d := by simp [G]
    have e : (leaves l + leaves r) * (d + 1 + 2)
        = leaves l * (d + 2) + leaves r * (d + 2) + (leaves l + leaves r) := by ring
    rw [h, ← a', ← b']
    simp only [leaves, sackin, e, pow_succ' 2 (d + 1)]
    omega

theorem exists_mem : ∀ d j, j ≤ 2 ^ d → ∃ t ∈ G d, leaves t = 2 ^ d + j
  | 0, j, h => by
    rw [pow_zero] at h
    interval_cases j <;> simp [G, leaves]
  | d + 1, j, h => by
    rw [pow_succ] at h
    obtain ⟨l, hl, a⟩ := exists_mem d (min j (2 ^ d)) (min_le_right _ _)
    obtain ⟨r, hr, b⟩ := exists_mem d (j - min j (2 ^ d)) (by omega)
    exact ⟨_, Finset.mem_image₂_of_mem hl hr, by simp only [leaves, a, b, pow_succ]; omega⟩

/-- Fischer's characterisation (Ann. Comb. 25 (2021), Theorems 3 and 8): for `n = 2^d + j` with
`j ≤ 2^d`, the trees with `n` leaves and minimal Sackin index are exactly those whose leaves all
have depth `d` or `d + 1`. -/
theorem isMin_iff (d j : ℕ) (hj : j ≤ 2 ^ d) (t : BT) :
    IsMinSackin (2 ^ d + j) t ↔ t ∈ G d ∧ leaves t = 2 ^ d + j := by
  obtain ⟨s, f, l⟩ := exists_mem d j hj
  have k := (key d s).2.2 f
  rw [l] at k
  constructor
  · rintro ⟨h1, h2⟩
    have := h2 s l
    have k1 := (key d t).1
    rw [h1] at k1
    exact ⟨(key d t).2.1 (by rw [h1]; omega), h1⟩
  · rintro ⟨f, h1⟩
    refine ⟨h1, fun u hu => ?_⟩
    have a := (key d t).2.2 f
    have b := (key d u).1
    rw [h1] at a
    rw [hu] at b
    omega

theorem iso_refl : ∀ t, Iso t t
  | .leaf => .leaf
  | .node l r => .node (iso_refl l) (iso_refl r)

noncomputable instance : DecidableEq (Quot Iso) := Classical.decEq _

def lv : Quot Iso → ℕ := Quot.lift leaves fun a b h => by induction h <;> simp only [leaves] <;> omega

def nd : Quot Iso → Quot Iso → Quot Iso :=
  Quot.map₂ .node (fun a _ _ h => .node (iso_refl a) h) fun _ _ b h => .node h (iso_refl b)

def kids : Quot Iso → Sym2 (Quot Iso) :=
  Quot.lift (fun
      | .leaf => s(.mk _ .leaf, .mk _ .leaf)
      | .node l r => s(.mk _ l, .mk _ r)) fun a b h => by
    induction h with
    | leaf => rfl
    | node h k => simp only [Quot.sound h, Quot.sound k]
    | swap h k => simp only [Quot.sound h, Quot.sound k, Sym2.eq_swap]

theorem nd_comm (a b) : nd a b = nd b a :=
  Quot.induction_on₂ a b fun _ _ => Quot.sound (.swap (iso_refl _) (iso_refl _))

theorem lv_nd (a b) : lv (nd a b) = lv a + lv b := Quot.induction_on₂ a b fun _ _ => rfl

theorem nd_inj : Function.Injective (Sym2.lift ⟨nd, nd_comm⟩) :=
  Function.LeftInverse.injective (g := kids) (Sym2.ind fun a b => Quot.induction_on₂ a b fun _ _ => rfl)

/-- The isomorphism classes of the trees in `G d`. -/
noncomputable def F (d : ℕ) : Finset (Quot Iso) := (G d).image (Quot.mk Iso)

theorem F_succ (d : ℕ) : F (d + 1) = (F d ×ˢ F d).image fun p => nd p.1 p.2 := by
  unfold F
  exact (Finset.image_image₂_distrib (f' := nd) (g₁ := .mk Iso) (g₂ := .mk Iso) fun _ _ => rfl).trans
    (Finset.image_uncurry_product nd _ _).symm

theorem F_leaves : ∀ d, ∀ q ∈ F d, 2 ^ d ≤ lv q ∧ lv q ≤ 2 ^ (d + 1) := by
  intro d
  induction d with
  | zero => simp [F, G, lv, leaves]
  | succ d ih =>
    simp only [F_succ, Finset.forall_mem_image, Finset.mem_product, lv_nd]
    intro p hp
    have := ih _ hp.1
    have := ih _ hp.2
    simp only [pow_succ] at *
    omega

/-- Number of classes with leaves at depths `d`, `d + 1` and `2^d + j` leaves. -/
noncomputable def c (d j : ℕ) : ℕ := ((F d).filter (fun q => lv q = 2 ^ d + j)).card

theorem a_eq (d j : ℕ) (hj : j ≤ 2 ^ d) : a (2 ^ d + j) = c d j := by
  rw [a, c, ← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [isMin_iff d j hj, F, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl, f, h⟩
    exact ⟨⟨t, f, rfl⟩, h⟩
  · rintro ⟨⟨t, f, rfl⟩, h⟩
    exact ⟨t, rfl, f, h⟩

/-- Unordered pairs via ordered pairs: twice the number of classes formed from the pairs of a
symmetric set is the number of all its ordered pairs plus the number of its diagonal pairs. -/
theorem pair_count (R : Finset (Quot Iso × Quot Iso)) (hR : ∀ p ∈ R, p.swap ∈ R) :
    2 * (R.image fun p => nd p.1 p.2).card = R.card + (R.filter fun p => p.1 = p.2).card := by
  rw [show (R.image fun p => nd p.1 p.2) = (R.image Sym2.mk.uncurry).image (Sym2.lift ⟨nd, nd_comm⟩) by
      rw [Finset.image_image]; rfl,
    Finset.card_image_of_injective _ nd_inj, Finset.card_filter, Finset.card_eq_sum_ones R,
    ← Finset.sum_add_distrib,
    ← Finset.sum_fiberwise_of_maps_to fun p => Finset.mem_image_of_mem Sym2.mk.uncurry,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨⟨a, b⟩, h, rfl⟩ := Finset.mem_image.1 hz
  rw [show R.filter (fun p => Sym2.mk.uncurry p = Sym2.mk.uncurry (a, b)) = {(a, b), (b, a)} by
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    refine (and_congr_right' Sym2.eq_iff).trans (and_iff_right_of_imp ?_)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h, hR _ h]]
  by_cases e : a = b <;> simp [e, Ne.symm]

theorem conv (d j : ℕ) :
    ((F d ×ˢ F d).filter (fun p => lv p.1 + lv p.2 = 2 ^ (d + 1) + j)).card =
      ∑ i ∈ Finset.range (j + 1), c d i * c d (j - i) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => lv p.1 - 2 ^ d)
    (t := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [c, c, ← Finset.card_product, ← Finset.filter_product, Finset.filter_filter]
    refine congrArg _ (Finset.filter_congr fun p hp => ?_)
    rw [Finset.mem_product] at hp
    rw [Finset.mem_range] at hi
    have := F_leaves d _ hp.1
    have := F_leaves d _ hp.2
    rw [pow_succ]
    omega
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_range,
      Set.mem_Iio] at hp ⊢
    have := F_leaves d _ hp.1.2
    rw [pow_succ] at hp
    omega

theorem rec (d j : ℕ) :
    2 * c (d + 1) j = ∑ i ∈ Finset.range (j + 1), c d i * c d (j - i)
      + (if j % 2 = 0 then c d (j / 2) else 0) := by
  have e : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  rw [c, F_succ, Finset.filter_image]
  simp only [lv_nd]
  rw [pair_count _ fun p h => by simp_all [add_comm], conv]
  congr 1
  rw [show Finset.filter (fun p => p.1 = p.2) _ =
      ((F d).filter fun q => lv q + lv q = 2 ^ (d + 1) + j).diag by ext ⟨x, y⟩; simp; grind,
    Finset.diag_card]
  split_ifs
  · exact congrArg _ (Finset.filter_congr fun _ _ => by omega)
  · rw [Finset.filter_false_of_mem fun _ _ => by omega, Finset.card_empty]

theorem c0 (j : ℕ) : c 0 j = if j < 2 then 1 else 0 := by
  have h : F 0 = {.mk _ .leaf, .mk _ (.node .leaf .leaf)} := by simp [F, G]
  rw [c, h, Finset.filter_insert, Finset.filter_singleton]
  rcases j with _ | _ | j <;> simp [lv, leaves, add_comm 1]

theorem col0 : ∀ d, c d 0 = 1
  | 0 => by simp [c0]
  | d + 1 => by
    have h := rec d 0
    simp [col0 d] at h
    omega

theorem col1 : ∀ d, c d 1 = 1
  | 0 => by simp [c0]
  | d + 1 => by
    have h := rec d 1
    simp [Finset.sum_range_succ, col1 d, col0] at h
    omega

theorem col2 : ∀ d, c d 2 = d
  | 0 => by simp [c0]
  | d + 1 => by
    have h := rec d 2
    simp [Finset.sum_range_succ, col2 d, col0, col1] at h
    omega

theorem col3 : ∀ d : ℕ, 2 * (c d 3 : ℤ) + d = d * d
  | 0 => by simp [c0]
  | d + 1 => by
    have h := rec d 3
    simp [Finset.sum_range_succ, col0, col1, col2] at h
    zify at h
    push_cast
    linear_combination h + col3 d

theorem col4 : ∀ d : ℕ, 6 * (c d 4 : ℤ) + 3 * d * d = 2 * d * d * d + d
  | 0 => by simp [c0]
  | d + 1 => by
    have h := rec d 4
    simp [Finset.sum_range_succ, col0, col1, col2] at h
    zify at h
    push_cast
    linear_combination 3 * h + col4 d + 3 * col3 d

theorem col5 : ∀ d : ℕ, 24 * (c d 5 : ℤ) + 18 * d ^ 3 + 6 * d = 5 * d ^ 4 + 19 * d ^ 2
  | 0 => by simp [c0]
  | d + 1 => by
    have h := rec d 5
    simp [Finset.sum_range_succ, col0, col1, col2] at h
    zify at h
    push_cast
    linear_combination 12 * h + col5 d + 4 * col4 d + 12 * d * col3 d

theorem sum_c (d : ℕ) : ∑ j ∈ Finset.range (2 ^ d + 1), c d j = (F d).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q => lv q - 2 ^ d)
    (t := Finset.range (2 ^ d + 1))]
  · exact Finset.sum_congr rfl fun j _ => congrArg _ (Finset.filter_congr fun q hq => by
      have := F_leaves d q hq; omega)
  · intro q hq
    have := F_leaves d q hq
    rw [pow_succ] at this
    simp
    omega

theorem card_F : ∀ d, A006893 (d + 1) + 1 = (F d).card
  | 0 => by simp [← sum_c, c0, A006893]; rfl
  | d + 1 => by
    have h : 2 * (F (d + 1)).card = (F d).card * (F d).card + (F d).card := by
      rw [F_succ, pair_count _ fun p h => by simp_all, Finset.card_product,
        ← Finset.diag_card (F d), Finset.diag_eq_filter]
    rw [← card_F d] at h
    have e : 2 * (F (d + 1)).card = A006893 (d + 1) * (A006893 (d + 1) + 3) + 2 := by rw [h]; ring
    rw [A006893]
    omega

theorem row_sum (d : ℕ) : ∑ j ∈ Finset.Icc 1 (2 ^ d), a (2 ^ d + j) = A006893 (d + 1) := by
  have h := sum_c d
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), col0, ← card_F] at h
  rw [Finset.sum_congr rfl fun j hj => a_eq d j (Finset.mem_Icc.1 hj).2,
    ← Finset.Ico_add_one_right_eq_Icc]
  exact Nat.add_left_cancel (h.trans (Nat.add_comm _ _))

end OMA.P299037

open OMA.S_oeis_a299037 OMA.P299037 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299037.main := by
  have T_eq : ∀ k j, j ≤ 2 ^ (k + 1) → T (k + 3) j = c (k + 1) j := fun k j h => by
    rw [T, if_neg (by omega)]; exact a_eq _ _ h
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun i hi => ?_⟩
  · have hp : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h := col3 (k + 1)
    have e : 2 * c (k + 1) 3 = k * (k + 1) := by zify; push_cast at h; linear_combination h
    rw [T_eq k 3 (by omega), A000217, ← e]
    omega
  · have hp : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h := col4 (k + 1)
    have e : 6 * c (k + 1) 4 = k * (k + 1) * (2 * k + 1) := by
      zify; push_cast at h; linear_combination h
    rw [T_eq k 4 (by omega), A000330, ← e]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hp : 2 ^ 3 ≤ 2 ^ (m + 2 + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h := col5 (m + 2 + 1)
    have e : 24 * c (m + 2 + 1) 5 = (m + 1) * (m + 2) * (m + 2 + 1) * (5 * (m + 2) + 2) := by
      zify; push_cast at h; linear_combination h
    rw [T_eq (m + 2) 5 (by omega), A212415, show m + 2 - 1 = m + 1 from rfl, ← e]
    omega
  · by_cases h1 : i = 1
    · subst h1
      have h := a_eq 0 0 (by simp)
      rw [c0] at h
      simpa [rowLen, T] using h
    · obtain ⟨d, rfl⟩ : ∃ d, i = d + 2 := ⟨i - 2, by omega⟩
      rw [if_neg h1, show d + 2 - 1 = d + 1 from rfl, ← row_sum d, rowLen, if_neg h1]
      exact Finset.sum_congr rfl fun j _ => by rw [T, if_neg h1]; rfl
