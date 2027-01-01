import OMAStatements.S_mo_325830_c2

namespace OMA.S_mo_325830_c2.Proof

/-! ### Part 1: Elementary `Vec8`, `dot`, `frame`, and `E8` lemmas -/

private lemma sum_fin8_eq (f : Fin 8 → ℤ) :
    (∑ k : Fin 8, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_eight]

private lemma sum_fin6_eq (f : Fin 6 → ℝ) :
    (∑ k : Fin 6, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_six]

private lemma dot_comm (u v : Vec8) : dot u v = dot v u := by
  unfold dot
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm (u k) (v k)

private lemma dot_two_smul_left (u v : Vec8) (h : 4 ∣ ∑ k : Fin 8, u k * v k) :
    dot (2 • u) v = 2 * dot u v := by
  unfold dot
  have hsum : (∑ k : Fin 8, (2 • u) k * v k) = 2 * ∑ k : Fin 8, u k * v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Pi.smul_apply, mul_assoc]
  rw [hsum]
  omega

private lemma dvd_sum_frame {r : Vec8} (hr : IsE8Root r) (j : Fin 8) :
    4 ∣ ∑ k : Fin 8, r k * frame j k := by
  have h := hr
  rw [sum_fin8_eq]
  rcases h with ⟨hval, hsq⟩ | ⟨hval, hev⟩
  · have h2 : ∀ k : Fin 8, 2 ∣ r k := fun k => by
      rcases hval k with h | h | h <;> simp [h]
    have h2f : ∀ k : Fin 8, 2 ∣ frame j k := fun k => by
      unfold frame; split_ifs <;> decide
    have hd : ∀ k : Fin 8, 4 ∣ r k * frame j k := fun k => by
      obtain ⟨a, ha⟩ := h2 k; obtain ⟨b, hb⟩ := h2f k
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hd 0) (hd 1)) (hd 2))
      (hd 3)) (hd 4)) (hd 5)) (hd 6)) (hd 7)
  · have hmod : ∀ k : Fin 8, (r k) % 2 = 1 := fun k => by
      rcases hval k with h | h <;> simp [h]
    have h0 := hmod 0; have h1 := hmod 1; have h2 := hmod 2; have h3 := hmod 3
    have h4 := hmod 4; have h5 := hmod 5; have h6 := hmod 6; have h7 := hmod 7
    fin_cases j <;> simp only [frame] <;> norm_num <;> omega

private lemma dot_frame_eq (r : Vec8) (j : Fin 8) :
    dot r (frame j) =
      (if j.1 % 2 = 0 then
        r ⟨2 * (j.1 / 2), by omega⟩ + r ⟨2 * (j.1 / 2) + 1, by omega⟩
      else
        r ⟨2 * (j.1 / 2), by omega⟩ - r ⟨2 * (j.1 / 2) + 1, by omega⟩) / 2 := by
  unfold dot
  fin_cases j <;> dsimp only [frame] <;> simp [Fin.sum_univ_eight] <;> omega

private lemma dot_frame6 (r : Vec8) : dot r (frame 6) = (r 6 + r 7) / 2 := by
  simpa using dot_frame_eq r 6

private lemma dot_frame7 (r : Vec8) : dot r (frame 7) = (r 6 - r 7) / 2 := by
  simpa using dot_frame_eq r 7

private lemma sum_eq_pair_val (i j : Fin 8) (hij : i ≠ j) (s₁ s₂ : ℤ) :
    (∑ k : Fin 8, (if k = i then s₁ else if k = j then s₂ else 0) ^ 2) = s₁ ^ 2 + s₂ ^ 2 := by
  rw [Finset.sum_eq_add i j hij]
  · simp [hij.symm]
  · intro k _ ⟨hk1, hk2⟩; simp [hk1, hk2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mem_intRoots_iff (v : Vec8) :
    v ∈ intRoots ↔ (∀ k : Fin 8, v k = 2 ∨ v k = -2 ∨ v k = 0) ∧ (∑ k : Fin 8, v k ^ 2) = 8 := by
  constructor
  · intro hv
    unfold intRoots at hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with ⟨⟨i, j⟩, hij, s₁, hs₁, s₂, hs₂, rfl⟩
    refine ⟨fun k => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rcases hs₁ with rfl | rfl <;> simp
      · rcases hs₂ with rfl | rfl <;> simp
      · simp
    · rw [sum_eq_pair_val i j (ne_of_lt hij) s₁ s₂]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
  · rintro ⟨hval, hsq⟩
    set S := Finset.univ.filter fun k : Fin 8 => v k ≠ 0
    have hsum_S : (∑ k : Fin 8, v k ^ 2) = 4 * (S.card : ℤ) := by
      have : ∀ k : Fin 8, v k ^ 2 = if v k ≠ 0 then 4 else 0 := fun k => by
        rcases hval k with h | h | h <;> simp [h]
      simp_rw [this]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
      ring
    have hcard : S.card = 2 := by omega
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard
    have hlt_or : a < b ∨ b < a := lt_or_gt_of_ne hab
    have mk_mem : ∀ i j : Fin 8, i < j → S = {i, j} → v ∈ intRoots := by
      intro i j hij hSij
      unfold intRoots
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      have hi : v i ≠ 0 := (Finset.mem_filter.mp (show i ∈ S by rw [hSij]; simp)).2
      have hj : v j ≠ 0 := (Finset.mem_filter.mp (show j ∈ S by rw [hSij]; simp)).2
      refine ⟨(i, j), hij, v i, ?_, v j, ?_, ?_⟩
      · rcases hval i with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h hi
      · rcases hval j with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h hj
      · funext k
        by_cases hk1 : k = i
        · subst hk1; simp
        · by_cases hk2 : k = j
          · subst hk2; simp [hk1]
          · simp only [hk1, hk2, ↓reduceIte]
            by_contra hne
            have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [hSij] at hmem
            simp [hk1, hk2] at hmem
    rcases hlt_or with h | h
    · exact mk_mem a b h hSab
    · exact mk_mem b a h (by rw [hSab, Finset.pair_comm])

private lemma mem_halfRoots_iff (v : Vec8) :
    v ∈ halfRoots ↔
      (∀ k : Fin 8, v k = 1 ∨ v k = -1) ∧
      Even (Finset.univ.filter fun k : Fin 8 => v k = -1).card := by
  constructor
  · intro hv
    unfold halfRoots at hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨b, hb, rfl⟩
    refine ⟨fun k => by cases b k <;> simp, ?_⟩
    convert hb using 2
    ext k; cases b k <;> simp
  · rintro ⟨hval, hev⟩
    unfold halfRoots
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun k => decide (v k = -1), ?_, ?_⟩
    · convert hev using 2
      ext k; simp
    · funext k
      rcases hval k with h | h <;> simp [h]

private lemma mem_E8_iff (v : Vec8) : v ∈ E8 ↔ IsE8Root v := by
  unfold E8 IsE8Root
  rw [Finset.mem_union, mem_intRoots_iff, mem_halfRoots_iff]

private lemma disjoint_intRoots_halfRoots : Disjoint intRoots halfRoots := by
  rw [Finset.disjoint_left]
  intro v hi hh
  have h1 := ((mem_intRoots_iff v).mp hi).1 0
  have h2 := ((mem_halfRoots_iff v).mp hh).1 0
  omega

private lemma card_intPair_eq (s : Finset (Fin 8 × Fin 8)) (hs : ∀ p ∈ s, p.1 < p.2) :
    (s.biUnion fun p =>
      ({-2, 2} : Finset ℤ).biUnion fun s₁ =>
        ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
          {fun k : Fin 8 => if k = p.1 then s₁ else if k = p.2 then s₂ else 0}).card = 4 * s.card := by
  have pair_vec_inj : ∀ {p q : Fin 8 × Fin 8} {s₁ s₂ t₁ t₂ : ℤ},
      p.1 < p.2 → q.1 < q.2 → s₁ ≠ 0 → s₂ ≠ 0 → t₁ ≠ 0 → t₂ ≠ 0 →
      (fun k : Fin 8 => if k = p.1 then s₁ else if k = p.2 then s₂ else 0) =
      (fun k : Fin 8 => if k = q.1 then t₁ else if k = q.2 then t₂ else 0) →
      p = q ∧ s₁ = t₁ ∧ s₂ = t₂ := by
    intro p q s₁ s₂ t₁ t₂ hp hq hs₁ hs₂ ht₁ ht₂ heq
    have hsupp : ({p.1, p.2} : Finset (Fin 8)) = {q.1, q.2} := by
      ext k
      have hk := congrFun heq k
      by_cases h1 : k = p.1 <;> by_cases h2 : k = p.2 <;>
        by_cases h3 : k = q.1 <;> by_cases h4 : k = q.2 <;>
        simp_all
    have hpq : p = q := by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hsupp
      have h1 := (hsupp p1).mp (Or.inl rfl)
      have h2 := (hsupp p2).mp (Or.inr rfl)
      have h3 := (hsupp q1).mpr (Or.inl rfl)
      have h4 := (hsupp q2).mpr (Or.inr rfl)
      have hp' : p1 < p2 := hp
      have hq' : q1 < q2 := hq
      have h1eq : p1 = q1 := by
        rcases h1 with h1 | h1
        · exact h1
        · rcases h2 with h2 | h2
          · exfalso; rw [h1, h2] at hp'; exact lt_asymm hp' hq'
          · exfalso; exact ne_of_lt hp' (h1.trans h2.symm)
      have h2eq : p2 = q2 := by
        rcases h2 with h2 | h2
        · exfalso; rw [h1eq, h2] at hp'; exact lt_irrefl _ hp'
        · exact h2
      exact Prod.ext h1eq h2eq
    subst hpq
    have hv1 := congrFun heq p.1
    have hv2 := congrFun heq p.2
    simp only [↓reduceIte, ne_of_gt hp] at hv1 hv2
    exact ⟨rfl, hv1, hv2⟩
  have ne0_of_mem : ∀ {s : ℤ}, s ∈ ({-2, 2} : Finset ℤ) → s ≠ 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num
  rw [Finset.card_biUnion]
  · calc ∑ p ∈ s, (({-2, 2} : Finset ℤ).biUnion fun s₁ =>
            ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
              {fun k : Fin 8 => if k = p.1 then s₁ else if k = p.2 then s₂ else 0}).card
        = ∑ p ∈ s, 4 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.card_biUnion]
          · calc ∑ s₁ ∈ ({-2, 2} : Finset ℤ), (({-2, 2} : Finset ℤ).biUnion fun s₂ =>
                    {fun k : Fin 8 => if k = p.1 then s₁ else if k = p.2 then s₂ else 0}).card
                = ∑ _s₁ ∈ ({-2, 2} : Finset ℤ), 2 := by
                  refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
                  rw [Finset.card_biUnion]
                  · simp
                  · intro s₂ hs₂ t₂ ht₂ hne
                    change Disjoint _ _
                    rw [Finset.disjoint_left]
                    intro v hv1 hv2
                    simp only [Finset.mem_singleton] at hv1 hv2
                    have := (pair_vec_inj (hs p hp) (hs p hp)
                      (ne0_of_mem hs₁) (ne0_of_mem hs₂)
                      (ne0_of_mem hs₁) (ne0_of_mem ht₂) (hv1.symm.trans hv2)).2.2
                    exact hne this
              _ = 4 := by decide
          · intro s₁ hs₁ t₁ ht₁ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
            rcases hv1 with ⟨s₂, hs₂, rfl⟩
            rcases hv2 with ⟨t₂, ht₂, heq⟩
            have := (pair_vec_inj (hs p hp) (hs p hp)
              (ne0_of_mem hs₁) (ne0_of_mem hs₂)
              (ne0_of_mem ht₁) (ne0_of_mem ht₂) heq).2.1
            exact hne this
      _ = 4 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp q hq hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rcases hv2 with ⟨t₁, ht₁, t₂, ht₂, heq⟩
    have := (pair_vec_inj (hs p hp) (hs q hq)
      (ne0_of_mem hs₁) (ne0_of_mem hs₂)
      (ne0_of_mem ht₁) (ne0_of_mem ht₂) heq).1
    exact hne this

private lemma card_intRoots : intRoots.card = 112 := by
  unfold intRoots
  rw [card_intPair_eq _ (fun _ hp => (Finset.mem_filter.mp hp).2)]
  have h : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card = 28 := by decide
  rw [h]

private lemma card_bool_even (n : ℕ) [NeZero n] :
    ((Finset.univ : Finset (Fin n → Bool)).filter fun b =>
      Even (Finset.univ.filter fun k : Fin n => b k = true).card).card = 2 ^ (n - 1) := by
  set ev := (Finset.univ : Finset (Fin n → Bool)).filter fun b =>
    Even (Finset.univ.filter fun k : Fin n => b k = true).card
  set od := (Finset.univ : Finset (Fin n → Bool)).filter fun b =>
    ¬ Even (Finset.univ.filter fun k : Fin n => b k = true).card
  have hsum : ev.card + od.card = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun b => Even (Finset.univ.filter fun k : Fin n => b k = true).card)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact h
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun b k => if k = 0 then !b k else b k
  have hflip_inv : ∀ b, flip (flip b) = b := fun b => by
    funext k; dsimp [flip]; split_ifs <;> simp
  have hflip_par : ∀ b : Fin n → Bool,
      Even (Finset.univ.filter fun k : Fin n => flip b k = true).card ↔
      ¬ Even (Finset.univ.filter fun k : Fin n => b k = true).card := by
    intro b
    set s1 := Finset.univ.filter fun k : Fin n => b k = true
    set s2 := Finset.univ.filter fun k : Fin n => flip b k = true
    cases hb : b 0
    · have hs : s2 = insert 0 s1 := by
        ext k; simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases hk : k = 0
        · subst hk; simp [hb]
        · simp [hk]
      have h0 : (0 : Fin n) ∉ s1 := by simp [s1, hb]
      rw [hs, Finset.card_insert_of_notMem h0, Nat.even_add_one]
    · have hs : s1 = insert 0 s2 := by
        ext k; simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip]
        by_cases hk : k = 0
        · subst hk; simp [hb]
        · simp [hk]
      have h0 : (0 : Fin n) ∉ s2 := by simp [s2, flip, hb]
      rw [hs, Finset.card_insert_of_notMem h0, Nat.even_add_one, not_not]
  have heq : ev.card = od.card := by
    refine Finset.card_bij (fun b _ => flip b) ?_ ?_ ?_
    · intro b hb; simp only [ev, od, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [hflip_par b, not_not]; exact hb
    · intro a _ b _ h; have := congrArg flip h; simpa [hflip_inv] using this
    · intro b hb; refine ⟨flip b, ?_, hflip_inv b⟩
      simp only [ev, od, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hflip_par b).mpr hb
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

private lemma card_bool_odd (n : ℕ) [NeZero n] :
    ((Finset.univ : Finset (Fin n → Bool)).filter fun b =>
      Odd (Finset.univ.filter fun k : Fin n => b k = true).card).card = 2 ^ (n - 1) := by
  have hev := card_bool_even n
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
    (p := fun b => Even (Finset.univ.filter fun k : Fin n => b k = true).card)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hodd : (Finset.univ.filter fun b : Fin n → Bool =>
      Odd (Finset.univ.filter fun k : Fin n => b k = true).card) =
      (Finset.univ.filter fun b : Fin n → Bool =>
      ¬ Even (Finset.univ.filter fun k : Fin n => b k = true).card) := by
    ext b; simp [Nat.not_even_iff_odd]
  rw [hodd]; omega

private lemma bool_to_vec_inj {n : ℕ} :
    Function.Injective (fun (b : Fin n → Bool) (k : Fin n) => if b k then (-1 : ℤ) else 1) := by
  intro a b h
  funext k
  have hk := congrFun h k
  cases ha : a k <;> cases hb : b k <;> simp_all

private lemma card_halfRoots : halfRoots.card = 128 := by
  unfold halfRoots
  rw [Finset.card_image_of_injective _ bool_to_vec_inj, card_bool_even 8]
  norm_num

private lemma card_E8 : E8.card = 240 := by
  unfold E8
  rw [Finset.card_union_of_disjoint disjoint_intRoots_halfRoots, card_intRoots, card_halfRoots]

private lemma e8_norm_and_dot (r : Vec8) (hr : r ∈ E8) :
    (∑ k : Fin 8, r k ^ 2) = 8 ∧ dot r r = 2 := by
  have hsq : (∑ k : Fin 8, r k ^ 2) = 8 := by
    rcases (mem_E8_iff r).mp hr with ⟨_, h⟩ | ⟨hval, _⟩
    · exact h
    · have : ∀ k : Fin 8, r k ^ 2 = 1 := fun k => by rcases hval k with h | h <;> simp [h]
      simp [this]
  refine ⟨hsq, ?_⟩
  unfold dot
  have : (∑ k : Fin 8, r k * r k) = ∑ k : Fin 8, r k ^ 2 :=
    Finset.sum_congr rfl fun k _ => (sq (r k)).symm
  rw [this, hsq]
  norm_num

private lemma frame_mem_E8 (j : Fin 8) : frame j ∈ E8 := by
  rw [mem_E8_iff]
  left
  refine ⟨fun k => ?_, ?_⟩
  · unfold frame; split_ifs <;> simp
  · fin_cases j <;> simp [Fin.sum_univ_eight, frame]

private lemma dot_frame_frame (i j : Fin 8) : dot (frame i) (frame j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [dot, Fin.sum_univ_eight, frame]

/-! ### Part 2: Exact slice descriptions and cardinalities -/

private def sliceD6 : Finset Vec8 :=
  (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ p.2.1 < 6).biUnion fun p =>
    ({-2, 2} : Finset ℤ).biUnion fun s₁ =>
      ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
        {fun k => if k = p.1 then s₁ else if k = p.2 then s₂ else 0}

private def slicePmE7 : Finset Vec8 := {frame 7, -frame 7}

private def sliceHalf (neg6 : Bool) : Finset Vec8 :=
  ((Finset.univ : Finset (Fin 6 → Bool)).filter fun b =>
    Odd (Finset.univ.filter fun k : Fin 6 => b k = true).card).image
    (fun b k =>
      if h : k.1 < 6 then (if b ⟨k.1, h⟩ then -1 else 1)
      else if k.1 = 6 then (if neg6 then -1 else 1)
      else (if neg6 then 1 else -1))

private def sliceC6 : Finset Vec8 :=
  (Finset.univ : Finset (Fin 6)).biUnion fun i =>
    ({-2, 2} : Finset ℤ).biUnion fun s =>
      {fun k : Fin 8 => if k.1 = i.1 then s else if k.1 = 6 then 2 else 0}

private def sliceC6All : Finset Vec8 :=
  (Finset.univ : Finset (Fin 6)).biUnion fun i =>
    ({-2, 2} : Finset ℤ).biUnion fun s₁ =>
      (Finset.univ : Finset (Fin 2)).biUnion fun j =>
        ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
          {fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0}

private lemma int_slice_D6 :
    intRoots.filter (fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 0) = sliceD6 := by
  ext r
  simp only [Finset.mem_filter, mem_intRoots_iff, dot_frame6, dot_frame7, sliceD6,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hval, hsq⟩, h67, h67'⟩
    have hr6 : r 6 = 0 := by rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
    have hr7 : r 7 = 0 := by rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
    have hmem : r ∈ intRoots := (mem_intRoots_iff r).mpr ⟨hval, hsq⟩
    unfold intRoots at hmem
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨⟨i, j⟩, hij, s₁, hs₁, s₂, hs₂, rfl⟩
    have hj6 : j.1 < 6 := by
      by_contra hge
      have : j = 6 ∨ j = 7 := by fin_cases j <;> simp_all
      rcases this with rfl | rfl
      · simp [ne_of_gt hij] at hr6; rcases hs₂ with rfl | rfl <;> omega
      · simp [ne_of_gt hij] at hr7; rcases hs₂ with rfl | rfl <;> omega
    exact ⟨(i, j), ⟨hij, hj6⟩, s₁, hs₁, s₂, hs₂, rfl⟩
  · rintro ⟨⟨i, j⟩, ⟨hij, hj6⟩, s₁, hs₁, s₂, hs₂, rfl⟩
    have hlt : i.1 < j.1 := hij
    have hj6' : j.1 < 6 := hj6
    have h6i : (6 : Fin 8) ≠ i := by intro h; have := congrArg Fin.val h; change 6 = i.1 at this; omega
    have h6j : (6 : Fin 8) ≠ j := by intro h; have := congrArg Fin.val h; change 6 = j.1 at this; omega
    have h7i : (7 : Fin 8) ≠ i := by intro h; have := congrArg Fin.val h; change 7 = i.1 at this; omega
    have h7j : (7 : Fin 8) ≠ j := by intro h; have := congrArg Fin.val h; change 7 = j.1 at this; omega
    refine ⟨⟨fun k => ?_, ?_⟩, by simp [h6i, h6j, h7i, h7j], by simp [h6i, h6j, h7i, h7j]⟩
    · dsimp only
      split_ifs
      · rcases hs₁ with rfl | rfl <;> simp
      · rcases hs₂ with rfl | rfl <;> simp
      · simp
    · rw [sum_eq_pair_val i j (ne_of_lt hij) s₁ s₂]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num

private lemma half_dot67_zero (r : Vec8) (hr : ∀ k : Fin 8, r k = 1 ∨ r k = -1) :
    ¬ (dot r (frame 6) = 0 ∧ dot r (frame 7) = 0) := by
  rw [dot_frame6, dot_frame7]
  rcases hr 6 with h | h <;> rcases hr 7 with h' | h' <;> simp [h, h']

private lemma half_dot67_ne (r : Vec8) (hr : ∀ k : Fin 8, r k = 1 ∨ r k = -1) :
    ¬ (dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0) := by
  rw [dot_frame6, dot_frame7]
  rcases hr 6 with h | h <;> rcases hr 7 with h' | h' <;> simp [h, h']

private lemma filter_E8_D6 :
    E8.filter (fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 0) = sliceD6 := by
  unfold E8
  rw [Finset.filter_union, int_slice_D6]
  have hemp : halfRoots.filter (fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r hr; exact half_dot67_zero r ((mem_halfRoots_iff r).mp hr).1
  rw [hemp, Finset.union_empty]

private lemma filter_E8_pmE7 :
    E8.filter (fun r => dot r (frame 6) = 0 ∧ (dot r (frame 7) = 2 ∨ dot r (frame 7) = -2)) =
      slicePmE7 := by
  ext r
  simp only [Finset.mem_filter, mem_E8_iff, dot_frame6, dot_frame7, slicePmE7,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, h6, h7⟩
    rcases hr with ⟨hval, hsq⟩ | ⟨hval, _⟩
    · have h67 : (r 6 = 2 ∧ r 7 = -2) ∨ (r 6 = -2 ∧ r 7 = 2) := by
        rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
      have hrest : ∀ k : Fin 8, k.1 < 6 → r k = 0 := by
        intro k hk
        have hsq67 : r 6 ^ 2 + r 7 ^ 2 = 8 := by rcases h67 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
        rw [Fin.sum_univ_eight] at hsq
        have hnn : ∀ m : Fin 8, 0 ≤ r m ^ 2 := fun m => sq_nonneg (r m)
        have hzero : r 0 ^ 2 = 0 ∧ r 1 ^ 2 = 0 ∧ r 2 ^ 2 = 0 ∧
            r 3 ^ 2 = 0 ∧ r 4 ^ 2 = 0 ∧ r 5 ^ 2 = 0 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5]
        have h0 : r k ^ 2 = 0 := by
          fin_cases k
          · exact hzero.1
          · exact hzero.2.1
          · exact hzero.2.2.1
          · exact hzero.2.2.2.1
          · exact hzero.2.2.2.2.1
          · exact hzero.2.2.2.2.2
          · simp at hk
          · simp at hk
        exact sq_eq_zero_iff.mp h0
      rcases h67 with ⟨a, b⟩ | ⟨a, b⟩
      · left; funext k; fin_cases k <;> simp [frame, a, b, hrest]
      · right; funext k; fin_cases k <;> simp [frame, a, b, hrest]
    · rcases hval 6 with h | h <;> rcases hval 7 with h' | h' <;> omega
  · rintro (rfl | rfl)
    · exact ⟨(mem_E8_iff _).mp (frame_mem_E8 7), by simp [frame], by simp [frame]⟩
    · refine ⟨Or.inl ⟨fun k => by fin_cases k <;> simp [frame], by simp [Fin.sum_univ_eight, frame]⟩,
        by simp [frame], by simp [frame]⟩

private lemma filter_E8_half_eq (neg6 : Bool) :
    E8.filter (fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = if neg6 then -1 else 1) =
      sliceHalf neg6 := by
  ext r
  simp only [Finset.mem_filter, mem_E8_iff, dot_frame6, dot_frame7, sliceHalf,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, h6, h7⟩
    rcases hr with ⟨hval, _⟩ | ⟨hval, hev⟩
    · rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> cases neg6 <;> omega
    · have h67 : r 6 = (if neg6 then -1 else 1) ∧ r 7 = (if neg6 then 1 else -1) := by
        rcases hval 6 with h | h <;> rcases hval 7 with h' | h' <;> cases neg6 <;> simp_all
      refine ⟨fun k => decide (r k.castSucc.castSucc = -1), ?_, ?_⟩
      · set s6 := Finset.univ.filter fun k : Fin 6 => decide (r k.castSucc.castSucc = -1) = true
        set s8 := Finset.univ.filter fun k : Fin 8 => r k = -1
        have hs8_eq : s8 = s6.map ⟨Fin.castSucc ∘ Fin.castSucc, fun a b h => by
            simp [Fin.ext_iff] at h; exact Fin.ext h⟩ ∪ {if neg6 then 6 else 7} := by
          ext k
          simp only [s6, s8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Function.comp_apply,
            Finset.mem_singleton, decide_eq_true_eq]
          by_cases hk : k.1 < 6
          · constructor
            · intro hkr
              left; refine ⟨⟨k.1, hk⟩, ?_, rfl⟩
              have heq : (⟨k.1, hk⟩ : Fin 6).castSucc.castSucc = k := Fin.ext rfl
              simpa [heq] using hkr
            · rintro (⟨a, ha, rfl⟩ | hke)
              · exact ha
              · exfalso; have := congrArg Fin.val hke; cases neg6 <;> simp at this <;> omega
          · have hk67 : k = 6 ∨ k = 7 := by fin_cases k <;> simp_all
            have hnot_img : ∀ a : Fin 6, a.castSucc.castSucc ≠ k := by
              intro a ha; have := congrArg Fin.val ha; simp at this; omega
            constructor
            · intro hkr
              right; rcases hk67 with rfl | rfl <;> cases neg6 <;> simp_all
            · rintro (⟨a, _, ha⟩ | hke)
              · exact absurd ha (hnot_img a)
              · rw [hke]; cases neg6 <;> simp_all
        have hdisj : Disjoint (s6.map ⟨Fin.castSucc ∘ Fin.castSucc, fun a b h => by
            simp [Fin.ext_iff] at h; exact Fin.ext h⟩) {if neg6 then (6 : Fin 8) else 7} := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Function.comp_apply,
            Finset.mem_singleton] at hx1 hx2
          rcases hx1 with ⟨a, _, rfl⟩
          have ha : a.1 < 6 := a.2
          have hv := congrArg Fin.val hx2
          cases neg6 <;> simp at hv <;> change a.1 = _ at hv <;> omega
        have hcard : s8.card = s6.card + 1 := by
          rw [hs8_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton]
        rw [hcard, Nat.even_add_one] at hev
        exact Nat.not_even_iff_odd.mp hev
      · funext k
        by_cases hk : k.1 < 6
        · simp only [hk, ↓reduceDIte]
          have hval_eq : r (⟨k.1, hk⟩ : Fin 6).castSucc.castSucc = r k := congrArg r (Fin.ext rfl)
          rcases hval k with h | h <;> simp [hval_eq, h]
        · have : k = 6 ∨ k = 7 := by fin_cases k <;> simp_all
          rcases this with rfl | rfl <;> simp [h67.1, h67.2]
  · rintro ⟨b, hodd, rfl⟩
    refine ⟨Or.inr ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
    · by_cases hk : k.1 < 6
      · simp only [hk, ↓reduceDIte]; cases b ⟨k.1, hk⟩ <;> simp
      · have : k = 6 ∨ k = 7 := by fin_cases k <;> simp_all
        rcases this with rfl | rfl <;> cases neg6 <;> simp
    · set s6 := Finset.univ.filter fun k : Fin 6 => b k = true
      set s8 := Finset.univ.filter fun k : Fin 8 =>
        (if h : k.1 < 6 then (if b ⟨k.1, h⟩ then (-1 : ℤ) else 1)
         else if k.1 = 6 then (if neg6 then -1 else 1)
         else (if neg6 then 1 else -1)) = -1
      let emb : Fin 6 ↪ Fin 8 := ⟨Fin.castSucc ∘ Fin.castSucc, fun a b h => by
        simp [Fin.ext_iff] at h; exact Fin.ext h⟩
      have hs8_eq : s8 = s6.map emb ∪ {if neg6 then 6 else 7} := by
        ext k
        simp only [s6, s8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Finset.mem_singleton]
        by_cases hk : k.1 < 6
        · simp only [hk, ↓reduceDIte]
          constructor
          · intro hbk
            left; refine ⟨⟨k.1, hk⟩, ?_, rfl⟩
            cases hb : b ⟨k.1, hk⟩ <;> simp [hb] at hbk ⊢
          · rintro (⟨a, ha, rfl⟩ | hke)
            · have hb_eq : b ⟨(emb a).1, hk⟩ = b a := congrArg b (Fin.ext rfl)
              simp only [hb_eq, ha, ↓reduceIte]
            · cases neg6 <;> simp [hke] at hk
        · have hk67 : k = 6 ∨ k = 7 := by fin_cases k <;> simp_all
          have hnot_img : ∀ a : Fin 6, emb a ≠ k := by
            intro a ha
            have hv : a.1 = k.1 := congrArg Fin.val ha
            have ha2 : a.1 < 6 := a.2
            omega
          constructor
          · intro hkr
            right; rcases hk67 with rfl | rfl <;> cases neg6 <;> simp_all
          · rintro (⟨a, _, ha⟩ | hke)
            · exact absurd ha (hnot_img a)
            · rw [hke]; cases neg6 <;> simp
      have hdisj : Disjoint (s6.map emb) {if neg6 then (6 : Fin 8) else 7} := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Function.comp_apply,
          Finset.mem_singleton] at hx1 hx2
        rcases hx1 with ⟨a, _, rfl⟩
        have ha : a.1 < 6 := a.2
        have hv := congrArg Fin.val hx2
        cases neg6 <;> simp at hv <;> change a.1 = _ at hv <;> omega
      rw [hs8_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton]
      exact hodd.add_one
    · cases neg6 <;> simp
    · cases neg6 <;> simp

private lemma filter_E8_C6 :
    E8.filter (fun r => dot r (frame 6) = 1 ∧ dot r (frame 7) = 1) = sliceC6 := by
  ext r
  simp only [Finset.mem_filter, mem_E8_iff, dot_frame6, dot_frame7, sliceC6,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, h6, h7⟩
    rcases hr with ⟨hval, hsq⟩ | ⟨hval, _⟩
    · have hr6 : r 6 = 2 := by rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
      have hr7 : r 7 = 0 := by rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
      have hmem : r ∈ intRoots := (mem_intRoots_iff r).mpr ⟨hval, hsq⟩
      unfold intRoots at hmem
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ⟨⟨i, j⟩, hij, s₁, hs₁, s₂, hs₂, rfl⟩
      have hj6 : j = 6 := by
        by_contra hne
        have : j.1 < 6 ∨ j = 7 := by fin_cases j <;> simp_all
        rcases this with hjlt | rfl
        · have hi6 : (6 : Fin 8) ≠ i := by
            intro h; have hv := congrArg Fin.val h; have hij' : i.1 < j.1 := hij; change 6 = i.1 at hv; omega
          have hj6' : (6 : Fin 8) ≠ j := fun h => hne h.symm
          simp [hi6, hj6'] at hr6
        · simp [ne_of_gt hij] at hr7; rcases hs₂ with rfl | rfl <;> omega
      subst hj6
      have hi6 : i.1 < 6 := Fin.lt_def.mp hij
      have hs₂_eq : s₂ = 2 := by simpa [ne_of_gt hij] using hr6
      subst hs₂_eq
      refine ⟨⟨i.1, hi6⟩, s₁, hs₁, ?_⟩
      funext k
      by_cases hki : k.1 = i.1
      · have : k = i := Fin.ext hki; subst this; simp
      · have hne : k ≠ i := fun h => hki (congrArg Fin.val h)
        by_cases hk6 : k.1 = 6
        · have : k = 6 := Fin.ext hk6; subst this
          have h6i : (6 : Fin 8) ≠ i := fun h => by have hv := congrArg Fin.val h; change 6 = i.1 at hv; omega
          simp [h6i, show (6 : ℕ) ≠ i.1 by omega]
        · have hne6 : k ≠ 6 := fun h => hk6 (congrArg Fin.val h)
          simp [hki, hk6, hne, hne6]
    · rcases hval 6 with h | h <;> rcases hval 7 with h' | h' <;> omega
  · rintro ⟨i, s, hs, rfl⟩
    have hi6 : i.1 < 6 := i.2
    refine ⟨Or.inl ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      split_ifs
      · rcases hs with rfl | rfl <;> simp
      · simp
      · simp
    · have hsum := sum_eq_pair_val ⟨i.1, by omega⟩ 6 (by simp [Fin.ext_iff]; omega) s 2
      have hcongr : (∑ k : Fin 8, (if k.1 = i.1 then s else if k.1 = 6 then 2 else 0) ^ 2) =
          ∑ k : Fin 8, (if k = ⟨i.1, by omega⟩ then s else if k = 6 then 2 else 0) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by
          by_cases h1 : k.1 = i.1 <;> by_cases h2 : k.1 = 6 <;> simp [Fin.ext_iff, h1, h2]
      rw [hcongr, hsum]
      rcases hs with rfl | rfl <;> norm_num
    · simp [show (6 : ℕ) ≠ i.1 by omega, show (7 : ℕ) ≠ i.1 by omega]
    · simp [show (6 : ℕ) ≠ i.1 by omega, show (7 : ℕ) ≠ i.1 by omega]

private lemma filter_E8_C6All :
    E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0) = sliceC6All := by
  ext r
  simp only [Finset.mem_filter, mem_E8_iff, dot_frame6, dot_frame7, sliceC6All,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, h6, h7⟩
    rcases hr with ⟨hval, hsq⟩ | ⟨hval, _⟩
    · have h67 : (r 6 ≠ 0 ∧ r 7 = 0) ∨ (r 6 = 0 ∧ r 7 ≠ 0) := by
        rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
      have hmem : r ∈ intRoots := (mem_intRoots_iff r).mpr ⟨hval, hsq⟩
      unfold intRoots at hmem
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ⟨⟨i, j⟩, hij, s₁, hs₁, s₂, hs₂, rfl⟩
      have hjs : (j = 6 ∧ i.1 < 6) ∨ (j = 7 ∧ i.1 < 6) := by
        rcases h67 with ⟨hn6, h07⟩ | ⟨h06, hn7⟩
        · have hj6 : j = 6 := by
            by_contra hne
            have : j.1 < 6 ∨ j = 7 := by fin_cases j <;> simp_all
            rcases this with hjlt | rfl
            · simp [show (6 : Fin 8) ≠ i by
                intro h; have hv := congrArg Fin.val h; have hij' : i.1 < j.1 := hij; change 6 = i.1 at hv; omega,
                Ne.symm hne] at hn6
            · simp [ne_of_gt hij] at h07; rcases hs₂ with rfl | rfl <;> omega
          subst hj6; exact Or.inl ⟨rfl, Fin.lt_def.mp hij⟩
        · have hj7 : j = 7 := by
            by_contra hne
            have : j.1 < 6 ∨ j = 6 := by fin_cases j <;> simp_all
            rcases this with hjlt | rfl
            · simp [show (7 : Fin 8) ≠ i by
                intro h; have hv := congrArg Fin.val h; have hij' : i.1 < j.1 := hij; change 7 = i.1 at hv; omega,
                Ne.symm hne] at hn7
            · simp [ne_of_gt hij] at h06; rcases hs₂ with rfl | rfl <;> omega
          subst hj7
          have hi6 : i.1 < 6 := by
            by_contra hge
            have : i = 6 := by fin_cases i <;> simp_all
            subst this; simp at h06; rcases hs₁ with rfl | rfl <;> omega
          exact Or.inr ⟨rfl, hi6⟩
      rcases hjs with ⟨rfl, hi6⟩ | ⟨rfl, hi6⟩
      · refine ⟨⟨i.1, hi6⟩, s₁, hs₁, 0, s₂, hs₂, ?_⟩
        funext k; by_cases h1 : k.1 = i.1 <;> by_cases h2 : k.1 = 6 <;> simp [Fin.ext_iff, h1, h2]
      · refine ⟨⟨i.1, hi6⟩, s₁, hs₁, 1, s₂, hs₂, ?_⟩
        funext k; by_cases h1 : k.1 = i.1 <;> by_cases h2 : k.1 = 7 <;> simp [Fin.ext_iff, h1, h2]
    · exact absurd (And.intro h6 h7) (by
        have h := half_dot67_ne r hval
        rwa [dot_frame6, dot_frame7] at h)
  · rintro ⟨i, s₁, hs₁, j, s₂, hs₂, rfl⟩
    refine ⟨Or.inl ⟨fun k => ?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      split_ifs
      · rcases hs₁ with rfl | rfl <;> simp
      · rcases hs₂ with rfl | rfl <;> simp
      · simp
    · have hsum := sum_eq_pair_val ⟨i.1, by omega⟩ ⟨6 + j.1, by omega⟩ (by simp [Fin.ext_iff]; omega) s₁ s₂
      have hcongr : (∑ k : Fin 8, (if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0) ^ 2) =
          ∑ k : Fin 8, (if k = ⟨i.1, by omega⟩ then s₁ else if k = ⟨6 + j.1, by omega⟩ then s₂ else 0) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by
          by_cases h1 : k.1 = i.1 <;> by_cases h2 : k.1 = 6 + j.1 <;> simp [Fin.ext_iff, h1, h2]
      rw [hcongr, hsum]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
    · fin_cases j <;> rcases hs₂ with rfl | rfl <;> simp [show (6 : ℕ) ≠ i.1 by omega, show (7 : ℕ) ≠ i.1 by omega]
    · fin_cases j <;> rcases hs₂ with rfl | rfl <;> simp [show (6 : ℕ) ≠ i.1 by omega, show (7 : ℕ) ≠ i.1 by omega]

private lemma card_sliceD6 : sliceD6.card = 60 := by
  unfold sliceD6
  rw [card_intPair_eq _ (fun _ hp => (Finset.mem_filter.mp hp).2.1)]
  have h : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ p.2.1 < 6).card = 15 := by decide
  rw [h]

private lemma card_slicePmE7 : slicePmE7.card = 2 := by
  unfold slicePmE7
  have hne : frame 7 ≠ -frame 7 := by
    intro h; have := congrFun h 6; simp [frame] at this
  exact Finset.card_pair hne

private lemma card_sliceHalf (neg6 : Bool) : (sliceHalf neg6).card = 32 := by
  unfold sliceHalf
  rw [Finset.card_image_of_injective]
  · rw [card_bool_odd 6]; norm_num
  · intro a b h; funext k
    have hk := congrFun h k.castSucc.castSucc
    simp only [Fin.val_castSucc, k.2, ↓reduceDIte] at hk
    cases ha : a k <;> cases hb : b k <;> simp_all

private lemma card_sliceC6 : sliceC6.card = 12 := by
  unfold sliceC6
  rw [Finset.card_biUnion]
  · calc ∑ i : Fin 6, (({-2, 2} : Finset ℤ).biUnion fun s =>
            {fun k : Fin 8 => if k.1 = i.1 then s else if k.1 = 6 then 2 else 0}).card
        = ∑ _i : Fin 6, 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_biUnion]
          · simp
          · intro s₁ hs₁ s₂ hs₂ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro v hv1 hv2
            simp only [Finset.mem_singleton] at hv1 hv2
            have := congrFun (hv1.symm.trans hv2) ⟨i.1, by omega⟩
            simp at this; exact hne this
      _ = 12 := by simp
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with ⟨s₁, hs₁, rfl⟩
    rcases hv2 with ⟨s₂, hs₂, heq⟩
    have := congrFun heq ⟨i.1, by omega⟩
    simp only [↓reduceIte, show i.1 ≠ j.1 from fun h => hne (Fin.ext h),
      show i.1 ≠ 6 by omega] at this
    simp at hs₁; omega

private lemma card_sliceC6All : sliceC6All.card = 48 := by
  unfold sliceC6All
  rw [Finset.card_biUnion]
  · calc ∑ i : Fin 6, (({-2, 2} : Finset ℤ).biUnion fun s₁ =>
            (Finset.univ : Finset (Fin 2)).biUnion fun j =>
              ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
                {fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0}).card
        = ∑ _i : Fin 6, 8 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_biUnion]
          · calc ∑ s₁ ∈ ({-2, 2} : Finset ℤ), ((Finset.univ : Finset (Fin 2)).biUnion fun j =>
                    ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
                      {fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0}).card
                = ∑ _s₁ ∈ ({-2, 2} : Finset ℤ), 4 := by
                  refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
                  rw [Finset.card_biUnion]
                  · calc ∑ j : Fin 2, (({-2, 2} : Finset ℤ).biUnion fun s₂ =>
                            {fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0}).card
                        = ∑ _j : Fin 2, 2 := by
                          refine Finset.sum_congr rfl fun j _ => ?_
                          rw [Finset.card_biUnion]
                          · simp
                          · intro s₂ hs₂ t₂ ht₂ hne
                            change Disjoint _ _
                            rw [Finset.disjoint_left]; intro v hv1 hv2
                            simp only [Finset.mem_singleton] at hv1 hv2
                            have := congrFun (hv1.symm.trans hv2) ⟨6 + j.1, by omega⟩
                            simp [show 6 + j.1 ≠ i.1 by omega] at this; exact hne this
                      _ = 4 := by simp
                  · intro j₁ _ j₂ _ hne
                    change Disjoint _ _
                    rw [Finset.disjoint_left]; intro v hv1 hv2
                    simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
                    rcases hv1 with ⟨s₂, hs₂, rfl⟩; rcases hv2 with ⟨t₂, ht₂, heq⟩
                    have := congrFun heq ⟨6 + j₁.1, by omega⟩
                    simp [show 6 + j₁.1 ≠ i.1 by omega,
                      show 6 + j₁.1 ≠ 6 + j₂.1 from fun h => hne (Fin.ext (by omega))] at this
                    simp at hs₂; omega
              _ = 8 := by decide
          · intro s₁ hs₁ t₁ ht₁ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro v hv1 hv2
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] at hv1 hv2
            rcases hv1 with ⟨j₁, s₂, hs₂, rfl⟩; rcases hv2 with ⟨j₂, t₂, ht₂, heq⟩
            have := congrFun heq ⟨i.1, by omega⟩
            simp at this; exact hne this
      _ = 48 := by simp
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with ⟨s₁, hs₁, j₁, s₂, hs₂, rfl⟩; rcases hv2 with ⟨t₁, ht₁, j₂, t₂, ht₂, heq⟩
    have := congrFun heq ⟨i₁.1, by omega⟩
    simp [show i₁.1 ≠ i₂.1 from fun h => hne (Fin.ext h),
      show i₁.1 ≠ 6 + j₂.1 by omega] at this
    simp at hs₁; omega

private lemma sliceE7_eq_union :
    E8.filter (fun r => dot r (frame 6) = 0) =
      (sliceD6 ∪ slicePmE7) ∪ (sliceHalf false ∪ sliceHalf true) := by
  ext r
  simp only [Finset.mem_union, ← filter_E8_D6, ← filter_E8_pmE7, ← filter_E8_half_eq false,
    ← filter_E8_half_eq true, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨hr, h6⟩
    have h7 : dot r (frame 7) = 0 ∨ dot r (frame 7) = 2 ∨ dot r (frame 7) = -2 ∨
        dot r (frame 7) = 1 ∨ dot r (frame 7) = -1 := by
      rw [dot_frame7]
      rcases (mem_E8_iff r).mp hr with ⟨hval, _⟩ | ⟨hval, _⟩
      · rcases hval 6 with h | h | h <;> rcases hval 7 with h' | h' | h' <;> omega
      · rcases hval 6 with h | h <;> rcases hval 7 with h' | h' <;> omega
    rcases h7 with h | h | h | h | h
    · exact Or.inl (Or.inl ⟨hr, h6, h⟩)
    · exact Or.inl (Or.inr ⟨hr, h6, Or.inl h⟩)
    · exact Or.inl (Or.inr ⟨hr, h6, Or.inr h⟩)
    · exact Or.inr (Or.inl ⟨hr, h6, h⟩)
    · exact Or.inr (Or.inr ⟨hr, h6, h⟩)
  · rintro ((⟨hr, h6, _⟩ | ⟨hr, h6, _⟩) | (⟨hr, h6, _⟩ | ⟨hr, h6, _⟩)) <;> exact ⟨hr, h6⟩

private lemma sliceE7_disjoint :
    Disjoint sliceD6 slicePmE7 ∧
    Disjoint (sliceHalf false) (sliceHalf true) ∧
    Disjoint (sliceD6 ∪ slicePmE7) (sliceHalf false ∪ sliceHalf true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← filter_E8_D6, ← filter_E8_pmE7, Finset.disjoint_left]
    intro r h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  · rw [← filter_E8_half_eq false, ← filter_E8_half_eq true, Finset.disjoint_left]
    intro r h1 h2; simp only [Finset.mem_filter] at h1 h2; simp at h1 h2; omega
  · rw [← filter_E8_D6, ← filter_E8_pmE7, ← filter_E8_half_eq false, ← filter_E8_half_eq true,
      Finset.disjoint_left]
    intro r h1 h2; simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rcases h2 with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;>
      simp at h2 <;> omega

private lemma card_sliceE7 : (E8.filter fun r => dot r (frame 6) = 0).card = 126 := by
  rw [sliceE7_eq_union,
    Finset.card_union_of_disjoint sliceE7_disjoint.2.2,
    Finset.card_union_of_disjoint sliceE7_disjoint.1,
    Finset.card_union_of_disjoint sliceE7_disjoint.2.1,
    card_sliceD6, card_slicePmE7, card_sliceHalf false, card_sliceHalf true]

/-! ### Part 3: Character formula & exact `D₆`, `S₋`, `C₆` sums -/

private lemma chi_eq_exp_u (α : Fin 6 → ℝ) {r : Vec8} (hr : r ∈ E8) :
    chi α r = Complex.exp (Complex.I * ∑ k : Fin 6, (r k.castSucc.castSucc : ℂ) * (uCoord α k : ℂ)) := by
  unfold chi
  congr 1; congr 1
  have hpair : ∀ (i j : Fin 8) (a b : ℝ),
      (∃ p q : ℤ, r i + r j = 2 * p ∧ r i - r j = 2 * q) →
      ((r i + r j) / 2 : ℤ) * (a : ℂ) + ((r i - r j) / 2 : ℤ) * (b : ℂ) =
      (r i : ℂ) * ((a + b) / 2 : ℂ) + (r j : ℂ) * ((a - b) / 2 : ℂ) := by
    intro i j a b ⟨p, q, hp, hq⟩
    have h1 : (r i + r j) / 2 = p := by omega
    have h2 : (r i - r j) / 2 = q := by omega
    have hp' : (2 : ℂ) * (p : ℂ) = (r i : ℂ) + (r j : ℂ) := by exact_mod_cast hp.symm
    have hq' : (2 : ℂ) * (q : ℂ) = (r i : ℂ) - (r j : ℂ) := by exact_mod_cast hq.symm
    rw [h1, h2]
    linear_combination (a : ℂ) / 2 * hp' + (b : ℂ) / 2 * hq'
  have hpar : ∀ i j : Fin 8, ∃ p q : ℤ, r i + r j = 2 * p ∧ r i - r j = 2 * q := by
    intro i j
    rcases (mem_E8_iff r).mp hr with ⟨hval, _⟩ | ⟨hval, _⟩
    · rcases hval i with h | h | h <;> rcases hval j with h' | h' | h' <;>
        exact ⟨(r i + r j) / 2, (r i - r j) / 2, by omega, by omega⟩
    · rcases hval i with h | h <;> rcases hval j with h' | h' <;>
        exact ⟨(r i + r j) / 2, (r i - r j) / 2, by omega, by omega⟩
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  have hd0 : dot r (frame 0) = (r 0 + r 1) / 2 := by simpa using dot_frame_eq r 0
  have hd1 : dot r (frame 1) = (r 0 - r 1) / 2 := by simpa using dot_frame_eq r 1
  have hd2 : dot r (frame 2) = (r 2 + r 3) / 2 := by simpa using dot_frame_eq r 2
  have hd3 : dot r (frame 3) = (r 2 - r 3) / 2 := by simpa using dot_frame_eq r 3
  have hd4 : dot r (frame 4) = (r 4 + r 5) / 2 := by simpa using dot_frame_eq r 4
  have hd5 : dot r (frame 5) = (r 4 - r 5) / 2 := by simpa using dot_frame_eq r 5
  simp only [alphaFrame, uCoord, Fin.castSucc_zero, Fin.castSucc_one]
  change (dot r (frame 0) : ℂ) * (α 0 : ℂ) + (dot r (frame 1) : ℂ) * (α 3 : ℂ) +
      (dot r (frame 2) : ℂ) * (α 1 : ℂ) + (dot r (frame 3) : ℂ) * (α 4 : ℂ) +
      (dot r (frame 4) : ℂ) * (α 2 : ℂ) + (dot r (frame 5) : ℂ) * (α 5 : ℂ) =
    (r 0 : ℂ) * (((α 0 + α 3) / 2 : ℝ) : ℂ) + (r 1 : ℂ) * (((α 0 - α 3) / 2 : ℝ) : ℂ) +
    (r 2 : ℂ) * (((α 1 + α 4) / 2 : ℝ) : ℂ) + (r 3 : ℂ) * (((α 1 - α 4) / 2 : ℝ) : ℂ) +
    (r 4 : ℂ) * (((α 2 + α 5) / 2 : ℝ) : ℂ) + (r 5 : ℂ) * (((α 2 - α 5) / 2 : ℝ) : ℂ)
  rw [hd0, hd1, hd2, hd3, hd4, hd5]
  push_cast
  linear_combination hpair 0 1 (α 0) (α 3) (hpar 0 1) +
    hpair 2 3 (α 1) (α 4) (hpar 2 3) +
    hpair 4 5 (α 2) (α 5) (hpar 4 5)

private lemma chi_two_smul (α : Fin 6 → ℝ) {r : Vec8} (hr : r ∈ E8) :
    chi α (2 • r) =
      Complex.exp (Complex.I * ∑ k : Fin 6, (2 * r k.castSucc.castSucc : ℂ) * (uCoord α k : ℂ)) := by
  have hdot : ∀ j : Fin 6, dot (2 • r) (frame j.castSucc.castSucc) = 2 * dot r (frame j.castSucc.castSucc) :=
    fun j => dot_two_smul_left r _ (dvd_sum_frame ((mem_E8_iff r).mp hr) _)
  have hchi2 : chi α (2 • r) = (chi α r) ^ 2 := by
    unfold chi
    rw [← Complex.exp_nat_mul]
    congr 1
    have hmul : (∑ x : Fin 6, ((dot (2 • r) (frame x.castSucc.castSucc) : ℤ) : ℂ) * (alphaFrame α x : ℂ)) =
        2 * ∑ x : Fin 6, ((dot r (frame x.castSucc.castSucc) : ℤ) : ℂ) * (alphaFrame α x : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hdot x]; push_cast; ring
    rw [hmul]; push_cast; ring
  rw [hchi2, chi_eq_exp_u α hr, ← Complex.exp_nat_mul]
  congr 1; push_cast
  rw [mul_left_comm (2 : ℂ), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => by ring

private lemma exp_I_add_neg (x : ℝ) :
    Complex.exp (Complex.I * x) + Complex.exp (-(Complex.I * x)) = (2 * Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have : (-(x : ℂ)) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
  rw [show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring, this]; ring

private lemma exp_I_sub_neg (x : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x)) = (2 * Complex.I * Real.sin x : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin,
    show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring,
    show (-(x : ℂ)) * Complex.I = -(Complex.I * (x : ℂ)) by ring]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  have : 2 * Complex.I * ((Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) * Complex.I / 2) =
      Complex.I ^ 2 * (Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) := by
    ring
  rw [this, hi]; ring

private lemma sum_D6_eq (α : Fin 6 → ℝ) :
    (∑ r ∈ sliceD6, chi α r) =
      ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
          Real.cos (2 * uCoord α p.1) * Real.cos (2 * uCoord α p.2) : ℝ) : ℂ) := by
  have hdisj : ∀ {p q : Fin 8 × Fin 8}, p.1 < p.2 → q.1 < q.2 → p ≠ q →
      Disjoint
        (({-2, 2} : Finset ℤ).biUnion fun s₁ =>
          ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
            {fun k : Fin 8 => if k = p.1 then s₁ else if k = p.2 then s₂ else 0})
        (({-2, 2} : Finset ℤ).biUnion fun s₁ =>
          ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
            {fun k : Fin 8 => if k = q.1 then s₁ else if k = q.2 then s₂ else 0}) := by
    intro p q hp hq hne
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with ⟨s₁, hs₁, s₂, hs₂, rfl⟩; rcases hv2 with ⟨t₁, ht₁, t₂, ht₂, heq⟩
    have hsupp : ({p.1, p.2} : Finset (Fin 8)) = {q.1, q.2} := by
      ext k; have hk := congrFun heq k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂ ht₁ ht₂ ⊢
      have hne0 : ∀ {z : ℤ}, z = -2 ∨ z = 2 → z ≠ 0 := by rintro z (rfl | rfl) <;> norm_num
      have hs10 := hne0 hs₁; have hs20 := hne0 hs₂; have ht10 := hne0 ht₁; have ht20 := hne0 ht₂
      by_cases h1 : k = p.1 <;> by_cases h2 : k = p.2 <;>
        by_cases h3 : k = q.1 <;> by_cases h4 : k = q.2 <;> simp_all
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hsupp
    have h1 := (hsupp p.1).mp (Or.inl rfl); have h2 := (hsupp p.2).mp (Or.inr rfl)
    have h3 := (hsupp q.1).mpr (Or.inl rfl); have h4 := (hsupp q.2).mpr (Or.inr rfl)
    apply hne; rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp_all <;> omega
  unfold sliceD6
  rw [Finset.sum_biUnion (fun p hp q hq hne => hdisj (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1 hne)]
  have hterm : ∀ p : Fin 6 × Fin 6, p.1 < p.2 →
      (∑ r ∈ (({-2, 2} : Finset ℤ).biUnion fun s₁ =>
          ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
            {fun k : Fin 8 => if k = p.1.castSucc.castSucc then s₁
              else if k = p.2.castSucc.castSucc then s₂ else 0}), chi α r) =
      ((4 * (Real.cos (2 * uCoord α p.1) * Real.cos (2 * uCoord α p.2)) : ℝ) : ℂ) := by
    intro p hp
    have hne : p.1.castSucc.castSucc ≠ p.2.castSucc.castSucc := by
      intro h; have := congrArg Fin.val h; have hp' : p.1.1 < p.2.1 := hp; simp at this; omega
    rw [Finset.sum_biUnion]
    · have hinner : ∀ s₁ ∈ ({-2, 2} : Finset ℤ),
          (∑ r ∈ (({-2, 2} : Finset ℤ).biUnion fun s₂ =>
            {fun k : Fin 8 => if k = p.1.castSucc.castSucc then s₁
              else if k = p.2.castSucc.castSucc then s₂ else 0}), chi α r) =
          Complex.exp (Complex.I * ((s₁ : ℂ) * (uCoord α p.1 : ℂ))) * (2 * Real.cos (2 * uCoord α p.2) : ℂ) := by
        intro s₁ hs₁
        rw [Finset.sum_biUnion]
        · have heval : ∀ s₂ ∈ ({-2, 2} : Finset ℤ),
              chi α (fun k : Fin 8 => if k = p.1.castSucc.castSucc then s₁
                else if k = p.2.castSucc.castSucc then s₂ else 0) =
              Complex.exp (Complex.I * ((s₁ : ℂ) * (uCoord α p.1 : ℂ))) *
              Complex.exp (Complex.I * ((s₂ : ℂ) * (uCoord α p.2 : ℂ))) := by
            intro s₂ hs₂
            have hmem : (fun k : Fin 8 => if k = p.1.castSucc.castSucc then s₁
                else if k = p.2.castSucc.castSucc then s₂ else 0) ∈ E8 := by
              rw [mem_E8_iff]; left
              refine ⟨fun k => ?_, ?_⟩
              · dsimp only; split_ifs
                · simp at hs₁; rcases hs₁ with rfl | rfl <;> simp
                · simp at hs₂; rcases hs₂ with rfl | rfl <;> simp
                · simp
              · rw [sum_eq_pair_val _ _ hne]
                simp at hs₁ hs₂; rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
            rw [chi_eq_exp_u α hmem, ← Complex.exp_add]
            congr 1
            rw [Finset.sum_eq_add p.1 p.2 (ne_of_lt hp)]
            · simp [hne, hne.symm]; ring
            · intro k _ ⟨hk1, hk2⟩
              have h1 : k.castSucc.castSucc ≠ p.1.castSucc.castSucc := by intro h; apply hk1; exact Fin.ext (by simpa [Fin.ext_iff] using h)
              have h2 : k.castSucc.castSucc ≠ p.2.castSucc.castSucc := by intro h; apply hk2; exact Fin.ext (by simpa [Fin.ext_iff] using h)
              simp [h1, h2]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [Finset.sum_singleton]
          rw [Finset.sum_pair (by norm_num : (-2 : ℤ) ≠ 2),
            heval (-2) (by simp), heval 2 (by simp), ← mul_add]
          congr 1
          have h2' : Complex.exp (Complex.I * (2 * (uCoord α p.2 : ℂ))) +
              Complex.exp (-(Complex.I * (2 * (uCoord α p.2 : ℂ)))) =
              2 * (Real.cos (2 * uCoord α p.2) : ℂ) := by
            simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using exp_I_add_neg (2 * uCoord α p.2)
          have hpair2 : Complex.exp (Complex.I * (((-2 : ℤ) : ℂ) * (uCoord α p.2 : ℂ))) +
              Complex.exp (Complex.I * (((2 : ℤ) : ℂ) * (uCoord α p.2 : ℂ))) =
              2 * (Real.cos (2 * uCoord α p.2) : ℂ) := by
            rw [show Complex.I * (((-2 : ℤ) : ℂ) * (uCoord α p.2 : ℂ)) = -(Complex.I * (2 * (uCoord α p.2 : ℂ))) by push_cast; ring,
              show Complex.I * (((2 : ℤ) : ℂ) * (uCoord α p.2 : ℂ)) = Complex.I * (2 * (uCoord α p.2 : ℂ)) by push_cast; ring,
              add_comm]
            exact h2'
          rw [hpair2]
        · intro s₂ _ t₂ _ hnet
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_singleton] at hv1 hv2
          have := congrFun (hv1.symm.trans hv2) p.2.castSucc.castSucc
          simp [hne.symm] at this; exact hnet this
      rw [Finset.sum_congr rfl hinner, Finset.sum_pair (by norm_num : (-2 : ℤ) ≠ 2), ← add_mul]
      have h1' : Complex.exp (Complex.I * (2 * (uCoord α p.1 : ℂ))) +
          Complex.exp (-(Complex.I * (2 * (uCoord α p.1 : ℂ)))) =
          2 * (Real.cos (2 * uCoord α p.1) : ℂ) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using exp_I_add_neg (2 * uCoord α p.1)
      have hpair_eq : Complex.exp (Complex.I * (((-2 : ℤ) : ℂ) * (uCoord α p.1 : ℂ))) +
          Complex.exp (Complex.I * (((2 : ℤ) : ℂ) * (uCoord α p.1 : ℂ))) =
          2 * (Real.cos (2 * uCoord α p.1) : ℂ) := by
        rw [show Complex.I * (((-2 : ℤ) : ℂ) * (uCoord α p.1 : ℂ)) = -(Complex.I * (2 * (uCoord α p.1 : ℂ))) by push_cast; ring,
          show Complex.I * (((2 : ℤ) : ℂ) * (uCoord α p.1 : ℂ)) = Complex.I * (2 * (uCoord α p.1 : ℂ)) by push_cast; ring,
          add_comm]
        exact h1'
      rw [hpair_eq]; push_cast; ring
    · intro s₁ _ t₁ _ hnet
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with ⟨s₂, _, rfl⟩; rcases hv2 with ⟨t₂, _, heq⟩
      have := congrFun heq p.1.castSucc.castSucc
      simp at this; exact hnet this
  have hbij :
      (∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2 ∧ p.2.1 < 6),
        ∑ r ∈ (({-2, 2} : Finset ℤ).biUnion fun s₁ =>
          ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
            {fun k : Fin 8 => if k = p.1 then s₁ else if k = p.2 then s₂ else 0}), chi α r) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
        ((4 * (Real.cos (2 * uCoord α p.1) * Real.cos (2 * uCoord α p.2)) : ℝ) : ℂ) := by
    refine (Finset.sum_bij (fun (p : Fin 6 × Fin 6) _ => (p.1.castSucc.castSucc, p.2.castSucc.castSucc))
      ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by exact hp, p.2.2⟩
    · intro a _ b _ h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨p.1.1, by omega⟩, ⟨p.2.1, hp.2⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.1
    · intro p hp; exact (hterm p (Finset.mem_filter.mp hp).2).symm
  rw [hbij, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by push_cast; ring

private lemma sum_half_eq (α : Fin 6 → ℝ) (neg6 : Bool) :
    (∑ r ∈ sliceHalf neg6, chi α r) =
      ((32 * (∏ k : Fin 6, Real.cos (uCoord α k) + ∏ k : Fin 6, Real.sin (uCoord α k)) : ℝ) : ℂ) := by
  unfold sliceHalf
  rw [Finset.sum_image]
  · have hchi : ∀ b : Fin 6 → Bool,
        b ∈ (Finset.univ : Finset (Fin 6 → Bool)).filter
          (fun b => Odd (Finset.univ.filter fun k : Fin 6 => b k = true).card) →
        chi α (fun k =>
          if h : k.1 < 6 then (if b ⟨k.1, h⟩ then -1 else 1)
          else if k.1 = 6 then (if neg6 then -1 else 1)
          else (if neg6 then 1 else -1)) =
        ∏ k : Fin 6, Complex.exp (Complex.I * ((if b k then (-1 : ℂ) else 1) * (uCoord α k : ℂ))) := by
      intro b hb
      have hmem : (fun k : Fin 8 =>
          if h : k.1 < 6 then (if b ⟨k.1, h⟩ then (-1 : ℤ) else 1)
          else if k.1 = 6 then (if neg6 then -1 else 1)
          else (if neg6 then 1 else -1)) ∈ E8 := by
        have hmem_s : (fun k : Fin 8 =>
            if h : k.1 < 6 then (if b ⟨k.1, h⟩ then (-1 : ℤ) else 1)
            else if k.1 = 6 then (if neg6 then -1 else 1)
            else (if neg6 then 1 else -1)) ∈ sliceHalf neg6 :=
          Finset.mem_image_of_mem _ hb
        rw [← filter_E8_half_eq neg6] at hmem_s
        exact (Finset.mem_filter.mp hmem_s).1
      rw [chi_eq_exp_u α hmem, ← Complex.exp_sum]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.val_castSucc, k.2, ↓reduceDIte]
      have hb_eq : b ⟨k.1, k.2⟩ = b k := congrArg b (Fin.ext rfl)
      simp [hb_eq]
    rw [Finset.sum_congr rfl hchi]
    let f : Fin 6 → Bool → ℂ := fun k b =>
      Complex.exp (Complex.I * ((if b then (-1 : ℂ) else 1) * (uCoord α k : ℂ)))
    let g : Fin 6 → Bool → ℂ := fun k b => (if b then (-1 : ℂ) else 1) * f k b
    have hsum_all : (∑ b : Fin 6 → Bool, ∏ k : Fin 6, f k (b k)) =
        ((64 * ∏ k : Fin 6, Real.cos (uCoord α k) : ℝ) : ℂ) := by
      rw [← Fintype.prod_sum f]
      have hf : ∀ k : Fin 6, (∑ b : Bool, f k b) = (2 * Real.cos (uCoord α k) : ℂ) := fun k => by
        simp [Fintype.sum_bool, f]
        rw [add_comm]
        simpa [mul_comm] using exp_I_add_neg (uCoord α k)
      simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; norm_num
    have hsum_sgn : (∑ b : Fin 6 → Bool, ∏ k : Fin 6, g k (b k)) =
        ((-64 * ∏ k : Fin 6, Real.sin (uCoord α k) : ℝ) : ℂ) := by
      rw [← Fintype.prod_sum g]
      have hg : ∀ k : Fin 6, (∑ b : Bool, g k b) = (2 * Complex.I * Real.sin (uCoord α k) : ℂ) := fun k => by
        have hs := exp_I_sub_neg (uCoord α k)
        simp only [Fintype.sum_bool, g, f, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
        rw [show Complex.I * -(uCoord α k : ℂ) = -(Complex.I * (uCoord α k : ℂ)) by ring]
        rw [← hs]; ring
      simp_rw [hg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hI6 : (2 : ℂ) ^ 6 * Complex.I ^ 6 = -64 := by
        rw [show (Complex.I : ℂ) ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]
        norm_num
      rw [hI6]; push_cast; ring
    have hdiff :
        (∑ b : Fin 6 → Bool, ∏ k : Fin 6, f k (b k)) -
        (∑ b : Fin 6 → Bool, ∏ k : Fin 6, g k (b k)) =
        2 * ∑ b ∈ (Finset.univ : Finset (Fin 6 → Bool)).filter
          (fun b => Odd (Finset.univ.filter fun k : Fin 6 => b k = true).card),
          ∏ k : Fin 6, f k (b k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      have hterm : ∀ b : Fin 6 → Bool,
          (∏ k : Fin 6, f k (b k)) - (∏ k : Fin 6, g k (b k)) =
          if Odd (Finset.univ.filter fun k : Fin 6 => b k = true).card
          then 2 * ∏ k : Fin 6, f k (b k) else 0 := by
        intro b
        have hgp : (∏ k : Fin 6, g k (b k)) =
            (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin 6 => b k = true).card * ∏ k : Fin 6, f k (b k) := by
          simp_rw [g, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
        rw [hgp]
        by_cases hodd : Odd (Finset.univ.filter fun k : Fin 6 => b k = true).card
        · rw [if_pos hodd, hodd.neg_one_pow]; ring
        · rw [if_neg hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]; ring
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsum_all, hsum_sgn] at hdiff
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    rw [← hdiff]; push_cast; ring
  · intro a _ b _ h; funext k
    have hk := congrFun h k.castSucc.castSucc
    simp only [Fin.val_castSucc, k.2, ↓reduceDIte] at hk
    cases ha : a k <;> cases hb : b k <;> simp_all

private lemma sum_C6_eq (α : Fin 6 → ℝ) :
    (∑ r ∈ sliceC6, chi α (2 • r)) = ((2 * ∑ k : Fin 6, Real.cos (4 * uCoord α k) : ℝ) : ℂ) := by
  unfold sliceC6
  rw [Finset.sum_biUnion]
  · calc ∑ i : Fin 6, ∑ r ∈ (({-2, 2} : Finset ℤ).biUnion fun s =>
            {fun k : Fin 8 => if k.1 = i.1 then s else if k.1 = 6 then 2 else 0}), chi α (2 • r)
        = ∑ i : Fin 6, ((2 * Real.cos (4 * uCoord α i) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_biUnion]
          · simp_rw [Finset.sum_singleton]
            rw [Finset.sum_pair (by norm_num : (-2 : ℤ) ≠ 2)]
            have heval : ∀ s ∈ ({-2, 2} : Finset ℤ),
                chi α (2 • fun k : Fin 8 => if k.1 = i.1 then s else if k.1 = 6 then 2 else 0) =
                Complex.exp (Complex.I * ((2 * s : ℂ) * (uCoord α i : ℂ))) := by
              intro s hs
              have hmem : (fun k : Fin 8 => if k.1 = i.1 then s else if k.1 = 6 then 2 else 0) ∈ E8 := by
                have hmem_s : (fun k : Fin 8 => if k.1 = i.1 then s else if k.1 = 6 then 2 else 0) ∈ sliceC6 := by
                  unfold sliceC6
                  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
                  exact ⟨i, s, hs, rfl⟩
                rw [← filter_E8_C6] at hmem_s
                exact (Finset.mem_filter.mp hmem_s).1
              rw [chi_two_smul α hmem]
              congr 1; congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hk; simp [show k.1 ≠ i.1 from fun h => hk (Fin.ext h), show k.1 ≠ 6 by omega]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [heval (-2) (by simp), heval 2 (by simp), add_comm]
            have h1 := exp_I_add_neg (4 * uCoord α i)
            push_cast at h1 ⊢
            convert h1 using 2 <;> ring_nf
          · intro s₁ _ s₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro v hv1 hv2
            simp only [Finset.mem_singleton] at hv1 hv2
            have := congrFun (hv1.symm.trans hv2) ⟨i.1, by omega⟩
            simp at this; exact hne this
      _ = ((2 * ∑ k : Fin 6, Real.cos (4 * uCoord α k) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with ⟨s₁, hs₁, rfl⟩; rcases hv2 with ⟨s₂, hs₂, heq⟩
    have := congrFun heq ⟨i.1, by omega⟩
    simp [show i.1 ≠ j.1 from fun h => hne (Fin.ext h), show i.1 ≠ 6 by omega] at this
    simp at hs₁; omega

private lemma sum_C6All_eq (α : Fin 6 → ℝ) :
    (∑ r ∈ sliceC6All, chi α (2 • r)) = 4 * ∑ r ∈ sliceC6, chi α (2 • r) := by
  have heq : ∀ i : Fin 6, ∀ s₁ ∈ ({-2, 2} : Finset ℤ), ∀ j : Fin 2, ∀ s₂ ∈ ({-2, 2} : Finset ℤ),
      chi α (2 • fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0) =
      Complex.exp (Complex.I * ((2 * s₁ : ℂ) * (uCoord α i : ℂ))) := by
    intro i s₁ hs₁ j s₂ hs₂
    have hmem : (fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0) ∈ E8 := by
      have hmem_s : (fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0) ∈ sliceC6All := by
        unfold sliceC6All
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨i, s₁, hs₁, j, s₂, hs₂, rfl⟩
      rw [← filter_E8_C6All] at hmem_s
      exact (Finset.mem_filter.mp hmem_s).1
    rw [chi_two_smul α hmem]
    congr 1; congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [show k.1 ≠ i.1 from fun h => hk (Fin.ext h), show k.1 ≠ 6 + j.1 by omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : (∑ r ∈ sliceC6All, chi α (2 • r)) =
      ∑ i : Fin 6, ∑ s₁ ∈ ({-2, 2} : Finset ℤ),
        4 * Complex.exp (Complex.I * ((2 * s₁ : ℂ) * (uCoord α i : ℂ))) := by
    unfold sliceC6All
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
        rw [Finset.sum_biUnion]
        · calc ∑ j : Fin 2, ∑ r ∈ (({-2, 2} : Finset ℤ).biUnion fun s₂ =>
                  {fun k : Fin 8 => if k.1 = i.1 then s₁ else if k.1 = 6 + j.1 then s₂ else 0}),
                  chi α (2 • r)
              = ∑ _j : Fin 2, (2 * Complex.exp (Complex.I * ((2 * s₁ : ℂ) * (uCoord α i : ℂ)))) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_biUnion]
                · simp_rw [Finset.sum_singleton]
                  rw [Finset.sum_pair (by norm_num : (-2 : ℤ) ≠ 2),
                    heq i s₁ hs₁ j (-2) (by simp), heq i s₁ hs₁ j 2 (by simp)]
                  ring
                · intro s₂ _ t₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]; intro v hv1 hv2
                  simp only [Finset.mem_singleton] at hv1 hv2
                  have := congrFun (hv1.symm.trans hv2) ⟨6 + j.1, by omega⟩
                  simp [show 6 + j.1 ≠ i.1 by omega] at this; exact hne this
            _ = 4 * Complex.exp (Complex.I * ((2 * s₁ : ℂ) * (uCoord α i : ℂ))) := by simp; ring
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
          rcases hv1 with ⟨s₂, hs₂, rfl⟩; rcases hv2 with ⟨t₂, ht₂, heq'⟩
          have := congrFun heq' ⟨6 + j₁.1, by omega⟩
          simp [show 6 + j₁.1 ≠ i.1 by omega,
            show 6 + j₁.1 ≠ 6 + j₂.1 from fun h => hne (Fin.ext (by omega))] at this
          simp at hs₂; omega
      · intro s₁ _ t₁ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v hv1 hv2
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] at hv1 hv2
        rcases hv1 with ⟨j₁, s₂, _, rfl⟩; rcases hv2 with ⟨j₂, t₂, _, heq'⟩
        have := congrFun heq' ⟨i.1, by omega⟩
        simp at this; exact hne this
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with ⟨s₁, hs₁, j₁, s₂, _, rfl⟩; rcases hv2 with ⟨t₁, ht₁, j₂, t₂, _, heq'⟩
      have := congrFun heq' ⟨i₁.1, by omega⟩
      simp [show i₁.1 ≠ i₂.1 from fun h => hne (Fin.ext h), show i₁.1 ≠ 6 + j₂.1 by omega] at this
      simp at hs₁; omega
  have h2 : (∑ r ∈ sliceC6, chi α (2 • r)) =
      ∑ i : Fin 6, ∑ s₁ ∈ ({-2, 2} : Finset ℤ),
        Complex.exp (Complex.I * ((2 * s₁ : ℂ) * (uCoord α i : ℂ))) := by
    unfold sliceC6
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
        rw [Finset.sum_singleton]
        simpa using heq i s₁ hs₁ 0 2 (by simp)
      · intro s₁ _ t₁ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro v hv1 hv2
        simp only [Finset.mem_singleton] at hv1 hv2
        have := congrFun (hv1.symm.trans hv2) ⟨i.1, by omega⟩
        simp at this; exact hne this
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_biUnion, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with ⟨s₁, hs₁, rfl⟩; rcases hv2 with ⟨t₁, ht₁, heq'⟩
      have := congrFun heq' ⟨i₁.1, by omega⟩
      simp [show i₁.1 ≠ i₂.1 from fun h => hne (Fin.ext h), show i₁.1 ≠ 6 by omega] at this
      simp at hs₁; omega
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private lemma sum_pmE7_eq (α : Fin 6 → ℝ) : (∑ r ∈ slicePmE7, chi α r) = 2 := by
  unfold slicePmE7
  have hne : frame 7 ≠ -frame 7 := by intro h; have := congrFun h 6; simp [frame] at this
  rw [Finset.sum_pair hne]
  have h1 : chi α (frame 7) = 1 := by
    rw [chi_eq_exp_u α (frame_mem_E8 7)]
    simp [Fin.sum_univ_six, frame]
  have h2 : chi α (-frame 7) = 1 := by
    have hmem : -frame 7 ∈ E8 := by
      have hmem_s : -frame 7 ∈ slicePmE7 := by simp [slicePmE7]
      rw [← filter_E8_pmE7] at hmem_s
      exact (Finset.mem_filter.mp hmem_s).1
    rw [chi_eq_exp_u α hmem]
    simp [Fin.sum_univ_six, frame]
  rw [h1, h2]; norm_num

private lemma gramMat_det_expand (s : ℝ) (α : Fin 6 → ℝ) :
    (gramMat s α).det =
      1 - (Real.cos (α 0) ^ 2 + Real.cos (α 1) ^ 2 + Real.cos (α 2) ^ 2 +
           Real.cos (α 3) ^ 2 + Real.cos (α 4) ^ 2 + Real.cos (α 5) ^ 2) * s ^ 2 +
      2 * s ^ 3 * (Real.cos (α 0) * Real.cos (α 1) * Real.cos (α 5) +
                   Real.cos (α 0) * Real.cos (α 2) * Real.cos (α 4) +
                   Real.cos (α 1) * Real.cos (α 2) * Real.cos (α 3) +
                   Real.cos (α 3) * Real.cos (α 4) * Real.cos (α 5)) +
      s ^ 4 * (Real.cos (α 0) ^ 2 * Real.cos (α 3) ^ 2 +
               Real.cos (α 1) ^ 2 * Real.cos (α 4) ^ 2 +
               Real.cos (α 2) ^ 2 * Real.cos (α 5) ^ 2 -
               2 * Real.cos (α 0) * Real.cos (α 1) * Real.cos (α 3) * Real.cos (α 4) -
               2 * Real.cos (α 0) * Real.cos (α 2) * Real.cos (α 3) * Real.cos (α 5) -
               2 * Real.cos (α 1) * Real.cos (α 2) * Real.cos (α 4) * Real.cos (α 5)) := by
  have hs0 : Fin.succAbove (0 : Fin 4) = ![1, 2, 3] := by funext j; fin_cases j <;> decide
  have hs1 : Fin.succAbove (1 : Fin 4) = ![0, 2, 3] := by funext j; fin_cases j <;> decide
  have hs2 : Fin.succAbove (2 : Fin 4) = ![0, 1, 3] := by funext j; fin_cases j <;> decide
  have hs3 : Fin.succAbove (3 : Fin 4) = ![0, 1, 2] := by funext j; fin_cases j <;> decide
  have hsucc : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by funext j; fin_cases j <;> decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, hsucc, hs0, hs1, hs2, hs3,
    Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [gramMat, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num
  ring

private lemma gramMat_eq_master (s : ℝ) (hs : s = -1 ∨ s = 1) (α : Fin 6 → ℝ) :
    let u := uCoord α
    (gramMat s α).det =
      -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
      (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
      s * 8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2 := by
  intro u
  rw [gramMat_det_expand]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs3 : s ^ 3 = s := by rcases hs with rfl | rfl <;> norm_num
  have hs4 : s ^ 4 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hs2, hs3, hs4]
  have hα0 : α 0 = u 0 + u 1 := by simp [u, uCoord]; ring
  have hα3 : α 3 = u 0 - u 1 := by simp [u, uCoord]; ring
  have hα1 : α 1 = u 2 + u 3 := by simp [u, uCoord]; ring
  have hα4 : α 4 = u 2 - u 3 := by simp [u, uCoord]; ring
  have hα2 : α 2 = u 4 + u 5 := by simp [u, uCoord]; ring
  have hα5 : α 5 = u 4 - u 5 := by simp [u, uCoord]; ring
  rw [hα0, hα1, hα2, hα3, hα4, hα5]
  rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.prod_univ_six, Fin.prod_univ_six]
  simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul]
  -- Eliminate all sin^(2k) via sin² x = 1 - cos² x!
  have hsp4 : ∀ x : ℝ, Real.sin x ^ 4 = (1 - Real.cos x ^ 2) ^ 2 := fun x => by
    calc Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 := by ring
      _ = (1 - Real.cos x ^ 2) ^ 2 := by rw [Real.sin_sq]
  have hsp3 : ∀ x : ℝ, Real.sin x ^ 3 = (1 - Real.cos x ^ 2) * Real.sin x := fun x => by
    calc Real.sin x ^ 3 = Real.sin x ^ 2 * Real.sin x := by ring
      _ = (1 - Real.cos x ^ 2) * Real.sin x := by rw [Real.sin_sq]
  ring_nf
  simp only [hsp4, hsp3, Real.sin_sq]
  ring

/-! ### Part 4: Master symmetries (`W(D₆)`, `62` reflections, `3` Regge symmetries) and `G₃` -/

private lemma master_perm (s : ℝ) (σ : Equiv.Perm (Fin 6)) (u : Fin 6 → ℝ) :
    -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u (σ k))) ^ 2 +
    (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u (σ k)) ^ 2) +
    s * 8 * (∏ k : Fin 6, Real.cos (u (σ k)) + ∏ k : Fin 6, Real.sin (u (σ k))) - 2 =
    -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
    (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
    s * 8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2 := by
  have h1 := Equiv.sum_comp σ (fun k => Real.cos (2 * u k))
  have h2 := Equiv.sum_comp σ (fun k => Real.cos (2 * u k) ^ 2)
  have h3 := Equiv.prod_comp σ (fun k => Real.cos (u k))
  have h4 := Equiv.prod_comp σ (fun k => Real.sin (u k))
  rw [h1, h2, h3, h4]

private lemma master_even_sign (s : ℝ) (ε : Fin 6 → Bool)
    (hev : Even (Finset.univ.filter fun k : Fin 6 => ε k = true).card) (u : Fin 6 → ℝ) :
    -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * (if ε k then -u k else u k))) ^ 2 +
    (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * (if ε k then -u k else u k)) ^ 2) +
    s * 8 * (∏ k : Fin 6, Real.cos (if ε k then -u k else u k) +
             ∏ k : Fin 6, Real.sin (if ε k then -u k else u k)) - 2 =
    -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
    (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
    s * 8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2 := by
  have hc2 : ∀ k : Fin 6, Real.cos (2 * (if ε k then -u k else u k)) = Real.cos (2 * u k) := fun k => by
    cases ε k <;> simp [Real.cos_neg]
  have hc : ∀ k : Fin 6, Real.cos (if ε k then -u k else u k) = Real.cos (u k) := fun k => by
    cases ε k <;> simp [Real.cos_neg]
  have hs : ∀ k : Fin 6, Real.sin (if ε k then -u k else u k) =
      (if ε k then (-1 : ℝ) else 1) * Real.sin (u k) := fun k => by
    cases ε k <;> simp [Real.sin_neg]
  simp_rw [hc2, hc, hs, Finset.prod_mul_distrib]
  have hpar : (∏ k : Fin 6, if ε k then (-1 : ℝ) else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one, hev.neg_one_pow]
  rw [hpar, one_mul]

private lemma weylRefl_pair_mem_E8 {a b : Fin 8} (hab : a < b) {s₁ s₂ : ℤ}
    (hs₁ : s₁ = -2 ∨ s₁ = 2) (hs₂ : s₂ = -2 ∨ s₂ = 2) {r : Vec8} (hr : r ∈ E8) :
    let w : Vec8 := fun k => if k = a then s₁ else if k = b then s₂ else 0
    weylRefl w r ∈ E8 := by
  intro w
  have hne : a ≠ b := ne_of_lt hab
  have hdot : ∀ v : Vec8, dot w v = (s₁ * v a + s₂ * v b) / 4 := by
    intro v
    unfold dot
    rw [Finset.sum_eq_add a b hne]
    · simp [w, hne.symm]
    · intro k _ ⟨hk1, hk2⟩; simp [w, hk1, hk2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have haction : ∀ (r : Vec8), (4 ∣ s₁ * r a + s₂ * r b) →
      weylRefl w r = fun k =>
        if k = a then (if s₁ = s₂ then -r b else r b)
        else if k = b then (if s₁ = s₂ then -r a else r a)
        else r k := by
    intro r hdvd
    funext k
    unfold weylRefl
    rw [hdot]
    obtain ⟨t, ht⟩ := hdvd
    have hq : (s₁ * r a + s₂ * r b) / 4 = t := by omega
    rw [hq]
    by_cases hka : k = a
    · subst hka; simp only [w, ↓reduceIte]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
    · by_cases hkb : k = b
      · subst hkb; simp only [w, hka, ↓reduceIte]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
      · simp [w, hka, hkb]
  have hdvd : 4 ∣ s₁ * r a + s₂ * r b := by
    rcases (mem_E8_iff r).mp hr with ⟨hval, _⟩ | ⟨hval, _⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        rcases hval a with ha | ha | ha <;> rcases hval b with hb | hb | hb <;> omega
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        rcases hval a with ha | ha <;> rcases hval b with hb | hb <;> omega
  rw [haction r hdvd, mem_E8_iff]
  let sw := Equiv.swap a b
  rcases (mem_E8_iff r).mp hr with ⟨hval, hsq⟩ | ⟨hval, hev⟩
  · left
    refine ⟨fun k => ?_, ?_⟩
    · dsimp only
      by_cases hka : k = a
      · simp only [hka, ↓reduceIte]
        by_cases heq_s : s₁ = s₂
        · simp only [heq_s, ↓reduceIte]; rcases hval b with h | h | h <;> simp [h]
        · simp only [heq_s, ↓reduceIte]; exact hval b
      · by_cases hkb : k = b
        · simp only [hka, hkb, hne.symm, ↓reduceIte]
          by_cases heq_s : s₁ = s₂
          · simp only [heq_s, ↓reduceIte]; rcases hval a with h | h | h <;> simp [h]
          · simp only [heq_s, ↓reduceIte]; exact hval a
        · simp only [hka, hkb, ↓reduceIte]; exact hval k
    · have hsq_eq : ∀ k : Fin 8,
          (if k = a then (if s₁ = s₂ then -r b else r b)
           else if k = b then (if s₁ = s₂ then -r a else r a)
           else r k) ^ 2 = (r (sw k)) ^ 2 := by
        intro k
        by_cases hka : k = a
        · subst hka; simp only [sw, ↓reduceIte, Equiv.swap_apply_left]; split_ifs <;> ring
        · by_cases hkb : k = b
          · subst hkb; simp only [sw, hka, ↓reduceIte, Equiv.swap_apply_right]; split_ifs <;> ring
          · simp only [sw, Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb, ↓reduceIte]
      simp_rw [hsq_eq]
      exact (Equiv.sum_comp sw (fun k => r k ^ 2)).trans hsq
  · right
    refine ⟨fun k => ?_, ?_⟩
    · dsimp only
      by_cases hka : k = a
      · simp only [hka, ↓reduceIte]
        by_cases heq_s : s₁ = s₂
        · simp only [heq_s, ↓reduceIte]; rcases hval b with h | h <;> simp [h]
        · simp only [heq_s, ↓reduceIte]; exact hval b
      · by_cases hkb : k = b
        · simp only [hka, hkb, hne.symm, ↓reduceIte]
          by_cases heq_s : s₁ = s₂
          · simp only [heq_s, ↓reduceIte]; rcases hval a with h | h <;> simp [h]
          · simp only [heq_s, ↓reduceIte]; exact hval a
        · simp only [hka, hkb, ↓reduceIte]; exact hval k
    · by_cases heq_s : s₁ = s₂
      · simp only [heq_s, ↓reduceIte]
        set s0 := Finset.univ.filter fun k : Fin 8 => r k = -1
        set s1 := Finset.univ.filter fun k : Fin 8 =>
          (if k = a then -r b else if k = b then -r a else r k) = -1
        have hpar : Even s1.card ↔ Even s0.card := by
          let r' : Vec8 := fun k => r (sw k)
          have hr'_card : (Finset.univ.filter fun k : Fin 8 => r' k = -1).card = s0.card :=
            Finset.card_bij (fun k _ => sw k)
              (fun k hk => by simpa [s0, r'] using hk)
              (fun _ _ _ _ h => sw.injective h)
              (fun k hk => ⟨sw k, by simpa [s0, r', sw] using hk, sw.apply_symm_apply k⟩)
          have htwo_flip : ∀ (u : Vec8), (∀ k, u k = 1 ∨ u k = -1) →
              (Even (Finset.univ.filter fun k : Fin 8 =>
                (if k = a then -u a else if k = b then -u b else u k) = -1).card ↔
              Even (Finset.univ.filter fun k : Fin 8 => u k = -1).card) := by
            intro u hu
            have hsum_card : ∀ p : Fin 8 → Prop, [DecidablePred p] →
                (Finset.univ.filter p).card = ∑ k : Fin 8, if p k then 1 else 0 := fun p _ => by
              rw [Finset.card_filter]
            rw [hsum_card, hsum_card]
            set R := ∑ k ∈ (Finset.univ.erase a).erase b, if u k = -1 then 1 else 0
            have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
            have hsplit : ∀ f : Fin 8 → ℕ,
                (∑ k : Fin 8, f k) = (∑ k ∈ (Finset.univ.erase a).erase b, f k) + f b + f a := by
              intro f
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
                ← Finset.sum_erase_add _ _ hb_mem]
            have hR_eq : (∑ k ∈ (Finset.univ.erase a).erase b,
                if (if k = a then -u a else if k = b then -u b else u k) = -1 then 1 else 0) = R :=
              Finset.sum_congr rfl fun k hk => by
                have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
                have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [hka, hkb]
            rw [hsplit, hsplit, hR_eq]
            change Even (R + _ + _) ↔ Even (R + _ + _)
            simp only [↓reduceIte, hne.symm]
            rcases hu a with ha | ha <;> rcases hu b with hb | hb <;>
              simp [ha, hb, Nat.even_iff] <;> omega
          have hs1_eq : s1 = Finset.univ.filter fun k : Fin 8 =>
              (if k = a then -r' a else if k = b then -r' b else r' k) = -1 := by
            ext k; simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, r', sw]
            by_cases hk1 : k = a <;> by_cases hk2 : k = b <;>
              simp [hk1, hk2, Equiv.swap_apply_of_ne_of_ne]
          rw [hs1_eq, htwo_flip r' (fun k => hval (sw k)), hr'_card]
        exact hpar.mpr hev
      · simp only [heq_s, ↓reduceIte]
        have hcard_eq : (Finset.univ.filter fun k : Fin 8 =>
            (if k = a then r b else if k = b then r a else r k) = -1).card =
            (Finset.univ.filter fun k : Fin 8 => r k = -1).card :=
          Finset.card_bij (fun k _ => sw k)
            (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              by_cases h1 : k = a <;> by_cases h2 : k = b <;>
                simp_all [sw, Equiv.swap_apply_of_ne_of_ne])
            (fun _ _ _ _ h => sw.injective h)
            (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              refine ⟨sw k, ?_, sw.apply_symm_apply k⟩
              by_cases h1 : k = a <;> by_cases h2 : k = b <;>
                simp_all [sw, Equiv.swap_apply_of_ne_of_ne])
        rw [hcard_eq]; exact hev

private lemma master_weyl_pair {a b : Fin 6} (hab : a < b) {s₁ s₂ : ℤ}
    (hs₁ : s₁ = -2 ∨ s₁ = 2) (hs₂ : s₂ = -2 ∨ s₂ = 2) (α : Fin 6 → ℝ) (s : ℝ) :
    let w : Vec8 := fun k =>
      if k = a.castSucc.castSucc then s₁ else if k = b.castSucc.castSucc then s₂ else 0
    let master (s : ℝ) (u : Fin 6 → ℝ) : ℝ :=
      -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
      (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
      s * 8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2
    master s (fun k : Fin 6 =>
      ∑ j : Fin 6, ((dot (weylRefl w (fun m => if m.1 = k.1 then 2 else 0))
        (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * uCoord α j) =
    master s (uCoord α) := by
  intro w master
  have hne : a ≠ b := ne_of_lt hab
  have hvec : ∀ k : Fin 6,
      (∑ j : Fin 6, ((dot (weylRefl w (fun m => if m.1 = k.1 then 2 else 0))
        (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * uCoord α j) =
      if (s₁ = s₂ ∧ (k = a ∨ k = b)) then -(uCoord α (Equiv.swap a b k))
      else uCoord α (Equiv.swap a b k) := by
    intro k
    have hdot_w : ∀ k' : Fin 6,
        dot w (fun r => if r.1 = k'.1 then 2 else 0) =
        if k'.1 = a.1 then s₁ / 2 else if k'.1 = b.1 then s₂ / 2 else 0 := by
      intro k'
      unfold dot
      rw [Finset.sum_eq_single k'.castSucc.castSucc]
      · simp only [Fin.val_castSucc, ↓reduceIte, w]
        by_cases h1 : k' = a
        · subst h1; simp; rcases hs₁ with rfl | rfl <;> norm_num
        · by_cases h2 : k' = b
          · subst h2
            simp [hne.symm, show k'.1 ≠ a.1 from fun h => hne (Fin.ext h.symm)]
            rcases hs₂ with rfl | rfl <;> norm_num
          · simp [show k'.castSucc.castSucc ≠ a.castSucc.castSucc from fun h => h1 (Fin.ext (by simpa [Fin.ext_iff] using h)),
              show k'.castSucc.castSucc ≠ b.castSucc.castSucc from fun h => h2 (Fin.ext (by simpa [Fin.ext_iff] using h)),
              show k'.1 ≠ a.1 from fun h => h1 (Fin.ext h),
              show k'.1 ≠ b.1 from fun h => h2 (Fin.ext h)]
      · intro r _ hr
        simp [show r.1 ≠ k'.1 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdot_ij : ∀ (v : Vec8) (j : Fin 6),
        dot v (fun r => if r.1 = j.1 then 2 else 0) = v j.castSucc.castSucc / 2 := by
      intro v j; unfold dot
      rw [Finset.sum_eq_single j.castSucc.castSucc]
      · simp; omega
      · intro r _ hr; simp [show r.1 ≠ j.1 from fun h => hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcoeff : ∀ j : Fin 6,
        dot (weylRefl w (fun m => if m.1 = k.1 then 2 else 0))
          (fun m => if m.1 = j.1 then 2 else 0) =
        if j = Equiv.swap a b k then (if s₁ = s₂ ∧ (k = a ∨ k = b) then -1 else 1) else 0 := by
      intro j
      rw [hdot_ij]
      unfold weylRefl
      rw [hdot_w k]
      dsimp only [w]
      by_cases hka : k = a
      · rw [hka]; by_cases hjb : j = b
        · rw [hjb]
          have hba_val : b.1 ≠ a.1 := fun h => hne (Fin.ext h.symm)
          simp [hne, hne.symm, hba_val]
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
        · by_cases hja : j = a
          · rw [hja]; simp [hne, hne.symm, hjb]; rcases hs₁ with rfl | rfl <;> norm_num
          · simp [Equiv.swap_apply_left, hja, hjb,
              show j.1 ≠ a.1 from fun h => hja (Fin.ext h),
              show j.1 ≠ b.1 from fun h => hjb (Fin.ext h),
              show j.castSucc.castSucc ≠ a.castSucc.castSucc from fun h => hja (Fin.ext (by simpa [Fin.ext_iff] using h)),
              show j.castSucc.castSucc ≠ b.castSucc.castSucc from fun h => hjb (Fin.ext (by simpa [Fin.ext_iff] using h))]
      · by_cases hkb : k = b
        · rw [hkb]; by_cases hja : j = a
          · rw [hja]
            have hab_val : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
            have hba_val : b.1 ≠ a.1 := fun h => hne (Fin.ext h.symm)
            simp [hne, hne.symm, hab_val, hba_val]
            rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
          · by_cases hjb : j = b
            · rw [hjb]
              have hba_val : b.1 ≠ a.1 := fun h => hne (Fin.ext h.symm)
              simp [hne, hne.symm, hja, hba_val]
              rcases hs₂ with rfl | rfl <;> norm_num
            · simp [Equiv.swap_apply_right, hja, hjb,
                show j.1 ≠ a.1 from fun h => hja (Fin.ext h),
                show j.1 ≠ b.1 from fun h => hjb (Fin.ext h),
                show j.castSucc.castSucc ≠ a.castSucc.castSucc from fun h => hja (Fin.ext (by simpa [Fin.ext_iff] using h)),
                show j.castSucc.castSucc ≠ b.castSucc.castSucc from fun h => hjb (Fin.ext (by simpa [Fin.ext_iff] using h))]
        · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb,
            show k.1 ≠ a.1 from fun h => hka (Fin.ext h),
            show k.1 ≠ b.1 from fun h => hkb (Fin.ext h)]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [show j.1 ≠ k.1 from fun h => hjk (Fin.ext h), hjk]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single (Equiv.swap a b k)]
    · by_cases hc : s₁ = s₂ ∧ (k = a ∨ k = b) <;> simp [hc]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hvec]
  by_cases heq_s : s₁ = s₂
  · let ε : Fin 6 → Bool := fun k => decide (k = a ∨ k = b)
    have hev : Even (Finset.univ.filter fun k : Fin 6 => ε k = true).card := by
      have : (Finset.univ.filter fun k : Fin 6 => ε k = true) = {a, b} := by
        ext k; simp [ε]
      rw [this, Finset.card_pair hne]; exact ⟨1, rfl⟩
    have h1 := master_even_sign s ε hev (uCoord α ∘ Equiv.swap a b)
    have h2 := master_perm s (Equiv.swap a b) (uCoord α)
    have hfun : (fun k : Fin 6 => if s₁ = s₂ ∧ (k = a ∨ k = b)
        then -uCoord α (Equiv.swap a b k) else uCoord α (Equiv.swap a b k)) =
        (fun k : Fin 6 => if ε k then -(uCoord α ∘ Equiv.swap a b) k else (uCoord α ∘ Equiv.swap a b) k) := by
      funext k; simp [ε, heq_s]
    rw [hfun]; exact h1.trans h2
  · have hfun : (fun k : Fin 6 => if s₁ = s₂ ∧ (k = a ∨ k = b)
        then -uCoord α (Equiv.swap a b k) else uCoord α (Equiv.swap a b k)) =
        (uCoord α ∘ Equiv.swap a b) := by
      funext k; simp [heq_s]
    rw [hfun]; exact master_perm s (Equiv.swap a b) (uCoord α)

private lemma clause6 (α : Fin 3 → ℝ) :
    (gramMat3 α).det =
      -4 * Real.cos ((α 0 + α 1 + α 2) / 2) *
        Real.cos ((α 0 + α 1 - α 2) / 2) *
        Real.cos ((α 0 - α 1 + α 2) / 2) *
        Real.cos ((-α 0 + α 1 + α 2) / 2) := by
  rw [Matrix.det_fin_three]
  simp only [gramMat3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h0 : α 0 = α 0 / 2 + α 0 / 2 := by ring
  have h1 : α 1 = α 1 / 2 + α 1 / 2 := by ring
  have h2 : α 2 = α 2 / 2 + α 2 / 2 := by ring
  set x := α 0 / 2; set y := α 1 / 2; set z := α 2 / 2
  rw [show (α 0 + α 1 + α 2) / 2 = x + y + z by dsimp [x, y, z]; ring,
    show (α 0 + α 1 - α 2) / 2 = x + y - z by dsimp [x, y, z]; ring,
    show (α 0 - α 1 + α 2) / 2 = x - y + z by dsimp [x, y, z]; ring,
    show (-α 0 + α 1 + α 2) / 2 = -x + y + z by dsimp [x, y, z]; ring,
    show α 0 = 2 * x by dsimp [x]; ring,
    show α 1 = 2 * y by dsimp [y]; ring,
    show α 2 = 2 * z by dsimp [z]; ring]
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg,
    Real.cos_two_mul]
  have hsp4 : ∀ t : ℝ, Real.sin t ^ 4 = (1 - Real.cos t ^ 2) ^ 2 := fun t => by
    calc Real.sin t ^ 4 = (Real.sin t ^ 2) ^ 2 := by ring
      _ = (1 - Real.cos t ^ 2) ^ 2 := by rw [Real.sin_sq]
  ring_nf
  simp only [hsp4, Real.sin_sq]
  ring

/-! ### Assembling all 6 clauses -/

private lemma clause3_and_4 (α : Fin 6 → ℝ) :
    let u := uCoord α
    ((gramMat (-1) α).det : ℂ) =
      -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0), chi α r) +
      (1 / 16 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 1 ∧ dot r (frame 7) = 1),
        chi α (2 • r)) - 1 ∧
    ((gramMat (-1) α).det : ℂ) =
      -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0), chi α r) +
      (1 / 64 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0),
        chi α (2 • r)) - 1 ∧
    ((gramMat 1 α).det : ℂ) =
      -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0),
        (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) +
      (1 / 64 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0),
        chi α (2 • r)) - 1 ∧
    (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 0), chi α r) =
      ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
          Real.cos (2 * u p.1) * Real.cos (2 * u p.2) : ℝ) : ℂ) ∧
    (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0 ∧ (dot r (frame 7) = 1 ∨ dot r (frame 7) = -1)),
        chi α r) =
      ((64 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) : ℝ) : ℂ) ∧
    (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 1 ∧ dot r (frame 7) = 1), chi α (2 • r)) =
      ((2 * ∑ k : Fin 6, Real.cos (4 * u k) : ℝ) : ℂ) ∧
    (gramMat (-1) α).det =
      -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
      (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) -
      8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2 ∧
    (gramMat 1 α).det =
      -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
      (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
      8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2 := by
  intro u
  have hd6 : (∑ r ∈ sliceD6, chi α r) =
      ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
          Real.cos (2 * u p.1) * Real.cos (2 * u p.2) : ℝ) : ℂ) := sum_D6_eq α
  have hpm : (∑ r ∈ slicePmE7, chi α r) = 2 := sum_pmE7_eq α
  have hhf := sum_half_eq α false
  have hht := sum_half_eq α true
  have hc6 := sum_C6_eq α
  have hc6all := sum_C6All_eq α
  have hs_split : (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0), chi α r) =
      (∑ r ∈ sliceD6, chi α r) + (∑ r ∈ slicePmE7, chi α r) +
      (∑ r ∈ sliceHalf false, chi α r) + (∑ r ∈ sliceHalf true, chi α r) := by
    rw [sliceE7_eq_union,
      Finset.sum_union sliceE7_disjoint.2.2,
      Finset.sum_union sliceE7_disjoint.1,
      Finset.sum_union sliceE7_disjoint.2.1]
    ring
  have hs_alt : (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0),
        (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) =
      (∑ r ∈ sliceD6, chi α r) + (∑ r ∈ slicePmE7, chi α r) -
      (∑ r ∈ sliceHalf false, chi α r) - (∑ r ∈ sliceHalf true, chi α r) := by
    rw [sliceE7_eq_union,
      Finset.sum_union sliceE7_disjoint.2.2,
      Finset.sum_union sliceE7_disjoint.1,
      Finset.sum_union sliceE7_disjoint.2.1]
    have hD : (∑ r ∈ sliceD6, (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) = ∑ r ∈ sliceD6, chi α r :=
      Finset.sum_congr rfl fun r hr => by
        rw [← filter_E8_D6] at hr
        rw [(Finset.mem_filter.mp hr).2.2]; simp
    have hP : (∑ r ∈ slicePmE7, (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) = ∑ r ∈ slicePmE7, chi α r :=
      Finset.sum_congr rfl fun r hr => by
        rw [← filter_E8_pmE7] at hr
        rcases (Finset.mem_filter.mp hr).2.2 with h | h <;> rw [h] <;> norm_num
    have hF : (∑ r ∈ sliceHalf false, (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) = -∑ r ∈ sliceHalf false, chi α r := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r hr => by
        rw [← filter_E8_half_eq false] at hr
        have := (Finset.mem_filter.mp hr).2.2
        simp at this; rw [this]; norm_num
    have hT : (∑ r ∈ sliceHalf true, (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) = -∑ r ∈ sliceHalf true, chi α r := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r hr => by
        rw [← filter_E8_half_eq true] at hr
        have := (Finset.mem_filter.mp hr).2.2
        simp at this; rw [this]; norm_num
    rw [hD, hP, hF, hT]; ring
  have hm_neg := gramMat_eq_master (-1) (Or.inl rfl) α
  have hm_pos := gramMat_eq_master 1 (Or.inr rfl) α
  have he2 : 2 * (∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
        Real.cos (2 * u p.1) * Real.cos (2 * u p.2)) =
      (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 - ∑ k : Fin 6, Real.cos (2 * u k) ^ 2 := by
    have hfin : (Finset.univ.filter fun p : Fin 6 × Fin 6 => p.1 < p.2) =
        {(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)} := by
      decide
    rw [hfin]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, Fin.sum_univ_six, Fin.sum_univ_six]
    ring
  have hc4 : ∑ k : Fin 6, Real.cos (4 * u k) = 2 * ∑ k : Fin 6, Real.cos (2 * u k) ^ 2 - 6 := by
    simp_rw [show ∀ k : Fin 6, 4 * u k = 2 * (2 * u k) from fun k => by ring, Real.cos_two_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hS_half : E8.filter (fun r => dot r (frame 6) = 0 ∧ (dot r (frame 7) = 1 ∨ dot r (frame 7) = -1)) =
      sliceHalf false ∪ sliceHalf true := by
    rw [← filter_E8_half_eq false, ← filter_E8_half_eq true]
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨hr, h6, h | h⟩
      · exact Or.inl ⟨hr, h6, h⟩
      · exact Or.inr ⟨hr, h6, h⟩
    · rintro (⟨hr, h6, h⟩ | ⟨hr, h6, h⟩)
      · exact ⟨hr, h6, Or.inl h⟩
      · exact ⟨hr, h6, Or.inr h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by linarith [hm_neg], by linarith [hm_pos]⟩
  · rw [hm_neg, hs_split, hd6, hpm, hhf, hht, filter_E8_C6, hc6, hc4]
    have he2c : ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
        Real.cos (2 * u p.1) * Real.cos (2 * u p.2) : ℝ) : ℂ) =
        2 * ((∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 - ∑ k : Fin 6, Real.cos (2 * u k) ^ 2 : ℝ) := by
      exact_mod_cast (by linarith [he2])
    rw [he2c]; push_cast; ring
  · rw [hm_neg, hs_split, hd6, hpm, hhf, hht, filter_E8_C6All, hc6all, hc6, hc4]
    have he2c : ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
        Real.cos (2 * u p.1) * Real.cos (2 * u p.2) : ℝ) : ℂ) =
        2 * ((∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 - ∑ k : Fin 6, Real.cos (2 * u k) ^ 2 : ℝ) := by
      exact_mod_cast (by linarith [he2])
    rw [he2c]; push_cast; ring
  · rw [hm_pos, hs_alt, hd6, hpm, hhf, hht, filter_E8_C6All, hc6all, hc6, hc4]
    have he2c : ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
        Real.cos (2 * u p.1) * Real.cos (2 * u p.2) : ℝ) : ℂ) =
        2 * ((∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 - ∑ k : Fin 6, Real.cos (2 * u k) ^ 2 : ℝ) := by
      exact_mod_cast (by linarith [he2])
    rw [he2c]; push_cast; ring
  · rw [filter_E8_D6, hd6]
  · rw [hS_half, Finset.sum_union sliceE7_disjoint.2.1, hhf, hht]; push_cast; ring
  · rw [filter_E8_C6, hc6]

end OMA.S_mo_325830_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_325830_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, OMA.S_mo_325830_c2.Proof.clause6⟩
  · -- Clause 1: parent disproof + Euler cosine identity
    refine ⟨fun h => ?_, fun α => ?_⟩
    · have hpi := h Real.pi
      rw [Real.cos_pi] at hpi
      have hpos : 0 < Real.exp Real.pi + Real.exp (-Real.pi) :=
        add_pos (Real.exp_pos _) (Real.exp_pos _)
      linarith
    · rw [Complex.ofReal_cos, Complex.cos,
        show (α : ℂ) * Complex.I = Complex.I * (α : ℂ) by ring,
        show (-(α : ℂ)) * Complex.I = -(Complex.I * (α : ℂ)) by ring,
        show -Complex.I * (α : ℂ) = -(Complex.I * (α : ℂ)) by ring]
  · -- Clause 2: E8 facts and slice counts
    refine ⟨OMA.S_mo_325830_c2.Proof.mem_E8_iff,
      OMA.S_mo_325830_c2.Proof.card_E8,
      OMA.S_mo_325830_c2.Proof.e8_norm_and_dot,
      OMA.S_mo_325830_c2.Proof.frame_mem_E8,
      OMA.S_mo_325830_c2.Proof.dot_frame_frame,
      OMA.S_mo_325830_c2.Proof.card_sliceE7,
      OMA.S_mo_325830_c2.Proof.filter_E8_D6 ▸ OMA.S_mo_325830_c2.Proof.card_sliceD6,
      OMA.S_mo_325830_c2.Proof.filter_E8_pmE7 ▸ OMA.S_mo_325830_c2.Proof.card_slicePmE7,
      OMA.S_mo_325830_c2.Proof.filter_E8_half_eq false ▸ OMA.S_mo_325830_c2.Proof.card_sliceHalf false,
      OMA.S_mo_325830_c2.Proof.filter_E8_half_eq true ▸ OMA.S_mo_325830_c2.Proof.card_sliceHalf true,
      OMA.S_mo_325830_c2.Proof.filter_E8_C6All ▸ OMA.S_mo_325830_c2.Proof.card_sliceC6All,
      OMA.S_mo_325830_c2.Proof.filter_E8_C6 ▸ OMA.S_mo_325830_c2.Proof.card_sliceC6⟩
  · -- Clause 3: E8 root-sum identities + counterexample at α = 0
    refine ⟨fun α => (OMA.S_mo_325830_c2.Proof.clause3_and_4 α).1,
      fun α => (OMA.S_mo_325830_c2.Proof.clause3_and_4 α).2.1,
      fun α => (OMA.S_mo_325830_c2.Proof.clause3_and_4 α).2.2.1, ?_⟩
    dsimp only
    set α0 : Fin 6 → ℝ := fun _ => 0
    have hchi0 : ∀ r : OMA.S_mo_325830_c2.Vec8, OMA.S_mo_325830_c2.chi α0 r = 1 := fun r => by
      have ha0 : ∀ j : Fin 6, OMA.S_mo_325830_c2.alphaFrame α0 j = 0 := fun j => by
        fin_cases j <;> rfl
      simp [OMA.S_mo_325830_c2.chi, ha0]
    have hc48 : (OMA.S_mo_325830_c2.E8.filter fun r =>
        OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 6) ≠ 0 ∧
        OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7) ≠ 0).card = 48 :=
      OMA.S_mo_325830_c2.Proof.filter_E8_C6All ▸ OMA.S_mo_325830_c2.Proof.card_sliceC6All
    have hs48 : (∑ r ∈ OMA.S_mo_325830_c2.E8.filter (fun r =>
        OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 6) ≠ 0 ∧
        OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7) ≠ 0),
        OMA.S_mo_325830_c2.chi α0 (2 • r)) = 48 := by
      simp_rw [hchi0, Finset.sum_const, nsmul_eq_mul, mul_one, hc48]; norm_num
    have hdet_m : (OMA.S_mo_325830_c2.gramMat (-1) α0).det = -16 := by
      rw [OMA.S_mo_325830_c2.Proof.gramMat_det_expand]; simp [α0]; norm_num
    have hdet_p : (OMA.S_mo_325830_c2.gramMat 1 α0).det = 0 := by
      rw [OMA.S_mo_325830_c2.Proof.gramMat_det_expand]; simp [α0]; norm_num
    have hsum1 : (∑ r ∈ OMA.S_mo_325830_c2.E8.filter (fun r =>
        OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 6) = 0),
        OMA.S_mo_325830_c2.chi α0 r) = 126 := by
      simp_rw [hchi0, Finset.sum_const, nsmul_eq_mul, mul_one, OMA.S_mo_325830_c2.Proof.card_sliceE7]
      norm_num
    have hsum_alt : (∑ r ∈ OMA.S_mo_325830_c2.E8.filter (fun r =>
        OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 6) = 0),
        (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7)) *
          OMA.S_mo_325830_c2.chi α0 r) = -2 := by
      simp_rw [hchi0, mul_one]
      rw [OMA.S_mo_325830_c2.Proof.sliceE7_eq_union,
        Finset.sum_union OMA.S_mo_325830_c2.Proof.sliceE7_disjoint.2.2,
        Finset.sum_union OMA.S_mo_325830_c2.Proof.sliceE7_disjoint.1,
        Finset.sum_union OMA.S_mo_325830_c2.Proof.sliceE7_disjoint.2.1]
      have hD : (∑ r ∈ OMA.S_mo_325830_c2.Proof.sliceD6,
          (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7))) = 60 := by
        have hbody : ∀ r ∈ OMA.S_mo_325830_c2.Proof.sliceD6,
            (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7)) = 1 := fun r hr => by
          rw [← OMA.S_mo_325830_c2.Proof.filter_E8_D6] at hr
          rw [(Finset.mem_filter.mp hr).2.2]; simp
        rw [Finset.sum_congr rfl hbody, Finset.sum_const, OMA.S_mo_325830_c2.Proof.card_sliceD6]; norm_num
      have hP : (∑ r ∈ OMA.S_mo_325830_c2.Proof.slicePmE7,
          (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7))) = 2 := by
        have hbody : ∀ r ∈ OMA.S_mo_325830_c2.Proof.slicePmE7,
            (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7)) = 1 := fun r hr => by
          rw [← OMA.S_mo_325830_c2.Proof.filter_E8_pmE7] at hr
          rcases (Finset.mem_filter.mp hr).2.2 with h | h <;> rw [h] <;> norm_num
        rw [Finset.sum_congr rfl hbody, Finset.sum_const, OMA.S_mo_325830_c2.Proof.card_slicePmE7]; norm_num
      have hF : (∑ r ∈ OMA.S_mo_325830_c2.Proof.sliceHalf false,
          (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7))) = -32 := by
        have hbody : ∀ r ∈ OMA.S_mo_325830_c2.Proof.sliceHalf false,
            (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7)) = -1 := fun r hr => by
          rw [← OMA.S_mo_325830_c2.Proof.filter_E8_half_eq false] at hr
          have := (Finset.mem_filter.mp hr).2.2
          simp at this; rw [this]; norm_num
        rw [Finset.sum_congr rfl hbody, Finset.sum_const, OMA.S_mo_325830_c2.Proof.card_sliceHalf false]; norm_num
      have hT : (∑ r ∈ OMA.S_mo_325830_c2.Proof.sliceHalf true,
          (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7))) = -32 := by
        have hbody : ∀ r ∈ OMA.S_mo_325830_c2.Proof.sliceHalf true,
            (-1 : ℂ) ^ (OMA.S_mo_325830_c2.dot r (OMA.S_mo_325830_c2.frame 7)) = -1 := fun r hr => by
          rw [← OMA.S_mo_325830_c2.Proof.filter_E8_half_eq true] at hr
          have := (Finset.mem_filter.mp hr).2.2
          simp at this; rw [this]; norm_num
        rw [Finset.sum_congr rfl hbody, Finset.sum_const, OMA.S_mo_325830_c2.Proof.card_sliceHalf true]; norm_num
      rw [hD, hP, hF, hT]; norm_num
    constructor
    · rw [hdet_m, hsum1, hs48]; norm_num
    · rw [hdet_p, hsum_alt, hs48]; norm_num
  · -- Clause 4: Lie-algebraic decomposition and master identity
    intro α
    have h := OMA.S_mo_325830_c2.Proof.clause3_and_4 α
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · -- Clause 5: W(D₆) invariance, 62 Weyl reflections, and 3 Regge symmetries
    refine ⟨OMA.S_mo_325830_c2.Proof.master_perm,
      OMA.S_mo_325830_c2.Proof.master_even_sign, ?_, ?_⟩
    · intro w hw
      have hmem := (Finset.mem_filter.mp hw)
      have hdisj := OMA.S_mo_325830_c2.Proof.sliceE7_disjoint.1
      have hw_split : w ∈ OMA.S_mo_325830_c2.Proof.sliceD6 ∨
          w ∈ OMA.S_mo_325830_c2.Proof.slicePmE7 := by
        rcases hmem.2.2 with h | h | h
        · exact Or.inl (OMA.S_mo_325830_c2.Proof.filter_E8_D6 ▸
            Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, h⟩)
        · exact Or.inr (OMA.S_mo_325830_c2.Proof.filter_E8_pmE7 ▸
            Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, Or.inl h⟩)
        · exact Or.inr (OMA.S_mo_325830_c2.Proof.filter_E8_pmE7 ▸
            Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, Or.inr h⟩)
      rcases hw_split with hD | hP
      · unfold OMA.S_mo_325830_c2.Proof.sliceD6 at hD
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with ⟨⟨i, j⟩, ⟨hij, hj6⟩, s₁, hs₁, s₂, hs₂, rfl⟩
        exact ⟨fun r hr => OMA.S_mo_325830_c2.Proof.weylRefl_pair_mem_E8 hij hs₁ hs₂ hr,
          fun α s => by
            have := OMA.S_mo_325830_c2.Proof.master_weyl_pair
              (a := ⟨i.1, by have : i.1 < j.1 := hij; have : j.1 < 6 := hj6; omega⟩) (b := ⟨j.1, hj6⟩) hij hs₁ hs₂ α s
            simpa using this⟩
      · unfold OMA.S_mo_325830_c2.Proof.slicePmE7 at hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        have hfix : ∀ (w' : OMA.S_mo_325830_c2.Vec8), (∀ k : Fin 6, w' k.castSucc.castSucc = 0) →
            ∀ α s,
            (-(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * ∑ j : Fin 6,
                ((OMA.S_mo_325830_c2.dot (OMA.S_mo_325830_c2.weylRefl w'
                  (fun m => if m.1 = k.1 then 2 else 0))
                  (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * OMA.S_mo_325830_c2.uCoord α j)) ^ 2 +
              (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * ∑ j : Fin 6,
                ((OMA.S_mo_325830_c2.dot (OMA.S_mo_325830_c2.weylRefl w'
                  (fun m => if m.1 = k.1 then 2 else 0))
                  (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * OMA.S_mo_325830_c2.uCoord α j) ^ 2) +
              s * 8 * (∏ k : Fin 6, Real.cos (∑ j : Fin 6,
                ((OMA.S_mo_325830_c2.dot (OMA.S_mo_325830_c2.weylRefl w'
                  (fun m => if m.1 = k.1 then 2 else 0))
                  (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * OMA.S_mo_325830_c2.uCoord α j) +
                ∏ k : Fin 6, Real.sin (∑ j : Fin 6,
                ((OMA.S_mo_325830_c2.dot (OMA.S_mo_325830_c2.weylRefl w'
                  (fun m => if m.1 = k.1 then 2 else 0))
                  (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * OMA.S_mo_325830_c2.uCoord α j)) - 2) =
            (-(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * OMA.S_mo_325830_c2.uCoord α k)) ^ 2 +
              (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * OMA.S_mo_325830_c2.uCoord α k) ^ 2) +
              s * 8 * (∏ k : Fin 6, Real.cos (OMA.S_mo_325830_c2.uCoord α k) +
                ∏ k : Fin 6, Real.sin (OMA.S_mo_325830_c2.uCoord α k)) - 2) := by
          intro w' hw0 α s
          have hvec : ∀ k : Fin 6,
              (∑ j : Fin 6, ((OMA.S_mo_325830_c2.dot (OMA.S_mo_325830_c2.weylRefl w'
                (fun m => if m.1 = k.1 then 2 else 0))
                (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * OMA.S_mo_325830_c2.uCoord α j) =
              OMA.S_mo_325830_c2.uCoord α k := by
            intro k
            have hdw : OMA.S_mo_325830_c2.dot w' (fun m => if m.1 = k.1 then 2 else 0) = 0 := by
              unfold OMA.S_mo_325830_c2.dot
              rw [Finset.sum_eq_single k.castSucc.castSucc]
              · simp [hw0 k]
              · intro r _ hr; simp [show r.1 ≠ k.1 from fun h => hr (Fin.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_eq_single k]
            · unfold OMA.S_mo_325830_c2.weylRefl
              rw [hdw]
              unfold OMA.S_mo_325830_c2.dot
              simp only [zero_mul, sub_zero]
              rw [Finset.sum_eq_single k.castSucc.castSucc]
              · simp
              · intro r _ hr; simp [show r.1 ≠ k.1 from fun h => hr (Fin.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hj; unfold OMA.S_mo_325830_c2.weylRefl
              rw [hdw]
              unfold OMA.S_mo_325830_c2.dot
              simp only [zero_mul, sub_zero]
              rw [Finset.sum_eq_single k.castSucc.castSucc]
              · simp [show k.1 ≠ j.1 from fun h => hj (Fin.ext h.symm)]
              · intro r _ hr; simp [show r.1 ≠ k.1 from fun h => hr (Fin.ext h)]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hvec]
        rcases hP with rfl | rfl
        · refine ⟨fun r hr => ?_, fun α s => hfix _ (fun k => by fin_cases k <;> simp [OMA.S_mo_325830_c2.frame]) α s⟩
          have hf7 : OMA.S_mo_325830_c2.frame 7 = fun k : Fin 8 => if k = 6 then 2 else if k = 7 then -2 else 0 := by
            funext k; fin_cases k <;> simp [OMA.S_mo_325830_c2.frame]
          rw [hf7]; exact OMA.S_mo_325830_c2.Proof.weylRefl_pair_mem_E8 (by decide : (6 : Fin 8) < 7) (Or.inr rfl) (Or.inl rfl) hr
        · refine ⟨fun r hr => ?_, fun α s => hfix _ (fun k => by fin_cases k <;> simp [OMA.S_mo_325830_c2.frame]) α s⟩
          have hf7 : -OMA.S_mo_325830_c2.frame 7 = fun k : Fin 8 => if k = 6 then -2 else if k = 7 then 2 else 0 := by
            funext k; fin_cases k <;> simp [OMA.S_mo_325830_c2.frame]
          rw [hf7]; exact OMA.S_mo_325830_c2.Proof.weylRefl_pair_mem_E8 (by decide : (6 : Fin 8) < 7) (Or.inl rfl) (Or.inr rfl) hr
    · intro α s hs
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [OMA.S_mo_325830_c2.Proof.gramMat_eq_master s hs, OMA.S_mo_325830_c2.Proof.gramMat_eq_master s hs]
        have hu : OMA.S_mo_325830_c2.uCoord ![(α 0 + α 1 + α 3 + α 4) / 2 - α 3,
            (α 0 + α 1 + α 3 + α 4) / 2 - α 4, α 2,
            (α 0 + α 1 + α 3 + α 4) / 2 - α 0,
            (α 0 + α 1 + α 3 + α 4) / 2 - α 1, α 5] =
            OMA.S_mo_325830_c2.uCoord α ∘ Equiv.swap (0 : Fin 6) 2 := by
          funext k; fin_cases k <;>
            simp [OMA.S_mo_325830_c2.uCoord, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne] <;> ring
        rw [hu]; exact OMA.S_mo_325830_c2.Proof.master_perm s (Equiv.swap 0 2) (OMA.S_mo_325830_c2.uCoord α)
      · rw [OMA.S_mo_325830_c2.Proof.gramMat_eq_master s hs, OMA.S_mo_325830_c2.Proof.gramMat_eq_master s hs]
        have hu : OMA.S_mo_325830_c2.uCoord ![(α 0 + α 2 + α 3 + α 5) / 2 - α 3, α 1,
            (α 0 + α 2 + α 3 + α 5) / 2 - α 5,
            (α 0 + α 2 + α 3 + α 5) / 2 - α 0, α 4,
            (α 0 + α 2 + α 3 + α 5) / 2 - α 2] =
            OMA.S_mo_325830_c2.uCoord α ∘ Equiv.swap (0 : Fin 6) 4 := by
          funext k; fin_cases k <;>
            simp [OMA.S_mo_325830_c2.uCoord, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne] <;> ring
        rw [hu]; exact OMA.S_mo_325830_c2.Proof.master_perm s (Equiv.swap 0 4) (OMA.S_mo_325830_c2.uCoord α)
      · rw [OMA.S_mo_325830_c2.Proof.gramMat_eq_master s hs, OMA.S_mo_325830_c2.Proof.gramMat_eq_master s hs]
        have hu : OMA.S_mo_325830_c2.uCoord ![α 0, (α 1 + α 2 + α 4 + α 5) / 2 - α 4,
            (α 1 + α 2 + α 4 + α 5) / 2 - α 5, α 3,
            (α 1 + α 2 + α 4 + α 5) / 2 - α 1,
            (α 1 + α 2 + α 4 + α 5) / 2 - α 2] =
            OMA.S_mo_325830_c2.uCoord α ∘ Equiv.swap (2 : Fin 6) 4 := by
          funext k; fin_cases k <;>
            simp [OMA.S_mo_325830_c2.uCoord, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne] <;> ring
        rw [hu]; exact OMA.S_mo_325830_c2.Proof.master_perm s (Equiv.swap 2 4) (OMA.S_mo_325830_c2.uCoord α)
