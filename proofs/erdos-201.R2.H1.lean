import OMAReductions.R_erdos_201_R2

-- Credit: @Qwert-ly

/-!
# Linear hashing for Erdős 201

Choose a prime congruent to one modulo the number of bins. Reducing the least
representatives modulo the bin count then changes a progression equation by
at most one wrap. Nonzero slopes give a finite collision bound, and a final
translation averages the occupied bins over the prescribed modular set.
-/

noncomputable section

open Finset
open Classical

private def affineAt {p : ℕ} (w : ZMod p × ZMod p) (x : ℤ) : ZMod p :=
  w.1 * (x : ZMod p) + w.2

private def binAt (M : ℕ) {p : ℕ} (w : ZMod p × ZMod p) (x : ℤ) : ZMod M :=
  ((affineAt w x).val : ZMod M)

private lemma wrap_bound {p M : ℕ} [NeZero p] (hpM : (p : ZMod M) = 1)
    {a b c : ZMod p} (h : a + c = b + b) :
    (a.val : ZMod M) + c.val - 2 * (b.val : ZMod M) = 0 ∨
    (a.val : ZMod M) + c.val - 2 * (b.val : ZMod M) = 1 ∨
    (a.val : ZMod M) + c.val - 2 * (b.val : ZMod M) = -1 := by
  have hd : (p : ℤ) ∣ (a.val : ℤ) + c.val - 2 * (b.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, h, two_mul, sub_self]
  obtain ⟨k, hk⟩ := hd
  have ha := a.val_lt
  have hb := b.val_lt
  have hc := c.val_lt
  have hlow : -(2 * (p : ℤ)) < (a.val : ℤ) + c.val - 2 * (b.val : ℤ) := by omega
  have hupp : (a.val : ℤ) + c.val - 2 * (b.val : ℤ) < 2 * (p : ℤ) := by omega
  have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by
    have hlo : -2 < k := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg p)
      linarith only [hlow, hk, hm]
    have hhi : k < 2 := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg p)
      linarith only [hupp, hk, hm]
    omega
  have he := congrArg (fun z : ℤ => (z : ZMod M)) hk
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    hpM, one_mul] at he
  rw [he]
  rcases hk' with rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (by simp))

private lemma bin_progression {p M : ℕ} [NeZero p] (hpM : (p : ZMod M) = 1)
    (w : ZMod p × ZMod p) (t : ZMod M) {x y z : ℤ} (h : x + z = y + y) :
    (binAt M w x + t) + (binAt M w z + t) - 2 * (binAt M w y + t) = 0 ∨
    (binAt M w x + t) + (binAt M w z + t) - 2 * (binAt M w y + t) = 1 ∨
    (binAt M w x + t) + (binAt M w z + t) - 2 * (binAt M w y + t) = -1 := by
  have he : affineAt w x + affineAt w z = affineAt w y + affineAt w y := by
    have h' : (x : ZMod p) + z = (y : ZMod p) + y := by
      rw [← Int.cast_add, ← Int.cast_add, h]
    unfold affineAt
    rw [add_add_add_comm, ← mul_add, h', mul_add, add_add_add_comm]
  rw [show (binAt M w x + t) + (binAt M w z + t) - 2 * (binAt M w y + t) =
    binAt M w x + binAt M w z - 2 * binAt M w y by ring]
  exact wrap_bound hpM he

-- With one value fixed, count other representatives in the same bin by quotient.
private lemma bin_capacity {p : ℕ} [NeZero p] (M : ℕ) (r : ZMod p) :
    M * ((univ.filter fun s : ZMod p => (s.val : ZMod M) = r.val).erase r).card ≤
      p - 1 := by
  let F := univ.filter fun s : ZMod p => (s.val : ZMod M) = r.val
  have hr : r ∈ F := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hF : F.card ≤ (p - 1) / M + 1 := by
    rw [← card_range ((p - 1) / M + 1)]
    apply card_le_card_of_injOn (fun s : ZMod p => s.val / M)
    · intro s _
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt s.val_lt))
    · intro a ha b hb hab
      change a.val / M = b.val / M at hab
      have he : (a.val : ZMod M) = b.val :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
      apply ZMod.val_injective p
      calc
        a.val = a.val % M + M * (a.val / M) := (Nat.mod_add_div _ _).symm
        _ = b.val % M + M * (b.val / M) := by rw [hmod, hab]
        _ = b.val := Nat.mod_add_div _ _
  have hsize : (F.erase r).card ≤ (p - 1) / M := by
    have := card_erase_add_one hr
    omega
  exact (Nat.mul_le_mul_left M hsize).trans (Nat.mul_div_le _ _)

private def samples (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  (univ.erase 0) ×ˢ univ

private lemma affine_pair_inj {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (hxy : (x : ZMod p) ≠ (y : ZMod p)) {w v : ZMod p × ZMod p}
    (hx : affineAt w x = affineAt v x) (hy : affineAt w y = affineAt v y) :
    w = v := by
  unfold affineAt at hx hy
  have hfst : w.1 = v.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    simpa only [mul_sub, add_sub_add_right_eq_sub] using congrArg₂ (· - ·) hx hy
  rw [hfst] at hx
  exact Prod.ext hfst (add_left_cancel hx)

private lemma collision_count {p : ℕ} [Fact p.Prime] (M : ℕ) {x y : ℤ}
    (hxy : (x : ZMod p) ≠ (y : ZMod p)) :
    M * ((samples p).filter fun w => binAt M w x = binAt M w y).card ≤
      (samples p).card := by
  let C := (samples p).filter fun w => binAt M w x = binAt M w y
  let f := fun w : ZMod p × ZMod p => affineAt w x
  have hf : Set.MapsTo f (C : Set _) (univ : Finset (ZMod p)) := fun _ _ => mem_univ _
  have hbound (r : ZMod p) : M * (C.filter fun w => f w = r).card ≤ p - 1 := by
    refine le_trans (Nat.mul_le_mul_left M ?_) (bin_capacity M r)
    apply card_le_card_of_injOn (fun w => affineAt w y)
    · intro w hw
      obtain ⟨hwC, hwr⟩ := mem_filter.mp hw
      obtain ⟨hwS, he⟩ := mem_filter.mp hwC
      have hw0 := (mem_erase.mp (mem_product.mp hwS).1).1
      change affineAt w x = r at hwr
      rw [← hwr]
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, he.symm⟩⟩
      intro h
      unfold affineAt at h
      exact hxy (mul_left_cancel₀ hw0 (add_right_cancel h.symm))
    · intro w hw v hv h
      exact affine_pair_inj hxy ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) h
  change M * C.card ≤ _
  rw [card_eq_sum_card_fiberwise hf, mul_sum]
  refine (sum_le_sum (fun r _ => hbound r)).trans ?_
  simp [samples, card_product, ZMod.card, mul_comm]

private lemma image_step {M : ℕ} (f : ℤ → ZMod M) (A : Finset ℤ) (x : ℤ) :
    (A.image f).card + 1 ≤ ((insert x A).image f).card +
      ∑ y ∈ A, if f x = f y then 1 else 0 := by
  rw [image_insert, sum_boole, Nat.cast_id]
  by_cases hx : f x ∈ A.image f
  · rw [card_insert_of_mem hx]
    obtain ⟨y, hy, he⟩ := mem_image.mp hx
    exact Nat.add_le_add_left (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, he.symm⟩⟩) _
  · rw [card_insert_of_notMem hx]
    exact Nat.le_add_right _ _

-- Each insertion loses at most one unit per collision with an earlier point.
private lemma image_average {ι : Type} {M : ℕ} (W : Finset ι) (f : ι → ℤ → ZMod M)
    (A : Finset ℤ)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      M * (W.filter fun w => f w x = f w y).card ≤ W.card) :
    W.card * (M * A.card) ≤ M * (∑ w ∈ W, (A.image (f w)).card) +
      W.card * A.card.choose 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have hprev := ih (fun a ha b hb => hc a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have hstep := sum_le_sum (s := W) (fun w _ => image_step (f w) A x)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hstep
    have hcost : M * (∑ w ∈ W, ∑ y ∈ A, if f w x = f w y then 1 else 0) ≤
        A.card * W.card := by
      rw [sum_comm, mul_sum]
      calc
        _ ≤ ∑ _y ∈ A, W.card := by
          apply sum_le_sum
          intro y hy
          rw [sum_boole, Nat.cast_id]
          exact hc x (mem_insert_self _ _) y (mem_insert_of_mem hy)
            (fun he => hx (he.symm ▸ hy))
        _ = _ := by simp
    rw [card_insert_of_notMem hx, Nat.choose_succ_succ' A.card 1, Nat.choose_one_right]
    linarith only [hprev, Nat.mul_le_mul_left M hstep, hcost]

private lemma good_bins {p : ℕ} [Fact p.Prime] (M : ℕ) (A : Finset ℤ)
    (hinj : Set.InjOn (fun x : ℤ => (x : ZMod p)) (A : Set ℤ)) :
    ∃ w : ZMod p × ZMod p, M * A.card ≤
      M * (A.image (binAt M w)).card + A.card.choose 2 := by
  have hw : (samples p).Nonempty :=
    ⟨(1, 0), mem_product.mpr ⟨mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩, mem_univ _⟩⟩
  have havg := image_average (samples p) (binAt M) A (fun x hx y hy hne =>
    collision_count (p := p) (x := x) (y := y) M (fun he => hne (hinj hx hy he)))
  have hs : (∑ _w ∈ samples p, M * A.card) ≤
      ∑ w ∈ samples p, (M * (A.image (binAt M w)).card + A.card.choose 2) := by
    rw [sum_const, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, smul_eq_mul]
    exact havg
  obtain ⟨w, _, hw'⟩ := exists_le_of_sum_le hw hs
  exact ⟨w, hw'⟩

private lemma shift_average {M : ℕ} [NeZero M] (D S : Finset (ZMod M)) (R : ℕ)
    (hR : ∀ t : ZMod M, (D.filter fun b => b + t ∈ S).card ≤ R) :
    S.card * D.card ≤ M * R := by
  have hcount (b : ZMod M) : (univ.filter fun t => b + t ∈ S).card = S.card := by
    refine card_bij (fun t _ => b + t) (fun _ ht => (mem_filter.mp ht).2)
      (fun _ _ _ _ he => add_left_cancel he) ?_
    intro s hs
    have he : b + (s - b) = s := by rw [add_comm, sub_add_cancel]
    exact ⟨s - b, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hs⟩, he⟩
  calc
    S.card * D.card = ∑ b ∈ D, ∑ t : ZMod M, if b + t ∈ S then 1 else 0 := by
      simp only [sum_boole, Nat.cast_id, hcount, sum_const, smul_eq_mul]
      exact Nat.mul_comm _ _
    _ = ∑ t : ZMod M, ∑ b ∈ D, if b + t ∈ S then 1 else 0 := sum_comm
    _ ≤ ∑ _t : ZMod M, R := by
      apply sum_le_sum
      intro t _
      rw [sum_boole, Nat.cast_id]
      exact hR t
    _ = M * R := by simp [ZMod.card]

private lemma shifted_roth {M p : ℕ} [NeZero M] [NeZero p] (hpM : (p : ZMod M) = 1)
    (A : Finset ℤ) (w : ZMod p × ZMod p) (S : Finset (ZMod M))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a + c - 2 * b = 0 ∨ a + c - 2 * b = 1 ∨ a + c - 2 * b = -1) →
        a = b ∧ b = c) :
    S.card * (A.image (binAt M w)).card ≤ M * addRothNumber A := by
  apply shift_average
  intro t
  let f := binAt M w
  let T := (A.image f).filter fun b => b + t ∈ S
  have hsurj : Set.SurjOn f (A : Set ℤ) (T : Set (ZMod M)) := by
    intro b hb
    exact mem_image.mp (mem_filter.mp hb).1
  obtain ⟨B, hBA, hinj, him⟩ :=
    exists_subset_injOn_image_eq_of_surjOn (A : Set ℤ) T hsurj
  have hmem (x : ℤ) (hx : x ∈ B) : f x + t ∈ S := by
    have hfx : f x ∈ T := him ▸ mem_image_of_mem f hx
    exact (mem_filter.mp hfx).2
  have hfree : ThreeAPFree (B : Set ℤ) := by
    intro x hx y hy z hz h
    have he := hS _ (hmem x hx) _ (hmem y hy) _ (hmem z hz) (bin_progression hpM w t h)
    exact hinj hx hy (add_right_cancel he.1)
  change T.card ≤ _
  rw [← him, card_image_of_injOn hinj]
  exact hfree.le_addRothNumber (fun _ hx => hBA hx)

private lemma finite_transfer {M : ℕ} (hM : 3 ≤ M) (A : Finset ℤ) (S : Finset (ZMod M))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (a + c - 2 * b = 0 ∨ a + c - 2 * b = 1 ∨ a + c - 2 * b = -1) →
        a = b ∧ b = c) :
    (S.card : ℝ) * ((A.card : ℝ) / M - (A.card.choose 2 : ℝ) / (M : ℝ) ^ 2) ≤
      (addRothNumber A : ℝ) := by
  have hm : M ≠ 0 := by omega
  have : NeZero M := ⟨hm⟩
  let d := fun u : ℤ × ℤ => (u.2 - u.1).natAbs
  obtain ⟨p, hp, hlarge, hcong⟩ := Nat.exists_prime_gt_modEq_one ((A ×ˢ A).sup d) hm
  have : Fact p.Prime := ⟨hp⟩
  have hpM : (p : ZMod M) = 1 := by
    exact ((ZMod.natCast_eq_natCast_iff p 1 M).mpr hcong).trans Nat.cast_one
  have hinj : Set.InjOn (fun x : ℤ => (x : ZMod p)) (A : Set ℤ) := by
    intro x hx y hy he
    have hpair : (x, y) ∈ A ×ˢ A := mem_product.mpr ⟨hx, hy⟩
    have hlt : (y - x).natAbs < p := (Finset.le_sup (f := d) hpair).trans_lt hlarge
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp he
    rw [← Int.natAbs_natCast p] at hlt
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm
  obtain ⟨w, hw⟩ := good_bins M A hinj
  have hR := shifted_roth hpM A w S hS
  have hn : S.card * (M * A.card) ≤ M ^ 2 * addRothNumber A + S.card * A.card.choose 2 := by
    calc
      _ ≤ S.card * (M * (A.image (binAt M w)).card + A.card.choose 2) :=
        Nat.mul_le_mul_left _ hw
      _ = M * (S.card * (A.image (binAt M w)).card) + S.card * A.card.choose 2 := by ring
      _ ≤ M * (M * addRothNumber A) + S.card * A.card.choose 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left M hR) _
      _ = _ := by ring
  have hr : (S.card : ℝ) * (M * (A.card : ℝ)) ≤
      (M : ℝ) ^ 2 * addRothNumber A + (S.card : ℝ) * A.card.choose 2 := by
    exact_mod_cast hn
  have hpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  field_simp
  linarith only [hr]

private lemma attained_201 (N : ℕ) :
    ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = OMA.S_erdos_201.G3 N := by
  have h : {r : ℕ | ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = r}.Nonempty := by
    refine ⟨_, Icc (1 : ℤ) N, ?_, rfl⟩
    rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
  exact Nat.sInf_mem h

end

theorem OMA.solution : OMA.R_erdos_201_R2.H1 := by
  intro M hM N S hS
  obtain ⟨A, hA, hmin⟩ := attained_201 N
  rw [← hmin, ← hA]
  exact finite_transfer hM A S hS
