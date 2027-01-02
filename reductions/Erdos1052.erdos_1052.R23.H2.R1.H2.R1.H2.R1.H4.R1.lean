import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-!
Each simple prime belongs to one of four groups. Index zero starts at
the dyadic successor and a square base indexes its own group. Eliminate
simple primes largest first, recording their groups. After removing
powers of two, the four residual products distribute exactly two copies
of each square base. No square keeps a copy of its own base.

Follow these residual factors from every base below 100000. Two steps
suffice for closure on three vertices. The four cases count the bases
outside this closure.
-/

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H4_R1

open Finset

variable {R T I : Finset ℕ} {D M : ℕ → ℕ} {a x i : ℕ}

private def Safe (R T : Finset ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ p ∈ R, ∃ C : ℕ → Prop,
    (∀ n, C n → ¬p ∣ n ∧ ∀ y ∈ T, y ∣ n → C (y + 1)) ∧
    ¬p ∣ D p ∧ ∀ y ∈ T, y ∣ D p → C (y + 1)

private def replaceAt (D : ℕ → ℕ) (i v j : ℕ) : ℕ :=
  if j = i then v else D j

private lemma safe_step {d : ℕ} (h : Safe R (insert x T) D)
    (hp : ∀ p ∈ R, Nat.Prime p) (ht : ∀ y ∈ T, Nat.Prime y)
    (hd : D i = x * d) : Safe R T (replaceAt D i (d * (x + 1))) := by
  intro p hpr
  obtain ⟨C, hc, hn, hy⟩ := h p hpr
  refine ⟨C, fun n hcn => ⟨(hc n hcn).1, fun y hyt =>
    (hc n hcn).2 y (mem_insert_of_mem hyt)⟩, ?_⟩
  by_cases he : p = i
  · subst p
    have hx := hy x (mem_insert_self _ _) (by rw [hd]; exact dvd_mul_right _ _)
    have hdv : d ∣ D i := by rw [hd]; exact dvd_mul_left d x
    rw [replaceAt, if_pos rfl]
    constructor
    · intro hv
      rcases (hp i hpr).dvd_mul.mp hv with hv | hv
      · exact hn (hv.trans hdv)
      · exact (hc _ hx).1 hv
    · intro y hyt hv
      have hy' : y ∈ insert x T := mem_insert_of_mem hyt
      rcases (ht y hyt).dvd_mul.mp hv with hv | hv
      · exact hy y hy' (hv.trans hdv)
      · exact (hc _ hx).2 y hy' hv
  · rw [replaceAt, if_neg he]
    exact ⟨hn, fun y hyt => hy y (mem_insert_of_mem hyt)⟩

/-- The largest remaining simple prime has to divide one of the current
group values. All other remaining successors are even and at most x. -/
private lemma find_group {K : ℕ} (hx : x.Prime) (ho : Odd x)
    (ht : ∀ y ∈ T, Odd y) (hlt : ∀ y ∈ T, y < x)
    (he : (∏ j ∈ I, D j) * ((x + 1) * ∏ y ∈ T, (y + 1)) =
      K * (x * ∏ y ∈ T, y)) : ∃ j ∈ I, x ∣ D j := by
  have hd : x ∣ (∏ j ∈ I, D j) * ((x + 1) * ∏ y ∈ T, (y + 1)) := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases hx.dvd_mul.mp hd with hg | hs
  · exact (hx.prime.dvd_finsetProd_iff D).mp hg
  rcases hx.dvd_mul.mp hs with hself | htail
  · exact (hx.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr hself)).elim
  obtain ⟨y, hy, hdv⟩ := (hx.prime.dvd_finsetProd_iff (fun y => y + 1)).mp htail
  have hle := Nat.le_of_dvd (Nat.succ_pos y)
    (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (ht y hy).add_one.two_dvd hdv)
  have := hlt y hy
  omega

private lemma update_product {d K : ℕ} (hi : i ∈ I) (hx : 0 < x) (hd : D i = x * d)
    (he : (∏ j ∈ I, D j) * ((x + 1) * ∏ y ∈ T, (y + 1)) =
      K * (x * ∏ y ∈ T, y)) :
    (∏ j ∈ I, replaceAt D i (d * (x + 1)) j) * (∏ y ∈ T, (y + 1)) =
      K * ∏ y ∈ T, y := by
  have hs : (∏ j ∈ I.erase i, replaceAt D i (d * (x + 1)) j) =
      ∏ j ∈ I.erase i, D j :=
    prod_congr rfl fun _ hj => if_neg (mem_erase.mp hj).1
  rw [← mul_prod_erase I D hi, hd] at he
  rw [← mul_prod_erase I _ hi, hs, replaceAt, if_pos rfl]
  apply Nat.eq_of_mul_eq_mul_left hx
  calc
    _ = x * d * (∏ j ∈ I.erase i, D j) * ((x + 1) * ∏ y ∈ T, (y + 1)) := by ring
    _ = _ := he.trans (mul_left_comm _ _ _)

private def Assigned (I T : Finset ℕ) (A : ℕ → Finset ℕ) : Prop :=
  ∀ j ∈ I, ∀ y ∈ A j, y ∈ T ∧ ∀ k ∈ I, y ∈ A k → k = j

private def Account (I : Finset ℕ) (D N : ℕ → ℕ) (A : ℕ → Finset ℕ) : Prop :=
  ∀ j ∈ I, D j * (∏ y ∈ A j, (y + 1)) = N j * ∏ y ∈ A j, y

private lemma extend_group {A : ℕ → Finset ℕ} {N : ℕ → ℕ} {d : ℕ}
    (ha : Assigned I T A) (hn : x ∉ T) (hd : D i = x * d)
    (he : Account I (replaceAt D i (d * (x + 1))) N A) :
    ∃ B, Assigned I (insert x T) B ∧ Account I D N B := by
  let B := fun j => if j = i then insert x (A j) else A j
  have hm (j y : ℕ) : y ∈ B j ↔ (j = i ∧ y = x) ∨ y ∈ A j := by
    by_cases hj : j = i <;> simp [B, hj]
  refine ⟨B, ?_, ?_⟩
  · intro j hj y hy
    rcases (hm j y).mp hy with ⟨hji, hyx⟩ | hy
    · subst y
      refine ⟨mem_insert_self _ _, ?_⟩
      intro k hk hkx
      rcases (hm k x).mp hkx with hki | hkx
      · exact hki.1.trans hji.symm
      · exact (hn (ha k hk x hkx).1).elim
    · obtain ⟨hyt, hu⟩ := ha j hj y hy
      refine ⟨mem_insert_of_mem hyt, ?_⟩
      intro k hk hky
      rcases (hm k y).mp hky with hki | hky
      · exact (hn (hki.2 ▸ hyt)).elim
      · exact hu k hk hky
  · intro j hj
    have h := he j hj
    by_cases hji : j = i
    · subst j
      have hxa : x ∉ A i := fun hx => hn (ha i hj x hx).1
      rw [replaceAt, if_pos rfl] at h
      rw [show B i = insert x (A i) by simp [B], prod_insert hxa, prod_insert hxa, hd]
      calc
        _ = x * (d * (x + 1) * ∏ y ∈ A i, (y + 1)) := by ring
        _ = _ := by rw [h, mul_left_comm x]
    · rw [replaceAt, if_neg hji] at h
      rw [show B j = A j from if_neg hji]
      exact h

private lemma eliminate {K : ℕ} (hp : ∀ p ∈ R, Nat.Prime p)
    (ht : ∀ y ∈ T, Nat.Prime y ∧ Odd y) (hs : Safe R T D)
    (he : (∏ j ∈ I, D j) * (∏ y ∈ T, (y + 1)) = K * ∏ y ∈ T, y) :
    ∃ (N : ℕ → ℕ) (A : ℕ → Finset ℕ), (∏ j ∈ I, N j) = K ∧ (∀ p ∈ R, ¬p ∣ N p) ∧
      Assigned I T A ∧ Account I D N A := by
  induction T using Finset.induction_on_max generalizing D with
  | empty =>
    refine ⟨D, fun _ => ∅, by simpa only [prod_empty, mul_one] using he, ?_, ?_, ?_⟩
    · intro p hpr
      obtain ⟨_, _, hn, _⟩ := hs p hpr
      exact hn
    · intro j _ y hy
      exact (notMem_empty y hy).elim
    · intro j _
      simp only [prod_empty]
  | insert x T hlt ih =>
    have hn : x ∉ T := fun hx => (hlt x hx).false
    have hx := ht x (mem_insert_self _ _)
    have ht' : ∀ y ∈ T, Nat.Prime y ∧ Odd y := fun y hy => ht y (mem_insert_of_mem hy)
    rw [prod_insert hn, prod_insert hn] at he
    obtain ⟨j, hj, d, hd⟩ := find_group hx.1 hx.2 (fun y hy => (ht' y hy).2) hlt he
    obtain ⟨N, A, hN, hsafe, ha, heq⟩ :=
      ih (D := replaceAt D j (d * (x + 1))) ht' (safe_step hs hp (fun y hy => (ht' y hy).1) hd)
        (update_product hj hx.1.pos hd he)
    obtain ⟨B, hb, hb'⟩ := extend_group ha hn hd heq
    exact ⟨N, B, hN, hsafe, hb, hb'⟩

private lemma odd_product {f : ℕ → ℕ} (h : ∀ j ∈ I, Odd (f j)) :
    Odd (∏ j ∈ I, f j) :=
  Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr fun j hj =>
    (h j hj).coprime_two_left)

private lemma split_twos {N : ℕ → ℕ} {k m : ℕ} (hm : Odd m)
    (he : (∏ j ∈ I, N j) = 2 ^ k * m) :
    ∃ b M : ℕ → ℕ, (∀ j ∈ I, Odd (M j) ∧ N j = 2 ^ b j * M j) ∧
      (∑ j ∈ I, b j) = k ∧ (∏ j ∈ I, M j) = m := by
  have hn : (∏ j ∈ I, N j) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (by positivity) hm.pos.ne'
  have hw : ∀ j, ∃ u v : ℕ, j ∈ I → Odd v ∧ N j = 2 ^ u * v := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨u, v, hv⟩ := Nat.exists_eq_two_pow_mul_odd (prod_ne_zero_iff.mp hn j hj)
      exact ⟨u, v, fun _ => hv⟩
    · exact ⟨0, 1, fun h => (hj h).elim⟩
  choose b M hb using hw
  have ho : Odd (∏ j ∈ I, M j) := odd_product fun j hj => (hb j hj).1
  have hd : (∏ j ∈ I, N j) = ∏ j ∈ I, (2 ^ b j * M j) :=
    prod_congr rfl fun j hj => (hb j hj).2
  rw [hd, prod_mul_distrib, prod_pow_eq_pow_sum] at he
  have heq : (∏ j ∈ I, M j) = m := by
    apply Nat.dvd_antisymm
    · apply (ho.coprime_two_left.symm.pow_right k).dvd_of_dvd_mul_left
      rw [← he]
      exact dvd_mul_left _ _
    · apply (hm.coprime_two_left.symm.pow_right (∑ j ∈ I, b j)).dvd_of_dvd_mul_left
      rw [he]
      exact dvd_mul_left _ _
  rw [heq] at he
  exact ⟨b, M, hb, Nat.pow_right_injective (by decide : 1 < 2)
    (Nat.eq_of_mul_eq_mul_right hm.pos he), heq⟩

/-- Every simple successor costs a factor of two. After removing these
factors the residual odd product can only decrease. -/
private lemma group_bound {d b m t : ℕ} (ht : 2 ^ t ∣ d)
    (hm : Odd m) (hy : ∀ y ∈ T, Odd y)
    (he : d * (∏ y ∈ T, (y + 1)) = 2 ^ b * m * ∏ y ∈ T, y) :
    t + T.card ≤ b ∧ 2 ^ t * m ≤ d := by
  have ho : Odd (∏ y ∈ T, y) := odd_product hy
  have hdiv : 2 ^ T.card ∣ ∏ y ∈ T, (y + 1) := by
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun y hyt => (hy y hyt).add_one.two_dvd
  have hb : t + T.card ≤ b := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    apply ((hm.mul ho).coprime_two_left.pow_left (t + T.card)).dvd_of_dvd_mul_right
    rw [← mul_assoc, ← he, pow_add]
    exact mul_dvd_mul ht hdiv
  have hle : (∏ y ∈ T, (y + 1)) ≤ ∏ y ∈ T, (2 * y) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun y hyt => by
      have := (hy y hyt).pos
      omega
  rw [prod_mul_distrib, prod_const] at hle
  refine ⟨hb, ?_⟩
  have hpos : 0 < 2 ^ T.card * ∏ y ∈ T, y := Nat.mul_pos (by positivity) ho.pos
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    _ = 2 ^ (t + T.card) * m * (∏ y ∈ T, y) := by rw [pow_add]; ring
    _ ≤ 2 ^ b * m * (∏ y ∈ T, y) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
    _ ≤ _ := by rw [← he]; exact Nat.mul_le_mul_left d hle

private def startValue (a i : ℕ) : ℕ := if i = 0 then 2 ^ a + 1 else i ^ 2 + 1

private structure Groups (R : Finset ℕ) (a : ℕ) (A : ℕ → Finset ℕ) (b M : ℕ → ℕ) : Prop where
  base : ∀ p ∈ R, Nat.Prime p ∧ Odd p
  simple : ∀ i ∈ insert 0 R, ∀ y ∈ A i, Nat.Prime y ∧ Odd y ∧ y ∉ R ∧
    ∀ j ∈ insert 0 R, y ∈ A j → j = i
  localEq : ∀ i ∈ insert 0 R, Odd (M i) ∧ (if i = 0 then 0 else 1) + (A i).card ≤ b i ∧
    startValue a i * (∏ y ∈ A i, (y + 1)) = 2 ^ b i * M i * ∏ y ∈ A i, y
  twos : (∑ i ∈ insert 0 R, b i) = a + 1
  mass : (∏ i ∈ insert 0 R, M i) = ∏ p ∈ R, p ^ 2
  root : M 0 ≤ 2 ^ a + 1
  smaller : ∀ p ∈ R, ¬p ∣ M p ∧ 2 * M p ≤ p ^ 2 + 1

private lemma assemble (hp : ∀ p ∈ R, Nat.Prime p ∧ Odd p)
    (ht : ∀ y ∈ T, Nat.Prime y ∧ Odd y ∧ y ∉ R) (hs : Safe R T (startValue a))
    (he : (∏ i ∈ insert 0 R, startValue a i) * (∏ y ∈ T, (y + 1)) =
      2 ^ (a + 1) * (∏ p ∈ R, p ^ 2) * ∏ y ∈ T, y) :
    ∃ A b M, Groups R a A b M := by
  obtain ⟨N, A, hN, hn, hA, ha⟩ :=
    eliminate (fun p h => (hp p h).1) (fun y h => ⟨(ht y h).1, (ht y h).2.1⟩) hs he
  have ho : Odd (∏ p ∈ R, p ^ 2) := odd_product fun p h => (hp p h).2.pow
  obtain ⟨b, M, hm, hb, hprod⟩ := split_twos ho hN
  have hlocal (i : ℕ) (hi : i ∈ insert 0 R) :
      startValue a i * (∏ y ∈ A i, (y + 1)) = 2 ^ b i * M i * ∏ y ∈ A i, y := by
    rw [ha i hi, (hm i hi).2]
  have hbound (i : ℕ) (hi : i ∈ insert 0 R) :
      (if i = 0 then 0 else 1) + (A i).card ≤ b i ∧
      2 ^ (if i = 0 then 0 else 1 : ℕ) * M i ≤ startValue a i := by
    refine group_bound ?_ (hm i hi).1 (fun y hy => (ht y (hA i hi y hy).1).2.1) (hlocal i hi)
    by_cases h : i = 0
    · rw [if_pos h, pow_zero]
      exact one_dvd _
    · rw [if_neg h, pow_one, startValue, if_neg h]
      exact (Odd.add_one (hp i ((mem_insert.mp hi).resolve_left h)).2.pow).two_dvd
  refine ⟨A, b, M, hp, ?_, fun i hi => ⟨(hm i hi).1, (hbound i hi).1, hlocal i hi⟩,
    hb, hprod, ?_, ?_⟩
  · intro i hi y hy
    obtain ⟨hyt, hu⟩ := hA i hi y hy
    obtain ⟨hpy, hoy, hny⟩ := ht y hyt
    exact ⟨hpy, hoy, hny, hu⟩
  · simpa [startValue] using (hbound 0 (mem_insert_self _ _)).2
  · intro p hpr
    have hi : p ∈ insert 0 R := mem_insert_of_mem hpr
    refine ⟨fun hd => hn p hpr ?_, ?_⟩
    · rw [(hm p hi).2]
      exact dvd_mul_of_dvd_right hd _
    · have hne := (hp p hpr).1.ne_zero
      simpa only [if_neg hne, pow_one, startValue] using (hbound p hi).2

private lemma partition_blocks {S : Finset ℕ} {e : ℕ → ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p) (ho : ∀ p ∈ S, Odd p)
    (he : ∀ p ∈ S, 0 < e p)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) =
      2 ^ (a + 1) * (∏ p ∈ S, p ^ e p))
    (hc : ∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1)))
    (hr : R = S.filter fun p => 2 ≤ e p) (hsq : ∀ p ∈ R, e p = 2) :
    ∃ A b M, Groups R a A b M := by
  have hsub : R ⊆ S := by rw [hr]; exact filter_subset _ _
  have hz : 0 ∉ R := fun h => (hp 0 (hsub h)).ne_zero rfl
  have hsimple (y : ℕ) (hy : y ∈ S \ R) : e y = 1 := by
    obtain ⟨hys, hyn⟩ := mem_sdiff.mp hy
    have hl := he y hys
    have hu : ¬2 ≤ e y := fun h => hyn (by rw [hr]; exact mem_filter.mpr ⟨hys, h⟩)
    omega
  apply assemble (T := S \ R) (fun p h => ⟨hp p (hsub h), ho p (hsub h)⟩)
  · intro y hy
    obtain ⟨hys, hyn⟩ := mem_sdiff.mp hy
    exact ⟨hp y hys, ho y hys, hyn⟩
  · intro p hpr
    obtain ⟨C, hstart, hn, hstep⟩ := hc p (hsub hpr) (hsq p hpr)
    have hinit : C (startValue a p) := by
      rw [startValue, if_neg (hp p (hsub hpr)).ne_zero]
      exact hstart
    have hnext (n : ℕ) (h : C n) (y : ℕ) (hy : y ∈ S \ R) :=
      hstep n h y (mem_sdiff.mp hy).1 (hsimple y hy)
    exact ⟨C, fun n h => ⟨hn n h, hnext n h⟩, hn _ hinit, hnext _ hinit⟩
  · have h1 : ∀ y ∈ S \ R, y ^ e y = y := fun y h => by rw [hsimple y h, pow_one]
    have h2 : ∀ p ∈ R, p ^ e p = p ^ 2 := fun p h => by rw [hsq p h]
    have h3 : ∀ y ∈ S \ R, y ^ e y + 1 = y + 1 :=
      fun y h => congrArg (· + 1) (h1 y h)
    have h4 : ∀ p ∈ R, p ^ e p + 1 = startValue a p := by
      intro p h
      rw [h2 p h, startValue, if_neg (hp p (hsub h)).ne_zero]
    rw [← prod_sdiff (f := fun p => p ^ e p + 1) hsub,
      ← prod_sdiff (f := fun p => p ^ e p) hsub, prod_congr rfl h1, prod_congr rfl h2,
      prod_congr rfl h3, prod_congr rfl h4] at hbal
    rw [prod_insert hz, show startValue a 0 = 2 ^ a + 1 by simp [startValue]]
    calc
      _ = (2 ^ a + 1) * ((∏ y ∈ S \ R, (y + 1)) * ∏ p ∈ R, startValue a p) := by ring
      _ = _ := hbal.trans (by ring)

private def fixedSet (R : Finset ℕ) (M : ℕ → ℕ) : Finset ℕ :=
  R.filter fun p => p < 100000 ∨
    ∃ q ∈ R, p ∣ M q ∧ (q < 100000 ∨ ∃ r ∈ R, r < 100000 ∧ q ∣ M r)

private lemma closed (hc : R.card = 3) {p q : ℕ}
    (hp : p ∈ R \ fixedSet R M) (hq : q ∈ fixedSet R M) : ¬p ∣ M q := by
  intro hd
  obtain ⟨hpr, hn⟩ := mem_sdiff.mp hp
  obtain ⟨hqr, hq'⟩ := mem_filter.mp hq
  have hfar : ∀ j ∈ R, p ∣ M j → ¬(j < 100000 ∨ ∃ k ∈ R, k < 100000 ∧ j ∣ M k) :=
    fun j hj hdj h => hn (mem_filter.mpr ⟨hpr, Or.inr ⟨j, hj, hdj, h⟩⟩)
  have hqfar := hfar q hqr hd
  rcases hq' with h | ⟨r, hr, hdr, h | ⟨s, hs, hl, hds⟩⟩
  · exact hqfar (Or.inl h)
  · exact hqfar (Or.inr ⟨r, hr, h, hdr⟩)
  have hr' : r ∈ fixedSet R M :=
    mem_filter.mpr ⟨hr, Or.inr ⟨s, hs, hds, Or.inl hl⟩⟩
  have hs' : s ∈ fixedSet R M := mem_filter.mpr ⟨hs, Or.inl hl⟩
  have hne : q ≠ r := fun h => hqfar (Or.inr ⟨s, hs, hl, h.symm ▸ hds⟩)
  have hne' : q ≠ s := fun h => hqfar (Or.inl (h.symm ▸ hl))
  have hrs : r ≠ s := fun h => hqfar (Or.inr ⟨r, hr, h.symm ▸ hl, hdr⟩)
  have hsub : ({q, r, s} : Finset ℕ) ⊆ fixedSet R M :=
    insert_subset hq (insert_subset hr' (singleton_subset_iff.mpr hs'))
  have hcard : ({q, r, s} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨q, r, s, hne, hne', hrs, rfl⟩
  have hsmall := card_le_card hsub
  have hsubR : fixedSet R M ⊆ R := filter_subset _ _
  have hlt := card_lt_card ((ssubset_iff_of_subset hsubR).mpr ⟨p, hpr, hn⟩)
  omega

variable {A : ℕ → Finset ℕ} {b : ℕ → ℕ}

private lemma Groups.less (g : Groups R a A b M) {p : ℕ} (hp : p ∈ R) :
    M p < p ^ 2 := by
  have hl : 1 < p ^ 2 := one_lt_pow₀ (g.base p hp).1.one_lt (by decide)
  have := (g.smaller p hp).2
  omega

private lemma Groups.fixed_bound (g : Groups R a A b M) :
    ∀ p ∈ fixedSet R M, p < 100000000000000000000 := by
  have step (p q n : ℕ) (hq : q ∈ R) (hd : p ∣ M q) (hl : q < n) : p < n ^ 2 :=
    (Nat.le_of_dvd (g.localEq q (mem_insert_of_mem hq)).1.pos hd).trans_lt
      ((g.less hq).trans (Nat.pow_lt_pow_left hl (by decide)))
  intro p hp
  rcases (mem_filter.mp hp).2 with h | ⟨q, hq, hd, hq'⟩
  · exact h.trans (by decide)
  have hlt : q < 10000000000 := by
    rcases hq' with h | ⟨r, hr, hl, hdr⟩
    · exact h.trans (by decide)
    · exact step q r 100000 hr hdr hl
  exact step p q 10000000000 hq hd hlt

/-- After cancellation of the closed groups, the dyadic group and the
remaining squares must supply both copies of every remaining base. -/
private lemma Groups.supply (g : Groups R a A b M) (hc : R.card = 3) :
    (∏ p ∈ R \ fixedSet R M, p ^ 2) ∣ M 0 * ∏ p ∈ R \ fixedSet R M, M p := by
  let F := fixedSet R M
  have hsub : F ⊆ R := filter_subset _ _
  have hz : 0 ∉ R := fun h => (g.base 0 h).1.ne_zero rfl
  have hd : (∏ p ∈ R \ F, p ^ 2) ∣ ∏ i ∈ insert 0 R, M i := by
    rw [g.mass]
    exact prod_dvd_prod_of_subset _ _ _ sdiff_subset
  rw [prod_insert hz, ← prod_sdiff (f := M) hsub, ← mul_assoc] at hd
  have hcop : Nat.Coprime (∏ p ∈ R \ F, p ^ 2) (∏ q ∈ F, M q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (g.base p (mem_sdiff.mp hp).1).1.coprime_iff_not_dvd.mpr (closed hc hp hq)
  exact hcop.dvd_of_dvd_mul_right hd

private lemma Groups.single (g : Groups R a A b M) (hc : R.card = 3)
    (h : (R \ fixedSet R M).card = 1) : ∀ p ∈ R \ fixedSet R M, p ^ 2 ∣ M 0 := by
  have hd := g.supply hc
  obtain ⟨p, he⟩ := card_eq_one.mp h
  have hp : p ∈ R := (mem_sdiff.mp (show p ∈ R \ fixedSet R M by
    rw [he]
    exact mem_singleton_self _)).1
  rw [he, prod_singleton, prod_singleton] at hd
  rw [he]
  intro q hq
  obtain rfl := mem_singleton.mp hq
  have hcop := (g.base _ hp).1.coprime_iff_not_dvd.mpr (g.smaller _ hp).1
  exact (hcop.pow_left 2).dvd_of_dvd_mul_right hd

private lemma Groups.source (g : Groups R a A b M) (hc : R.card = 3)
    (h : 0 < (R \ fixedSet R M).card) : ∃ p ∈ R \ fixedSet R M, p ∣ M 0 := by
  let U := R \ fixedSet R M
  by_contra! hn
  have hcop : Nat.Coprime (∏ p ∈ U, p ^ 2) (M 0) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact ((g.base p (mem_sdiff.mp hp).1).1.coprime_iff_not_dvd.mpr (hn p hp)).pow_left 2
  have hpos (p : ℕ) (hp : p ∈ U) : 0 < M p :=
    (g.localEq p (mem_insert_of_mem (mem_sdiff.mp hp).1)).1.pos
  have hlt : (∏ p ∈ U, M p) < ∏ p ∈ U, p ^ 2 :=
    prod_lt_prod_of_nonempty hpos (fun _ hp => g.less (mem_sdiff.mp hp).1) (card_pos.mp h)
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos hpos) (hcop.dvd_of_dvd_mul_left (g.supply hc)))

/-- Every square is reached from a small square, possibly in zero steps. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ) (A : ℕ → Finset ℕ) (b M : ℕ → ℕ),
    let I := insert 0 R
    let F := R.filter fun p => p < 100000 ∨
      ∃ q ∈ R, p ∣ M q ∧ (q < 100000 ∨ ∃ r ∈ R, r < 100000 ∧ q ∣ M r)
    let U := R \ F
    4 ≤ a → R.card = 3 → (∀ p ∈ R, Nat.Prime p ∧ Odd p) →
    (∀ i ∈ I, ∀ y ∈ A i, Nat.Prime y ∧ Odd y ∧ y ∉ R ∧ ∀ j ∈ I, y ∈ A j → j = i) →
    (∀ i ∈ I, Odd (M i) ∧ (if i = 0 then 0 else 1) + (A i).card ≤ b i ∧
      (if i = 0 then 2 ^ a + 1 else i ^ 2 + 1) * (∏ y ∈ A i, (y + 1)) =
        2 ^ b i * M i * ∏ y ∈ A i, y) →
    (∑ i ∈ I, b i) = a + 1 → (∏ i ∈ I, M i) = (∏ p ∈ R, p ^ 2) →
    M 0 ≤ 2 ^ a + 1 → (∀ p ∈ R, ¬p ∣ M p ∧ 2 * M p ≤ p ^ 2 + 1) →
    (∀ p ∈ F, p < 100000000000000000000) → U.card = 0 → a = 6 ∨ a = 18

/-- One large square remains. Its two copies both come from group zero. -/
def H2 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ) (A : ℕ → Finset ℕ) (b M : ℕ → ℕ),
    let I := insert 0 R
    let F := R.filter fun p => p < 100000 ∨
      ∃ q ∈ R, p ∣ M q ∧ (q < 100000 ∨ ∃ r ∈ R, r < 100000 ∧ q ∣ M r)
    let U := R \ F
    4 ≤ a → R.card = 3 → (∀ p ∈ R, Nat.Prime p ∧ Odd p) →
    (∀ i ∈ I, ∀ y ∈ A i, Nat.Prime y ∧ Odd y ∧ y ∉ R ∧ ∀ j ∈ I, y ∈ A j → j = i) →
    (∀ i ∈ I, Odd (M i) ∧ (if i = 0 then 0 else 1) + (A i).card ≤ b i ∧
      (if i = 0 then 2 ^ a + 1 else i ^ 2 + 1) * (∏ y ∈ A i, (y + 1)) =
        2 ^ b i * M i * ∏ y ∈ A i, y) →
    (∑ i ∈ I, b i) = a + 1 → (∏ i ∈ I, M i) = (∏ p ∈ R, p ^ 2) →
    M 0 ≤ 2 ^ a + 1 → (∀ p ∈ R, ¬p ∣ M p ∧ 2 * M p ≤ p ^ 2 + 1) →
    (∀ p ∈ F, p < 100000000000000000000) → U.card = 1 →
    (∀ p ∈ U, 100000 ≤ p ∧ ∀ q ∈ F, ¬p ∣ M q) →
    ((∏ p ∈ U, p ^ 2) ∣ M 0 * ∏ p ∈ U, M p) →
    (∀ p ∈ U, p ^ 2 ∣ M 0) → a = 6 ∨ a = 18

/-- Two large squares remain outside the closed group. -/
def H3 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ) (A : ℕ → Finset ℕ) (b M : ℕ → ℕ),
    let I := insert 0 R
    let F := R.filter fun p => p < 100000 ∨
      ∃ q ∈ R, p ∣ M q ∧ (q < 100000 ∨ ∃ r ∈ R, r < 100000 ∧ q ∣ M r)
    let U := R \ F
    4 ≤ a → R.card = 3 → (∀ p ∈ R, Nat.Prime p ∧ Odd p) →
    (∀ i ∈ I, ∀ y ∈ A i, Nat.Prime y ∧ Odd y ∧ y ∉ R ∧ ∀ j ∈ I, y ∈ A j → j = i) →
    (∀ i ∈ I, Odd (M i) ∧ (if i = 0 then 0 else 1) + (A i).card ≤ b i ∧
      (if i = 0 then 2 ^ a + 1 else i ^ 2 + 1) * (∏ y ∈ A i, (y + 1)) =
        2 ^ b i * M i * ∏ y ∈ A i, y) →
    (∑ i ∈ I, b i) = a + 1 → (∏ i ∈ I, M i) = (∏ p ∈ R, p ^ 2) →
    M 0 ≤ 2 ^ a + 1 → (∀ p ∈ R, ¬p ∣ M p ∧ 2 * M p ≤ p ^ 2 + 1) →
    (∀ p ∈ F, p < 100000000000000000000) → U.card = 2 →
    (∀ p ∈ U, 100000 ≤ p ∧ ∀ q ∈ F, ¬p ∣ M q) →
    ((∏ p ∈ U, p ^ 2) ∣ M 0 * ∏ p ∈ U, M p) →
    (∃ p ∈ U, p ∣ M 0) → a = 6 ∨ a = 18

/-- All three bases are large. At least one occurs in group zero. -/
def H4 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ) (A : ℕ → Finset ℕ) (b M : ℕ → ℕ),
    let I := insert 0 R
    let F := R.filter fun p => p < 100000 ∨
      ∃ q ∈ R, p ∣ M q ∧ (q < 100000 ∨ ∃ r ∈ R, r < 100000 ∧ q ∣ M r)
    let U := R \ F
    4 ≤ a → R.card = 3 → (∀ p ∈ R, Nat.Prime p ∧ Odd p) →
    (∀ i ∈ I, ∀ y ∈ A i, Nat.Prime y ∧ Odd y ∧ y ∉ R ∧ ∀ j ∈ I, y ∈ A j → j = i) →
    (∀ i ∈ I, Odd (M i) ∧ (if i = 0 then 0 else 1) + (A i).card ≤ b i ∧
      (if i = 0 then 2 ^ a + 1 else i ^ 2 + 1) * (∏ y ∈ A i, (y + 1)) =
        2 ^ b i * M i * ∏ y ∈ A i, y) →
    (∑ i ∈ I, b i) = a + 1 → (∏ i ∈ I, M i) = (∏ p ∈ R, p ^ 2) →
    M 0 ≤ 2 ^ a + 1 → (∀ p ∈ R, ¬p ∣ M p ∧ 2 * M p ≤ p ^ 2 + 1) →
    (∀ p ∈ F, p < 100000000000000000000) → U.card = 3 →
    (∀ p ∈ U, 100000 ≤ p ∧ ∀ q ∈ F, ¬p ∣ M q) →
    ((∏ p ∈ U, p ^ 2) ∣ M 0 * ∏ p ∈ U, M p) →
    (∃ p ∈ U, p ∣ M 0) → a = 6 ∨ a = 18

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 S e a
  let R := S.filter fun p => 2 ≤ e p
  change 4 ≤ a → (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, Odd p) → (∀ p ∈ S, 0 < e p) →
    (2 ^ a + 1) * (∏ p ∈ S, (p ^ e p + 1)) = 2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    (∀ p ∈ S, e p = 2 → ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧
      (∀ n, C n → ¬p ∣ n) ∧ (∀ n, C n → ∀ r ∈ S, e r = 1 → r ∣ n → C (r + 1))) →
    (∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ R = {p, q, r} ∧
      e p = 2 ∧ e q = 2 ∧ e r = 2) → a = 6 ∨ a = 18
  intro ha hp ho he hbal hc hshape
  obtain ⟨p, q, r, hpq, hpr, hqr, hR, ep, eq, er⟩ := hshape
  have hr : R = {p, q, r} := hR
  have hcard : R.card = 3 := card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, hr⟩
  have hsq : ∀ y ∈ R, e y = 2 := by
    intro y hy
    rw [hr, mem_insert, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ep
    · exact eq
    · exact er
  obtain ⟨A, b, M, g⟩ := partition_blocks (R := R) hp ho he hbal hc rfl hsq
  let F := fixedSet R M
  let U := R \ F
  have hu : ∀ y ∈ U, 100000 ≤ y ∧ ∀ z ∈ F, ¬y ∣ M z := by
    intro y hy
    obtain ⟨hyr, hyn⟩ := mem_sdiff.mp hy
    exact ⟨le_of_not_gt (fun h => hyn (mem_filter.mpr ⟨hyr, Or.inl h⟩)),
      fun _ hz => closed hcard hy hz⟩
  have hle : U.card ≤ 3 := (card_le_card (show U ⊆ R from sdiff_subset)).trans hcard.le
  interval_cases h : U.card
  · exact h1 a R A b M ha hcard g.base g.simple g.localEq g.twos g.mass g.root g.smaller
      g.fixed_bound h
  · exact h2 a R A b M ha hcard g.base g.simple g.localEq g.twos g.mass g.root g.smaller
      g.fixed_bound h hu (g.supply hcard) (g.single hcard h)
  · exact h3 a R A b M ha hcard g.base g.simple g.localEq g.twos g.mass g.root g.smaller
      g.fixed_bound h hu (g.supply hcard) (g.source hcard (show 0 < U.card by omega))
  · exact h4 a R A b M ha hcard g.base g.simple g.localEq g.twos g.mass g.root g.smaller
      g.fixed_bound h hu (g.supply hcard) (g.source hcard (show 0 < U.card by omega))

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H4_R1
