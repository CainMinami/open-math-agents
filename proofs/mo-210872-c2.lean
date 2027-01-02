import OMAStatements.S_mo_210872_c2

open Finset OMA.S_mo_210872_c2

namespace ZeroSums
noncomputable section
variable {n : ℕ}

/- Splitting x as 2y+b simultaneously halves all box constraints and all
subset-sum targets. The bound on a digit sum ensures that a possible target
never leaves the finite interval of offsets. -/
private def joinBits (b : Bits n) (y : Point n) : Point n :=
  fun i => 2 * y i + digit b i

private lemma target_iff (b : Bits n) (s : Mask n) (a : Option (Offset n)) (v : ℤ) :
    (a.bind (halfTarget b s)).map Subtype.val = some v ↔
    a.map Subtype.val = some (2 * v + subsum (digit b) s) := by
  cases a with
  | none => simp
  | some a =>
    have hd : 0 ≤ subsum (digit b) s := sum_nonneg fun i _ => by simp [digit]
    have hu : subsum (digit b) s ≤ (n : ℤ) := by
      calc
        _ ≤ ∑ _i ∈ s, (1 : ℤ) := sum_le_sum fun i _ => by
          unfold digit
          have := (b i).isLt
          omega
        _ = (s.card : ℤ) := by simp
        _ ≤ n := by exact_mod_cast s.card_le_univ.trans_eq (Fintype.card_fin n)
    obtain ⟨ha, ha'⟩ := a.property
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, halfTarget]
    split
    · rename_i h
      simp only [Option.map_some, Option.some.injEq]
      have he := Int.emod_add_mul_ediv (a.val - subsum (digit b) s) 2
      rw [h.1] at he
      constructor <;> intro hv <;> linarith
    · rename_i h
      simp only [Option.map_none, reduceCtorEq, false_iff]
      intro hv
      apply h
      have eq : a.val - subsum (digit b) s = 2 * v := by linarith
      rw [eq]
      simp only [Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0),
        Set.mem_Icc]
      exact ⟨Int.emod_eq_zero_of_dvd ⟨v, rfl⟩, by linarith, by linarith⟩

private lemma score_join (q : State n) (r : Fin 2) (b : Bits n) (y : Point n) :
    score (advance r b q) y = score q (joinBits b y) := by
  unfold score
  congr 1
  apply filter_congr
  intro s _
  have h : subsum (joinBits b y) s = 2 * subsum y s + subsum (digit b) s := by
    simp [subsum, joinBits, sum_add_distrib, mul_sum]
  rw [h]
  exact target_iff b s _ _

private lemma window_join (q : State n) (K : ℕ) (r : Fin 2) (b : Bits n) (y : Point n) :
    joinBits b y ∈ window (2*K+r.val) q ↔ y ∈ window K (advance r b q) := by
  simp only [window, mem_Icc, Pi.le_def, joinBits, advance, halfFace, digit,
    Bool.false_eq_true, ↓reduceIte]
  apply and_congr <;> apply forall_congr' <;> intro i <;> omega

private def low (x : Point n) : Bits n := fun i => ⟨(x i % 2).toNat, by omega⟩
private def high (x : Point n) : Point n := fun i => x i / 2

private lemma join_split (x : Point n) : joinBits (low x) (high x) = x := by
  funext i
  simp only [joinBits, low, high, digit]
  omega

private def samples (m L : ℕ) (q : State n) : Finset (Point n) :=
  (window L q).filter fun x => score q x = m

private lemma step_count (m K : ℕ) (r : Fin 2) (q : State n) :
    (samples m (2*K+r.val) q).card =
      ∑ b : Bits n, (samples m K (advance r b q)).card := by
  have h (b : Bits n) (y : Point n) :
      joinBits b y ∈ samples m (2*K+r.val) q ↔ y ∈ samples m K (advance r b q) := by
    simp only [samples, mem_filter, window_join, score_join]
  symm
  rw [← card_sigma]
  refine card_bij' (fun p _ => joinBits p.1 p.2) (fun x _ => ⟨low x, high x⟩) ?_ ?_ ?_ ?_
  · intro p hp
    exact (h _ _).mpr (mem_sigma.mp hp).2
  · intro x hx
    exact mem_sigma.mpr ⟨mem_univ _, (h _ _).mp (by rw [join_split]; exact hx)⟩
  · rintro ⟨b,y⟩ _
    have hb : low (joinBits b y) = b := by
      funext i
      apply Fin.ext
      simp only [low, joinBits, digit]
      have := (b i).isLt
      omega
    have hy : high (joinBits b y) = y := by
      funext i
      simp only [high, joinBits, digit]
      have := (b i).isLt
      omega
    simp only [hb, hy]
  · exact fun x _ => join_split x

private lemma compute_table (m L : ℕ) (q : State n) :
    (samples m L q).card = table n m L q := by
  induction L using Nat.strong_induction_on generalizing q with
  | h L ih =>
    rw [table]
    split
    · subst L
      rfl
    · let r : Fin 2 := ⟨L % 2, by omega⟩
      have e : 2 * (L / 2) + r.val = L := by dsimp [r]; omega
      have h := step_count m (L / 2) r q
      rw [e] at h
      rw [h]
      exact sum_congr rfl fun b _ => ih _ (by omega) _

private lemma exact_law (n m L : ℕ) : mass n L m = table n m L (start n) := by
  rw [← compute_table]
  simp [mass, samples, window, OMA.S_mo_210872_c2.box, score, start, z, eq_comm]

private lemma box_card (n L : ℕ) :
    (OMA.S_mo_210872_c2.box n L).card = (2*L+1)^n := by
  have hb : OMA.S_mo_210872_c2.box n L =
      Fintype.piFinset (fun _ : Fin n => Icc (-(L : ℤ)) (L : ℤ)) := by
    ext x
    simp only [OMA.S_mo_210872_c2.box, mem_Icc, Pi.le_def, Fintype.mem_piFinset, forall_and]
  have h : ((L : ℤ) + 1 + L).toNat = 2*L+1 := by omega
  simp [hb, Fintype.card_piFinset, Int.card_Icc, h]

private lemma prob_law (n m L : ℕ) :
    probability n L m = (table n m L (start n) : ℚ) / (2 * (L : ℚ) + 1)^n := by
  simp [probability, exact_law, box_card]

open scoped Classical

private def cells (n m : ℕ) : Finset (Pattern n) :=
  univ.filter fun p => ∃ x : Point n, pattern x = p ∧ z x = m

private lemma minimizer (p : Pattern n) :
    ∃ J : Mask n, separates p J ∧ dimension p = J.card := by
  unfold dimension
  have h : (univ.filter (separates p)).Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact fun x y _ _ e => funext fun i => e i (mem_univ _)
  obtain ⟨J,hJ,e⟩ := exists_mem_eq_inf' h card
  exact ⟨J,(mem_filter.mp hJ).2,e⟩

private lemma dim_le {p : Pattern n} {J : Mask n} (hJ : separates p J) :
    dimension p ≤ J.card := by
  unfold dimension
  exact inf'_le card (mem_filter.mpr ⟨mem_univ _, hJ⟩)

private lemma upper_cell (L : ℕ) (p : Pattern n) :
    #{x ∈ OMA.S_mo_210872_c2.box n L | pattern x = p} ≤ (2*L+1) ^ dimension p := by
  obtain ⟨J,hJ,e⟩ := minimizer p
  let t := Fintype.piFinset (fun _ : J => Icc (-(L : ℤ)) (L : ℤ))
  have ht : t.card = (2*L+1) ^ dimension p := by
    have h : ((L : ℤ) + 1 + L).toNat = 2*L+1 := by omega
    simp [t, Fintype.card_piFinset, Int.card_Icc, h, e]
  rw [← ht]
  apply card_le_card_of_injOn (fun x (i : J) => x i.val)
  · intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨hl i, hu i⟩
  · intro x hx y hy h
    exact hJ x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      fun i hi => congrFun h ⟨i, hi⟩

private lemma same_z {x y : Point n} (e : pattern x = pattern y) : z x = z y := by
  unfold z
  congr 1
  apply filter_congr
  intro s _
  rw [← compare_eq_iff_eq, ← compare_eq_iff_eq (a := subsum y s)]
  exact iff_of_eq (congrArg (fun p : Pattern n => p s = .eq) e)

private lemma add_same {x y : Point n} {p : Pattern n} (hx : pattern x = p)
    (hy : pattern y = p) (a : ℕ) : pattern (x + a • y) = p := by
  funext s
  have hx' := congrFun hx s
  have hy' := congrFun hy s
  simp only [pattern] at hx' hy' ⊢
  have h : subsum (x + a • y) s = subsum x s + (a : ℤ) * subsum y s := by
    simp [subsum, sum_add_distrib, mul_sum]
  rw [h]
  cases e : p s <;> rw [e] at hx' hy'
  · exact compare_lt_iff_lt.mpr (add_neg_of_neg_of_nonpos (compare_lt_iff_lt.mp hx')
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (compare_lt_iff_lt.mp hy').le))
  · simp [compare_eq_iff_eq.mp hx', compare_eq_iff_eq.mp hy']
  · exact compare_gt_iff_gt.mpr (add_pos_of_pos_of_nonneg (compare_gt_iff_gt.mp hx')
      (mul_nonneg (by positivity) (compare_gt_iff_gt.mp hy').le))

private def radius (x : Point n) : ℕ := univ.sup fun i => (x i).natAbs

private lemma coord_le (x : Point n) (i : Fin n) : |x i| ≤ (radius x : ℤ) := by
  have h : (x i).natAbs ≤ radius x := le_sup (f := fun j => (x j).natAbs) (mem_univ i)
  exact abs_le.mpr ⟨by omega, by omega⟩

private def grid {J : Mask n} (x : Point n) (u v : J → Point n)
    {k : ℕ} (a : J → Fin (k+1)) : Point n :=
  x + ∑ j : J, ((a j).val • u j + (k - (a j).val) • v j)

private lemma grid_pattern {p : Pattern n} {J : Mask n} {x : Point n} {u v : J → Point n}
    (hx : pattern x = p) (hu : ∀ i, pattern (u i) = p) (hv : ∀ i, pattern (v i) = p)
    {k : ℕ} (a : J → Fin (k+1)) : pattern (grid x u v a) = p := by
  unfold grid
  induction (univ : Finset J) using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm _ (∑ j ∈ s, _), ← add_assoc, ← add_assoc]
    exact add_same (add_same ih (hu i) _) (hv i) _

/- The j-th projected coordinate sees only the j-th digit. -/
private lemma grid_diff {J : Mask n} (x : Point n) {u v : J → Point n}
    (ho : ∀ i j : J, i ≠ j → u i j = v i j) {k : ℕ}
    (a b : J → Fin (k+1)) (j : J) :
    grid x u v a j - grid x u v b j =
      (((a j).val : ℤ) - (b j).val) * (u j j - v j j) := by
  simp only [grid, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul,
    Nat.cast_sub (Nat.le_of_lt_succ (a _).isLt),
    Nat.cast_sub (Nat.le_of_lt_succ (b _).isLt)]
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ (fun i : J =>
    ((b i).val : ℤ) * u i j + ((k : ℤ) - (b i).val) * v i j) (mem_univ j)]
  have he : ∀ i : J, i ∈ univ.erase j →
      ((a i).val : ℤ) * u i j + ((k : ℤ) - (a i).val) * v i j =
      ((b i).val : ℤ) * u i j + ((k : ℤ) - (b i).val) * v i j := by
    intro i hi
    rw [ho i j (mem_erase.mp hi).1]
    ring
  rw [sum_congr rfl he]
  ring

private def scaleSize {J : Mask n} (x : Point n) (u v : J → Point n) : ℕ :=
  1 + radius x + ∑ j : J, (radius (u j) + radius (v j))

private lemma grid_bound {J : Mask n} (x : Point n) (u v : J → Point n)
    {k : ℕ} (a : J → Fin (k+1)) (i : Fin n) :
    |grid x u v a i| ≤ ((k+1 : ℕ) : ℤ) * (scaleSize x u v : ℤ) := by
  have aux (y : Point n) (c : ℕ) (hc : c ≤ k+1) :
      |(c • y) i| ≤ ((k+1 : ℕ) : ℤ) * (radius y : ℤ) := by
    rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hc) (coord_le y i) (abs_nonneg _) (by positivity)
  have hx : |x i| ≤ ((k+1 : ℕ) : ℤ) * ((1 + radius x : ℕ) : ℤ) := by
    have := coord_le x i
    push_cast
    nlinarith
  unfold scaleSize grid
  rw [Pi.add_apply, Finset.sum_apply, Nat.cast_add (1 + radius x), Nat.cast_sum, mul_add, mul_sum]
  apply (abs_add_le _ _).trans
  refine add_le_add hx ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_))
  intro j _
  rw [Pi.add_apply, Nat.cast_add (radius (u j)), mul_add]
  exact (abs_add_le _ _).trans (add_le_add (aux _ _ (a j).isLt.le) (aux _ _ (by omega)))

/- Minimality supplies a pair of points for each essential coordinate.
On the chosen projection the two points differ only there. -/
private lemma witnesses {p : Pattern n} {J : Mask n} (hJ : separates p J)
    (e : dimension p = J.card) (i : J) :
    ∃ u v : Point n, pattern u = p ∧ pattern v = p ∧ u i ≠ v i ∧
      ∀ j : J, i ≠ j → u j = v j := by
  have h : ¬ separates p (J.erase i.val) := fun h =>
    (card_erase_lt_of_mem i.property).not_ge (e ▸ dim_le h : J.card ≤ _)
  unfold separates at h
  push Not at h
  obtain ⟨u,v,hu,hv,he,hn⟩ := h
  refine ⟨u,v,hu,hv,?_,?_⟩
  · intro hi
    apply hn
    apply hJ u v hu hv
    intro j hj
    by_cases hj' : j = i.val
    · exact hj'.symm ▸ hi
    · exact he j (mem_erase.mpr ⟨hj',hj⟩)
  · intro j hj
    exact he j (mem_erase.mpr ⟨fun heq => hj (Subtype.ext heq.symm), j.property⟩)

private def points (p : Pattern n) (L : ℕ) :=
  (OMA.S_mo_210872_c2.box n L).filter fun x => pattern x = p

private def pack {J : Mask n} (x : Point n) (u v : J → Point n) {k : ℕ}
    (w : Point n × (J → Fin (k+1))) : Point n :=
  grid x u v w.2 + (k+1) • w.1

/- The scaled sample disappears modulo k+1. Coprimality then recovers
the grid digits, after which we can cancel the common translation. -/
private lemma pack_inj {J : Mask n} (x : Point n) {u v : J → Point n}
    (ho : ∀ i j : J, i ≠ j → u i j = v i j) (k : ℕ)
    (hc : ∀ i : J, Nat.Coprime (k+1) (u i i - v i i).natAbs) :
    Function.Injective (pack x u v (k := k)) := by
  rintro ⟨y,a⟩ ⟨z,b⟩ h
  change grid x u v a + (k+1) • y = grid x u v b + (k+1) • z at h
  have hab : a = b := by
    funext j
    let δ := ((a j).val : ℤ) - (b j).val
    have hd : ((k+1 : ℕ) : ℤ) ∣ δ * (u j j - v j j) := by
      refine ⟨z j - y j, ?_⟩
      have hh := congrFun h j.val
      simp only [Pi.add_apply, Pi.smul_apply] at hh
      simp only [nsmul_eq_mul] at hh
      unfold δ
      rw [← grid_diff x ho a b j]
      linarith
    have hnat := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    have hdiv := (hc j).dvd_of_dvd_mul_right hnat
    have hlt : δ.natAbs < k+1 := by unfold δ; omega
    have hz : δ.natAbs = 0 := by
      by_contra ne
      exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) hdiv)
    apply Fin.ext
    unfold δ at hz
    omega
  subst b
  have he := add_left_cancel h
  suffices y = z by rw [this]
  funext i
  have hi := congrFun he i
  simp only [Pi.smul_apply] at hi
  simp only [nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by positivity : ((k+1 : ℕ) : ℤ) ≠ 0) hi

/- For scales congruent to one modulo P, every point of the smaller
box yields a full grid of distinct points in the same sign cell. -/
private lemma packing {p : Pattern n} {m : ℕ} (hp : p ∈ cells n m) :
    ∃ B P : ℕ, 0 < B ∧ 0 < P ∧ ∀ L M t : ℕ, (t*P+1)*(L+B) ≤ M →
      (points p L).card * (t*P+1)^dimension p ≤ (points p M).card := by
  obtain ⟨x,hx,_⟩ := (mem_filter.mp hp).2
  obtain ⟨J,hJ,e⟩ := minimizer p
  choose u v hu hv hd ho using witnesses hJ e
  let B := scaleSize x u v
  let P := ∏ j : J, (u j j - v j j).natAbs
  have hP : 0 < P := prod_pos fun j _ => Int.natAbs_pos.mpr (sub_ne_zero.mpr (hd j))
  refine ⟨B,P,by unfold B scaleSize; omega,hP,?_⟩
  intro L M t hM
  let k := t * P
  have hc : Nat.Coprime (k+1) P := by
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    have h3 : q ∣ k := dvd_mul_of_dvd_right h2 t
    exact hq.not_dvd_one ((Nat.dvd_add_right h3).mp h1)
  have hc' : ∀ j : J, Nat.Coprime (k+1) (u j j - v j j).natAbs :=
    fun j => hc.of_dvd_right (dvd_prod_of_mem (fun i : J => (u i i - v i i).natAbs) (mem_univ j))
  have he : ((points p L) ×ˢ (univ : Finset (J → Fin (k+1)))).card =
      (points p L).card * (t*P+1)^dimension p := by simp [k, e]
  rw [← he]
  apply card_le_card_of_injOn (pack x u v (k := k)) _ (pack_inj x ho k hc').injOn
  rintro ⟨y,a⟩ hy
  obtain ⟨hb,hyp⟩ := mem_filter.mp (mem_product.mp hy).1
  obtain ⟨hl,hr⟩ := mem_Icc.mp hb
  refine mem_filter.mpr ⟨?_, add_same (grid_pattern hx hu hv a) hyp _⟩
  have bound (i : Fin n) : |pack x u v (k := k) (y,a) i| ≤ (M : ℤ) := by
    have h₁ : |y i| ≤ (L : ℤ) := abs_le.mpr ⟨hl i,hr i⟩
    simp only [pack, Pi.add_apply, Pi.smul_apply]
    rw [nsmul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, Nat.abs_cast]
    apply (add_le_add (grid_bound x u v a i) (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans
    rw [← mul_add, add_comm (scaleSize x u v : ℤ)]
    exact_mod_cast hM
  exact mem_Icc.mpr ⟨fun i => (abs_le.mp (bound i)).1, fun i => (abs_le.mp (bound i)).2⟩

open Filter Topology

private lemma round_down {A P M : ℕ} (hA : 0 < A) (hP : 0 < P) (hM : A ≤ M) :
    ∃ t : ℕ, (t*P+1)*A ≤ M ∧ M ≤ (t*P+1)*A + P*A := by
  let t := (M-A) / (P*A)
  have h₁ : t * (P*A) ≤ M-A := Nat.div_mul_le_self _ _
  have h₂ : M-A < P*A * (t+1) := Nat.lt_mul_div_succ _ (by positivity)
  refine ⟨t, ?_, ?_⟩ <;> nlinarith [Nat.sub_add_cancel hM]

/- A packing inequality along an arithmetic progression suffices for a limit.
The supremum of the counts normalized with a fixed padding B gives the limit. -/
private lemma density (f : ℕ → ℕ) (d B P : ℕ) (hB : 0 < B) (hP : 0 < P)
    (hu : ∀ L, f L ≤ (2*L+1)^d) (hf : ∃ L, 0 < f L)
    (hp : ∀ L M t : ℕ, (t*P+1)*(L+B) ≤ M → f L * (t*P+1)^d ≤ f M) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun L : ℕ => (f L : ℝ) / (L : ℝ)^d) atTop (𝓝 c) := by
  let g := fun L : ℕ => (f L : ℝ) / ((L : ℝ) + B)^d
  let c := ⨆ L, g L
  have hb : BddAbove (Set.range g) := by
    refine ⟨2^d, ?_⟩
    rintro _ ⟨L,rfl⟩
    unfold g
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact_mod_cast (hu L).trans (Nat.pow_le_pow_left (by omega : 2*L+1 ≤ 2*(L+B)) d)
  have hle (L : ℕ) : g L ≤ c := le_ciSup hb L
  have hc : 0 < c := by
    obtain ⟨L,hL⟩ := hf
    apply lt_of_lt_of_le _ (hle L)
    unfold g
    positivity
  have ht : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨c, hc, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r hr
    obtain ⟨L,hL⟩ := exists_lt_of_lt_ciSup (f := g) hr
    let A := L+B
    let E := P*A
    have ha : 0 < A := by unfold A; omega
    have he : 0 < E := Nat.mul_pos hP ha
    have hlim : Tendsto (fun M : ℕ => g L * (1 - (E : ℝ) / M)^d) atTop (𝓝 (g L)) := by
      simpa using (tendsto_const_nhds (x := g L)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_div_atTop E)).pow d)
    filter_upwards [hlim.eventually_const_lt hL, eventually_ge_atTop E,
      eventually_ge_atTop A] with M hlt hME hMA
    have hM : (0:ℝ) < M := by exact_mod_cast he.trans_le hME
    have hA : (0:ℝ) < A := by exact_mod_cast ha
    obtain ⟨t,h₁,h₂⟩ := round_down ha hP hMA
    have h₃ : (M : ℝ) - E ≤ ((t*P+1 : ℕ) : ℝ) * A := by
      rw [sub_le_iff_le_add]
      exact_mod_cast h₂
    have h₄ : (0 : ℝ) ≤ (M : ℝ) - E := sub_nonneg.mpr (by exact_mod_cast hME)
    apply hlt.trans_le
    calc
      _ = ((f L : ℝ) * (((M : ℝ) - E) / A)^d) / (M : ℝ)^d := by
        have hg : g L = (f L : ℝ) / (A : ℝ)^d := by simp [g,A]
        have es : (1 : ℝ) - E / (M : ℝ) = ((M : ℝ) - E) / M := by field_simp
        rw [hg, es, div_pow, div_pow]
        ring
      _ ≤ ((f L : ℝ) * ((t*P+1 : ℕ) : ℝ)^d) / (M : ℝ)^d := by
        gcongr
        exact (div_le_iff₀ hA).mpr h₃
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hp L M t h₁
  · intro r hr
    have hlim : Tendsto (fun M : ℕ => c * (1 + (B : ℝ) / M)^d) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add (ht.const_div_atTop B)).pow d)
    filter_upwards [hlim.eventually_lt_const hr, eventually_gt_atTop 0] with M hlt hM
    have hm : (0:ℝ) < M := by exact_mod_cast hM
    apply lt_of_le_of_lt _ hlt
    calc
      _ = g M * (1 + (B : ℝ) / M)^d := by
        have e : (1 : ℝ) + B / (M : ℝ) = ((M : ℝ) + B) / M := by field_simp
        unfold g
        rw [e,div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hle M) (by positivity)

private lemma cell_limit {p : Pattern n} {m : ℕ} (hp : p ∈ cells n m) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun L : ℕ =>
      ((points p L).card : ℝ) / (L : ℝ)^dimension p) atTop (𝓝 c) := by
  obtain ⟨B,P,hB,hP,hpack⟩ := packing hp
  apply density _ _ B P hB hP (fun L => upper_cell L p) _ hpack
  obtain ⟨x,hx,_⟩ := (mem_filter.mp hp).2
  refine ⟨radius x, card_pos.mpr ⟨x, mem_filter.mpr ⟨?_,hx⟩⟩⟩
  exact mem_Icc.mpr ⟨fun i => (abs_le.mp (coord_le x i)).1,
    fun i => (abs_le.mp (coord_le x i)).2⟩

private lemma rescale {f : ℕ → ℝ} {c : ℝ} {d D : ℕ} (hd : d ≤ D)
    (h : Tendsto (fun L : ℕ => f L / (L : ℝ)^d) atTop (𝓝 c)) :
    Tendsto (fun L : ℕ => f L / (L : ℝ)^D) atTop (𝓝 (if d = D then c else 0)) := by
  split
  · subst D
    exact h
  · rename_i hne
    have hpow : Tendsto (fun L : ℕ => (L : ℝ)^(D-d)) atTop atTop :=
      (tendsto_pow_atTop (by omega : D-d ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hlim := h.div_atTop hpow
    simpa only [← div_mul_eq_div_div, ← pow_add, Nat.add_sub_of_le hd] using hlim

private lemma decompose (n m L : ℕ) :
    mass n L m = ∑ p ∈ cells n m, (points p L).card := by
  unfold points mass
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  apply filter_congr
  intro x _
  constructor
  · intro hx
    exact mem_filter.mpr ⟨mem_univ _, x, rfl, hx⟩
  · intro hx
    obtain ⟨y,hy,hz⟩ := (mem_filter.mp hx).2
    exact (same_z hy.symm).trans hz

private lemma mass_limit {m : ℕ} (h : (cells n m).Nonempty) :
    degree n m ≤ n ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun L : ℕ => (mass n L m : ℝ) / (L : ℝ)^degree n m) atTop (𝓝 c) := by
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ h dimension
  change degree n m = dimension p at he
  constructor
  · obtain ⟨J,_,e⟩ := minimizer p
    rw [he,e]
    exact J.card_le_univ.trans_eq (Fintype.card_fin _)
  choose! c hc hl using (fun q (hq : q ∈ cells n m) => cell_limit hq)
  let a := fun q => if dimension q = degree n m then c q else 0
  refine ⟨∑ q ∈ cells n m, a q, ?_, ?_⟩
  · apply sum_pos'
    · intro q hq
      unfold a
      split
      · exact (hc q hq).le
      · exact le_rfl
    · exact ⟨p,hp,by simpa [a,he] using hc p hp⟩
  · have lim (q : Pattern n) (hq : q ∈ cells n m) :
        Tendsto (fun L : ℕ => ((points q L).card : ℝ) / (L : ℝ)^degree n m)
          atTop (𝓝 (a q)) :=
      rescale (f := fun L => ((points q L).card : ℝ))
        (show dimension q ≤ degree n m from le_sup hq) (hl q hq)
    simpa only [decompose, Nat.cast_sum, Finset.sum_div] using tendsto_finsetSum _ lim

private lemma prob_limit {m : ℕ} {c : ℝ} (hd : degree n m ≤ n)
    (h : Tendsto (fun L : ℕ => (mass n L m : ℝ) / (L : ℝ)^degree n m) atTop (𝓝 c)) :
    Tendsto (fun L : ℕ => (L : ℝ)^(n - degree n m) * (probability n L m : ℝ))
      atTop (𝓝 (c / 2^n)) := by
  have ht : Tendsto (fun L : ℕ => (2 : ℝ) + 1 / L) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  apply (h.div (ht.pow n) (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (L : ℝ) ≠ 0 := by positivity
  rw [prob_law, ← exact_law]
  push_cast
  have e : (2 : ℝ) + 1 / L = (2 * L + 1) / L := by field_simp
  simp only [Pi.div_apply]
  rw [e, div_pow, pow_sub₀ _ hL' hd]
  field_simp

/- Any nonempty zero subset determines one coordinate from the rest. -/
private lemma degree_lt {m : ℕ} (hm : m ≠ 1) (h : (cells n m).Nonempty) :
    degree n m < n := by
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ h dimension
  change degree n m = dimension p at he
  obtain ⟨x,hx,hz⟩ := (mem_filter.mp hp).2
  have hs : ∃ s : Mask n, subsum x s = 0 ∧ s.Nonempty := by
    by_contra! hn
    have hsingle : (univ.filter fun s : Mask n => subsum x s = 0) = {∅} := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hzero
        exact hn s hzero
      · rintro rfl
        simp [subsum]
    apply hm
    rw [← hz,z,hsingle,card_singleton]
  obtain ⟨s,hs,i,hi⟩ := hs
  have hzero (y : Point n) (hy : pattern y = p) : subsum y s = 0 := by
    apply compare_eq_iff_eq.mp
    exact (congrFun (hy.trans hx.symm) s).trans (compare_eq_iff_eq.mpr hs)
  have hsep : separates p (univ.erase i) := by
    intro y w hy hw hcoord
    funext j
    by_cases hj : j = i
    · subst j
      have heq : subsum y s = subsum w s := (hzero y hy).trans (hzero w hw).symm
      unfold subsum at heq
      have he' : ∑ a ∈ s.erase i, y a = ∑ a ∈ s.erase i, w a :=
        sum_congr rfl fun a ha => hcoord a (mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩)
      rw [← sum_erase_add s y hi, ← sum_erase_add s w hi, he'] at heq
      exact add_left_cancel heq
    · exact hcoord j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  rw [he]
  exact (dim_le hsep).trans_lt ((card_erase_lt_of_mem (mem_univ i)).trans_eq
    (by simp : (univ : Mask n).card = n))

private lemma vanishes (n m : ℕ) (hm : m ≠ 1) :
    Tendsto (fun L : ℕ => (probability n L m : ℝ)) atTop (𝓝 0) := by
  by_cases h : (cells n m).Nonempty
  · obtain ⟨hd,c,_,hl⟩ := mass_limit h
    have ht := prob_limit hd hl
    have hpow : Tendsto (fun L : ℕ => (L : ℝ)^(n-degree n m)) atTop atTop :=
      (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt (degree_lt hm h))).comp
        tendsto_natCast_atTop_atTop
    apply (ht.div_atTop hpow).congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact mul_div_cancel_left₀ _ (by positivity)
  · simp [probability, decompose, not_nonempty_iff_eq_empty.mp h]

private lemma total_prob (n L : ℕ) :
    ∑ m ∈ range (Fintype.card (Mask n) + 1), (probability n L m : ℝ) = 1 := by
  have he : ∑ m ∈ range (Fintype.card (Mask n) + 1), mass n L m =
      (OMA.S_mo_210872_c2.box n L).card := by
    unfold mass
    rw [sum_card_fiberwise_eq_card_filter]
    have hm (x : Point n) : z x ∈ range (Fintype.card (Mask n) + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    rw [filter_true_of_mem (fun x _ => hm x)]
  simp only [probability, Rat.cast_div, Rat.cast_natCast, ← Finset.sum_div, ← Nat.cast_sum, he]
  rw [box_card]
  exact div_self (by positivity)

private lemma point_limit (n m : ℕ) :
    Tendsto (fun L : ℕ => (probability n L m : ℝ)) atTop (𝓝 (if m = 1 then 1 else 0)) := by
  split
  · subst m
    let S := range (Fintype.card (Mask n) + 1)
    have h1 : 1 ∈ S := mem_range.mpr (Nat.succ_lt_succ Fintype.card_pos)
    have ht : Tendsto (fun L : ℕ => ∑ j ∈ S.erase 1, (probability n L j : ℝ))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (f := fun j L => (probability n L j : ℝ))
        (a := fun _ => 0) (S.erase 1) (fun j hj => vanishes n j (mem_erase.mp hj).1)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards with L
    have h := sum_erase_add S (fun j => (probability n L j : ℝ)) h1
    rw [show (∑ j ∈ S, (probability n L j : ℝ)) = 1 from total_prob n L] at h
    exact sub_eq_of_eq_add' h.symm
  · rename_i hm
    exact vanishes n m hm

end
end ZeroSums

open ZeroSums in
theorem OMA.solution : type_of% @OMA.S_mo_210872_c2.main := by
  intro n m
  refine ⟨prob_law n m, point_limit n m, ?_⟩
  by_cases h : (cells n m).Nonempty
  · obtain ⟨hd,c,hc,hl⟩ := mass_limit h
    exact Or.inr ⟨hd, c / 2^n, by positivity, prob_limit hd hl⟩
  · left
    intro L
    simp [probability, decompose, not_nonempty_iff_eq_empty.mp h]
