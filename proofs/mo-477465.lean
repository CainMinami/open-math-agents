import OMAStatements.S_mo_477465
import Mathlib

/-!
Appending a down-step to a nonnegative path ending in an up-step creates a peak,
so the weighted path recurrence has a correction term for paths ending in an up-step.
The UPD1 table is this weighted path table with its column index shifted by one.
The original table is a sum of diagonal translates of the weighted path table,
with coefficients given by the defining convolution for `S`.
-/

namespace OMA_mo_477465

open OMA.S_mo_477465 DyckStep
open scoped BigOperators

private abbrev Poly := Polynomial ℤ
private noncomputable abbrev z : Poly := Polynomial.X

/-- The entry at column `j` after processing the first `i` rows. -/
private noncomputable def F (c : Poly) : ℕ → ℕ → Poly
  | 0, _ => 1
  | i + 1, j => F c i j + c * (F c i i +
      ∑ k ∈ Finset.range (j - (i + 1)), z ^ (k + 1) * F c i (i + 1 + k))

private noncomputable def B (c : Poly) (i m : ℕ) : Poly :=
  F c i i + ∑ k ∈ Finset.range m, z ^ (k + 1) * F c i (i + 1 + k)

private theorem F_step (c : Poly) (i m : ℕ) :
    F c (i + 1) (i + 1 + m) = F c i (i + 1 + m) + c * B c i m := by
  simp [F, B]

private theorem F_grid (c : Poly) (i j : ℕ) (h : i < j) :
    F c (i + 1) (j + 1) = F c (i + 1) j + F c i (j + 1) +
      (c * z ^ (j - i) - 1) * F c i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.succ_eq_add_one, add_assoc (i + 1), F_step, F_step, B, B, Finset.sum_range_succ,
    show i + 1 + m - i = m + 1 by omega]
  ring

private theorem stepPair_getD (c : Poly) (v : List Poly) (i j k : ℕ) (hk : k < v.length) :
    (stepPair c v i j).getD k 0 = if j = k then c * v.getD i 0 + v.getD j 0
      else if i = k then v.getD i 0 + z ^ (j - i) * v.getD j 0 else v.getD k 0 := by
  simp [stepPair, List.getD_eq_getElem?_getD, hk]
  split_ifs <;> simp_all

private theorem inner_prefix (c : Poly) (n i : ℕ) (v : List Poly)
    (hi : i < n) (hv : v.length = n)
    (hrow : ∀ k, i ≤ k → k < n → v.getD k 0 = F c i k)
    (m : ℕ) (hm : i + 1 + m ≤ n) :
    let w := (List.range' (i + 1) m).foldl (fun acc j => stepPair c acc i j) v
    w.length = n ∧ w.getD i 0 = B c i m ∧
      ∀ k, i < k → k < n →
        w.getD k 0 = if k < i + 1 + m then F c (i + 1) k else F c i k := by
  induction m with
  | zero =>
    exact ⟨hv, by simpa [B] using hrow i le_rfl hi,
      fun k hk hkn => by simpa [Nat.not_lt.mpr hk] using hrow k hk.le hkn⟩
  | succ m ih =>
    obtain ⟨hw, hp, ht⟩ := ih (by omega)
    have hj := ht (i + 1 + m) (by omega) (by omega)
    rw [if_neg (lt_irrefl _)] at hj
    simp only [List.range'_concat, List.foldl_append, one_mul, List.foldl_cons, List.foldl_nil]
    refine ⟨List.length_set.trans (List.length_set.trans hw), ?_, fun k hk hkn => ?_⟩
    · rw [stepPair_getD _ _ _ _ _ (by omega), if_neg (by omega), if_pos rfl, hp, hj,
        show i + 1 + m - i = m + 1 by omega, B, B, Finset.sum_range_succ, add_assoc]
    · rw [stepPair_getD _ _ _ _ _ (by omega)]
      by_cases h : i + 1 + m = k
      · subst h
        rw [if_pos rfl, if_pos (by omega), hp, hj, F_step, add_comm]
      · rw [if_neg h, if_neg hk.ne, ht k hk hkn]
        exact if_congr (by omega) rfl rfl

private noncomputable def outerState (c : Poly) (n m : ℕ) : List Poly × List Poly :=
  (List.range m).foldl
    (fun st i =>
      let v := innerLoop c n i st.1
      (v, st.2.set (i + 1) (v.getD (i + 1) 0))) (List.replicate n 1, List.replicate n 1)

/-- Every completed row fixes one more diagonal entry of the output. -/
private theorem outer_prefix (c : Poly) (n m : ℕ) (hm : m < n) :
    let st := outerState c n m
    st.1.length = n ∧ st.2.length = n ∧
      (∀ k, m ≤ k → k < n → st.1.getD k 0 = F c m k) ∧
      ∀ k, k ≤ m → st.2.getD k 0 = F c k k := by
  induction m with
  | zero =>
    exact ⟨List.length_replicate, List.length_replicate, fun k _ hk => List.getD_replicate _ hk,
      fun k hk => by
        obtain rfl := Nat.le_zero.mp hk
        exact List.getD_replicate _ hm⟩
  | succ m ih =>
    obtain ⟨hv, ht, hrow, hdiag⟩ := ih (by omega)
    obtain ⟨hvl, -, hnew⟩ := inner_prefix c n m _ (by omega) hv hrow (n - (m + 1)) (by omega)
    have hrow' : ∀ k, m + 1 ≤ k → k < n → (innerLoop c n m (outerState c n m).1).getD k 0 =
        F c (m + 1) k := fun k hk hkn => (hnew k hk hkn).trans (if_pos (by omega))
    rw [outerState, List.range_succ, List.foldl_append]
    refine ⟨hvl, List.length_set.trans ht, hrow', fun k hk => ?_⟩
    change ((outerState c n m).2.set (m + 1) _).getD k 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    split_ifs with h h'
    · subst h; exact hrow' _ le_rfl hm
    · omega
    · exact hdiag k (by omega)

private theorem run_eq (c : Poly) (n i : ℕ) (hi : i < n) :
    (runAlgo c n).getD i 0 = F c i i :=
  (outer_prefix c n (n - 1) (by omega)).2.2.2 i (by omega)

private def height (h : ℕ) (l : List DyckStep) : ℕ :=
  l.foldl (fun h s => if s = U then h + 1 else h - 1) h

private theorem stats_snoc (h : ℕ) (l : List DyckStep) (s : DyckStep) :
    peakStatsAux h (l ++ [s]) = if l.getLast? = some U ∧ s = D then
      ((peakStatsAux h l).1 + height h l, (peakStatsAux h l).2 + 1) else peakStatsAux h l := by
  fun_induction peakStatsAux h l with
  | case1 => cases s <;> rfl
  | case2 h l r ih =>
    have e : (U :: D :: l).getLast? = some U ↔ l.getLast? = some U := by
      cases l <;> simp
    simp only [List.cons_append, peakStatsAux, ih, e]
    split <;> simp [height, add_right_comm, r]
  | case3 h l hl ih =>
    rcases l with _ | ⟨_|_, l⟩
    · cases s <;> simp [peakStatsAux, height]
    · simpa [peakStatsAux, height] using ih
    · exact (hl l rfl).elim
  | case4 h l ih => cases l <;> simpa [peakStatsAux, height] using ih

private theorem stats (h : ℕ) (l : List DyckStep) :
    (peakStatsAux h l).2 ≤ (peakStatsAux h l).1 ∧ (peakStatsAux h l).2 ≤ l.count D ∧
    (peakStatsAux h l).2 ≤ l.count U ∧
    (peakStatsAux h l).1 ≤ (peakStatsAux h l).2 * (h + l.count U - (peakStatsAux h l).2 + 1) := by
  fun_induction peakStatsAux h l with
  | case1 => simp
  | case2 h l r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp [r]
    refine ⟨by omega, h2, h3, ?_⟩
    rw [show h + (l.count U + 1) - ((peakStatsAux h l).2 + 1) + 1 =
      h + l.count U - (peakStatsAux h l).2 + 1 by omega, add_one_mul]
    omega
  | case3 h l hl ih =>
    simp
    refine ⟨ih.1, ih.2.1, ih.2.2.1.trans (Nat.le_succ _), ?_⟩
    rw [← add_assoc, add_right_comm h]
    exact ih.2.2.2
  | case4 h l ih =>
    simp
    exact ⟨ih.1, ih.2.1.trans (Nat.le_succ _), ih.2.2.1,
      ih.2.2.2.trans (Nat.mul_le_mul_left _ (by omega))⟩

private def valid (l : List DyckStep) : Prop :=
  ∀ p, p <+: l → p.count D ≤ p.count U

private theorem valid_snoc (l : List DyckStep) (s : DyckStep) :
    valid (l ++ [s]) ↔ valid l ∧ (l ++ [s]).count D ≤ (l ++ [s]).count U := by
  simp [valid, List.prefix_concat_iff, or_imp, forall_and, and_comm]

private theorem height_valid (l : List DyckStep) (hl : valid l) :
    height 0 l = l.count U - l.count D := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l s ih =>
    have hv := ((valid_snoc l s).mp hl).1
    have := hv l l.prefix_rfl
    simp only [height, List.foldl_append] at ih ⊢
    rw [ih hv]
    cases s <;> simp <;> omega

private def snoc (s : DyckStep) : List DyckStep ↪ List DyckStep :=
  ⟨(· ++ [s]), List.append_left_injective _⟩

private noncomputable def paths (a b : ℕ) : Finset (List DyckStep) := by
  classical
  exact (List.replicate a D ++ List.replicate b U).permutations.toFinset.filter valid

private theorem mem_paths {l : List DyckStep} {a b : ℕ} :
    l ∈ paths a b ↔ l.count D = a ∧ l.count U = b ∧ valid l := by
  have h : l ⊆ [D, U] := fun s _ => by cases s <;> simp
  simp [paths, List.perm_replicate_append_replicate (show D ≠ U by decide), h, and_assoc]

private theorem mem_paths_U {l : List DyckStep} {a b : ℕ} :
    l ++ [U] ∈ paths a (b + 1) ↔ l ∈ paths a b := by
  simp [mem_paths, valid_snoc]
  exact fun _ _ h => by have := h l l.prefix_rfl; omega

private theorem mem_paths_D {l : List DyckStep} {a b : ℕ} (h : a + 1 ≤ b) :
    l ++ [D] ∈ paths (a + 1) b ↔ l ∈ paths a b := by
  simp [mem_paths, valid_snoc]
  exact fun _ _ _ => by omega

private theorem paths_split (a b : ℕ) (h : a ≤ b) :
    paths (a + 1) (b + 1) =
      (paths (a + 1) b).map (snoc U) ∪ (paths a (b + 1)).map (snoc D) := by
  ext l
  obtain rfl | ⟨l, _|_, rfl⟩ := l.eq_nil_or_concat' <;>
    simp [snoc, mem_paths_U, mem_paths_D (Nat.succ_le_succ h)] <;> simp [mem_paths]

private theorem paths_lastU (a b : ℕ) :
    ((paths a (b + 1)).filter fun l => l.getLast? = some U) =
      (paths a b).map (snoc U) := by
  ext l
  obtain rfl | ⟨l, _|_, rfl⟩ := l.eq_nil_or_concat' <;> simp [snoc, mem_paths_U]

private def wt (l : List DyckStep) : ℕ := (peakStatsAux 0 l).1 - (peakStatsAux 0 l).2

/-- The weighted sum of nonnegative paths with `a` down-steps and `b` up-steps. -/
private noncomputable def W (a b : ℕ) : Poly := ∑ l ∈ paths a b, z ^ wt l

private theorem W_zero (b : ℕ) : W 0 b = 1 := by
  have he : paths 0 b = {List.replicate b U} := by
    ext l
    simp [paths, List.perm_replicate]
    exact fun h p hp => (h ▸ hp.sublist.count_le D).trans (by simp [List.count_replicate])
  obtain ⟨_, h, _, h'⟩ := stats 0 (List.replicate b U)
  simp [List.count_replicate] at h
  rw [h, zero_mul] at h'
  simp [W, he, wt, Nat.le_zero.mp h']

private theorem W_upper (a b : ℕ) (h : b < a) : W a b = 0 :=
  Finset.sum_eq_zero fun l hl => by
    obtain ⟨rfl, rfl, hv⟩ := mem_paths.mp hl
    exact absurd (hv l l.prefix_rfl) h.not_ge

/-- An appended down-step creates a peak exactly when the preceding step was up. -/
private theorem W_grid (a b : ℕ) (h : a ≤ b) :
    W (a + 1) (b + 1) = W (a + 1) b + W a (b + 1) +
      (z ^ (b - a) - 1) * W a b := by
  have he (l) (hl : l ∈ paths a (b + 1)) : z ^ wt (l ++ [D]) = z ^ wt l +
      if l.getLast? = some U then (z ^ (b - a) - 1) * z ^ wt l else 0 := by
    obtain ⟨ha, hb, hv⟩ := mem_paths.mp hl
    have := (stats 0 l).1
    simp only [wt, stats_snoc, and_true]
    split
    · rw [height_valid l hv, ha, hb, sub_one_mul, add_sub_cancel, ← pow_add]
      congr 1
      omega
    · rw [add_zero]
  have hu (l) : wt (l ++ [U]) = wt l := by simp [wt, stats_snoc]
  rw [W, paths_split a b h, Finset.sum_union (by simp [Finset.disjoint_left, snoc]),
    Finset.sum_map, Finset.sum_map]
  simp only [snoc, Function.Embedding.coeFn_mk, hu, add_assoc]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_filter,
    paths_lastU, Finset.sum_map, ← Finset.mul_sum]
  simp only [snoc, Function.Embedding.coeFn_mk, hu, W]

private theorem W_diag (a : ℕ) : W (a + 1) (a + 1) = W a (a + 1) := by
  rw [W_grid a a le_rfl, W_upper (a + 1) a (by omega)]
  simp

private theorem W_R (n : ℕ) : W n n = R n := by
  have hw : (∑ d : {d : DyckWord // d.semilength = n}, z ^ wt d.1.toList) = W n n := by
    refine Finset.sum_bij (fun d _ => d.1.toList) (fun d _ => ?_)
      (fun d _ e _ h => Subtype.ext (DyckWord.ext h)) (fun l hl => ?_) fun _ _ => rfl
    · exact mem_paths.mpr ⟨d.1.semilength_eq_count_D.symm.trans d.2, d.2, fun p hp =>
        List.prefix_iff_eq_take.mp hp ▸ d.1.count_D_le_count_U _⟩
    · obtain ⟨hd, hu, hv⟩ := mem_paths.mp hl
      exact ⟨⟨⟨l, hu.trans hd.symm, fun i => hv _ (l.take_prefix i)⟩, hu⟩, Finset.mem_univ _, rfl⟩
  refine hw.symm.trans <| (Finset.sum_fiberwise_of_maps_to' (t := Finset.range (n ^ 2 / 4 + 1))
    (g := fun d : {d : DyckWord // d.semilength = n} => wt d.1.toList) (fun d _ => ?_)
    (z ^ ·)).symm.trans <| Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_const, natCast_zsmul]; rfl
  have := stats 0 d.1.toList
  rw [show d.1.toList.count U = n from d.2, zero_add] at this
  obtain ⟨_, _, hn, hb⟩ := this
  have := four_mul_le_sq_add (peakStatsAux 0 d.1.toList).2 (n - (peakStatsAux 0 d.1.toList).2)
  rw [Nat.add_sub_of_le hn, mul_assoc] at this
  rw [mul_add_one] at hb
  rw [Finset.mem_range, wt]
  omega

/-- The diagonal and interior recurrences determine the triangular table. -/
private theorem F_unique (c : Poly) (G : ℕ → ℕ → Poly) (hz : ∀ j, G 0 j = 1)
    (hd : ∀ i, G (i + 1) (i + 1) = G i (i + 1) + c * G i i)
    (hg : ∀ i j, i < j → G (i + 1) (j + 1) =
      G (i + 1) j + G i (j + 1) + (c * z ^ (j - i) - 1) * G i j) :
    ∀ i j, i ≤ j → F c i j = G i j := by
  intro i
  induction i with
  | zero => intro j _; exact (hz j).symm
  | succ i ih =>
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [hd, ← ih _ (by omega), ← ih _ le_rfl]; simp [F]
    | succ j _ hm =>
      rw [F_grid c i j (by omega), hg i j (by omega), hm, ih _ (by omega), ih _ (by omega)]

private theorem F_upd (i j : ℕ) (h : i ≤ j) : F z i j = W i (j + 1) := by
  apply F_unique z (fun a b => W a (b + 1)) (fun j => W_zero (j + 1)) _ _ i j h
  · intro a
    rw [W_grid a (a + 1) (by omega), W_diag]
    simp
    ring
  · intro a b hab
    rw [W_grid a (b + 1) (by omega), Nat.sub_add_comm hab.le, pow_succ']

/-- The original table is the convolution of the prefix table with the sequence of diagonal terms. -/
private noncomputable def G (i j : ℕ) : Poly :=
  ∑ k ∈ Finset.range (i + 1), S k * W (i - k) (j - k)

private theorem G_diag_value (i : ℕ) : G i i = S (i + 1) := by
  rw [G, S, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [add_tsub_cancel_right, Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hk), W_R, mul_comm]

private theorem G_succ (i j : ℕ) :
    G (i + 1) j = (∑ k ∈ Finset.range (i + 1), S k * W (i + 1 - k) (j - k)) +
      S (i + 1) := by
  simp [G, Finset.sum_range_succ _ (i + 1), W_zero]

private theorem G_diag (i : ℕ) : G (i + 1) (i + 1) = G i (i + 1) + 1 * G i i := by
  rw [G_succ, one_mul, G_diag_value, G]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hk), W_diag]

private theorem G_grid (i j : ℕ) (h : i < j) :
    G (i + 1) (j + 1) = G (i + 1) j + G i (j + 1) +
      (1 * z ^ (j - i) - 1) * G i j := by
  rw [G_succ, G_succ, one_mul, G, G, Finset.mul_sum, add_right_comm _ (S (i + 1)),
    add_right_comm _ (S (i + 1)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range_succ_iff.mp hk
  rw [Nat.sub_add_comm this, Nat.sub_add_comm (this.trans h.le), W_grid (i - k) (j - k) (by omega),
    show j - k - (i - k) = j - i by omega]
  ring

end OMA_mo_477465

theorem OMA.solution : type_of% @OMA.S_mo_477465.main := by
  open OMA.S_mo_477465 OMA_mo_477465 in
  intro n i hi
  constructor
  · rw [algoOrig, run_eq _ _ _ hi, F_unique 1 G (fun j => by simp [G, S, W_zero]) G_diag G_grid
      i i le_rfl, G_diag_value]
  · rw [algoUpd1, run_eq _ _ _ hi, F_upd _ _ le_rfl, ← W_diag, W_R]
