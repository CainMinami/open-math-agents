import OMAStatements.S_oeis_a314220
import Mathlib

open OMA.S_oeis_a314220 PowerSeries ENNReal

abbrev V := ℤ × ℤ × Fin 10

def T : List (ℤ × ℤ × List ℤ) := [(-1, -6, [0, -1, -6, -2, -5, -2, -5, -3, -4, -3]), (0, -10, [0, -1, -9, -2, -8, -3, -7, -4, -6, -5]), (1, -6, [0, -1, -5, -1, -5, -2, -4, -2, -3, -3])]

def B : List ℕ := [1, 1, 10, 10]

def P : List ℤ := [-1, -3, -3, -3, -2, -4, -2, -3, -3, -3, -1]

def M (f : ℤ × ℤ × List ℤ → ℤ) : ℕ := T.foldr (fun t b => max (f t).natAbs b) 0

def φ (v : V) (t : ℤ × ℤ × List ℤ) : ℤ := t.1 * v.1 + t.2.1 * v.2.1 + t.2.2.getD v.2.2 0

def F (v : V) : ℕ := M (φ v)

def N (u : V) : ℕ := M fun t => t.1 * u.1 + t.2.1 * u.2.1

abbrev D (v : V) : Prop := ∃ e ∈ E, e.1 = v.2.2 ∧ F (v + (e.2.2.1, e.2.2.2, e.2.1 - e.1)) < F v

abbrev W (v : V) (l : List V) : Prop := (∃ t ∈ T, ∃ i ∈ [1, -1], i * φ v t = F v ∧ ∀ u ∈ l, i * (t.1 * u.1 + t.2.1 * u.2.1) = N u) ∧ (D v ∨ l = [] ∧ v = v0) ∧ ∀ u ∈ l, u.2.2 = 0

def ad : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ad p q

def mu (p q : List ℤ) : List ℤ := p.foldr (fun c r => ad (q.map (c * ·)) (0 :: r)) []

def wp (l : List ℕ) : List ℤ := l.foldr (fun g p => ad p (List.replicate g 0 ++ p.map (-·))) [1]

def go : ℕ → V → List V → Option (List ℤ)
  | 0, _, _ => none
  | n + 1, v, l => if W v l ∧ (l.map N ++ B.diff (l.map N)).isPerm B then some (List.replicate (F v) 0 ++ wp (B.diff (l.map N))) else match l with
    | [t] => Option.map₂ ad (go n v []) (go n (v + t) [t])
    | [t, u] => if N (t + u) < N t + N u then Option.map₂ ad (go n v [t, t + u]) (go n (v + u) [t + u, u]) else Option.map₂ ad (go n v [u]) (go n (v + t) [u, t])
    | _ => none

def Z : List V := (List.finRange 10).flatMap fun s => [(0, 0, s), (0, -1, s), (-1, 0, s), (-1, -1, s)]

def L (l : List V) : Option (List ℤ) := l.foldr (fun v => Option.map₂ ad (go 40 v [(2 * v.1 + 1, 0, 0), (0, 2 * v.2.1 + 1, 0)])) (some [])

theorem m1 {f b} : M f ≤ b ↔ ∀ t ∈ T, (f t).natAbs ≤ b := by
  unfold M
  induction T <;> simp_all

theorem sb {v u : V} (h : u.2.2 = 0) (a : ℕ) : F (v + (a : ℤ) • u) ≤ F v + a * N u := by
  refine m1.2 fun t i => ?_
  have x := m1.1 (le_refl (F v)) t i
  have y := Nat.mul_le_mul_left a (m1.1 (le_refl (N u)) t i)
  have : φ (v + (a : ℤ) • u) t = φ v t + a * (t.1 * u.1 + t.2.1 * u.2.1) := by
    simp [φ, h]
    ring
  rw [this]
  exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul]; exact add_le_add x y)

theorem tr {v u : V} {l} (h : W v (u :: l)) (a : ℕ) : W (v + (a : ℤ) • u) (u :: l) ∧ F (v + (a : ℤ) • u) = F v + a * N u := by
  obtain ⟨⟨t, i, s, k, h, g⟩, d, z⟩ := h
  have o := z u (by simp)
  have y : s * φ (v + (a : ℤ) • u) t = F v + a * N u := by
    rw [← h, ← g u (by simp)]
    simp [φ, o]
    ring
  have q : F (v + (a : ℤ) • u) = F v + a * N u := (sb o a).antisymm (by
    have := m1.1 (le_refl (F (v + (a : ℤ) • u))) t i
    simp at k
    zify
    rw [← y]
    rcases k with rfl | rfl <;> omega)
  obtain ⟨e, j, r, c⟩ : D v := by simpa using d
  refine ⟨⟨⟨t, i, s, k, by rw [y, q]; simp, g⟩, .inl ⟨e, j, by simp [r, o], ?_⟩, z⟩, q⟩
  have := sb (v := v + (e.2.2.1, e.2.2.2, e.2.1 - e.1)) o a
  rw [q, add_right_comm]
  omega

theorem wk {v u : V} {l} (h : W v (u :: l)) : W v l := by
  obtain ⟨⟨t, i, s, k, h, g⟩, d, z⟩ := h
  exact ⟨⟨t, i, s, k, h, fun w h => g w (.tail _ h)⟩, .inl (by simpa using d), fun w h => z w (.tail _ h)⟩

noncomputable def w (n : ℕ) (v : V) : ℝ≥0∞ := if D v ∨ v = v0 then if F v = n then 1 else 0 else ⊤

noncomputable def u (n : ℕ) : List V → V → ℝ≥0∞
  | [], v => w n v
  | t :: l, v => ∑' a : ℕ, u n l (v + (a : ℤ) • t)

theorem zz {n} : ∀ l v, W v l → n < F v → u n l v = 0
  | [], v, h, i => by rw [u, w, if_pos (h.2.1.imp_right And.right), if_neg i.ne']
  | t :: l, v, h, i => ENNReal.tsum_eq_zero.2 fun a => zz l _ (wk (tr h a).1) (by rw [(tr h a).2]; omega)

theorem sp (f : ℕ → ℕ → ℝ≥0∞) : ∑' a, ∑' b, f a b = ∑' a, ∑' b, f (a + b) b + ∑' a, ∑' b, f a (a + b + 1) := by
  have h : Function.Bijective (Sum.elim (fun x : ℕ × ℕ => (x.1 + x.2, x.2)) fun x : ℕ × ℕ => (x.1, x.1 + x.2 + 1)) := by
    refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp at h ⊢ <;> omega
    · obtain h | h := le_or_gt b a
      · exact ⟨.inl (a - b, b), by simp [h]⟩
      · exact ⟨.inr (a, b - a - 1), by simp; omega⟩
  simp only [← ENNReal.tsum_prod]
  rw [← (Equiv.ofBijective _ h).tsum_eq]
  exact ENNReal.summable.tsum_sum ENNReal.summable

theorem pe {n t l v} : u n (t :: l) v = u n l v + u n (t :: l) (v + t) := by
  simp only [u]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp [add_smul, add_comm, add_left_comm, add_assoc]

theorem re {n t s v} : u n [t, s] v = u n [t, t + s] v + u n [t + s, s] (v + s) := by
  simp only [u]
  rw [sp]
  congr! 6 <;> push_cast <;> module

theorem sw {n t s v} : u n [t, s] v = u n [s, t] v := by
  simp only [u]
  rw [ENNReal.tsum_comm]
  simp only [add_right_comm]

noncomputable def ev (l : List ℤ) : ℚ⟦X⟧ := l.foldr (fun c p => (c : ℚ⟦X⟧) + X * p) 0

theorem ea : ∀ p q, ev (ad p q) = ev p + ev q
  | [], q => by simp [ad, ev]
  | a :: p, [] => by simp [ad, ev]
  | a :: p, b :: q => by
    have := ea p q
    simp [ad, ev] at *
    rw [this]
    ring

theorem eu (p q) : ev (mu p q) = ev p * ev q := by
  have h c : ev (q.map (c * ·)) = c * ev q := by
    induction q <;> simp_all [ev]
    ring
  induction p with
  | nil => simp [mu, ev]
  | cons c p i =>
    change ev (ad _ (0 :: mu p q)) = _
    rw [ea, h]
    simp [ev] at *
    rw [i]
    ring

theorem ez {l} (h : l.all (· == 0)) : ev l = 0 := by
  induction l <;> simp_all [ev]

theorem sh (n p) : ev (List.replicate n 0 ++ p) = X ^ n * ev p := by
  induction n with
  | zero => simp
  | succ n h =>
    simp [ev, List.replicate_succ] at *
    rw [h]
    ring

theorem ew (l) : ev (wp l) = (l.map fun a => 1 - X ^ a).prod := by
  induction l with
  | nil => simp [wp, ev]
  | cons a l h =>
    change ev (ad (wp l) (_ ++ (wp l).map _)) = _
    have k (q : List ℤ) : ev (q.map (-·)) = -ev q := by
      induction q <;> simp_all [ev]
      ring
    rw [ea, sh, k, h]
    simp
    ring

noncomputable abbrev Y (l : List ℕ) : ℚ⟦X⟧ := (l.map fun a => 1 - X ^ a).prod

theorem gc : ∀ l : List ℕ, (∀ a ∈ l, 0 < a) → Y l * (Y l)⁻¹ = 1 := fun l h => PowerSeries.mul_inv_cancel _ (by
  induction l with
  | nil => simp [Y]
  | cons a l i => simp_all [Y, Nat.pos_iff_ne_zero])

theorem se : ∀ l : List V, (∀ a ∈ l.map N, 0 < a) → ∀ n v, W v l → ∃ k : ℕ, u n l v = k ∧ (k : ℚ) = coeff n (X ^ F v * (Y (l.map N))⁻¹)
  | [], _, n, v, h => ⟨if F v = n then 1 else 0, by rw [u, w, if_pos (h.2.1.imp_right And.right)]; simp, by simp [Y, coeff_X_pow, eq_comm]⟩
  | t :: l, h, n, v, i => by
    obtain o | o := lt_or_ge n (F v)
    · exact ⟨0, by simp [zz _ _ i o], by rw [coeff_X_pow_mul']; simp [o]⟩
    have r : (Y ((t :: l).map N))⁻¹ = (Y (l.map N))⁻¹ + (Y ((t :: l).map N))⁻¹ * X ^ N t := by
      have := gc _ h
      have := gc (l.map N) fun a i => h a (by simp_all)
      simp only [Y, List.map_cons, List.prod_cons] at *
      grind
    have p := h (N t) (by simp)
    have ⟨q, c⟩ : W (v + t) (t :: l) ∧ F (v + t) = F v + N t := by simpa using tr i 1
    obtain ⟨k, x, y⟩ := se l (fun a i => h a (by simp_all)) n v (wk i)
    obtain ⟨b, z, w⟩ := se (t :: l) h n (v + t) q
    exact ⟨k + b, by simp [pe, x, z], by rw [r]; push_cast; rw [y, w, c]; simp only [← map_add]; congr 1; ring⟩
termination_by l _ n v => l.length + (n + 1 - F v)

def K (g : ℕ → ℝ≥0∞) (q : List ℤ) : Prop := ∀ n, ∃ k : ℕ, g n = k ∧ k = coeff n (ev q * (Y B)⁻¹)

theorem ka {f g r p q} (j : ∀ n, r n = f n + g n) (h : K f p) (i : K g q) : K r (ad p q) := fun n => by
  obtain ⟨a, x, y⟩ := h n
  obtain ⟨b, z, w⟩ := i n
  exact ⟨a + b, by simp [j, x, z], by simp [ea, add_mul, y, w]⟩

theorem kt {v l} (h : W v l) (i : (l.map N ++ B.diff (l.map N)).isPerm B) : K (fun n => u n l v) (List.replicate (F v) 0 ++ wp (B.diff (l.map N))) := fun n => by
  have p : ∀ a ∈ B, 0 < a := by decide
  have j := List.isPerm_iff.1 i
  have q a (i : a ∈ l.map N) := p a (j.subset (by simp [i]))
  have x := gc _ p
  have y := gc _ q
  have := (j.map fun a => (1 - X ^ a : ℚ⟦X⟧)).prod_eq
  rw [List.map_append, List.prod_append] at this
  rw [sh, ew, show X ^ F v * (List.map _ _).prod * (Y B)⁻¹ = X ^ F v * (Y (l.map N))⁻¹ by grind]
  exact se l q n v h

theorem gs : ∀ k v l q, go k v l = some q → K (fun n => u n l v) q
  | k + 1, v, l, q, h => by
    unfold go at h
    split_ifs at h with i
    · exact Option.some_inj.1 h ▸ kt i.1 i.2
    split at h
    · obtain ⟨a, b, x, y, rfl⟩ := Option.map₂_eq_some_iff.1 h
      exact ka (fun n => pe) (gs _ _ _ _ x) (gs _ _ _ _ y)
    · split_ifs at h <;> obtain ⟨a, b, x, y, rfl⟩ := Option.map₂_eq_some_iff.1 h
      · exact ka (fun n => re) (gs _ _ _ _ x) (gs _ _ _ _ y)
      · exact ka (fun n => by rw [pe, sw (v := v + _)]) (gs _ _ _ _ x) (gs _ _ _ _ y)
    · simp at h

theorem ls : ∀ l q, L l = some q → K (fun n => (l.map fun v => u n [(2 * v.1 + 1, 0, 0), (0, 2 * v.2.1 + 1, 0)] v).sum) q
  | [], q, h => fun n => ⟨0, by simp, by cases h; simp [ev]⟩
  | v :: l, q, h => by
    obtain ⟨a, b, x, y, rfl⟩ := Option.map₂_eq_some_iff.1 h
    exact ka (fun n => by simp) (gs _ _ _ _ x) (ls _ _ y)

theorem tot (n : ℕ) : ∑' v, w n v = (Z.map fun v => u n [(2 * v.1 + 1, 0, 0), (0, 2 * v.2.1 + 1, 0)] v).sum := by
  have h (f : ℤ → ℝ≥0∞) : ∑' x, f x = ∑' a : ℕ, f a + ∑' a : ℕ, f (-(a + 1)) := tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable
  have i (f : V → ℝ≥0∞) : (Z.map f).sum = ∑ s, (f (0, 0, s) + f (0, -1, s) + (f (-1, 0, s) + f (-1, -1, s))) := by
    simp [Z, Fin.sum_univ_def, List.flatMap_def, Function.comp_def, add_assoc]
  rw [i, ← tsum_fintype (L := .unconditional _)]
  simp only [ENNReal.tsum_prod', h, ENNReal.tsum_add, u]
  simp only [ENNReal.tsum_comm (α := Fin 10)]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_add_rev, smul_zero]
  norm_num

theorem li {x y} (h : R x y) : F y ≤ F x + 1 ∧ F x ≤ F y + 1 := by
  obtain ⟨e, i, p, q, r, s⟩ := h
  have H : ∀ e ∈ E, ∀ t ∈ T, (t.1 * e.2.2.1 + t.2.1 * e.2.2.2 + t.2.2.getD e.2.1 0 - t.2.2.getD e.1 0).natAbs ≤ 1 := by decide +kernel
  constructor <;> refine m1.2 fun t j => ?_
  · have := H e i t j
    have := m1.1 (le_refl (F x)) t j
    simp only [φ, p, q, r, s, mul_add] at *
    omega
  · have := H e i t j
    have := m1.1 (le_refl (F y)) t j
    simp only [φ, p, q, r, s, mul_add] at *
    omega

theorem wa (h : ∀ v, D v ∨ v = v0) (v) : ∃ p : G.Walk v0 v, p.length ≤ F v := by
  obtain ⟨e, a, b, j⟩ | rfl := h v
  · obtain ⟨p, q⟩ := wa h (v + (e.2.2.1, e.2.2.2, e.2.1 - e.1))
    have r : G.Adj (v + (e.2.2.1, e.2.2.2, e.2.1 - e.1)) v := ⟨fun h => by rw [h] at j; omega, .inr ⟨e, a, b.symm, by simp [b], rfl, rfl⟩⟩
    exact ⟨p.concat r, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  · exact ⟨.nil, by simp⟩
termination_by F v

theorem wb {x y} : ∀ p : G.Walk x y, F y ≤ F x + p.length
  | .nil => by simp
  | .cons i p => by
    have := wb p
    have := i.2.elim (fun i => (li i).1) fun i => (li i).2
    simp
    omega

theorem di (h : ∀ v, D v ∨ v = v0) (v) : G.dist v0 v = F v := by
  obtain ⟨p, i⟩ := wa h v
  obtain ⟨r, j⟩ := p.reachable.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le p
  have := wb r
  have : F v0 = 0 := by decide +kernel
  omega

theorem as {f : ℕ → ℕ} {s t : ℝ} {p : ℕ} (i : 0 < s) (j : 0 < t) (o : 0 < p) (h : ∀ n, s * f (n + 1 + p) = s * f (n + 1) + t * p) : Asymptotics.IsEquivalent .atTop (fun n => (f n : ℝ)) fun n : ℕ => t * (n : ℝ) / s := by
  have ⟨M, b⟩ : ∃ M, ∀ n, |s * f n - t * n| ≤ M := ⟨∑ i ∈ Finset.range (p + 1), |s * f i - t * i|, fun n => by
    induction n using Nat.strong_induction_on with | _ n g =>
    obtain i | i := lt_or_ge n (p + 1)
    · exact Finset.single_le_sum (f := fun i : ℕ => |s * f i - t * i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 i)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le i
    have := g (m + 1) (by omega)
    have := h m
    grind⟩
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun _ => (1 : ℝ)) (.of_bound (M / s) (.of_forall fun n => ?_)) (Asymptotics.isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (.atTop_div_const i (.const_mul_atTop j tendsto_natCast_atTop_atTop)))))
  have := b n
  rw [show s * f n - t * n = s * (f n - t * n / s) by field_simp, abs_mul, abs_of_pos i] at this
  simpa [le_div_iff₀' i]

theorem OMA.solution : type_of% @OMA.S_oeis_a314220.main := by
  have o : (L Z).any (fun q => (ad (mu q [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1]) (mu (wp B) P)).all (· == 0)) = true := by
    decide +kernel
  obtain ⟨q, x, y⟩ := (Option.any_eq_true _ _).1 o
  have k n := ls Z q x n
  simp only [← tot] at k
  have d v : D v ∨ v = v0 := by
    by_contra i
    obtain ⟨k, j, -⟩ := k 0
    have := j ▸ ENNReal.le_tsum v
    rw [w, if_neg i] at this
    simp at this
  have c : (mk fun n => (a n : ℚ)) = ev q * (Y B)⁻¹ := by
    ext n
    obtain ⟨k, j, i⟩ := k n
    have : (({v | G.dist v0 v = n}.encard : ℕ∞) : ℝ≥0∞) = k := by
      rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => 1, ← j]
      refine tsum_congr fun v => ?_
      rw [w, if_pos (d v)]
      simp [Set.indicator, di d]
    have : {v | G.dist v0 v = n}.encard = k := mod_cast this
    rw [← i, coeff_mk, a, Set.ncard, this]
    simp
  have z := ez y
  rw [ea, eu, eu, ew] at z
  have o := gc B (by decide)
  have c : (mk fun n => (a n : ℚ)) * ev [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] = -ev P := by
    rw [c]
    linear_combination (Y B)⁻¹ * z - ev P * o
  have i : (mk fun n => (n : ℚ)) * ev (wp [1, 1]) = ev [0, 1] := by
    rw [ew]
    ext (_ | _ | n) <;> simp [pow_two, ev, mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_X]
  have j := ez (l := ad (mu [5, -3, -1, 1, -2, 0, 2, -1, 1, 3, -5] (mu [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] (wp [1, 1]))) (mu (wp [10]) (ad (mu [5] (mu P (wp [1, 1]))) (mu [28] (mu [0, 1] [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1]))))) (by decide +kernel)
  simp only [ea, eu] at j
  have e : (ev [5] * mk (fun n => (a n : ℚ)) - ev [28] * mk fun n => (n : ℚ)) * ev (wp [10]) = ev [5, -3, -1, 1, -2, 0, 2, -1, 1, 3, -5] := mul_right_cancel₀ (b := ev [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] * ev (wp [1, 1])) (fun h => by rw [ew] at h; simpa [ev] using congrArg constantCoeff h) (by linear_combination ev [5] * ev (wp [1, 1]) * ev (wp [10]) * c - ev [28] * ev (wp [10]) * ev [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] * i - j)
  rw [ew] at e
  have g m := congrArg (coeff (m + 1 + 10)) e
  simp [mul_sub, sub_mul, mul_assoc, coeff_mul_X_pow, coeff_X, ev, ← map_ofNat PowerSeries.C] at g
  refine ⟨?_, fun n h => ?_, as (s := 5) (t := 28) (p := 10) (by simp) (by simp) (by simp) fun m => ?_⟩
  · simp [ev, P] at c
    linear_combination c
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := congrArg (coeff (m + 11)) c
    simp [ev, P, mul_add, mul_sub, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_one, ← map_ofNat PowerSeries.C] at this ⊢
    qify
    linarith
  · have : (5 * a (m + 1 + 10) : ℚ) = 5 * a (m + 1) + 28 * (10 : ℕ) := by
      push_cast
      linarith [g m]
    exact_mod_cast this
