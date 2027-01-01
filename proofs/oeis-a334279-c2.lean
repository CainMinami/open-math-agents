import OMAStatements.S_oeis_a334279_c2

/-! Sorting the colourings by the set of pairs that get one colour gives
`P = ∑ j, C(n,j) (x)_(2n-j)` with falling factorials `(x)_m`. The three coefficients are read off:
the first is an inclusion-exclusion count of permutations, the second a count of quadruples. -/

namespace OMA.P_oeis_a334279_c2

open OMA.S_oeis_a334279_c2 Finset

/-! ### The chromatic polynomial -/

section colour
variable (n q : ℕ)

def Ok (f : Fin n × Bool → Fin q) : Prop := ∀ u v, u.1 ≠ v.1 → f u ≠ f v

def colEquiv : (crossGraph n).Coloring (Fin q) ≃ {f : Fin n × Bool → Fin q // Ok n q f} where
  toFun c := ⟨fun x => c x, fun _ _ h => c.valid h⟩
  invFun f := SimpleGraph.Coloring.mk f.1 (fun h => f.2 _ _ h)
  left_inv c := by ext x; rfl
  right_inv f := rfl

abbrev V (J : Finset (Fin n)) := {x : Fin n × Bool // x.1 ∈ J → x.2 = false}

def embEquiv (J : Finset (Fin n)) :
    {f : Fin n × Bool → Fin q // Ok n q f ∧ ∀ i, f (i, false) = f (i, true) ↔ i ∈ J} ≃
      (V n J ↪ Fin q) where
  toFun f := ⟨fun x => f.1 x.1, by
    rintro ⟨⟨i, a⟩, hx⟩ ⟨⟨j, b⟩, hy⟩ h
    simp only at h hx hy
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ J
      · simp [hx hi, hy hi]
      · have := mt (f.2.2 i).mp hi
        cases a <;> cases b <;> simp_all
    · exact absurd h (f.2.1 (i, a) (j, b) hij)⟩
  invFun g := ⟨fun x => g ⟨(x.1, if x.1 ∈ J then false else x.2), fun h => if_pos h⟩, by
    constructor
    · intro u v h e
      have := g.injective e
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
      exact h this.1
    · intro i
      constructor
      · intro e
        have := g.injective e
        by_contra hi
        simp [hi] at this
      · intro hi
        show g ⟨(i, if i ∈ J then false else false), _⟩ = g ⟨(i, if i ∈ J then false else true), _⟩
        exact congrArg g (Subtype.ext (by simp [hi]))⟩
  left_inv f := by
    apply Subtype.ext
    funext ⟨i, b⟩
    show f.1 (i, if i ∈ J then false else b) = f.1 (i, b)
    by_cases hi : i ∈ J
    · have := (f.2.2 i).mpr hi
      cases b <;> simp [hi, this]
    · simp [hi]
  right_inv g := by
    apply Function.Embedding.ext
    rintro ⟨⟨i, b⟩, hx⟩
    show g ⟨(i, if i ∈ J then false else b), _⟩ = g ⟨(i, b), _⟩
    refine congrArg g (Subtype.ext ?_)
    by_cases hi : i ∈ J
    · have hb : b = false := hx hi
      simp [hi, hb]
    · simp [hi]

lemma card_V (J : Finset (Fin n)) : Fintype.card (V n J) = 2 * n - J.card := by
  classical
  have h1 : (univ.filter fun x : Fin n × Bool => ¬ (x.1 ∈ J → x.2 = false)) =
      J.image (fun i => (i, true)) := by
    ext ⟨i, b⟩; cases b <;> simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Bool)))
    (fun x => x.1 ∈ J → x.2 = false)
  rw [h1, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  rw [Fintype.card_subtype]
  omega

lemma count_col : Nat.card ((crossGraph n).Coloring (Fin q)) =
    ∑ j ∈ range (n + 1), n.choose j * q.descFactorial (2 * n - j) := by
  classical
  rw [Nat.card_congr (colEquiv n q), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (t := (univ : Finset (Fin n)).powerset)
    (f := fun f => univ.filter fun i => f (i, false) = f (i, true)) (by intro x _; simp)]
  have h : ∀ J ∈ (univ : Finset (Fin n)).powerset,
      ((univ.filter fun f : Fin n × Bool → Fin q => Ok n q f).filter
        fun f => (univ.filter fun i => f (i, false) = f (i, true)) = J).card =
      q.descFactorial (2 * n - J.card) := by
    intro J _
    have h1 := Fintype.card_congr (embEquiv n q J)
    rw [Fintype.card_embedding_eq, card_V, Fintype.card_fin, Fintype.card_subtype] at h1
    rw [← h1, filter_filter]
    congr 1
    refine filter_congr fun f _ => and_congr_right fun _ => ?_
    simp [Finset.ext_iff]
  rw [sum_congr rfl h, sum_powerset_apply_card (fun c => q.descFactorial (2 * n - c))]
  simp
end colour

open Polynomial in
lemma chrom (n : ℕ) (P : ℤ[X]) (h : IsChromatic n P) :
    P = ∑ j ∈ range (n + 1), C (n.choose j : ℤ) * descPochhammer ℤ (2 * n - j) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))))
  rintro _ ⟨q, rfl⟩
  show eval _ _ = eval _ _
  rw [h q, count_col, eval_finsetSum]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]

/-! ### Coefficients of falling factorials -/

noncomputable abbrev d (m : ℕ) : Polynomial ℤ := descPochhammer ℤ m

lemma d_succ (m : ℕ) : d (m + 1) = d m * Polynomial.X - Polynomial.C (m : ℤ) * d m := by
  show descPochhammer ℤ (m + 1) = _
  rw [descPochhammer_succ_right, mul_sub, ← Polynomial.C_eq_natCast]
  simp [mul_comm]

lemma d_c0 (m : ℕ) : (d (m + 1)).coeff 0 = 0 := by
  induction m with
  | zero => simp [d]
  | succ m ih => rw [d_succ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih]; simp

lemma d_c (m k : ℕ) : (d (m + 1)).coeff (k + 1) = (d m).coeff k - m * (d m).coeff (k + 1) := by
  rw [d_succ, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]

lemma d_c1 (m : ℕ) : (d (m + 1)).coeff 1 = (-1) ^ m * (m.factorial : ℤ) := by
  induction m with
  | zero => simp [d]
  | succ m ih =>
    rw [d_c, d_c0, ih, Nat.factorial_succ]; push_cast; ring

lemma d_big (m : ℕ) : ∀ k, m < k → (d m).coeff k = 0 := by
  induction m with
  | zero => intro k hk; simp [d, Polynomial.coeff_one, hk.ne']
  | succ m ih =>
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [d_c, ih j (by omega), ih _ (by omega)]; simp

lemma d_top (m : ℕ) : (d m).coeff m = 1 := by
  induction m with
  | zero => simp [d]
  | succ m ih => rw [d_c, ih, d_big m _ (by omega)]; simp

lemma d_top1 (m : ℕ) : 2 * (d (m + 1)).coeff m = -((m + 1) * m : ℤ) := by
  induction m with
  | zero => rw [d_c0]; simp
  | succ m ih => rw [d_c, d_top]; push_cast; linear_combination ih

lemma d_top2 (m : ℕ) : 24 * (d (m + 2)).coeff m = ((m + 2) * (m + 1) * m * (3 * m + 5) : ℤ) := by
  induction m with
  | zero => rw [d_c0]; simp
  | succ m ih =>
    have := d_top1 (m + 1)
    rw [d_c]; push_cast at this ⊢; linear_combination ih - 12 * (m + 2 : ℤ) * this

/-! ### First coefficient -/

lemma card_fix (k : ℕ) (t : Finset (Fin k)) :
    (univ.filter fun s : Equiv.Perm (Fin k) => ∀ i ∈ t, s i = i).card = (k - t.card).factorial := by
  classical
  have h := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun i : Fin k => i ∉ t))
  rw [Fintype.card_perm, Fintype.card_subtype, Fintype.card_subtype] at h
  have h2 : (univ.filter fun i : Fin k => i ∉ t).card = k - t.card := by
    have : (univ.filter fun i : Fin k => i ∉ t) = tᶜ := by ext; simp
    rw [this, card_compl, Fintype.card_fin]
  rw [h2] at h
  rw [h]
  congr 1
  ext s; simp

lemma avoid (k : ℕ) (S : Finset (Fin k)) :
    ((univ.filter fun s : Equiv.Perm (Fin k) => ∀ i ∈ S, s i ≠ i).card : ℤ) =
      ∑ j ∈ range (S.card + 1), S.card.choose j * ((-1) ^ j * ((k - j).factorial : ℤ)) := by
  classical
  rw [← sum_boole]
  have h : ∀ s : Equiv.Perm (Fin k), (if ∀ i ∈ S, s i ≠ i then (1 : ℤ) else 0) =
      ∑ t ∈ S.powerset, (-1) ^ t.card * (if ∀ i ∈ t, s i = i then 1 else 0) := by
    intro s
    have h0 : (if ∀ i ∈ S, s i ≠ i then (1 : ℤ) else 0) = ∏ i ∈ S, if s i ≠ i then (1 : ℤ) else 0 := by
      rw [prod_boole]; congr
    rw [h0]
    have : ∀ i ∈ S, (if s i ≠ i then (1 : ℤ) else 0) = -(if s i = i then 1 else 0) + 1 := by
      intro i _; by_cases h : s i = i <;> simp [h]
    rw [prod_congr rfl this, prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_const_one, mul_one, prod_neg, prod_boole]; congr
  rw [sum_congr rfl fun s _ => h s, sum_comm]
  have h2 : ∀ t ∈ S.powerset, ∑ s : Equiv.Perm (Fin k),
      (-1 : ℤ) ^ t.card * (if ∀ i ∈ t, s i = i then 1 else 0) =
      (-1) ^ t.card * ((k - t.card).factorial : ℤ) := by
    intro t _
    rw [← mul_sum, sum_boole, card_fix]
  rw [sum_congr rfl h2, sum_powerset_apply_card (fun c => (-1 : ℤ) ^ c * ((k - c).factorial : ℤ))]
  simp

lemma evens (m : ℕ) : (univ.filter fun i : Fin (2 * m + 1) => Even i.val).card = m + 1 := by
  refine (card_bij (s := range (m + 1)) (fun i hi => (⟨2 * i, by
    have := mem_range.mp hi; omega⟩ : Fin (2 * m + 1))) ?_ ?_ ?_).symm.trans (card_range _)
  · intro i _; simp
  · intro a _ b _ h; have := congrArg Fin.val h; simp only at this; omega
  · intro b hb
    obtain ⟨r, hr⟩ := (mem_filter.mp hb).2
    have := b.isLt
    exact ⟨r, mem_range.mpr (by omega), Fin.ext (by simp only; omega)⟩

lemma first (m : ℕ) : (a161131 (2 * m + 1) : ℤ) =
    ∑ j ∈ range (m + 2), (m + 1).choose j * ((-1) ^ j * ((2 * m + 1 - j).factorial : ℤ)) := by
  classical
  have h := avoid (2 * m + 1) (univ.filter fun i => Even i.val)
  rw [evens] at h
  rw [← h, a161131, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-! ### Second coefficient -/

lemma pairs (k c : ℕ) (h1 : 1 ≤ c) (h2 : c < k) :
    (univ.filter fun p : Fin k × Fin k => k - Nat.dist p.1.val p.2.val = c).card = 2 * c := by
  classical
  have : Fintype.card (Fin c × Bool) = 2 * c := by simp [mul_comm]
  rw [← this, ← card_univ]
  symm
  refine card_bij (fun x _ => if x.2 then
      ((⟨x.1.val, by omega⟩ : Fin k), (⟨x.1.val + (k - c), by omega⟩ : Fin k))
      else (⟨x.1.val + (k - c), by omega⟩, ⟨x.1.val, by omega⟩)) ?_ ?_ ?_
  · rintro ⟨i, b⟩ _
    have := i.isLt
    cases b <;> refine mem_filter.mpr ⟨mem_univ _, ?_⟩ <;>
      simp only [Nat.dist, if_true, Bool.false_eq_true, if_false] <;> omega
  · rintro ⟨i, b⟩ _ ⟨j, b'⟩ _ h
    have := i.isLt
    have := j.isLt
    cases b <;> cases b' <;> simp [Fin.ext_iff] at h ⊢ <;> omega
  · rintro ⟨x, y⟩ h
    have h := (mem_filter.mp h).2
    have := x.isLt
    have := y.isLt
    simp only [Nat.dist] at h
    rcases lt_or_ge x.val y.val with hxy | hxy
    · exact ⟨(⟨x.val, by omega⟩, true), mem_univ _, by simp [Fin.ext_iff]; omega⟩
    · exact ⟨(⟨y.val, by omega⟩, false), mem_univ _, by simp [Fin.ext_iff]; omega⟩

lemma fib (k : ℕ) (g : ℕ → ℤ) (hk : g k = 0) :
    ∑ p : Fin k × Fin k, g (k - Nat.dist p.1.val p.2.val) = ∑ c ∈ range k, 2 * (c : ℤ) * g c := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (k + 1))
    (g := fun p : Fin k × Fin k => k - Nat.dist p.1.val p.2.val)
    (fun p _ => mem_range.mpr (by omega)), sum_range_succ]
  have hl : ∑ p : Fin k × Fin k with k - Nat.dist p.1.val p.2.val = k,
      g (k - Nat.dist p.1.val p.2.val) = 0 :=
    sum_eq_zero fun p hp => by rw [(mem_filter.mp hp).2, hk]
  rw [hl, add_zero]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.mp hc
  rw [sum_congr rfl (g := fun _ => g c) (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const,
    nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos c with rfl | h
  · rw [card_eq_zero.mpr]
    · simp
    · refine filter_eq_empty_iff.mpr fun p _ => ?_
      have := p.1.isLt
      have := p.2.isLt
      simp only [Nat.dist]; omega
  · rw [pairs k c h hc]; push_cast; ring

lemma near (k c : ℕ) (h : 2 * c < k) :
    ((univ.filter fun p : Fin k × Fin k => 2 * c + Nat.dist p.1.val p.2.val < k).card : ℤ) =
      (k : ℤ) ^ 2 - 2 * c * (2 * c + 1) := by
  classical
  have h1 := fib k (fun x => if x ≤ 2 * c then 1 else 0) (if_neg (by omega))
  have h2 : ∑ p : Fin k × Fin k, (if k - Nat.dist p.1.val p.2.val ≤ 2 * c then (1 : ℤ) else 0) =
      ((univ.filter fun p : Fin k × Fin k => ¬ 2 * c + Nat.dist p.1.val p.2.val < k).card : ℤ) := by
    rw [sum_boole]
    congr 2
    refine filter_congr fun p _ => ?_
    omega
  have h3 : ∀ N, 2 * c < N → ∑ x ∈ range N, 2 * (x : ℤ) * (if x ≤ 2 * c then 1 else 0) =
      2 * c * (2 * c + 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      have : ∀ M, M ≤ 2 * c + 1 → ∑ x ∈ range M, 2 * (x : ℤ) * (if x ≤ 2 * c then 1 else 0) =
          (M : ℤ) * (M - 1) := by
        intro M
        induction M with
        | zero => intro _; simp
        | succ M ih =>
          intro hM
          rw [sum_range_succ, ih (by omega), if_pos (by omega)]; push_cast; ring
      rw [Nat.succ_eq_add_one, this _ le_rfl]; push_cast; ring
    | succ N hN ih => rw [sum_range_succ, ih, if_neg (by omega)]; ring
  have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k × Fin k)))
    (fun p => 2 * c + Nat.dist p.1.val p.2.val < k)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h4
  rw [h2, h3 k h] at h1
  have h5 : ((univ.filter fun p : Fin k × Fin k => 2 * c + Nat.dist p.1.val p.2.val < k).card : ℤ) +
      ((univ.filter fun p : Fin k × Fin k => ¬ 2 * c + Nat.dist p.1.val p.2.val < k).card : ℤ) =
      (k : ℤ) * k := by exact_mod_cast h4
  rw [h1] at h5
  linear_combination h5

lemma quad (m : ℕ) : 3 * (a212689 (2 * m + 1) : ℤ) =
    (m + 1) * m * (6 * (m + 1) ^ 2 - 10 * (m + 1) + 5) := by
  classical
  set k := 2 * m + 1 with hk
  set g : ℕ → ℤ := fun c =>
    ((univ.filter fun p : Fin k × Fin k => 2 * c + Nat.dist p.1.val p.2.val < k).card : ℤ) with hg
  have h0 : ∀ c, k ≤ 2 * c → g c = 0 := by
    intro c hc
    rw [hg]
    simp only [Nat.cast_eq_zero, card_eq_zero]
    exact filter_eq_empty_iff.mpr fun p _ => by omega
  have h1 : (a212689 k : ℤ) = ∑ p : Fin k × Fin k, g (k - Nat.dist p.1.val p.2.val) := by
    rw [a212689, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [hg]
    simp only
    rw [← sum_boole]
    refine sum_congr rfl fun p _ => ?_
    have := w.isLt
    have := x.isLt
    have hd : Nat.dist w.val x.val < k := by simp only [Nat.dist]; omega
    refine if_congr ?_ rfl rfl
    omega
  rw [h1, fib k g (h0 k (by omega)), show k = (m + 1) + m by omega, sum_range_add]
  rw [sum_eq_zero (s := range m) (fun c _ => by rw [h0 _ (by omega), mul_zero]), add_zero]
  have h2 : ∀ N, N ≤ m + 1 → 3 * ∑ c ∈ range N, 2 * (c : ℤ) * g c =
      3 * (k : ℤ) ^ 2 * N * (N - 1) - 6 * N ^ 2 * (N - 1) ^ 2 - 2 * N * (N - 1) * (2 * N - 1) := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      rw [sum_range_succ, mul_add, ih (by omega), hg]
      simp only
      rw [near k N (by omega)]; push_cast; ring
  rw [h2 _ le_rfl, hk]; push_cast; ring

end OMA.P_oeis_a334279_c2

open OMA.S_oeis_a334279_c2 OMA.P_oeis_a334279_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a334279_c2.main := by
  intro n hn P hP
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := chrom _ P hP
  have hc : ∀ k, P.coeff k = ∑ j ∈ range (m + 2), ((m + 1).choose j : ℤ) * (d (2 * (m + 1) - j)).coeff k := by
    intro k
    conv_lhs => rw [h]
    rw [Polynomial.finsetSum_coeff]
    exact sum_congr rfl fun j _ => Polynomial.coeff_C_mul _
  have hc' : ∀ k, 2 * m ≤ k → P.coeff k = (d (2 * m + 2)).coeff k +
      (m + 1) * (d (2 * m + 1)).coeff k + ((m + 1).choose 2 : ℤ) * (d (2 * m)).coeff k := by
    intro k hk
    have e : P.coeff k = ∑ j ∈ range (m + 2 + 1), ((m + 1).choose j : ℤ) *
        (d (2 * (m + 1) - j)).coeff k := by
      rw [sum_range_succ, ← hc, Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [e, sum_range_succ', sum_range_succ', sum_range_succ', sum_eq_zero]
    · rw [show 2 * (m + 1) - 0 = 2 * m + 2 by omega, show 2 * (m + 1) - (0 + 1) = 2 * m + 1 by omega,
        show 2 * (m + 1) - (0 + 1 + 1) = 2 * m by omega]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add]
      push_cast; ring
    · intro j hj
      rcases Nat.lt_or_ge (m + 1) (j + 1 + 1 + 1) with h1 | h1
      · rw [Nat.choose_eq_zero_of_lt h1]; simp
      · rw [d_big _ _ (by omega), mul_zero]
  have hch : 2 * ((m + 1).choose 2 : ℤ) = (m + 1) * m := by
    have := Nat.triangle_succ m
    have h2 : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_cancel (by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd)
    rw [mul_comm]; exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, first, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [show 2 * (m + 1) - j = (2 * m + 1 - j) + 1 by omega, d_c1]
    have : (-1 : ℤ) ^ (2 * m + 1 - j) = -(-1) ^ j := by
      have h1 : (-1 : ℤ) ^ (2 * m + 1 - j) * (-1) ^ j = -1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega), pow_succ, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
      linear_combination (-1 : ℤ) ^ j * h1 - (-1 : ℤ) ^ (2 * m + 1 - j) * h2
    rw [this]; ring
  · rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      hc' _ le_rfl, d_top]
    have h1 := d_top2 (2 * m)
    have h2 := d_top1 (2 * m)
    have h3 := quad m
    push_cast at h1 h2
    have : 24 * ((d (2 * m + 2)).coeff (2 * m) + (m + 1) * (d (2 * m + 1)).coeff (2 * m) +
        ((m + 1).choose 2 : ℤ) * 1) = 24 * (a212689 (2 * m + 1) : ℤ) := by
      linear_combination h1 + 12 * (m + 1 : ℤ) * h2 + 12 * hch - 8 * h3
    exact mul_left_cancel₀ (by norm_num) this
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hc' _ (by omega), d_top, d_big (2 * m) _ (by omega)]
    have h2 := d_top1 (2 * m + 1)
    rw [Nat.add_sub_cancel, a046092]
    push_cast at h2 ⊢
    have : 2 * ((d (2 * m + 2)).coeff (2 * m + 1) + (m + 1) * 1 + ((m + 1).choose 2 : ℤ) * 0) =
        2 * (-(2 * m * (m + 1)) : ℤ) := by linear_combination h2
    exact mul_left_cancel₀ (by norm_num) this
