import OMAStatements.S_mo_179089_c2

/-!
# Proof sketch (mo-179089-c2)

Notation: `G` is a generalized inverse of `T` (`T G T = T`), `P = I - G T`, `N = A P`, so
`T P = 0`; `Λ = {w ≥ 0 : wᵀ N = 0}`, `W` its normalised minimal-support elements,
`C' = T C`, `K = {v : Tᵀ v ∈ cone(rows of A)}`.

* Farkas' lemma (theorem of alternatives): if `wᵀ c ≥ 0` for every `w ≥ 0` with `wᵀ N = 0`,
  then `N z ≤ c` has a solution. Proof by induction on the number of variables (Fourier–Motzkin
  elimination): each new row is a nonnegative combination of two old rows that cancels the first
  variable, so multipliers for the reduced system pull back to multipliers for the original one;
  a solution of the reduced system extends because every lower bound for the first variable is at
  most every upper bound. From it: `u ∈ cone(rows of B)` iff `uᵀ y ≤ 0` whenever `B y ≤ 0`.
* `W` generates `Λ` and is finite. Key step: if `u, w ∈ Λ`, `w ≠ 0`, `supp w ⊆ supp u`, and
  `t = min_{w_i > 0} u_i / w_i`, then `t > 0`, `u - t w ∈ Λ`, and `supp (u - t w)` is strictly
  smaller than `supp u`. A nonzero `u ∈ Λ` contains (in support) a nonzero element of `Λ` of
  least support size, which normalised lies in `W`; strong induction on `|supp u|` gives
  `u ∈ cone(W)`. Two elements of `W` with the same support are proportional by the key step and
  minimality, hence equal since both sum to `1`; so `W` injects into the finite set of supports.
* (1) If `y = T x` with `A x ≤ 0`, then `(I - T G) y = (T - T G T) x = 0` and, for `w ∈ Λ`,
  `wᵀ A G y = wᵀ A x - wᵀ N x = wᵀ A x ≤ 0`. Conversely, if `(I - T G) y = 0` and
  `wᵀ A G y ≤ 0` on `W`, hence on `Λ = cone(W)`, Farkas gives `z` with `N z ≤ -A G y`; then
  `x = G y + P z` has `A x = A G y + N z ≤ 0` and `T x = T G y = y`. `R' = T R` is immediate
  from `C = {R z : z ≥ 0}`.
* (2) `v ∈ K` iff `vᵀ y ≤ 0` on `C'` (Farkas for `A`). By (1), `C'` is cut out by the rows
  `wᵀ A G` and `±(I - T G)_k`, which are all in `K`; so `C' = {y : vᵀ y ≤ 0 for all v ∈ K}`.
  If `{B y ≤ 0} = C'` then by Farkas for `B`, `cone(rows of B) = K`; conversely if
  `cone(rows of B) = K` then `{B y ≤ 0} = {y : vᵀ y ≤ 0 on K} = C'`.
* (3) If `A G y ≤ 0` and `(I - T G) y = 0`, then `x = G y` has `A x ≤ 0` and `T x = y`. The
  description is exact iff `A G T x ≤ 0` for every `x ∈ C`.

Prior work: the projection-cone method (S. N. Chernikov 1965, https://mathnet.ru/eng/zvmmf7605;
E. Balas and W. Pulleyblank 1983, https://doi.org/10.1002/net.3230130405; E. Balas 2005,
https://doi.org/10.1007/s10479-005-3969-1) and Fourier–Motzkin elimination, which the
asker and tmyklebu mention in the comments on the question.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open Matrix

namespace OMA_mo_179089_c2_aux

open OMA.S_mo_179089_c2

open Matrix



lemma dot_nonpos_of_nonneg_of_nonpos {ι : Type*} [Fintype ι] {w v : ι → ℝ} (hw : 0 ≤ w)
    (hv : v ≤ 0) : w ⬝ᵥ v ≤ 0 :=
  Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hv i)

lemma exists_between_finite {α β : Type*} [Finite α] [Finite β] (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a b, f a ≤ g b) : ∃ t, (∀ a, f a ≤ t) ∧ ∀ b, t ≤ g b := by
  rcases isEmpty_or_nonempty α with hα | hα
  · obtain ⟨M, hM⟩ := Finite.exists_ge g
    exact ⟨M, fun a => (hα.false a).elim, hM⟩
  · have := Fintype.ofFinite α
    exact ⟨Finset.univ.sup' Finset.univ_nonempty f, fun a => Finset.le_sup' f (Finset.mem_univ a),
      fun b => Finset.sup'_le _ _ fun a _ => h a b⟩

/-- Farkas' lemma (theorem of alternatives), proved by Fourier–Motzkin elimination. -/
theorem farkas : ∀ (m : ℕ) {ι : Type} [Fintype ι] (N : Matrix ι (Fin m) ℝ) (c : ι → ℝ),
    (∀ w : ι → ℝ, 0 ≤ w → w ᵥ* N = 0 → 0 ≤ w ⬝ᵥ c) → ∃ z : Fin m → ℝ, N *ᵥ z ≤ c
  | 0, ι, _, N, c, h => by
    classical
    refine ⟨0, fun i => ?_⟩
    have := h (Pi.single i 1) (Pi.single_nonneg.2 zero_le_one) (by ext j; exact j.elim0)
    simpa [single_dotProduct] using this
  | m + 1, ι, _, N, c, h => by
    classical
    let a : ι → ℝ := fun i => N i 0
    let κ := {i // a i = 0} ⊕ ({i // 0 < a i} × {j // a j < 0})
    let U : Matrix κ ι ℝ := fun k => match k with
      | Sum.inl i => Pi.single i.1 1
      | Sum.inr (i, j) => (-a j.1) • Pi.single i.1 1 + (a i.1) • Pi.single j.1 1
    have hUnn : ∀ k l, 0 ≤ U k l := by
      rintro (i | ⟨i, j⟩) l
      · simp only [U, Pi.single_apply]
        split_ifs <;> norm_num
      · have hi := i.2
        have hj := j.2
        simp only [U, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> nlinarith
    have hUN : ∀ k t, (U * N) k t = match k with
        | Sum.inl i => N i.1 t
        | Sum.inr (i, j) => -a j.1 * N i.1 t + a i.1 * N j.1 t := by
      rintro (i | ⟨i, j⟩) t
      · rw [Matrix.mul_apply]; simp [U, Pi.single_apply]
      · rw [Matrix.mul_apply]
        simp [U, Pi.single_apply, add_mul, Finset.sum_add_distrib, mul_assoc]
    have hUc : ∀ k, (U *ᵥ c) k = match k with
        | Sum.inl i => c i.1
        | Sum.inr (i, j) => -a j.1 * c i.1 + a i.1 * c j.1 := by
      rintro (i | ⟨i, j⟩)
      · simp [U, Matrix.mulVec, dotProduct, Pi.single_apply]
      · simp [U, Matrix.mulVec, dotProduct, Pi.single_apply, add_mul, Finset.sum_add_distrib,
          mul_assoc]
    have hUN0 : ∀ k, (U * N) k 0 = 0 := by
      rintro (i | ⟨i, j⟩)
      · rw [hUN]; exact i.2
      · rw [hUN]; simp only [a]; ring
    let N' : Matrix κ (Fin m) ℝ := fun k t => (U * N) k t.succ
    obtain ⟨z', hz'⟩ := farkas m N' (U *ᵥ c) (by
      intro w' hw' hw'N
      have hw : 0 ≤ w' ᵥ* U := fun l =>
        Finset.sum_nonneg fun k _ => mul_nonneg (hw' k) (hUnn k l)
      have hwN : (w' ᵥ* U) ᵥ* N = 0 := by
        rw [vecMul_vecMul]
        ext t
        refine Fin.cases ?_ (fun s => ?_) t
        · simp [vecMul, dotProduct, hUN0]
        · have := congrFun hw'N s
          simpa [vecMul, dotProduct, N'] using this
      have := h _ hw hwN
      rwa [← dotProduct_mulVec] at this)
    let s : ι → ℝ := fun i => c i - ∑ t, N i t.succ * z' t
    have hs0 : ∀ i, a i = 0 → 0 ≤ s i := by
      intro i hi
      have := hz' (Sum.inl ⟨i, hi⟩)
      rw [hUc] at this
      simp only [mulVec, dotProduct, N', hUN] at this
      simp only [s]; linarith
    have hs2 : ∀ i j, 0 < a i → a j < 0 → 0 ≤ -a j * s i + a i * s j := by
      intro i j hi hj
      have := hz' (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
      rw [hUc] at this
      simp only [mulVec, dotProduct, N', hUN, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum] at this
      simp only [s]; linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between_finite
      (fun j : {j // a j < 0} => s j.1 / a j.1) (fun i : {i // 0 < a i} => s i.1 / a i.1)
      (by
        rintro ⟨j, hj⟩ ⟨i, hi⟩
        have h2 := hs2 i j hi hj
        show s j / a j ≤ s i / a i
        rw [← neg_div_neg_eq (s j), div_le_div_iff₀ (neg_pos.2 hj) hi]
        nlinarith)
    refine ⟨Fin.cons t z', fun i => ?_⟩
    have key : (N *ᵥ Fin.cons t z') i = a i * t + (c i - s i) := by
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, s, a]
      ring
    rw [key]
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have := ht1 ⟨i, hi⟩
      simp only at this
      rw [div_le_iff_of_neg hi] at this
      linarith
    · rw [hi]; linarith [hs0 i hi]
    · have := ht2 ⟨i, hi⟩
      simp only at this
      rw [le_div_iff₀ hi] at this
      linarith



lemma hull_range_iff {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ PointedCone.hull ℝ (Set.range B) ↔ ∃ c : Fin r → ℝ, 0 ≤ c ∧ c ᵥ* B = v := by
  change v ∈ Submodule.span {c : ℝ // 0 ≤ c} (Set.range (fun i => B i)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => (c i : ℝ), fun i => (c i).2, ?_⟩
    rw [vecMul_eq_sum, ← hc]
    rfl
  · rintro ⟨c, hc0, hc⟩
    refine ⟨fun i => ⟨c i, hc0 i⟩, ?_⟩
    rw [← hc, vecMul_eq_sum]
    rfl

lemma mem_cone_of_valid {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℝ) (u : Fin m → ℝ)
    (h : ∀ x, A *ᵥ x ≤ 0 → u ⬝ᵥ x ≤ 0) : ∃ c : Fin k → ℝ, 0 ≤ c ∧ c ᵥ* A = u := by
  obtain ⟨c, hc⟩ := farkas k (ι := Fin k ⊕ (Fin m ⊕ Fin m))
    (Matrix.fromRows (-1) (Matrix.fromRows Aᵀ (-Aᵀ))) (Sum.elim 0 (Sum.elim u (-u))) (by
      intro w hw hwN
      have hw_eq : w = Sum.elim (w ∘ Sum.inl) (Sum.elim (w ∘ Sum.inr ∘ Sum.inl)
          (w ∘ Sum.inr ∘ Sum.inr)) := by
        funext x; rcases x with i | i | i <;> rfl
      rw [hw_eq, sumElim_vecMul_fromRows, sumElim_vecMul_fromRows, vecMul_neg, vecMul_neg,
        vecMul_one, vecMul_transpose, vecMul_transpose] at hwN
      have hA : A *ᵥ (w ∘ Sum.inr ∘ Sum.inr - w ∘ Sum.inr ∘ Sum.inl) ≤ 0 := by
        rw [mulVec_sub]
        intro i
        have h1 := congrFun hwN i
        have h2 := hw (Sum.inl i)
        simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, Pi.zero_apply,
          Pi.sub_apply] at h1 h2 ⊢
        linarith
      have h3 := h _ hA
      rw [hw_eq, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
      simp only [dotProduct_sub, dotProduct_zero, dotProduct_neg] at h3 ⊢
      rw [dotProduct_comm u, dotProduct_comm u] at h3
      linarith)
  refine ⟨c, fun i => ?_, ?_⟩
  · have := hc (Sum.inl i)
    simp only [fromRows_mulVec, Sum.elim_inl, neg_mulVec, one_mulVec, Pi.neg_apply,
      Pi.zero_apply] at this
    show (0 : ℝ) ≤ c i
    linarith
  · ext j
    have h1 := hc (Sum.inr (Sum.inl j))
    have h2 := hc (Sum.inr (Sum.inr j))
    simp only [fromRows_mulVec, Sum.elim_inr, Sum.elim_inl, neg_mulVec, mulVec_transpose,
      Pi.neg_apply] at h1 h2
    linarith

lemma mem_hull_iff_valid {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ∈ PointedCone.hull ℝ (Set.range B) ↔ ∀ y, B *ᵥ y ≤ 0 → v ⬝ᵥ y ≤ 0 := by
  rw [hull_range_iff]
  constructor
  · rintro ⟨c, hc0, rfl⟩ y hy
    rw [← dotProduct_mulVec]
    exact dot_nonpos_of_nonneg_of_nonpos hc0 hy
  · exact mem_cone_of_valid B v

/-- The cone `{w ≥ 0 : wᵀ N = 0}`. -/
def L {p m : ℕ} (N : Matrix (Fin p) (Fin m) ℝ) : Set (Fin p → ℝ) := {w | 0 ≤ w ∧ w ᵥ* N = 0}

/-- Normalised minimal-support elements of `L N`. -/
def E {p m : ℕ} (N : Matrix (Fin p) (Fin m) ℝ) : Set (Fin p → ℝ) :=
  {w | w ∈ L N ∧ ∑ i, w i = 1 ∧
    ∀ u ∈ L N, u ≠ 0 → Function.support u ⊆ Function.support w →
      Function.support u = Function.support w}

lemma reduce {p m : ℕ} {N : Matrix (Fin p) (Fin m) ℝ} {u w : Fin p → ℝ} (hu : u ∈ L N)
    (hw : w ∈ L N) (hw0 : w ≠ 0) (hsub : Function.support w ⊆ Function.support u) :
    ∃ t : ℝ, 0 < t ∧ u - t • w ∈ L N ∧ Function.support (u - t • w) ⊆ Function.support u ∧
      ∃ i ∈ Function.support u, (u - t • w) i = 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  have hS : (Finset.univ.filter fun i => w i ≠ 0).Nonempty := ⟨j, by simpa using hj⟩
  obtain ⟨i₀, hi₀S, hmin⟩ := (Finset.univ.filter fun i => w i ≠ 0).exists_min_image
    (fun i => u i / w i) hS
  have hwi₀ : w i₀ ≠ 0 := (Finset.mem_filter.1 hi₀S).2
  have hwi₀pos : 0 < w i₀ := lt_of_le_of_ne (hw.1 i₀) (Ne.symm hwi₀)
  have hui₀ : u i₀ ≠ 0 := hsub hwi₀
  have hui₀pos : 0 < u i₀ := lt_of_le_of_ne (hu.1 i₀) (Ne.symm hui₀)
  refine ⟨u i₀ / w i₀, div_pos hui₀pos hwi₀pos, ⟨fun i => ?_, ?_⟩, fun i hi => ?_, i₀, hui₀, ?_⟩
  · show (0 : ℝ) ≤ u i - u i₀ / w i₀ * w i
    by_cases hwi : w i = 0
    · rw [hwi, mul_zero, sub_zero]; exact hu.1 i
    · have hwipos : 0 < w i := lt_of_le_of_ne (hw.1 i) (Ne.symm hwi)
      have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwi⟩)
      rw [le_div_iff₀ hwipos] at this
      linarith
  · rw [sub_vecMul, smul_vecMul, hu.2, hw.2, smul_zero, sub_zero]
  · by_contra hui
    have hwi : w i = 0 := by
      by_contra hwi
      exact hui (hsub hwi)
    apply hi
    simp [Function.notMem_support.1 hui, hwi]
  · simp [div_mul_cancel₀ _ hwi₀]

lemma exists_extreme {p m : ℕ} {N : Matrix (Fin p) (Fin m) ℝ} {u : Fin p → ℝ} (hu : u ∈ L N)
    (hu0 : u ≠ 0) : ∃ w ∈ E N, Function.support w ⊆ Function.support u := by
  classical
  have hex : ∃ n, ∃ v : Fin p → ℝ, v ∈ L N ∧ v ≠ 0 ∧ Function.support v ⊆ Function.support u ∧
      (Function.support v).ncard = n := ⟨_, u, hu, hu0, subset_rfl, rfl⟩
  obtain ⟨v, hvL, hv0, hvsub, hvcard⟩ := Nat.find_spec hex
  have hmin : ∀ v' ∈ L N, v' ≠ 0 → Function.support v' ⊆ Function.support v →
      Function.support v' = Function.support v := by
    intro v' hv'L hv'0 hv'sub
    have h1 : Nat.find hex ≤ (Function.support v').ncard :=
      Nat.find_min' hex ⟨v', hv'L, hv'0, hv'sub.trans hvsub, rfl⟩
    exact Set.eq_of_subset_of_ncard_le hv'sub (by omega) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hσ : 0 < ∑ i, v i :=
    Finset.sum_pos' (fun i _ => hvL.1 i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hvL.1 j) (Ne.symm hj)⟩
  have hsupp : Function.support ((∑ i, v i)⁻¹ • v) = Function.support v :=
    Function.support_const_smul_of_ne_zero _ _ (inv_ne_zero hσ.ne')
  refine ⟨(∑ i, v i)⁻¹ • v, ⟨⟨smul_nonneg (inv_nonneg.2 hσ.le) hvL.1, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [smul_vecMul, hvL.2, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hσ.ne'
  · intro u' hu'L hu'0 hu'sub
    rw [hsupp] at hu'sub ⊢
    exact hmin u' hu'L hu'0 hu'sub
  · rw [hsupp]; exact hvsub

lemma E_subset_L {p m : ℕ} {N : Matrix (Fin p) (Fin m) ℝ} {w : Fin p → ℝ} (hw : w ∈ E N) :
    w ∈ L N := hw.1

lemma E_ne_zero {p m : ℕ} {N : Matrix (Fin p) (Fin m) ℝ} {w : Fin p → ℝ} (hw : w ∈ E N) :
    w ≠ 0 := by
  rintro rfl
  have := hw.2.1
  simp at this

lemma L_subset_hull {p m : ℕ} {N : Matrix (Fin p) (Fin m) ℝ} :
    ∀ u ∈ L N, u ∈ PointedCone.hull ℝ (E N) := by
  intro u hu
  induction h : (Function.support u).ncard using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu0 : u = 0
    · rw [hu0]; exact Submodule.zero_mem _
    obtain ⟨w, hwE, hwsub⟩ := exists_extreme hu hu0
    obtain ⟨t, ht, hdL, hdsub, i₀, hi₀, hdi₀⟩ := reduce hu (E_subset_L hwE) (E_ne_zero hwE) hwsub
    have hlt : (Function.support (u - t • w)).ncard < n := by
      rw [← h]
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      exact (Set.ssubset_iff_of_subset hdsub).2 ⟨i₀, hi₀, fun hh => hh hdi₀⟩
    have h1 := ih _ hlt (u - t • w) hdL rfl
    have h2 : t • w ∈ PointedCone.hull ℝ (E N) :=
      PointedCone.smul_mem _ ht.le (PointedCone.subset_hull hwE)
    have := Submodule.add_mem _ h1 h2
    simpa using this

lemma E_finite {p m : ℕ} {N : Matrix (Fin p) (Fin m) ℝ} : (E N).Finite := by
  refine Set.Finite.of_finite_image (f := Function.support) (Set.toFinite _) ?_
  intro w hw w' hw' heq
  obtain ⟨t, ht, hdL, hdsub, i₀, hi₀, hdi₀⟩ :=
    reduce (E_subset_L hw') (E_subset_L hw) (E_ne_zero hw) (le_of_eq heq)
  have hd0 : w' - t • w = 0 := by
    by_contra hd0
    have := hw'.2.2 _ hdL hd0 hdsub
    rw [← this] at hi₀
    exact hi₀ hdi₀
  have hw'eq : w' = t • w := sub_eq_zero.1 hd0
  have hsum := hw'.2.1
  rw [hw'eq] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw.2.1, mul_one] at hsum
  rw [hw'eq, hsum, one_smul]

lemma dot_nonpos_of_mem_hull {p : ℕ} {S : Set (Fin p → ℝ)} {x : Fin p → ℝ}
    (hS : ∀ w ∈ S, w ⬝ᵥ x ≤ 0) {w : Fin p → ℝ} (hw : w ∈ PointedCone.hull ℝ S) :
    w ⬝ᵥ x ≤ 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact hS w hw
  | zero => simp
  | add u v _ _ hu hv => rw [add_dotProduct]; exact add_nonpos hu hv
  | smul a u _ hu =>
    rw [← Nonneg.coe_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos a.2 hu

lemma TG_mulVec {n m : ℕ} {T : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin n → ℝ} (h : (1 - T * G) *ᵥ y = 0) : (T * G) *ᵥ y = y := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

lemma image_sub {p m n : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : T * G * T = T) {y : Fin n → ℝ}
    (hy : y ∈ imageCone A T) :
    (1 - T * G) *ᵥ y = 0 ∧ ∀ w ∈ L (A * (1 - G * T)), w ⬝ᵥ ((A * G) *ᵥ y) ≤ 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine ⟨?_, fun w hw => ?_⟩
  · rw [mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hG, sub_self, zero_mulVec]
  · have hAGT : A * G * T = A - A * (1 - G * T) := by
      rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel, Matrix.mul_assoc]
    rw [mulVec_mulVec, hAGT, sub_mulVec, dotProduct_sub, dotProduct_mulVec w (A * (1 - G * T)),
      hw.2, zero_dotProduct, sub_zero]
    exact dot_nonpos_of_nonneg_of_nonpos hw.1 hx

lemma sub_image {p m n : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : T * G * T = T) {y : Fin n → ℝ}
    (h1 : (1 - T * G) *ᵥ y = 0) (h2 : ∀ w ∈ L (A * (1 - G * T)), w ⬝ᵥ ((A * G) *ᵥ y) ≤ 0) :
    y ∈ imageCone A T := by
  obtain ⟨z, hz⟩ := farkas m (A * (1 - G * T)) (-((A * G) *ᵥ y)) (by
    intro w hw hwN
    rw [dotProduct_neg, neg_nonneg]
    exact h2 w ⟨hw, hwN⟩)
  refine ⟨G *ᵥ y + (1 - G * T) *ᵥ z, ?_, ?_⟩
  · rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
    intro i
    have := hz i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at this ⊢
    linarith
  · rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, TG_mulVec h1, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hG, sub_self, zero_mulVec, add_zero]

lemma part1 {p m n : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : T * G * T = T) (y : Fin n → ℝ) :
    y ∈ imageCone A T ↔ ((1 - T * G) *ᵥ y = 0 ∧
      ∀ w ∈ E (A * (1 - G * T)), w ⬝ᵥ ((A * G) *ᵥ y) ≤ 0) := by
  constructor
  · intro hy
    obtain ⟨h1, h2⟩ := image_sub hG hy
    exact ⟨h1, fun w hw => h2 w (E_subset_L hw)⟩
  · rintro ⟨h1, h2⟩
    exact sub_image hG h1 fun w hw => dot_nonpos_of_mem_hull h2 (L_subset_hull w hw)

lemma part1c {p m n q : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {R : Matrix (Fin m) (Fin q) ℝ}
    {T : Matrix (Fin n) (Fin m) ℝ}
    (hDD : ∀ x : Fin m → ℝ, A *ᵥ x ≤ 0 ↔ ∃ z : Fin q → ℝ, 0 ≤ z ∧ R *ᵥ z = x)
    (y : Fin n → ℝ) : y ∈ imageCone A T ↔ ∃ z : Fin q → ℝ, 0 ≤ z ∧ (T * R) *ᵥ z = y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (hDD x).1 hx
    exact ⟨z, hz, by rw [mulVec_mulVec]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨R *ᵥ z, (hDD _).2 ⟨z, hz, rfl⟩, by rw [mulVec_mulVec]⟩

lemma polar {p m n : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    (v : Fin n → ℝ) :
    v ᵥ* T ∈ PointedCone.hull ℝ (Set.range A) ↔ ∀ y ∈ imageCone A T, v ⬝ᵥ y ≤ 0 := by
  rw [mem_hull_iff_valid]
  constructor
  · rintro h y ⟨x, hx, rfl⟩
    rw [dotProduct_mulVec]
    exact h x hx
  · intro h x hx
    rw [← dotProduct_mulVec]
    exact h _ ⟨x, hx, rfl⟩

lemma bipolar {p m n : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : T * G * T = T) (y : Fin n → ℝ) :
    y ∈ imageCone A T ↔ ∀ v, v ᵥ* T ∈ PointedCone.hull ℝ (Set.range A) → v ⬝ᵥ y ≤ 0 := by
  constructor
  · intro hy v hv
    exact (polar v).1 hv y hy
  · intro h
    refine sub_image hG ?_ fun w hw => ?_
    · ext k
      set M : Matrix (Fin n) (Fin n) ℝ := 1 - T * G with hM
      have hr : ∀ y' ∈ imageCone A T, M k ⬝ᵥ y' = 0 := fun y' hy' =>
        congrFun (image_sub hG hy').1 k
      have h1 := h _ ((polar _).2 fun y' hy' => (hr y' hy').le)
      have h2 := h _ ((polar (-(M k))).2 fun y' hy' => by
        rw [neg_dotProduct, hr y' hy', neg_zero])
      rw [neg_dotProduct] at h2
      show M k ⬝ᵥ y = 0
      linarith
    · have := h (w ᵥ* (A * G)) ((polar _).2 fun y' hy' => by
        rw [← dotProduct_mulVec]
        exact (image_sub hG hy').2 w hw)
      rwa [← dotProduct_mulVec] at this

lemma part2 {p m n r : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : T * G * T = T) (B : Matrix (Fin r) (Fin n) ℝ) :
    (∀ y : Fin n → ℝ, B *ᵥ y ≤ 0 ↔ y ∈ imageCone A T) ↔
      ∀ v : Fin n → ℝ, v ∈ PointedCone.hull ℝ (Set.range B) ↔
        v ᵥ* T ∈ PointedCone.hull ℝ (Set.range A) := by
  constructor
  · intro hB v
    rw [mem_hull_iff_valid, polar]
    exact ⟨fun h y hy => h y ((hB y).2 hy), fun h y hy => h y ((hB y).1 hy)⟩
  · intro hK y
    rw [bipolar hG]
    constructor
    · intro hy v hv
      exact (mem_hull_iff_valid B v).1 ((hK v).2 hv) y hy
    · intro h k
      exact h (B k) ((hK _).1 (PointedCone.subset_hull ⟨k, rfl⟩))

lemma part3 {p m n : ℕ} {A : Matrix (Fin p) (Fin m) ℝ} {T : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : T * G * T = T) :
    (∀ y : Fin n → ℝ, (A * G) *ᵥ y ≤ 0 → (1 - T * G) *ᵥ y = 0 → y ∈ imageCone A T) ∧
      ((∀ y : Fin n → ℝ, y ∈ imageCone A T ↔ ((A * G) *ᵥ y ≤ 0 ∧ (1 - T * G) *ᵥ y = 0)) ↔
        ∀ x : Fin m → ℝ, A *ᵥ x ≤ 0 → A *ᵥ ((G * T) *ᵥ x) ≤ 0) := by
  have h3a : ∀ y : Fin n → ℝ, (A * G) *ᵥ y ≤ 0 → (1 - T * G) *ᵥ y = 0 →
      y ∈ imageCone A T := fun y h1 h2 =>
    ⟨G *ᵥ y, by rwa [mulVec_mulVec], by rw [mulVec_mulVec, TG_mulVec h2]⟩
  refine ⟨h3a, ⟨fun h x hx => ?_, fun h y => ⟨fun hy => ?_, fun hy => h3a y hy.1 hy.2⟩⟩⟩
  · have := ((h (T *ᵥ x)).1 ⟨x, hx, rfl⟩).1
    rw [mulVec_mulVec] at this
    rw [mulVec_mulVec, ← Matrix.mul_assoc]
    exact this
  · obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨?_, (image_sub hG ⟨x, hx, rfl⟩).1⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec]
    exact h x hx

end OMA_mo_179089_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_179089_c2.main := by
  intro p m n q A R T G hDD hG
  exact ⟨⟨OMA_mo_179089_c2_aux.E_finite, fun w hw => OMA_mo_179089_c2_aux.L_subset_hull w hw,
    OMA_mo_179089_c2_aux.part1 hG, OMA_mo_179089_c2_aux.part1c hDD⟩,
    fun _ B => OMA_mo_179089_c2_aux.part2 hG B, OMA_mo_179089_c2_aux.part3 hG⟩
