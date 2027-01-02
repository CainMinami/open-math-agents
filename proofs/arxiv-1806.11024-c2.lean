import OMAStatements.S_arxiv_1806_11024_c2
import Mathlib

namespace P1806_11024
open OMA.S_arxiv_1806_11024_c2 MvPolynomial

variable {k : Type} [Field k] (p : ℕ)

lemma sig0 : sig k (X 0) = X 0 + X 1 := by simp [sig]
lemma sig1 : sig k (X 1) = X 1 + X 2 := by simp [sig]
lemma sig2 : sig k (X 2) = X 2 := by simp [sig]

lemma iter0 (m : ℕ) : (sig k)^[m] (X 0) = X 0 + (m : MvPolynomial (Fin 3) k) * X 1
    + ((m.choose 2 : ℕ) : MvPolynomial (Fin 3) k) * X 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [map_add, map_mul, map_natCast, sig0, sig1, sig2]
    rw [Nat.choose_succ_succ' m 1]
    push_cast
    simp; ring

lemma iter1 (m : ℕ) : (sig k)^[m] (X 1) = X 1 + (m : MvPolynomial (Fin 3) k) * X 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [map_add, map_mul, map_natCast, sig1, sig2]
    push_cast; ring

lemma iter2 (m : ℕ) : (sig k)^[m] (X 2) = X 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, sig2]

/-- `σ` has order dividing `p`. -/
lemma sig_order [Fact p.Prime] (hp : p ≠ 2) [CharP k p] (f : MvPolynomial (Fin 3) k) : (sig k)^[p] f = f := by
  have hc : ((p : ℕ) : MvPolynomial (Fin 3) k) = 0 := CharP.cast_eq_zero _ p
  have hpr : p.Prime := Fact.out
  have hc2 : ((p.choose 2 : ℕ) : MvPolynomial (Fin 3) k) = 0 := by
    have h2 := hpr.two_le
    obtain ⟨t, ht⟩ := hpr.dvd_choose_self two_ne_zero (lt_of_le_of_ne h2 (Ne.symm hp))
    rw [ht]; push_cast; rw [hc, zero_mul]
  have h1 : (sig k) ^ p = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.coe_pow, AlgHom.id_apply]
    fin_cases i
    · show (sig k)^[p] (X 0) = X 0
      rw [iter0, hc, hc2]; ring
    · show (sig k)^[p] (X 1) = X 1
      rw [iter1, hc]; ring
    · exact iter2 p
  rw [← AlgHom.coe_pow, h1, AlgHom.id_apply]

/-- `Δ^p = 0`. -/
lemma delta_order [Fact p.Prime] (hp : p ≠ 2) [CharP k p] (f : MvPolynomial (Fin 3) k) :
    (fun h => sig k h - h)^[p] f = 0 := by
  let s : Module.End k (MvPolynomial (Fin 3) k) := (sig k).toLinearMap
  have hch : CharP (Module.End k (MvPolynomial (Fin 3) k)) p := by
    refine Module.charP_end ⟨1, ?_⟩
    ext r
    rw [Ideal.mem_torsionOf_iff]
    simp
  have h1 : (s - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute _ (Commute.one_right s), one_pow, sub_eq_zero]
    apply LinearMap.ext
    intro f
    rw [Module.End.pow_apply]
    exact sig_order p hp f
  have h2 := congrArg (fun L : Module.End k (MvPolynomial (Fin 3) k) => L f) h1
  simp only [Module.End.pow_apply, LinearMap.zero_apply] at h2
  exact h2

lemma param_inv [Fact p.Prime] (hp : p ≠ 2) [CharP k p] (i : Fin 3) : sig k (param k p i) = param k p i := by
  fin_cases i
  · simp [param, sig2]
  · simp only [param, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, map_pow, sig0, sig1,
      sig2, map_ofNat]
    ring
  · show sig k (∏ i ∈ Finset.range p, (sig k)^[i] (X 0)) = ∏ i ∈ Finset.range p, (sig k)^[i] (X 0)
    rw [map_prod]
    simp only [← Function.iterate_succ_apply' (sig k)]
    have h1 := Finset.prod_range_succ' (fun i => (sig k)^[i] (X 0 : MvPolynomial (Fin 3) k)) p
    have h2 := Finset.prod_range_succ (fun i => (sig k)^[i] (X 0 : MvPolynomial (Fin 3) k)) p
    rw [h2, sig_order p hp] at h1
    have hX : (X 0 : MvPolynomial (Fin 3) k) ≠ 0 := X_ne_zero 0
    exact (mul_right_cancel₀ hX h1).symm

lemma A_inv [Fact p.Prime] (hp : p ≠ 2) [CharP k p] (a : MvPolynomial (Fin 3) k) (ha : a ∈ A k p) :
    sig k a = a := by
  unfold A at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i, rfl⟩ := ha; exact param_inv p hp i
  | algebraMap r => exact AlgHom.commutes _ r
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

/-! ### The basis of `k[V]` over `k` adapted to the parameters -/

/-- The element with weight data `(i, j, l)`. -/
noncomputable def E (k : Type) [Field k] (p : ℕ) (m : ℕ × ℕ × ℕ) : MvPolynomial (Fin 3) k :=
  param k p 0 ^ m.2.2 * param k p 1 ^ (m.2.1 / 2) * param k p 2 ^ (m.1 / p) * (X 0 ^ (m.1 % p) * X 1 ^ (m.2.1 % 2))

def deg3 (m : ℕ × ℕ × ℕ) : ℕ := m.1 + m.2.1 + m.2.2

noncomputable def S (k : Type) [Field k] (p N : ℕ) : Submodule k (MvPolynomial (Fin 3) k) :=
  Submodule.span k (E k p '' {m | deg3 m ≤ N})

lemma S_mono {N M : ℕ} (h : N ≤ M) : S k p N ≤ S k p M :=
  Submodule.span_mono (Set.image_mono fun _ hm => le_trans hm h)

lemma S_mul {N d : ℕ} (a : MvPolynomial (Fin 3) k) (g : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hg : ∀ m, a * E k p m = E k p (g m)) (hd : ∀ m, deg3 (g m) = deg3 m + d)
    {f : MvPolynomial (Fin 3) k} (hf : f ∈ S k p N) : a * f ∈ S k p (N + d) := by
  unfold S at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, rfl⟩ := hf
    rw [hg]
    exact Submodule.subset_span ⟨g m, by
      show deg3 (g m) ≤ N + d
      have : deg3 m ≤ N := hm
      rw [hd]; omega, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf

lemma S0 {N : ℕ} {f : MvPolynomial (Fin 3) k} (hf : f ∈ S k p N) : param k p 0 * f ∈ S k p (N + 1) :=
  S_mul p _ (fun m => (m.1, m.2.1, m.2.2 + 1)) (fun m => by simp only [E, pow_succ]; ring)
    (fun m => by simp only [deg3]; omega) hf

lemma S1 {N : ℕ} {f : MvPolynomial (Fin 3) k} (hf : f ∈ S k p N) : param k p 1 * f ∈ S k p (N + 2) :=
  S_mul p _ (fun m => (m.1, m.2.1 + 2, m.2.2)) (fun m => by
    simp only [E, Nat.add_mod_right, Nat.add_div_right _ (by norm_num : 0 < 2), Nat.succ_eq_add_one, pow_succ]; ring)
    (fun m => by simp only [deg3]; omega) hf

lemma S2 (hp : 0 < p) {N : ℕ} {f : MvPolynomial (Fin 3) k} (hf : f ∈ S k p N) :
    param k p 2 * f ∈ S k p (N + p) :=
  S_mul p _ (fun m => (m.1 + p, m.2.1, m.2.2)) (fun m => by
    simp only [E, Nat.add_mod_right, Nat.add_div_right _ hp, Nat.succ_eq_add_one, pow_succ]; ring)
    (fun m => by simp only [deg3]; omega) hf

/-- Homogeneous combinations of degree `r` of monomials with `x1`-degree below `r`. -/
noncomputable def T (k : Type) [Field k] (r : ℕ) : Submodule k (MvPolynomial (Fin 3) k) :=
  Submodule.span k {f | ∃ a b c : ℕ, a < r ∧ a + b + c = r ∧ f = X 0 ^ a * X 1 ^ b * X 2 ^ c}

lemma T_mul (r : ℕ) (i : Fin 3) {f : MvPolynomial (Fin 3) k} (hf : f ∈ T k r) : f * X i ∈ T k (r + 1) := by
  unfold T at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, c, ha, hs, rfl⟩ := hf
    fin_cases i
    · exact Submodule.subset_span ⟨a + 1, b, c, by omega, by omega, by
        show X 0 ^ a * X 1 ^ b * X 2 ^ c * X 0 = _
        ring⟩
    · exact Submodule.subset_span ⟨a, b + 1, c, by omega, by omega, by
        show X 0 ^ a * X 1 ^ b * X 2 ^ c * X 1 = _
        ring⟩
    · exact Submodule.subset_span ⟨a, b, c + 1, by omega, by omega, by
        show X 0 ^ a * X 1 ^ b * X 2 ^ c * X 2 = _
        ring⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf

lemma natCast_mul_mem (U : Submodule k (MvPolynomial (Fin 3) k)) (n : ℕ) {f : MvPolynomial (Fin 3) k}
    (hf : f ∈ U) : (n : MvPolynomial (Fin 3) k) * f ∈ U := by
  rw [← nsmul_eq_mul]; exact U.nsmul_mem hf n

lemma norm_lead (r : ℕ) : (∏ i ∈ Finset.range r, (sig k)^[i] (X 0)) - X 0 ^ r ∈ T k r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    set N := ∏ i ∈ Finset.range r, (sig k)^[i] (X 0 : MvPolynomial (Fin 3) k)
    have e : N * (sig k)^[r] (X 0) - X 0 ^ (r + 1) = (N - X 0 ^ r) * X 0
        + (r : MvPolynomial (Fin 3) k) * ((N - X 0 ^ r) * X 1)
        + ((r.choose 2 : ℕ) : MvPolynomial (Fin 3) k) * ((N - X 0 ^ r) * X 2)
        + (r : MvPolynomial (Fin 3) k) * (X 0 ^ r * X 1)
        + ((r.choose 2 : ℕ) : MvPolynomial (Fin 3) k) * (X 0 ^ r * X 2) := by
      rw [iter0]; ring
    rw [e]
    have m1 : X 0 ^ r * X 1 ∈ T k (r + 1) :=
      Submodule.subset_span ⟨r, 1, 0, by omega, by omega, by ring⟩
    have m2 : X 0 ^ r * X 2 ∈ T k (r + 1) :=
      Submodule.subset_span ⟨r, 0, 1, by omega, by omega, by ring⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (T_mul r 0 ih)
      (natCast_mul_mem _ _ (T_mul r 1 ih))) (natCast_mul_mem _ _ (T_mul r 2 ih)))
      (natCast_mul_mem _ _ m1)) (natCast_mul_mem _ _ m2)

lemma S0_pow {N : ℕ} (l : ℕ) {f : MvPolynomial (Fin 3) k} (hf : f ∈ S k p N) :
    param k p 0 ^ l * f ∈ S k p (N + l) := by
  induction l with
  | zero => simpa using hf
  | succ l ih => rw [pow_succ', mul_assoc]; exact S0 p ih

/-- Every monomial of degree `N` is in `S N`. -/
lemma mono_mem (hp : 0 < p) : ∀ n i j : ℕ, i + j = n → X 0 ^ i * X 1 ^ j ∈ S k p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ihi =>
  intro j hij
  have p0 : param k p 0 = X 2 := rfl
  by_cases hj : 2 ≤ j
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h1 := S1 p (ihn (i + t) (by omega) i t rfl)
    have h2 := S0 p (ihn (i + 1 + t) (by omega) (i + 1) t rfl)
    have h3 := S0 p (ihn (i + (t + 1)) (by omega) i (t + 1) rfl)
    have e : (X 0 ^ i * X 1 ^ (2 + t) : MvPolynomial (Fin 3) k) = param k p 1 * (X 0 ^ i * X 1 ^ t)
        + ((2 : ℕ) : MvPolynomial (Fin 3) k) * (param k p 0 * (X 0 ^ (i + 1) * X 1 ^ t))
        + param k p 0 * (X 0 ^ i * X 1 ^ (t + 1)) := by
      have p1 : param k p 1 = X 1 ^ 2 - 2 * X 0 * X 2 - X 1 * X 2 := rfl
      rw [p0, p1]; push_cast; ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (S_mono p (by omega) h1)
      (natCast_mul_mem _ _ (S_mono p (by omega) h2))) (S_mono p (by omega) h3)
  by_cases hi : p ≤ i
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h1 := S2 p hp (ihn (t + j) (by omega) t j rfl)
    have h2 : ∀ f ∈ T k p, f * (X 0 ^ t * X 1 ^ j) ∈ S k p n := by
      intro f hf
      unfold T at hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨a, b, c, ha, hs, rfl⟩ := hf
        have h3 : X 0 ^ (a + t) * X 1 ^ (b + j) ∈ S k p (a + t + (b + j)) := by
          by_cases hc : c = 0
          · have hn : a + t + (b + j) = n := by omega
            rw [hn]
            exact ihi (a + t) (by omega) (b + j) hn
          · exact ihn _ (by omega) _ _ rfl
        have h4 := S0_pow p c h3
        have e : X 0 ^ a * X 1 ^ b * X 2 ^ c * (X 0 ^ t * X 1 ^ j)
            = param k p 0 ^ c * (X 0 ^ (a + t) * X 1 ^ (b + j)) := by rw [p0]; ring
        rw [e]
        exact S_mono p (by omega) h4
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add f g _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
      | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf
    have h3 := h2 _ (norm_lead p)
    have e : X 0 ^ (p + t) * X 1 ^ j = param k p 2 * (X 0 ^ t * X 1 ^ j)
        - ((∏ i ∈ Finset.range p, (sig k)^[i] (X 0)) - X 0 ^ p) * (X 0 ^ t * X 1 ^ j) := by
      have p2 : param k p 2 = ∏ i ∈ Finset.range p, (sig k)^[i] (X 0) := rfl
      rw [p2]; ring
    rw [e]
    exact Submodule.sub_mem _ (S_mono p (by omega) h1) h3
  · refine Submodule.subset_span ⟨(i, j, 0), ?_, ?_⟩
    · show i + j + 0 ≤ n
      omega
    · simp only [E, Nat.div_eq_of_lt (not_le.1 hi), Nat.mod_eq_of_lt (not_le.1 hi),
        Nat.div_eq_of_lt (not_le.1 hj), Nat.mod_eq_of_lt (not_le.1 hj)]
      ring

lemma mono3_mem (hp : 0 < p) (m : ℕ × ℕ × ℕ) : X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2 ∈ S k p (deg3 m) := by
  have h := S0_pow p m.2.2 (mono_mem (k := k) p hp _ m.1 m.2.1 rfl)
  have e : X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2 = param k p 0 ^ m.2.2 * (X 0 ^ m.1 * X 1 ^ m.2.1) := by
    have p0 : param k p 0 = X 2 := rfl
    rw [p0]; ring
  rw [e]; exact h

noncomputable def expo (m : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 m.1 + Finsupp.single 1 m.2.1 + Finsupp.single 2 m.2.2

lemma expo_apply (m : ℕ × ℕ × ℕ) : expo m 0 = m.1 ∧ expo m 1 = m.2.1 ∧ expo m 2 = m.2.2 := by
  simp [expo, Finsupp.single_apply]

lemma expo_inj : Function.Injective expo := by
  intro m n h
  have h1 := expo_apply m
  rw [h] at h1
  obtain ⟨a, b, c⟩ := h1
  obtain ⟨a', b', c'⟩ := expo_apply n
  exact Prod.ext (a.symm.trans a') (Prod.ext (b.symm.trans b') (c.symm.trans c'))

lemma monomial_expo (m : ℕ × ℕ × ℕ) :
    (monomial (expo m) (1 : k)) = X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2 := by
  simp only [X_pow_eq_monomial, monomial_mul, expo, one_mul]

lemma mono_li : LinearIndependent k fun m : ℕ × ℕ × ℕ =>
    (X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2 : MvPolynomial (Fin 3) k) := by
  have h := (basisMonomials (Fin 3) k).linearIndependent.comp expo expo_inj
  have e : (fun m : ℕ × ℕ × ℕ => (X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2 : MvPolynomial (Fin 3) k))
      = (basisMonomials (Fin 3) k) ∘ expo := by
    funext m
    simp [← monomial_expo]
  rw [e]; exact h

lemma E_li (hp : 0 < p) : LinearIndependent k (E k p) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let N := ∑ m ∈ s, deg3 m
  let D : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun m => deg3 m ≤ N
  have hD : ∀ m, m ∈ D ↔ deg3 m ≤ N := by
    intro m
    constructor
    · intro h; exact (Finset.mem_filter.1 h).2
    · intro h
      refine Finset.mem_filter.2 ⟨?_, h⟩
      have h' : m.1 + m.2.1 + m.2.2 ≤ N := h
      simp only [Finset.mem_product, Finset.mem_range]
      omega
  have hsD : s ⊆ D := fun m hm => (hD m).2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm)
  have hS : Submodule.span k (Set.range fun m : D => E k p m) = S k p N := by
    unfold S
    congr 1
    ext f
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m, (hD _).1 m.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, (hD m).2 hm⟩, rfl⟩
  have hDli : LinearIndependent k fun m : D => E k p m := by
    rw [linearIndependent_iff_card_le_finrank_span, Set.finrank, hS]
    have h1 : LinearIndependent k fun m : D =>
        (⟨X 0 ^ m.1.1 * X 1 ^ m.1.2.1 * X 2 ^ m.1.2.2, S_mono p ((hD _).1 m.2) (mono3_mem p hp m.1)⟩ : S k p N) := by
      refine LinearIndependent.of_comp (S k p N).subtype ?_
      exact (mono_li (k := k)).comp (fun m : D => m.1) Subtype.val_injective
    have : Module.Finite k (S k p N) := by
      rw [← hS]; exact Module.Finite.span_of_finite k (Set.finite_range _)
    exact h1.fintype_card_le_finrank
  exact hDli.comp (fun m : s => (⟨m.1, hsD m.2⟩ : D)) fun a b h => Subtype.ext (congrArg (fun z : D => z.1) h)

lemma E_span (hp : 0 < p) : Submodule.span k (Set.range (E k p)) = ⊤ := by
  rw [eq_top_iff, ← (basisMonomials (Fin 3) k).span_eq, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have h := mono3_mem (k := k) p hp (m 0, m 1, m 2)
  have e : expo (m 0, m 1, m 2) = m := by
    ext i
    fin_cases i
    · exact (expo_apply _).1
    · exact (expo_apply _).2.1
    · exact (expo_apply _).2.2
  rw [← monomial_expo, e] at h
  have h2 : S k p (deg3 (m 0, m 1, m 2)) ≤ Submodule.span k (Set.range (E k p)) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  simpa using h2 h

/-! ### Freeness over `A` -/

/-- `x1^a x2^b`. -/
noncomputable def ee (k : Type) [Field k] (p : ℕ) (e : Fin p × Fin 2) : MvPolynomial (Fin 3) k :=
  X 0 ^ (e.1 : ℕ) * X 1 ^ (e.2 : ℕ)

/-- The combination with coefficients evaluated at the parameters. -/
noncomputable def L (k : Type) [Field k] (p : ℕ) :
    (Fin p × Fin 2 → MvPolynomial (Fin 3) k) →ₗ[k] MvPolynomial (Fin 3) k :=
  ∑ e, (LinearMap.mulRight k (ee k p e)).comp ((aeval (param k p)).toLinearMap.comp (LinearMap.proj e))

lemma L_apply (q : Fin p × Fin 2 → MvPolynomial (Fin 3) k) :
    L k p q = ∑ e, aeval (param k p) (q e) * ee k p e := by
  simp [L]

lemma L_inj (hp : 0 < p) : Function.Injective (L k p) := by
  classical
  let b := Pi.basis fun _ : Fin p × Fin 2 => basisMonomials (Fin 3) k
  refine LinearMap.injective_of_linearIndependent (v := b) b.span_eq ?_
  let g : (Σ _ : Fin p × Fin 2, (Fin 3 →₀ ℕ)) → ℕ × ℕ × ℕ := fun x =>
    (p * x.2 2 + x.1.1, 2 * x.2 1 + x.1.2, x.2 0)
  have hg : Function.Injective g := by
    rintro ⟨⟨a, b⟩, m⟩ ⟨⟨a', b'⟩, m'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have a1 := congrArg (· % p) h1
    have a2 := congrArg (· / p) h1
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2, Nat.mul_add_div hp,
      Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt a'.2, add_zero] at a1 a2
    have hb := b.2
    have hb' := b'.2
    have b1 : (b : ℕ) = b' := by omega
    have b2 : m 1 = m' 1 := by omega
    obtain rfl : a = a' := Fin.ext a1
    obtain rfl : b = b' := Fin.ext b1
    congr 1
    ext i
    fin_cases i
    · exact h3
    · exact b2
    · exact a2
  have h := (E_li (k := k) p hp).comp g hg
  suffices key : (L k p) ∘ b = E k p ∘ g by rw [key]; exact h
  funext ⟨⟨a, c⟩, m⟩
  have hc := c.2
  have c1 : (2 * m 1 + (c : ℕ)) / 2 = m 1 := by omega
  have c2 : (2 * m 1 + (c : ℕ)) % 2 = c := by omega
  simp only [Function.comp_apply, b, Pi.basis_apply, coe_basisMonomials, L_apply]
  rw [Finset.sum_eq_single (a, c)]
  · rw [Pi.single_eq_same, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    simp only [E, g, ee, c1, c2, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2, Nat.mul_add_div hp,
      Nat.div_eq_of_lt a.2, add_zero]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, map_zero, zero_mul]
  · simp

lemma L_surj (hp : 0 < p) : Function.Surjective (L k p) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← E_span p hp, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  refine ⟨Pi.single (⟨m.1 % p, Nat.mod_lt _ hp⟩, ⟨m.2.1 % 2, Nat.mod_lt _ two_pos⟩)
    (X 0 ^ m.2.2 * X 1 ^ (m.2.1 / 2) * X 2 ^ (m.1 / p)), ?_⟩
  rw [L_apply, Finset.sum_eq_single (⟨m.1 % p, Nat.mod_lt _ hp⟩, ⟨m.2.1 % 2, Nat.mod_lt _ two_pos⟩)]
  · rw [Pi.single_eq_same]; simp [E, ee]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, map_zero, zero_mul]
  · simp

lemma mem_A (a : MvPolynomial (Fin 3) k) : a ∈ A k p ↔ ∃ q : MvPolynomial (Fin 3) k, aeval (param k p) q = a := by
  unfold A
  rw [Algebra.adjoin_range_eq_range_aeval]; rfl

lemma algInd (hp : 0 < p) : AlgebraicIndependent k (param k p) := by
  classical
  intro q q' h
  let e₀ : Fin p × Fin 2 := (⟨0, hp⟩, 0)
  have h1 : ∀ q, L k p (Pi.single e₀ q) = aeval (param k p) q := by
    intro q
    rw [L_apply, Finset.sum_eq_single e₀]
    · rw [Pi.single_eq_same]; simp [ee, e₀]
    · intro e _ he
      rw [Pi.single_eq_of_ne he, map_zero, zero_mul]
    · simp
  have h2 : L k p (Pi.single e₀ q) = L k p (Pi.single e₀ q') := by rw [h1, h1]; exact h
  exact Pi.single_injective e₀ (L_inj p hp h2)

lemma unique_expr (hp : 0 < p) (f : MvPolynomial (Fin 3) k) :
    ∃! c : Fin p × Fin 2 → A k p, f = ∑ e, (c e : MvPolynomial (Fin 3) k) * ee k p e := by
  obtain ⟨q, rfl⟩ := L_surj (k := k) p hp f
  refine ⟨fun e => ⟨aeval (param k p) (q e), (mem_A p _).2 ⟨_, rfl⟩⟩, L_apply p q, fun c hc => ?_⟩
  choose q' hq' using fun e => (mem_A p (c e).1).1 (c e).2
  have h1 : L k p q = L k p q' := by
    rw [hc, L_apply]
    exact Finset.sum_congr rfl fun e _ => by rw [hq']
  have h2 := L_inj p hp h1
  funext e
  apply Subtype.ext
  rw [← hq' e, h2]

/-! ### Covariants -/

lemma cov_step {n : ℕ} (φ : Fin n → MvPolynomial (Fin 3) k) (i : ℕ) (hi : i + 1 < n) :
    (∑ j : Fin n, (if (⟨i, by omega⟩ : Fin n) ≤ j then (-1) ^ ((j : ℕ) - i) else 0) * sig k (φ j))
      = sig k (φ ⟨i, by omega⟩)
        - ∑ j : Fin n, (if (⟨i + 1, hi⟩ : Fin n) ≤ j then (-1) ^ ((j : ℕ) - (i + 1)) else 0) * sig k (φ j) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_eq_single (⟨i, by omega⟩ : Fin n)]
  · simp
  · intro j _ hj
    have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [Fin.le_def]
    rw [← add_mul]
    by_cases h : i ≤ (j : ℕ)
    · rw [if_pos h, if_pos (by omega)]
      obtain ⟨t, ht⟩ : ∃ t, (j : ℕ) = i + 1 + t := ⟨j - (i + 1), by omega⟩
      have e1 : (j : ℕ) - i = t + 1 := by omega
      have e2 : (j : ℕ) - (i + 1) = t := by omega
      rw [e1, e2, pow_succ]; ring
    · rw [if_neg h, if_neg (by omega)]; ring
  · simp

lemma cov_last {n : ℕ} (φ : Fin (n + 1) → MvPolynomial (Fin 3) k) :
    (∑ j : Fin (n + 1), (if (Fin.last n) ≤ j then (-1) ^ ((j : ℕ) - ((Fin.last n : Fin (n + 1)) : ℕ)) else 0)
      * sig k (φ j)) = sig k (φ (Fin.last n)) := by
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj
    rw [if_neg (fun h => hj (le_antisymm (Fin.le_last j) h)), zero_mul]
  · simp

/-- The characterisation of covariants by `f_i = Δ^i f_0`. -/
lemma cov_iff {n : ℕ} (φ : Fin (n + 1) → MvPolynomial (Fin 3) k) :
    IsCovariant φ ↔ (∀ i (hi : i + 1 < n + 1), sig k (φ ⟨i, by omega⟩) - φ ⟨i, by omega⟩ = φ ⟨i + 1, hi⟩) ∧
      sig k (φ (Fin.last n)) - φ (Fin.last n) = 0 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have h1 := h ⟨i, by omega⟩
      have h2 := h ⟨i + 1, hi⟩
      have h3 := cov_step φ i hi
      simp only at h1 h2 h3
      rw [h1, h2] at h3
      linear_combination -h3
    · have h1 := h (Fin.last n)
      rw [cov_last] at h1
      rw [h1, sub_self]
  · rintro ⟨h, hl⟩
    have key : ∀ d i (hi : i < n + 1), i + d = n →
        ∑ j : Fin (n + 1), (if (⟨i, hi⟩ : Fin (n + 1)) ≤ j then (-1) ^ ((j : ℕ) - i) else 0) * sig k (φ j)
          = φ ⟨i, hi⟩ := by
      intro d
      induction d with
      | zero =>
        intro i hi hd
        obtain rfl : i = n := by omega
        have := cov_last φ
        rw [sub_eq_zero.1 hl] at this
        exact this
      | succ d ih =>
        intro i hi hd
        rw [cov_step φ i (by omega), ih (i + 1) (by omega) (by omega), ← h i (by omega)]
        ring
    intro i
    exact key (n - i) i i.2 (by omega)

lemma delta_sum [Fact p.Prime] (hp : p ≠ 2) [CharP k p] (c : Fin p × Fin 2 → A k p) (i : ℕ)
    (g : Fin p × Fin 2 → MvPolynomial (Fin 3) k) :
    (fun h => sig k h - h)^[i] (∑ e, (c e : MvPolynomial (Fin 3) k) * g e)
      = ∑ e, (c e : MvPolynomial (Fin 3) k) * (fun h => sig k h - h)^[i] (g e) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [Function.iterate_succ_apply', ih]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, A_inv p hp _ (c e).2]; ring

end P1806_11024

open P1806_11024 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024_c2.main := by
  intro p hpr hp2 k _ _
  have hp : 0 < p := hpr.out.pos
  refine ⟨algInd p hp, A_inv p hp2, fun φ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hform : ∀ c : Fin (n + 1) × Fin 2 → OMA.S_arxiv_1806_11024_c2.A k (n + 1), ∀ i : Fin (n + 1),
      (∑ e, (c e : MvPolynomial (Fin 3) k) • OMA.S_arxiv_1806_11024_c2.Theta (n + 1)
        (MvPolynomial.X 0 ^ (e.1 : ℕ) * MvPolynomial.X 1 ^ (e.2 : ℕ))) i
      = (fun h => OMA.S_arxiv_1806_11024_c2.sig k h - h)^[i]
          (∑ e, (c e : MvPolynomial (Fin 3) k) * ee k (n + 1) e) := by
    intro c i
    rw [delta_sum (n + 1) hp2, Finset.sum_apply]
    rfl
  constructor
  · intro hφ
    rw [cov_iff] at hφ
    obtain ⟨h1, _⟩ := hφ
    have h2 : ∀ i (hi : i < n + 1), φ ⟨i, hi⟩ = (fun h => OMA.S_arxiv_1806_11024_c2.sig k h - h)^[i] (φ 0) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ← ih (by omega), ← h1 i hi]
    obtain ⟨c, hc, hu⟩ := unique_expr (k := k) (n + 1) hp (φ 0)
    refine ⟨c, ?_, fun c' hc' => hu c' ?_⟩
    · funext i
      rw [hform, ← hc]
      exact h2 i i.2
    · have := congrFun hc' 0
      rw [hform] at this
      exact this
  · rintro ⟨c, hc, _⟩
    have h1 : ∀ i, φ i = (fun h => OMA.S_arxiv_1806_11024_c2.sig k h - h)^[i]
          (∑ e, (c e : MvPolynomial (Fin 3) k) * ee k (n + 1) e) := fun i => by rw [hc, hform]
    rw [cov_iff]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h1, h1, ← Function.iterate_succ_apply' (fun h => OMA.S_arxiv_1806_11024_c2.sig k h - h)]
    · rw [h1, ← Function.iterate_succ_apply' (fun h => OMA.S_arxiv_1806_11024_c2.sig k h - h)]
      exact delta_order (n + 1) hp2 _
