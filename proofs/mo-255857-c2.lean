import OMAStatements.S_mo_255857_c2

noncomputable section
open OMA.S_mo_255857_c2
open Finset
namespace WeylInverse

variable {d : ℕ}

theorem coeff_zero (a u : Sm (Phase d)) : coeff a u 0 = u := by
  let : Unique (Composition 0) := ⟨⟨.ones 0⟩, fun c => Composition.ext (c.blocks_eq_nil.2 rfl)⟩
  rw [coeff, Fintype.sum_unique]
  rfl

/- 按第一块的大小重排有序分拆的有限和。 -/
theorem coeff_succ (a u : Sm (Phase d)) (n : ℕ) :
    coeff a u (n+1) = ∑ i ∈ range (n+1), factor a u (i+1) (coeff a u (n-i)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [coeff, map_sum]
  rw [← Fintype.sum_sigma']
  symm
  refine Fintype.sum_bijective (fun p : Σ i : Fin (n+1), Composition (n - i) =>
    (⟨(p.1+1) :: p.2.blocks, fun h => ?_, ?_⟩ : Composition (n+1)))
    ⟨?_, ?_⟩ _ _ fun _ => by simp
  · rcases List.mem_cons.mp h with rfl | h
    exacts [Nat.succ_pos _, p.2.blocks_pos h]
  · have := p.1.is_le
    simp
    omega
  · rintro ⟨i, p⟩ ⟨j, q⟩ he
    obtain ⟨h, hpq⟩ := List.cons.inj (congrArg Composition.blocks he)
    obtain rfl : i = j := Fin.ext (Nat.succ.inj h)
    obtain rfl := Composition.ext hpq
    rfl
  · rintro ⟨_ | ⟨_ | k, l⟩, hp, hs⟩
    · simp at hs
    · cases hp List.mem_cons_self
    · simp at hs
      exact ⟨⟨⟨k, by omega⟩, l, fun h => hp (List.mem_cons_of_mem _ h), by dsimp; omega⟩, rfl⟩

theorem cancel (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0) (n : ℕ) :
    (∑ k ∈ range (n + 1), moyal a k (coeff a (recip a ha) (n-k))) =
      if n = 0 then constS 1 else 0 := by
  have moyal_zero (b) : moyal a 0 b = times a b := by
    simp [moyal]
    rfl
  cases n with
  | zero =>
    ext z
    simp [coeff_zero, moyal_zero, times, recip, constS, ha z]
  | succ n =>
    rw [sum_range_succ', if_neg n.succ_ne_zero, Nat.sub_zero, moyal_zero, coeff_succ, map_sum,
      ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    ext z
    simp [factor, times, recip, ha z]

section SymbolBounds
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem diff (f : Sm E) : Differentiable ℝ f.val :=
  ContDiff.differentiable (n := (⊤:ℕ∞)) f.2 (by simp)

theorem D_times (v : E) (f g : Sm E) :
    D v (times f g) = times f (D v g) + times g (D v f) := by
  ext z
  exact congr($(fderiv_mul (diff f z) (diff g z)) v)

def obs (vs : List E) (z : E) : Sm E →ₗ[ℂ] ℂ :=
  .proj z ∘ₗ (smoothSpace E).subtype ∘ₗ jet vs

theorem jet_pull (L : E →L[ℝ] F) (vs : List E) (f : Sm F) :
    jet vs (pull L f) = pull L (jet (vs.map L) f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    have h : D v (pull L f) = pull L (D (L v) f) := by
      ext z
      exact congr($(((diff f _).hasFDerivAt.comp z L.hasFDerivAt).fderiv) v)
    exact (congrArg (jet vs) h).trans (ih _)

theorem obs_pull (L : E →L[ℝ] F) (vs : List E) (z : E) (f : Sm F) :
    obs vs z (pull L f) = obs (vs.map L) (L z) f :=
  congr($(jet_pull L vs f).val z)

def Bdd (f : Sm E) : Prop := ∃ C : ℝ, ∀ z, ‖f.val z‖ ≤ C

theorem Bdd.add {f g : Sm E} : Bdd f → Bdd g → Bdd (f + g) :=
  fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun z => norm_add_le_of_le (h z) (k z)⟩

theorem Bdd.mul {f g : Sm E} : Bdd f → Bdd g → Bdd (times f g) :=
  fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun z => norm_mul_le_of_le (h z) (k z)⟩

theorem Bdd.smul (c : ℂ) {f : Sm E} (hf : Bdd f) : Bdd (c • f) :=
  Bdd.mul (f := constS c) ⟨‖c‖, fun _ => le_rfl⟩ hf

def UpTo (n : ℕ) (f : Sm E) := ∀ vs : List E, vs.length ≤ n → Bdd (jet vs f)

theorem jet_mul (vs : List E) {f g : Sm E} (hf : UpTo vs.length f) (hg : UpTo vs.length g) :
    Bdd (jet vs (times f g)) := by
  induction vs generalizing f g with
  | nil => exact (hf [] le_rfl).mul (hg [] le_rfl)
  | cons v vs ih =>
    change Bdd (jet vs (D v (times f g)))
    rw [D_times, map_add]
    exact (ih (fun w h => hf w (h.trans (by simp))) fun w h => hg (v::w) (by simpa)).add
      (ih (fun w h => hg w (h.trans (by simp))) fun w h => hf (v::w) (by simpa))

theorem sym_recip {a : Sm E} (ha : ∀ z, a.val z ≠ 0) (hs : S0 a)
    (he : ∃ δ : ℝ, 0 < δ ∧ ∀ z, δ ≤ ‖a.val z‖) : ∀ vs, Bdd (jet vs (recip a ha))
  | [] => let ⟨δ, hδ, h⟩ := he
    ⟨δ⁻¹, fun z => (norm_inv (a.val z)).trans_le (inv_anti₀ hδ (h z))⟩
  | v :: vs => by
    have hD : D v (recip a ha) = (-1:ℂ) • times (recip a ha) (times (recip a ha) (D v a)) := by
      ext z
      refine congr($(((hasDerivAt_inv (ha z)).comp_hasFDerivAt z (diff a z).hasFDerivAt).fderiv) v).trans ?_
      change -(a.val z ^ 2)⁻¹ * (D v a).val z = -1 * ((a.val z)⁻¹ * ((a.val z)⁻¹ * (D v a).val z))
      ring
    change Bdd (jet vs (D v (recip a ha)))
    rw [hD, map_smul]
    have h (w : List E) (_ : w.length ≤ vs.length) := sym_recip ha hs he w
    exact .smul _ (jet_mul vs h fun w _ => jet_mul w (fun u _ => h u (by omega)) fun u _ => hs (v::u))
termination_by vs => vs.length

def symb : Submodule ℂ (Sm E) where
  carrier := {f | S0 f}
  zero_mem' _ := ⟨0, fun _ => by simp⟩
  add_mem' hf hg vs := by
    rw [map_add]
    exact Bdd.add (hf vs) (hg vs)
  smul_mem' c _ hf vs := by
    rw [map_smul]
    exact Bdd.smul c (hf vs)

theorem sym_times {f g : Sm E} (hf : S0 f) (hg : S0 g) : S0 (times f g) :=
  fun vs => jet_mul vs (fun w _ => hf w) fun w _ => hg w

theorem sym_D (v : E) {f : Sm E} (hf : S0 f) : S0 (D v f) :=
  fun vs => hf (v :: vs)

theorem sym_pull (L : E →L[ℝ] F) {f : Sm F} (hf : S0 f) : S0 (pull L f) := fun vs => by
  rw [jet_pull]
  exact (hf _).imp fun _ h _ => h _

end SymbolBounds

theorem sym_tensor {a b : Sm (Phase d)} (ha : S0 a) (hb : S0 b) : S0 (tensor a b) :=
  sym_times (sym_pull _ ha) (sym_pull _ hb)

theorem sym_gen {f : Sm (DoublePhase d)} (hf : S0 f) : S0 (generator d f) := by
  simp [generator]
  exact symb.smul_mem _ (symb.sub_mem (symb.sum_mem fun _ _ => sym_D _ (sym_D _ hf))
    (symb.sum_mem fun _ _ => sym_D _ (sym_D _ hf)))

theorem sym_pow {f : Sm (DoublePhase d)} (hf : S0 f) : ∀ k, S0 ((generator d ^ k) f)
  | 0 => hf
  | k+1 => by
    rw [pow_succ']
    exact sym_gen (sym_pow hf k)

theorem sym_moyal {a b : Sm (Phase d)} (ha : S0 a) (hb : S0 b) (k : ℕ) : S0 (moyal a k b) :=
  symb.smul_mem _ (sym_pull _ (sym_pow (sym_tensor ha hb) k))

theorem sym_coeff {a u : Sm (Phase d)} (ha : S0 a) (hu : S0 u) (n : ℕ) :
    S0 (coeff a u n) := by
  refine symb.sum_mem fun p _ => ?_
  induction p.blocks with
  | nil => exact hu
  | cons k l ih => exact symb.neg_mem (sym_times hu (sym_moyal ha ih k))

variable {U : Evolution d}

theorem trace_iter (hU : WeylEvolution U) (vs : List (DoublePhase d)) (z : DoublePhase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) (k : ℕ) :
    iteratedDeriv k (fun t => obs vs z (U t f)) = fun t => obs vs z (U t ((generator d ^ k) f)) := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, pow_succ']
    exact funext fun t => (hU.2.2.1 _ (sym_pow hf k) vs t z).deriv

theorem trace_smooth (hU : WeylEvolution U) (vs : List (DoublePhase d)) (z : DoublePhase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) {k : ℕ∞} : ContDiff ℝ k (fun t => obs vs z (U t f)) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ t => by
    rw [trace_iter hU vs z hf]
    exact (hU.2.2.1 _ (sym_pow hf m) vs t z).differentiableAt

theorem trace_within (hU : WeylEvolution U) (vs : List (DoublePhase d)) (z : DoublePhase d)
    {f : Sm (DoublePhase d)} (hf : S0 f) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    iteratedDerivWithin k (fun t => obs vs z (U t f)) (Set.Icc 0 1) t =
      obs vs z (U t ((generator d ^ k) f)) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (trace_smooth hU vs z hf (k := k)).contDiffAt ht, trace_iter hU vs z hf]

def expansion (a b : Sm (Phase d)) (n : ℕ) (h : ℝ) : Sm (Phase d) :=
  ∑ k ∈ range (n+1), (h:ℂ)^k • moyal a k b

theorem sharp_error (hU : WeylEvolution U) {a b : Sm (Phase d)}
    (ha : S0 a) (hb : S0 b) (vs : List (Phase d)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ z : Phase d,
      ‖obs vs z (sharp U h a b - expansion a b n h)‖ ≤ C * h ^ (n+1) := by
  have hf := sym_tensor ha hb
  obtain ⟨B,hB⟩ := hU.2.2.2 _ (sym_pow hf (n+1)) (vs.map (diagonal d))
  have hB0 := (norm_nonneg _).trans (hB 0 (by simp) 0)
  refine ⟨B / n.factorial, by positivity, fun h hh z => ?_⟩
  have hr := taylor_mean_remainder_bound (n := n) zero_le_one
    (trace_smooth hU (vs.map (diagonal d)) (diagonal d z) hf).contDiffOn hh
    fun t ht => (congrArg norm (trace_within hU _ _ hf (n+1) ht)).trans_le (hB t ht _)
  have e : taylorWithinEval (fun t => obs (vs.map (diagonal d)) (diagonal d z) (U t (tensor a b)))
      n (Set.Icc 0 1) 0 h = obs vs z (expansion a b n h) := by
    rw [taylor_within_apply, expansion, map_sum]
    refine sum_congr rfl fun k _ => ?_
    simp [trace_within hU _ _ hf k (t := 0) (by simp), moyal, obs_pull, hU.1 _ (sym_pow hf k)]
    ring
  rw [e, sub_zero, mul_div_right_comm] at hr
  rw [map_sub, sharp, obs_pull]
  exact hr

theorem sharp_sum (hU : WeylEvolution U) {a u : Sm (Phase d)}
    (ha : S0 a) (hu : S0 u) (N : ℕ) (h : ℝ) :
    sharp U h a (truncation a u N h) =
      ∑ i ∈ range (N+1), (h:ℂ)^i • sharp U h a (coeff a u i) := by
  have hf i := sym_tensor ha (sym_coeff ha hu i)
  simp only [sharp, truncation, map_sum, map_smul]
  induction range (N+1) using Finset.induction_on with
  | empty => simp [show U h 0 = 0 by simpa using hU.2.1 h 1 0 0 symb.zero_mem symb.zero_mem]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi,
      hU.2.1 _ _ _ _ (hf i) (symb.sum_mem fun j _ => symb.smul_mem _ (hf j)), map_add, map_smul, ih]

/- Taylor 多项式求和后按总次数整理。 -/
theorem collect (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0) (N : ℕ) (h : ℝ) :
    (∑ i ∈ range (N+1), (h:ℂ)^i • expansion a (coeff a (recip a ha) i) (N-i) h) =
      constS 1 := by
  let F (i k : ℕ) := (h:ℂ)^(i+k) • moyal a k (coeff a (recip a ha) i)
  have hF (m) : ∑ i ∈ range (m+1), F i (m-i) = (h:ℂ)^m • if m = 0 then constS 1 else 0 := by
    rw [← cancel a ha m, smul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [F]
    congr 3 <;> omega
  calc
    _ = ∑ i ∈ range (N+1), ∑ k ∈ range (N+1-i), F i k := sum_congr rfl fun i hi => by
      simp only [F, expansion, smul_sum, smul_smul, ← pow_add,
        Nat.sub_add_comm (mem_range_succ_iff.1 hi)]
    _ = constS 1 := by
      rw [← sum_range_diag_flip]
      simp [hF, smul_ite]

theorem remainder (hU : WeylEvolution U) (a : Sm (Phase d)) (ha : ∀ z, a.val z ≠ 0)
    (hs : S0 a) (hu : S0 (recip a ha)) (N : ℕ) (vs : List (Phase d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ z : Phase d,
      ‖obs vs z (sharp U h a (truncation a (recip a ha) N h) - constS 1)‖ ≤
        C * h ^ (N+1) := by
  choose C hC hbound using
    fun i : ℕ => sharp_error hU hs (sym_coeff hs hu i) vs (N-i)
  refine ⟨∑ i ∈ range (N+1), C i, sum_nonneg fun i _ => hC i, fun h hh z => ?_⟩
  rw [sharp_sum hU hs hu, ← collect a ha N h, ← sum_sub_distrib, map_sum, sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [map_sub, map_smul, map_smul, ← smul_sub, ← map_sub, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.1]
  apply (mul_le_mul_of_nonneg_left (hbound i h hh z) (pow_nonneg hh.1 i)).trans
  rw [mul_left_comm, ← pow_add, ← add_assoc, Nat.add_sub_of_le (mem_range_succ_iff.1 hi)]

end WeylInverse

open WeylInverse

theorem OMA.solution : type_of% @OMA.S_mo_255857_c2.main := by
  intro d _ a ha
  refine ⟨WeylInverse.cancel a ha, fun hs he => ?_⟩
  have hu := sym_recip ha hs he
  exact ⟨sym_coeff hs hu, fun _ hU => remainder hU a ha hs hu⟩

end
