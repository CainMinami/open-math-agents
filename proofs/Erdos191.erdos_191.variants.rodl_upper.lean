import FormalConjectures.ErdosProblems.«191»

/-! Rödl's weighted Ramsey upper bound via double-exponential blocks. -/

open Finset Filter

namespace OMA.Rodl

private def Mono {V : Type*} [DecidableEq V] (c : Finset V → Bool) (S : Finset V) (b : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c {x, y} = b

private lemma ramsey_coloring (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ)
    (hV : Fintype.card V ≤ 2 ^ L) :
    ∃ c : Finset V → Bool, ∀ S b, Mono c S b → S.card < 2 * L + 3 := by
  classical
  let k := 2 * L + 3
  by_cases hk : k ≤ Fintype.card V
  swap
  · exact ⟨fun _ => false, fun X _ _ => (card_le_univ X).trans_lt (lt_of_not_ge hk)⟩
  -- Count free Boolean coordinates as in the sibling three_colours proof.
  let bad (b : Bool) (X : Finset V) := Fintype.piFinset fun e : Finset V =>
    if e ∈ X.powersetCard 2 then {b} else univ
  let N := Fintype.card (Finset V)
  let cfg := (univ : Finset Bool) ×ˢ (univ : Finset V).powersetCard k
  let badAll := cfg.biUnion fun i => bad i.1 i.2
  have hbad (b : Bool) (X : Finset V) (hX : X.card = k) : (bad b X).card ≤ 2 ^ (N - k.choose 2) := by
    -- As in the Erdős 78 union bound, only coordinates outside the pairs of X are free.
    simp only [bad, Fintype.card_piFinset, apply_ite card, card_singleton, card_univ,
      Fintype.card_bool, prod_ite, prod_const_one, one_mul, prod_const, filter_notMem_eq_sdiff,
      card_univ_sdiff, card_powersetCard, hX, N, le_refl]
  have hchoose : k.choose 2 = k * (L + 1) := by
    rw [Nat.choose_two_right, show k - 1 = (L + 1) * 2 by dsimp [k]; omega, ← Nat.mul_assoc]; simp
  have hn : k.choose 2 ≤ N := by
    exact (Nat.choose_le_choose 2 hk).trans (by
      simpa [N] using card_le_univ ((univ : Finset V).powersetCard 2))
  have hix : cfg.card ≤ 2 ^ (L * k + 1) := by
    rw [pow_succ', pow_mul]
    simp only [cfg, card_product, card_univ, Fintype.card_bool, card_powersetCard]
    exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hV _))
  have hsmall : badAll.card < (univ : Finset (Finset V → Bool)).card := by
    refine (card_biUnion_le_card_mul cfg (fun i => bad i.1 i.2) _ fun i hi =>
      hbad _ _ (mem_powersetCard.1 (mem_product.1 hi).2).2).trans_lt
      ((Nat.mul_le_mul_right _ hix).trans_lt ?_)
    rw [← pow_add, card_univ, Fintype.card_fun, Fintype.card_bool]
    change _ < 2 ^ N
    apply Nat.pow_lt_pow_right (by decide)
    have : L * k + 1 < k.choose 2 := by rw [hchoose]; dsimp [k]; nlinarith
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨c, fun X b hmono => ?_⟩
  by_contra! hX
  obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq hX
  refine hc (mem_biUnion.2 ⟨(b, Y), mem_product.2 ⟨mem_univ _,
    mem_powersetCard.2 ⟨subset_univ _, hY⟩⟩, Fintype.mem_piFinset.2 fun e => ?_⟩)
  split_ifs with he
  · obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 he
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hcard
    exact mem_singleton.2 (hmono x (hYX (hsub (by simp))) y (hYX (hsub (by simp))) hxy)
  · exact mem_univ _

private def cutoff (j : ℕ) : ℕ := 2 ^ (2 ^ j)
private def block (x : ℕ) : ℕ := Nat.log 2 (Nat.log 2 x)

private lemma log2_bound {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h := Real.log_le_log (by positivity) (show ((2 : ℕ) ^ Nat.log 2 n : ℝ) ≤ n by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  simp only [Nat.cast_ofNat, Real.log_pow] at h
  have hh : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢; linarith
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

set_option maxHeartbeats 600000 in
private lemma weighted_ramsey (n : ℕ) (hn : 2 ≤ n) (h₂ : 2 ≤ Real.log (Real.log (n : ℝ)))
    (h₃ : 1 ≤ Real.log (Real.log (Real.log (n : ℝ)))) :
    ∃ G : SimpleGraph (↥(Icc 2 n)), ∀ X : Finset (↥(Icc 2 n)),
      G.IsClique X ∨ G.IsIndepSet X →
      (∑ x ∈ X, 1 / Real.log (x : ℕ)) ≤ (7 / Real.log 2 * 17) * Real.log (Real.log (Real.log (n : ℝ))) := by
  classical
  let A := ↥(Icc 2 n)
  let J := Fin (block n + 1)
  let j (x : A) : J := ⟨block (x : ℕ), Nat.lt_succ_of_le (Nat.log_mono_right (Nat.log_mono_right (mem_Icc.1 x.2).2))⟩
  have hx (x : A) : cutoff (j x).1 ≤ (x : ℕ) ∧ (x : ℕ) < cutoff ((j x).1 + 1) := by
    have hx2 : 2 ≤ (x : ℕ) := (mem_Icc.1 x.2).1
    have hlog : 0 < Nat.log 2 (x : ℕ) := Nat.log_pos (by decide) hx2
    exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 hlog.ne')).trans
             (Nat.pow_log_le_self 2 (by omega)),
           (Nat.lt_pow_succ_log_self (by decide) (x : ℕ)).trans_le
             (Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 (x : ℕ))))⟩
  let L := Nat.log 2 (block n + 1) + 1
  obtain ⟨outer, hOuter⟩ := ramsey_coloring J L (by
    rw [Fintype.card_fin]; exact (Nat.lt_pow_succ_log_self (by decide) (block n + 1)).le)
  let V (i : J) := Fin (cutoff (i.1 + 1))
  have inner_ex (i : J) := ramsey_coloring (V i) (2 ^ (i.1 + 1)) (by
    change Fintype.card (Fin (cutoff (i.1 + 1))) ≤ _; rw [Fintype.card_fin, cutoff])
  let inner (i : J) := (inner_ex i).choose
  let idx (i : J) (x : A) : V i := ⟨(x : ℕ) % cutoff (i.1 + 1), Nat.mod_lt _ (by unfold cutoff; positivity)⟩
  have hIdx (i : J) (x : A) (h : j x = i) : (idx i x).1 = (x : ℕ) :=
    Nat.mod_eq_of_lt (h ▸ (hx x).2)
  let color (x y : A) : Bool :=
    if j x = j y then inner (j x) {idx (j x) x, idx (j x) y} else outer {j x, j y}
  have hSym (x y : A) : color x y = color y x := by
    by_cases h : j x = j y
    · simp only [color, if_pos h, if_pos h.symm]; rw [h, pair_comm]
    · simp [color, h, Ne.symm h, pair_comm]
  let G : SimpleGraph A :=
    { Adj := fun x y => x ≠ y ∧ color x y = true
      symm := ⟨fun x y h => ⟨h.1.symm, (hSym y x).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G, fun X hX => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → color x y = b :=
    hX.elim (fun hc => ⟨true, fun x hx y hy hxy => (hc hx hy hxy).2⟩)
      (fun hi => ⟨false, fun x hx y hy hxy => by
        cases h : color x y
        · rfl
        · exact (hi hx hy hxy ⟨hxy, h⟩).elim⟩)
  let Y := X.image j
  have hOutMono : Mono outer Y b := fun p hp q hq hpq => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    simpa [color, hpq] using hb x hx y hy fun he => hpq (congrArg j he)
  have hY : Y.card < 2 * L + 3 := hOuter Y b hOutMono
  let S (i : J) := X.filter fun x => j x = i
  let wt (x : A) := 1 / Real.log (x : ℕ)
  have hS (i : J) : (∑ x ∈ S i, wt x) ≤ 7 / Real.log 2 := by
    have hmono : Mono (inner i) ((S i).image (idx i)) b := fun p hp q hq hpq => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      obtain ⟨hxX, hxj⟩ := mem_filter.1 hx; obtain ⟨hyX, hyj⟩ := mem_filter.1 hy
      have h := hb x hxX y hyX fun he => hpq (congrArg (idx i) he)
      unfold color at h; rw [if_pos (hxj.trans hyj.symm), hxj] at h; exact h
    have hinj : Set.InjOn (idx i) (S i : Set A) := fun x hx y hy he =>
      Subtype.ext (by simpa [hIdx i x (mem_filter.1 hx).2, hIdx i y (mem_filter.1 hy).2] using congrArg Fin.val he)
    have hc := (inner_ex i).choose_spec ((S i).image (idx i)) b hmono
    rw [card_image_of_injOn hinj, pow_succ] at hc
    have h1 : 1 ≤ 2 ^ i.1 := Nat.one_le_pow _ _ (by decide)
    have hr : ((S i).card : ℝ) ≤ 7 * (2 : ℝ) ^ i.1 := by exact_mod_cast (show (S i).card ≤ 7 * 2 ^ i.1 by omega)
    calc ∑ x ∈ S i, wt x ≤ ∑ _ ∈ S i, 1 / ((2 : ℝ) ^ i.1 * Real.log 2) := sum_le_sum fun a ha => by
          have hh := Real.log_le_log (by unfold cutoff; positivity : (0 : ℝ) < cutoff i.1)
            (show (cutoff i.1 : ℝ) ≤ ((a : ℕ) : ℝ) by
              exact_mod_cast (show cutoff i.1 ≤ (a : ℕ) by rw [← (mem_filter.1 ha).2]; exact (hx a).1))
          simp only [cutoff, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hh
          exact one_div_le_one_div_of_le (mul_pos (by positivity) (Real.log_pos (by norm_num))) hh
      _ = ((S i).card : ℝ) * (1 / ((2 : ℝ) ^ i.1 * Real.log 2)) := by simp [nsmul_eq_mul]
      _ ≤ (7 * (2 : ℝ) ^ i.1) * (1 / ((2 : ℝ) ^ i.1 * Real.log 2)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0), (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hYreal : (Y.card : ℝ) ≤ 17 * Real.log (Real.log (Real.log (n : ℝ))) := by
    have hnlog : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hll := Real.log_le_log (by exact_mod_cast hnlog) (log2_bound (by omega : 0 < n))
    rw [Real.log_mul (by norm_num) hlogn.ne'] at hll
    have hbl : (block n : ℝ) ≤ 2 * Real.log (Nat.log 2 n : ℝ) := log2_bound hnlog
    have hnum : ((block n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ)) := by push_cast; linarith
    have hlb := Real.log_le_log (by positivity) hnum
    rw [Real.log_mul (by norm_num) (by linarith)] at hlb
    have hl4 : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
    have hlast := log2_bound (by omega : 0 < block n + 1)
    have haux : (Y.card : ℝ) ≤ 2 * (L : ℝ) + 3 := by exact_mod_cast hY.le
    dsimp [L] at haux; push_cast at haux; linarith
  calc _ = ∑ i ∈ Y, ∑ x ∈ S i, wt x := (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem j hx) wt).symm
    _ ≤ ∑ _ ∈ Y, 7 / Real.log 2 := sum_le_sum fun i _ => hS i
    _ = (Y.card : ℝ) * (7 / Real.log 2) := by simp [nsmul_eq_mul]
    _ ≤ (17 * Real.log (Real.log (Real.log (n : ℝ)))) * (7 / Real.log 2) := mul_le_mul_of_nonneg_right hYreal (by positivity)
    _ = _ := by ring

end OMA.Rodl

open OMA.Rodl in
theorem OMA.solution : type_of% @Erdos191.erdos_191.variants.rodl_upper := by
  refine ⟨7 / Real.log 2 * 17, ?_⟩
  have h₂ := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℕ), h₂ (eventually_ge_atTop (2 : ℝ)),
    (Real.tendsto_log_atTop.comp h₂) (eventually_ge_atTop (1 : ℝ))] with n hn h₂n h₃n
  exact weighted_ramsey n hn h₂n h₃n
