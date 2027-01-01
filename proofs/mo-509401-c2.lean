import OMAStatements.S_mo_509401_c2

open OMA.S_mo_509401_c2 Filter Topology Finset

private lemma powerSum (s : ℕ) (hs : 1 < s) :
    HasSum (fun n : ℕ => 1 / (n + 1 : ℂ) ^ s) (riemannZeta s) := by
  have h : 1 < (s : ℂ).re := by simp; exact_mod_cast hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h]
  simp only [Complex.cpow_natCast]
  apply Summable.hasSum
  have he := (Complex.summable_one_div_nat_cpow.mpr h)
  simpa [Complex.cpow_natCast] using (summable_nat_add_iff 1).mpr he

private lemma productSum {a b : ℕ → ℂ} {x y : ℂ} (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun n => ∑ i ∈ range (n + 1), a i * b (n - i)) (x * y) := by
  rw [← ha.tsum_eq, ← hb.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm

private lemma modelSum {a : ℕ → ℂ} (ha : Model a) :
    ∃ z ∈ zetaPolys, HasSum a z := by
  induction ha with
  | scalar q => exact ⟨q, zetaPolys.algebraMap_mem q, hasSum_ite_eq 0 _⟩
  | power s hs => exact ⟨_, Algebra.subset_adjoin ⟨s, hs, rfl⟩, powerSum s hs⟩
  | add _ _ ih jh =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, hy, g⟩ := jh
    exact ⟨_, zetaPolys.add_mem hx hy, h.add g⟩
  | mul _ _ ih jh =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨y, hy, g⟩ := jh
    exact ⟨_, zetaPolys.mul_mem hx hy, productSum h g⟩

private lemma realize {z : ℂ} (hz : z ∈ zetaPolys) :
    ∃ a, Model a ∧ HasSum a z := by
  unfold zetaPolys at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨_, .power s hs, powerSum s hs⟩
  | algebraMap q => exact ⟨_, .scalar q, hasSum_ite_eq 0 _⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, g⟩ := jh
    exact ⟨_, .add ha hb, h.add g⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, g⟩ := jh
    exact ⟨_, .mul ha hb, productSum h g⟩

private lemma family (m k : ℕ) :
    Produces (fun z : ℂ => (m : ℂ) * (z + 1) ^ (-2 : ℤ)) k := by
  let c : ℂ := m * ∏ i ∈ range k, ((-2 : ℂ) - i)
  have hc : c ∈ zetaPolys := by
    unfold c
    apply zetaPolys.mul_mem (zetaPolys.natCast_mem m)
    apply prod_mem
    intro i _
    exact zetaPolys.sub_mem (zetaPolys.neg_mem (by norm_num))
      (zetaPolys.natCast_mem i)
  have hs : 1 < 2 + k := by omega
  refine ⟨_, zetaPolys.mul_mem hc (show riemannZeta ↑(2+k) ∈ zetaPolys from
    Algebra.subset_adjoin ⟨2+k, hs, rfl⟩), ?_⟩
  apply HasSum.tendsto_sum_nat
  convert! (powerSum (2+k) hs).mul_left c using 1
  funext n
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const k
    (fun z : ℂ => z ^ (-2 : ℤ)) 1]
  have hd := iteratedDerivWithin_zpow (𝕜 := ℂ) (-2) k isOpen_univ
    (Set.mem_univ ((n : ℂ) + 1))
  rw [iteratedDerivWithin_univ] at hd
  dsimp only at hd ⊢
  rw [hd, show (-2 : ℤ) - k = -((↑(2+k) : ℤ)) by omega, zpow_neg, zpow_natCast]
  simp [c, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_509401_c2.main := by
  constructor
  · intro f k _
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨a, ha, g⟩ := realize hz
      refine ⟨a, fun N => (∑ n ∈ range N, iteratedDeriv k f (n : ℂ)) -
        ∑ n ∈ range N, a n, ha, by simp, ?_, ?_⟩
      · simpa only [sub_self] using h.sub g.tendsto_sum_nat
      · intro n
        simp only [sum_range_succ]
        ring
    · rintro ⟨a, r, ha, hr, ht, he⟩
      obtain ⟨z, hz, g⟩ := modelSum ha
      refine ⟨z, hz, ?_⟩
      simp_rw [he, sum_add_distrib, sum_range_sub, hr, sub_zero]
      simpa only [add_zero] using g.tendsto_sum_nat.add ht
  · let F := fun (m : ℕ) (z : ℂ) => (m : ℂ) * (z + 1) ^ (-2 : ℤ)
    have hi : Function.Injective F := by
      intro m n h
      simpa [F] using congrFun h 0
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨m, rfl⟩ k
    refine ⟨?_, family m k⟩
    intro n
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    unfold F
    simp only [zpow_neg, zpow_ofNat]
    exact contDiffAt_const.mul (((contDiffAt_id.add contDiffAt_const).pow 2).inv
      (pow_ne_zero 2 hn))

