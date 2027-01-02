import OMAStatements.S_mo_129288_c2

open Filter
open scoped Topology

namespace FiniteTransfer

private abbrev SeqR := ℕ → ℝ

private def ratio (x y : SeqR) (c : ℝ) :=
  Tendsto (fun n => x n / y n) atTop (𝓝 c)

private lemma selfLim {x : SeqR} (hx : ∀ᶠ n in atTop, x n ≠ 0) : ratio x x 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with n hn using (div_self hn).symm

private lemma compose {x y z : SeqR} {a b : ℝ}
    (hy : ∀ᶠ n in atTop, y n ≠ 0) (h : ratio x y a) (g : ratio y z b) :
    ratio x z (a * b) := by
  apply (Tendsto.mul h g).congr'
  filter_upwards [hy] with n hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

private lemma ranks {ι : Type} [Fintype ι] (x : ι → SeqR)
    (nz : ∀ i, ∀ᶠ n in atTop, x i n ≠ 0)
    (cmp : ∀ i j, (∃ c, ratio (x i) (x j) c) ∨ (∃ c, ratio (x j) (x i) c)) :
    ∃ d : ι → ℕ, (∀ i, d i ≤ Fintype.card ι) ∧
      ∀ i j, (d i = d j ↔ ∃ c, c ≠ 0 ∧ ratio (x i) (x j) c) ∧
        (d j < d i ↔ ratio (x i) (x j) 0) := by
  classical
  let R (i j : ι) := ∃ c, ratio (x i) (x j) c
  let S (i : ι) := Finset.univ.filter (R i)
  let d (i : ι) := (S i).card
  have mem (i j) : j ∈ S i ↔ R i j := by simp [S]
  have sub (i j) (h : R i j) : S j ⊆ S i := by
    intro k hk
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := (mem j k).mp hk
    exact (mem i k).mpr ⟨_, compose (nz j) ha hb⟩
  have strict (i j) (h : R i j) (g : ¬ R j i) : d j < d i := by
    apply Finset.card_lt_card
    refine ⟨sub i j h, fun e => g ((mem j i).mp (e ?_))⟩
    exact (mem i i).mpr ⟨1, selfLim (nz i)⟩
  have le (i j) : d j ≤ d i ↔ R i j := by
    refine ⟨fun h => ?_, fun h => Finset.card_le_card (sub i j h)⟩
    by_contra g
    exact (not_lt_of_ge h) (strict j i ((cmp i j).resolve_left g) g)
  have rev (i j) {c} (hc : c ≠ 0) (h : ratio (x i) (x j) c) : R j i := by
    refine ⟨c⁻¹, ?_⟩
    simpa [ratio, inv_div] using Tendsto.inv₀ h hc
  have nonzero (i j) {c} (h : ratio (x i) (x j) c) (g : R j i) : c ≠ 0 := by
    obtain ⟨b, hb⟩ := g
    have e : c * b = 1 := tendsto_nhds_unique (compose (nz j) h hb) (selfLim (nz i))
    exact fun z => by simp [z] at e
  refine ⟨d, fun i => Finset.card_le_univ _, fun i j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro e
    obtain ⟨c, hc⟩ := (le i j).mp e.ge
    exact ⟨c, nonzero i j hc ((le j i).mp e.le), hc⟩
  · rintro ⟨c, hc, h⟩
    exact le_antisymm ((le j i).mpr (rev i j hc h)) ((le i j).mpr ⟨c, h⟩)
  · intro lt
    obtain ⟨c, hc⟩ := (le i j).mp lt.le
    have z : c = 0 := by
      by_contra g
      exact lt.not_ge ((le j i).mpr (rev i j g hc))
    exact z ▸ hc
  · intro h
    exact strict i j ⟨0, h⟩ (fun g => nonzero i j h g rfl)

/- Extend the normalized limit linearly. On faster growing sequences the
extension is arbitrary, affecting only coefficients past their leading term. -/
private lemma coordinate (y : SeqR) :
    ∃ L : SeqR →ₗ[ℝ] ℝ, ∀ x c, ratio x y c → L x = c := by
  let V : Submodule ℝ SeqR :=
    { carrier := {x | ∃ c, ratio x y c}
      zero_mem' := by exact ⟨0, by simp [ratio]⟩
      add_mem' := by
        rintro x z ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, by simpa [ratio, add_div] using Tendsto.add ha hb⟩
      smul_mem' := by
        rintro r x ⟨a, ha⟩
        exact ⟨r * a, by simpa [ratio, mul_div_assoc] using
          (tendsto_const_nhds (x := r)).mul ha⟩ }
  have ex (u : V) : ∃ c, ratio u.val y c := u.property
  choose f hf using ex
  let F : V →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := by
        intro u v
        apply tendsto_nhds_unique (hf (u + v))
        simpa [add_div] using Tendsto.add (hf u) (hf v)
      map_smul' := by
        intro r u
        change f (r • u) = r * f u
        apply tendsto_nhds_unique (hf (r • u))
        simpa [mul_div_assoc] using (tendsto_const_nhds (x := r)).mul (hf u) }
  obtain ⟨L, hL⟩ := F.exists_extend
  refine ⟨L, fun x c h => ?_⟩
  let u : V := ⟨x, c, h⟩
  exact (DFunLike.congr_fun hL u).trans (tendsto_nhds_unique (hf u) h)

/- A linear choice of representatives for germs. -/
private lemma representatives :
    ∃ P : SeqR →ₗ[ℝ] SeqR, ∀ x, P x = 0 ↔ ∀ᶠ n in atTop, x n = 0 := by
  let Z : Submodule ℝ SeqR :=
    { carrier := {x | ∀ᶠ n in atTop, x n = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro x y hx hy
        change ∀ᶠ n in atTop, (x + y) n = 0
        filter_upwards [show ∀ᶠ n in atTop, x n = 0 from hx,
          show ∀ᶠ n in atTop, y n = 0 from hy] with n h g
        simp [h, g]
      smul_mem' := by
        intro r x hx
        change ∀ᶠ n in atTop, (r • x) n = 0
        filter_upwards [show ∀ᶠ n in atTop, x n = 0 from hx] with n h
        simp [h] }
  obtain ⟨W, hw⟩ := Z.exists_isCompl
  exact ⟨W.projection Z hw.symm, fun _ => Submodule.projection_apply_eq_zero_iff hw.symm⟩

end FiniteTransfer

open FiniteTransfer

theorem OMA.solution : type_of% @OMA.S_mo_129288_c2.main := by
  classical
  intro ι inst x nz cmp
  obtain ⟨d, bound, ord⟩ := ranks x nz cmp
  choose L hL using fun i => coordinate (x i)
  obtain ⟨P, hP⟩ := representatives
  let N := Fintype.card ι + 1
  let row (k : ℕ) : SeqR →ₗ[ℝ] ℝ :=
    if k < N then
      if h : ∃ i, d i = k then L h.choose else 0
    else (LinearMap.proj (k - N)).comp P
  have small (i) : d i < N := Nat.lt_succ_of_le (bound i)
  have tail (n : ℕ) (u) : row (n + N) u = P u n := by
    simp [row]
  have kill (u : SeqR) (hu : ∀ᶠ n in atTop, u n = 0) (k) : row k u = 0 := by
    have hz (i) : L i u = 0 := by
      apply hL
      apply tendsto_const_nhds.congr'
      filter_upwards [hu] with n hn
      simp [hn]
    by_cases hk : k < N
    · simp only [row, if_pos hk]
      split
      · exact hz _
      · rfl
    · simp [row, hk, (hP u).mpr hu]
  let p (i : ι) : PowerSeries ℝ := PowerSeries.mk fun k => row k (x i)
  have coeff (k i) : PowerSeries.coeff k (p i) = row k (x i) :=
    PowerSeries.coeff_mk _ _
  refine ⟨p, d, fun i => ⟨?_, ?_⟩, ord, fun a => ?_⟩
  · have e : ∃ j, d j = d i := ⟨i, rfl⟩
    rw [coeff, show row (d i) = L e.choose by simp [row, small i, e]]
    obtain ⟨c, hc, h⟩ := (ord i e.choose).1.mp e.choose_spec.symm
    rwa [hL _ _ _ h]
  · intro k hk
    rw [coeff]
    simp only [row, if_pos (hk.trans (small i))]
    split
    · next e => exact hL _ _ _ ((ord i e.choose).2.mp (e.choose_spec.trans_lt hk))
    · rfl
  · let u : SeqR := ∑ i, a i • x i
    have ev (n) : u n = ∑ i, a i * x i n := by
      simp [u, Finset.sum_apply]
    have eq (k) : PowerSeries.coeff k (∑ i, a i • p i) = row k u := by
      simp only [u, map_sum, map_smul, coeff]
    constructor
    · intro h
      have z : P u = 0 := by
        funext n
        rw [← tail, ← eq, h, map_zero]
        rfl
      simpa only [ev] using (hP u).mp z
    · intro h
      have hu : ∀ᶠ n in atTop, u n = 0 := by simpa only [ev] using h
      apply PowerSeries.ext
      intro k
      rw [eq, kill u hu, map_zero]
