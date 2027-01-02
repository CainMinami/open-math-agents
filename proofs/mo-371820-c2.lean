import OMAStatements.S_mo_371820_c2

namespace OMA.S_mo_371820_c2
noncomputable section
open Finset

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : Vec m}
  {β : Interference n} {ε : ℝ}

private def price (k : Grid β ε) : ℝ := ∑ i, (level k i + mesh n ε)

private def attainable (A : Matrix (Fin m) (Fin n) ℝ) (p : Vec m)
    (k : Grid β ε) : Prop :=
  ∃ x ∈ feasible A p, ∀ i, level k i ≤ term β x i

private lemma noise_pos (hβ : ∀ i j, 0 < β i j) {x : Vec n}
    (hx : ∀ i, 0 ≤ x i) (i : Fin n) : 0 < 1 + ∑ j, β j i * x j :=
  add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun j _ => mul_nonneg (hβ j i).le (hx j))

private lemma threshold (hβ : ∀ i j, 0 < β i j) {x : Vec n}
    (hx : ∀ i, 0 ≤ x i) (i : Fin n) (t : ℝ) :
    t ≤ term β x i ↔ (Real.exp t - 1) * (1 + ∑ j, β j i * x j) ≤ x i := by
  have hd := noise_pos hβ hx i
  have hp := add_pos_of_pos_of_nonneg (one_pos : (0 : ℝ) < 1)
    (div_nonneg (hx i) hd.le)
  rw [term, Real.le_log_iff_exp_le hp, ← le_div_iff₀ hd, sub_le_iff_le_add']

private lemma cover (hβ : ∀ i j, 0 < β i j) (he : 0 < ε)
    {x : Vec n} (hx : x ∈ feasible A p) :
    ∃ k : Grid β ε, attainable A p k ∧ rate β x ≤ price k := by
  have hd : 0 < mesh n ε := by unfold mesh; positivity
  have hpos (i : Fin n) := div_nonneg (hx.1 i) (noise_pos hβ hx.1 i).le
  have hcap (i : Fin n) : term β x i ≤ Real.log (1 + 1 / β i i) := by
    apply Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (hpos i))
    apply add_le_add_right
    rw [div_le_div_iff₀ (noise_pos hβ hx.1 i) (hβ i i), one_mul, mul_comm]
    have hsum : β i i * x i ≤ ∑ j, β j i * x j :=
      single_le_sum (f := fun j => β j i * x j)
        (fun j _ => mul_nonneg (hβ j i).le (hx.1 j)) (mem_univ i)
    exact hsum.trans (le_add_of_nonneg_left zero_le_one)
  let k : Grid β ε := fun i =>
    ⟨⌊term β x i / mesh n ε⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (hcap i) hd.le))⟩
  refine ⟨k, ⟨x, hx, fun i => ?_⟩, sum_le_sum fun i _ => ?_⟩
  · have ht : 0 ≤ term β x i := Real.log_nonneg (le_add_of_nonneg_right (hpos i))
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
  · have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (term β x i / mesh n ε))
    rw [add_mul, one_mul] at h
    exact h.le

private lemma price_bound (he : 0 < ε) {k : Grid β ε} (hk : attainable A p k) :
    ∃ x ∈ feasible A p, price k < rate β x + ε := by
  obtain ⟨x, hx, hi⟩ := hk
  refine ⟨x, hx, ?_⟩
  have hs : (n : ℝ) * mesh n ε < ε := by
    rw [mesh, ← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith
  unfold price rate
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_lt_add_of_le_of_lt (sum_le_sum fun i _ => hi i) hs

private lemma single_plan (hβ : ∀ i j, 0 < β i j)
    {k : Grid β ε} (hk : attainable A p k) : price k ∈ score '' region A p β ε := by
  classical
  obtain ⟨x, hx, hi⟩ := hk
  let z : Plan β ε := (fun l => if l = k then 1 else 0, fun l => if l = k then x else 0)
  refine ⟨z, ⟨by simp [z], ?_⟩, ?_⟩
  · intro l
    by_cases hl : l = k
    · subst l
      simpa [z] using And.intro hx.1 (And.intro hx.2
        (show ∀ i, (Real.exp (level k i) - 1) * (1 + ∑ j, β j i * x j) ≤ x i from
          fun i => (threshold hβ hx.1 i _).mp (hi i)))
    · simp [z, hl]
  · simp [score, z, ite_mul, price]

private lemma recover (hβ : ∀ i j, 0 < β i j) {z : Plan β ε}
    (hz : z ∈ region A p β ε) (k : Grid β ε) (ht : 0 < z.1 k) :
    attainable A p k := by
  obtain ⟨_, hy, hA, hB⟩ := hz.2 k
  let x : Vec n := fun i => z.2 k i / z.1 k
  have hx (i : Fin n) : 0 ≤ x i := div_nonneg (hy i) ht.le
  refine ⟨x, ⟨hx, fun r => ?_⟩, fun i => (threshold hβ hx i _).mpr ?_⟩
  · simp only [x, ← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ ht, mul_comm]
    exact hA r
  · simp only [x, ← mul_div_assoc, ← sum_div]
    have h (s : ℝ) : 1 + s / z.1 k = (z.1 k + s) / z.1 k := by
      rw [add_div, div_self ht.ne']
    rw [h, ← mul_div_assoc, div_le_div_iff_of_pos_right ht]
    exact hB i

private lemma nonempty_iff (hβ : ∀ i j, 0 < β i j) (he : 0 < ε) :
    (region A p β ε).Nonempty ↔ (feasible A p).Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero (hz.1.trans_ne one_ne_zero)
    obtain ⟨x, hx, _⟩ := recover hβ hz k (lt_of_le_of_ne (hz.2 k).1 (Ne.symm hk))
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk, _⟩ := cover hβ he hx
    obtain ⟨z, hz, _⟩ := single_plan hβ hk
    exact ⟨z, hz⟩

private lemma optimum (hβ : ∀ i j, 0 < β i j) (he : 0 < ε)
    (hf : (feasible A p).Nonempty) :
    ∃ u, IsGreatest (score '' region A p β ε) u ∧
      u ∈ upperBounds (rate β '' feasible A p) ∧
      ∃ x ∈ feasible A p, u < rate β x + ε := by
  classical
  let s := univ.filter (fun k : Grid β ε => attainable A p k)
  have mem (k : Grid β ε) : k ∈ s ↔ attainable A p k := by simp [s]
  obtain ⟨x, hx⟩ := hf
  obtain ⟨j, hj, _⟩ := cover hβ he hx
  obtain ⟨k, hk, hmax⟩ := exists_max_image s price ⟨j, (mem j).mpr hj⟩
  have ha := (mem k).mp hk
  refine ⟨price k, ⟨single_plan hβ ha, ?_⟩, ?_, price_bound he ha⟩
  · rintro _ ⟨z, hz, rfl⟩
    calc
      score z ≤ ∑ l, z.1 l * price k := by
        apply sum_le_sum
        intro l _
        rcases (hz.2 l).1.eq_or_lt with hl | hl
        · simp [← hl]
        · exact mul_le_mul_of_nonneg_left
            (hmax l ((mem l).mpr (recover hβ hz l hl))) hl.le
      _ = price k := by rw [← sum_mul, hz.1, one_mul]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨l, hl, hle⟩ := cover hβ he hy
    exact hle.trans (hmax l ((mem l).mpr hl))

private lemma mix_sum {ι : Type} [Fintype ι] (a b : ℝ) (c x y : ι → ℝ) :
    ∑ i, c i * (a * x i + b * y i) = a * ∑ i, c i * x i + b * ∑ i, c i * y i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma convex_region : Convex ℝ (region A p β ε) := by
  intro x hx y hy a b ha hb hab
  constructor
  · change ∑ k, (a * x.1 k + b * y.1 k) = 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.1, hy.1, mul_one, mul_one, hab]
  intro k
  obtain ⟨hxw, hxv, hxA, hxB⟩ := hx.2 k
  obtain ⟨hyw, hyv, hyA, hyB⟩ := hy.2 k
  refine ⟨add_nonneg (mul_nonneg ha hxw) (mul_nonneg hb hyw),
    fun i => add_nonneg (mul_nonneg ha (hxv i)) (mul_nonneg hb (hyv i)), ?_, ?_⟩
  · intro r
    change ∑ i, A r i * (a * x.2 k i + b * y.2 k i) ≤
      (a * x.1 k + b * y.1 k) * p r
    rw [mix_sum a b (A r) (x.2 k) (y.2 k), add_mul, mul_assoc, mul_assoc b]
    exact add_le_add (mul_le_mul_of_nonneg_left (hxA r) ha)
      (mul_le_mul_of_nonneg_left (hyA r) hb)
  · intro i
    change (Real.exp (level k i) - 1) * ((a * x.1 k + b * y.1 k) +
      ∑ j, β j i * (a * x.2 k j + b * y.2 k j)) ≤ a * x.2 k i + b * y.2 k i
    rw [mix_sum a b (fun j => β j i) (x.2 k) (y.2 k)]
    calc
      _ = a * ((Real.exp (level k i) - 1) * (x.1 k + ∑ j, β j i * x.2 k j)) +
          b * ((Real.exp (level k i) - 1) * (y.1 k + ∑ j, β j i * y.2 k j)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hxB i) ha)
        (mul_le_mul_of_nonneg_left (hyB i) hb)

private lemma concave_score : ConcaveOn ℝ (region A p β ε) score := by
  refine ⟨convex_region, ?_⟩
  intro x _ y _ a b _ _ _
  change a * (∑ k, x.1 k * price k) + b * (∑ k, y.1 k * price k) ≤
    ∑ k, (a * x.1 k + b * y.1 k) * price k
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

end
end OMA.S_mo_371820_c2

open OMA.S_mo_371820_c2

theorem OMA.solution : type_of% @OMA.S_mo_371820_c2.main := by
  intro m n A p β hβ
  refine ⟨fun ε he => ⟨convex_region, concave_score, nonempty_iff hβ he,
    optimum hβ he⟩, ?_⟩
  intro hf
  obtain ⟨u, _, hub, _⟩ := optimum hβ zero_lt_one hf
  have hv := isLUB_csSup (hf.image (rate β)) ⟨u, hub⟩
  refine ⟨_, hv, ?_, ?_⟩
  · rintro w ⟨ε, he, hw⟩
    obtain ⟨t, ht, htub, _⟩ := optimum hβ he hf
    exact (hv.2 htub).trans (hw.2 ht.1)
  · intro w hw
    apply le_of_forall_pos_lt_add
    intro ε he
    obtain ⟨t, ht, _, x, hx, hgap⟩ := optimum hβ he hf
    have hwt : w ≤ t := hw (show t ∈ lpOptima A p β from ⟨ε, he, ht⟩)
    exact (hwt.trans_lt hgap).trans_le
      (add_le_add_left (hv.1 (Set.mem_image_of_mem _ hx)) ε)
