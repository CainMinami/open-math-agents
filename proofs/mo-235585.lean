import OMAStatements.S_mo_235585
import Mathlib

/-!
# Batched coupon collection with arbitrary quotas

For a nonempty set of deficient types, the probability that a batch covers it per coupon purchased is increasing with batch size. The batch operators commute. Summing their finite-horizon comparison and using the tail formula gives the comparison of expected purchase costs.
-/

section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open OMA.S_mo_235585

namespace BatchQuota

abbrev Quota (n : ℕ) := Fin n → ℕ

def reduce {n : ℕ} (m : Quota n) (s : Fin n → Bool) : Quota n :=
  fun i => m i - if s i then 1 else 0

noncomputable def mass (n k : ℕ) (s : Fin n → Bool) : ℝ≥0∞ :=
  if (univ.filter fun i => s i = true).card = k then (n.choose k : ℝ≥0∞)⁻¹ else 0

noncomputable def fail {n : ℕ} (m : Quota n) : ℝ≥0∞ := if m = 0 then 0 else 1

noncomputable def K {n : ℕ} (k : ℕ) (f : Quota n → ℝ≥0∞) (m : Quota n) : ℝ≥0∞ :=
  ∑ s, mass n k s * f (reduce m s)

lemma Kmono {n : ℕ} (k : ℕ) {f g : Quota n → ℝ≥0∞} (h : ∀ m, f m ≤ g m) (m : Quota n) :
    K k f m ≤ K k g m :=
  sum_le_sum fun _ _ => mul_le_mul_right (h _) _

lemma Kscale {n : ℕ} (k : ℕ) (a : ℝ≥0∞) (f : Quota n → ℝ≥0∞) (m : Quota n) :
    K k (fun v => a * f v) m = a * K k f m := by
  simp only [K, mul_sum, mul_left_comm]

lemma Kadd {n : ℕ} (k : ℕ) (f g : Quota n → ℝ≥0∞) (m : Quota n) :
    K k (fun v => f v + g v) m = K k f m + K k g m := by
  simp only [K, mul_add, sum_add_distrib]

lemma Kcomm {n : ℕ} (k l : ℕ) (f : Quota n → ℝ≥0∞) (m : Quota n) :
    K k (K l f) m = K l (K k f) m := by
  have h (s t) : reduce (reduce m s) t = reduce (reduce m t) s :=
    funext fun _ => Nat.sub_right_comm _ _ _
  simp only [K, mul_sum]
  rw [sum_comm]
  simp only [h, mul_left_comm]

lemma Ktsum {n : ℕ} (k : ℕ) (f : ℕ → Quota n → ℝ≥0∞) (m : Quota n) :
    K k (fun v => ∑' t, f t v) m = ∑' t, K k (f t) m := by
  simp only [K, ← ENNReal.tsum_mul_left]
  exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm

lemma Ksum {n : ℕ} (k : ℕ) (f : ℕ → Quota n → ℝ≥0∞) (T : ℕ) (m : Quota n) :
    K k (fun v => ∑ t ∈ range T, f t v) m = ∑ t ∈ range T, K k (f t) m := by
  simp only [K, mul_sum]
  exact sum_comm

lemma containing (n k : ℕ) (D : Finset (Fin n)) :
    ((univ.powersetCard k).filter (D ⊆ ·)).card * n.choose D.card = n.choose k * k.choose D.card := by
  by_cases h : D.card ≤ k
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ, Fintype.card_fin,
      Nat.choose_mul h, Nat.mul_comm]
  · rw [filter_false_of_mem fun S hS hD => h ((card_le_card hD).trans_eq (mem_powersetCard.1 hS).2),
      Nat.choose_eq_zero_of_lt (not_le.1 h), card_empty, zero_mul, mul_zero]

lemma rateMono {k l d : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hd : 0 < d) :
    l * k.choose d ≤ k * l.choose d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk.trans_le hkl).ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply Nat.le_of_mul_le_mul_right (c := d+1) _ d.succ_pos
  rw [mul_assoc, mul_assoc, ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq,
    Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))

lemma failOne {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    (l-k : ℕ) * fail m + (k:ℝ≥0∞) * K l fail m ≤ (l:ℝ≥0∞) * K k fail m := by
  by_cases hz : m = 0
  · have h0 (s) : reduce (0 : Quota n) s = 0 := funext fun _ => Nat.zero_sub _
    simp [hz, K, fail, h0]
  have cnt (j : ℕ) (P : Finset (Fin n) → Prop) [DecidablePred P] :
      (∑ s : Fin n → Bool, if P (univ.filter fun i => s i = true) then mass n j s else 0) =
        (n.choose j : ℝ≥0∞)⁻¹ * ((univ.powersetCard j).filter P).card := by
    refine (Equiv.sum_comp (⟨fun s => univ.filter fun i => s i = true, fun S i => decide (i ∈ S),
      fun s => by ext; simp, fun S => by ext; simp⟩ : (Fin n → Bool) ≃ Finset (Fin n))
      fun S => if P S then (if S.card = j then (n.choose j : ℝ≥0∞)⁻¹ else 0) else 0).trans ?_
    simp only [powersetCard_eq_filter, powerset_univ, filter_filter, ← ite_and, ← sum_filter, sum_const,
      nsmul_eq_mul, and_comm, mul_comm]
  let p (j : ℕ) : ℝ≥0∞ := ∑ s, if reduce m s = 0 then mass n j s else 0
  have tot (j) (hj : j ≤ n) : K j fail m + p j = 1 := by
    have h := cnt j fun _ => True
    simp only [if_true, filter_true, card_powersetCard, card_univ, Fintype.card_fin] at h
    rw [ENNReal.inv_mul_cancel (mod_cast (Nat.choose_pos hj).ne') (by simp)] at h
    rw [← h, K, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by unfold fail; split_ifs <;> simp
  let D : Finset (Fin n) := univ.filter fun i => m i ≠ 0
  have hD : 0 < D.card := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    exact card_pos.2 ⟨i, by simpa [D] using hi⟩
  have key : (l:ℝ≥0∞) * p k ≤ k * p l := by
    by_cases low : ∀ i, m i ≤ 1
    · have cov (s : Fin n → Bool) : reduce m s = 0 ↔ D ⊆ univ.filter fun i => s i = true := by
        simp only [funext_iff, subset_iff, D, mem_filter, mem_univ, true_and]
        exact forall_congr' fun i => by
          simp only [reduce, Pi.zero_apply]; cases s i <;> simp [low i]
      have rate (j) (hj : j ≤ n) : p j * n.choose D.card = j.choose D.card := by
        rw [show p j = _ from (sum_congr rfl fun s _ => if_congr (cov s) rfl rfl).trans (cnt j (D ⊆ ·)),
          mul_assoc, ← Nat.cast_mul, containing, Nat.cast_mul,
          ENNReal.inv_mul_cancel_left (mod_cast (Nat.choose_pos hj).ne') (by simp)]
      rw [← ENNReal.mul_le_mul_iff_left (c := (n.choose D.card : ℝ≥0∞))
        (mod_cast (Nat.choose_pos (D.card_le_univ.trans_eq (Fintype.card_fin n))).ne') (by simp),
        mul_assoc, mul_assoc, rate k (hkl.trans hl), rate l hl]
      exact mod_cast rateMono hk hkl hD
    · have h (s) : reduce m s ≠ 0 := fun h => low fun i => by
        have := congrFun h i
        simp only [reduce, Pi.zero_apply] at this
        split_ifs at this <;> omega
      simp [p, h]
  apply ENNReal.le_of_add_le_add_right (a := (k:ℝ≥0∞) * p l)
    (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (tot l hl).le)))
  rw [fail, if_neg hz, mul_one, add_assoc, ← mul_add, tot l hl, mul_one, ← Nat.cast_add,
    Nat.sub_add_cancel hkl]
  calc (l:ℝ≥0∞) = l * (K k fail m + p k) := by rw [tot k (hkl.trans hl), mul_one]
    _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl key

noncomputable def tail {n : ℕ} (k : ℕ) : ℕ → Quota n → ℝ≥0∞
  | 0 => fail
  | t+1 => K k (tail k t)

noncomputable def V {n : ℕ} (k : ℕ) (m : Quota n) : ℝ≥0∞ := ∑' t : ℕ, tail k t m

lemma potential {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    (l:ℝ≥0∞)*fail m + (k:ℝ≥0∞)*K l (V k) m ≤ (k:ℝ≥0∞)*V k m := by
  have step (t : ℕ) : ∀ m : Quota n, (l-k : ℕ) * tail k t m + (k:ℝ≥0∞) * K l (tail k t) m ≤
      (l:ℝ≥0∞) * K k (tail k t) m := by
    induction t with
    | zero => exact failOne hk hkl hl
    | succ t ih =>
      intro m
      have h := Kmono k ih m
      simp only [Kadd, Kscale] at h
      simpa only [tail, Kcomm l k (tail k t)] using h
  have total : (l-k : ℕ) * V k m + (k:ℝ≥0∞) * K l (V k) m ≤ (l:ℝ≥0∞) * K k (V k) m := by
    unfold V
    rw [Ktsum, Ktsum]
    simpa only [ENNReal.tsum_add, ENNReal.tsum_mul_left] using ENNReal.tsum_le_tsum fun t => step t m
  by_cases hv : V k m = ∞
  · simp [hv, ENNReal.mul_top, hk.ne']
  apply ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (l-k)) hv)
  rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hkl, add_left_comm]
  refine (add_le_add le_rfl total).trans_eq ?_
  rw [← mul_add]
  unfold V
  rw [Ktsum, tsum_eq_zero_add' (f := fun t => tail k t m) ENNReal.summable]
  rfl

lemma meanCmp {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    (l:ℝ≥0∞)*V l m ≤ (k:ℝ≥0∞)*V k m := by
  rw [V, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le fun T => ?_
  induction T generalizing m with
  | zero => simp
  | succ T ih =>
    have h := Kmono l ih m
    simp only [Ksum, Kscale] at h
    rw [sum_range_succ']
    exact (add_le_add h le_rfl).trans ((add_comm _ _).trans_le (potential hk hkl hl m))

def remaining {n t : ℕ} (m : Quota n) (x : Fin t → Fin n → Bool) : Quota n :=
  fun i => m i - ∑ j, if x j i then 1 else 0

lemma wordMean {n : ℕ} (k t : ℕ) (m : Quota n) :
    (∑ x : Fin t → Fin n → Bool, (∏ i, mass n k (x i)) * fail (remaining m x)) = tail k t m := by
  induction t generalizing m with
  | zero => simp [tail]; rfl
  | succ t ih =>
    have cons (s) (y : Fin t → Fin n → Bool) :
        remaining m (Fin.cons s y) = remaining (reduce m s) y := by
      funext i
      simp only [remaining, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, reduce, Nat.sub_sub]
    rw [← (Fin.consEquiv fun _ : Fin (t+1) => Fin n → Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cons,
      mul_assoc, ← mul_sum, ih]
    rfl

/-- Count the unsuccessful prefixes up to the first success, including the infinite case. -/
lemma firstSuccess (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ {s t}, s ≤ t → p s → p t) :
    ((⨅ (t : ℕ) (_ : p t), (t : ℕ∞)) : ℕ∞).toENNReal =
      ∑' t : ℕ, if p t then (0 : ℝ≥0∞) else 1 := by
  by_cases h : ∃ t, p t
  · rw [show (⨅ (t : ℕ) (_ : p t), (t : ℕ∞)) = Nat.find h from
        le_antisymm (iInf₂_le _ (Nat.find_spec h)) (le_iInf₂ fun _ ht => mod_cast Nat.find_min' h ht),
      ENat.toENNReal_coe, tsum_eq_sum (s := range (Nat.find h))]
    · rw [sum_ite_of_false fun t ht => Nat.find_min h (mem_range.1 ht)]
      simp
    · exact fun t ht => if_pos (hp (by simpa using ht) (Nat.find_spec h))
  · simp [not_exists.1 h, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

variable {n k : ℕ} {Ω : Type*} [MeasureSpace Ω] {B : ℕ → Ω → Fin n → Bool}

lemma meanBatches (hb : IsUniformBatches n k B) (m : Quota n) :
    (∫⁻ w, (batchesNeeded m B w : ℝ≥0∞)) = V k m := by
  have hw (t : ℕ) : Measurable fun w (i : Fin t) => B i w := measurable_pi_lambda _ fun i => hb.1 i
  have hf (t : ℕ) : Measurable fun x : Fin t → Fin n → Bool => fail (remaining m x) :=
    measurable_of_finite _
  have series (w : Ω) : (batchesNeeded m B w : ℝ≥0∞) =
      ∑' t : ℕ, fail (remaining m fun i : Fin t => B i w) := by
    refine (firstSuccess _ ?_).trans (tsum_congr fun t => ?_)
    · exact fun h hs i => (hs i).trans (card_le_card (filter_subset_filter _ (range_mono h)))
    unfold fail
    exact if_congr (by simp only [remaining, funext_iff, Pi.zero_apply, Nat.sub_eq_zero_iff_le, card_filter,
      ← Fin.sum_univ_eq_sum_range]) rfl rfl
  simp_rw [series]
  rw [lintegral_tsum fun t => ((hf t).fun_comp (hw t)).aemeasurable]
  refine tsum_congr fun t => ?_
  rw [← wordMean, ← lintegral_map (hf t) (hw t), lintegral_fintype]
  refine sum_congr rfl fun x _ => ?_
  have : (fun w (i : Fin t) => B i w) ⁻¹' {x} = ⋂ i : Fin t, B i ⁻¹' {x i} := by ext; simp [funext_iff]
  rw [mul_comm, Measure.map_apply (hw t) (measurableSet_singleton x), this,
    (hb.2.1.precomp Fin.val_injective).meas_iInter fun i => ⟨_, measurableSet_singleton (x i), rfl⟩]
  exact congrArg (· * _) (prod_congr rfl fun i _ => hb.2.2 _ _)

end BatchQuota

theorem OMA.solution : type_of% @OMA.S_mo_235585.main := by
  intro n m k l hk hkl hl Ω Ω' _ _ _ _ B B' hb hb'
  rw [lintegral_const_mul' _ _ (by simp),lintegral_const_mul' _ _ (by simp),
    BatchQuota.meanBatches hb', BatchQuota.meanBatches hb]
  exact BatchQuota.meanCmp hk hkl hl m
end
