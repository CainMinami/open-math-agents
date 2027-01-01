import OMAStatements.S_mo_446314_c2

open OMA.S_mo_446314_c2 MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Thinning

variable {a b : Rate} {x y : Times}

-- A sparse stream uses zero for rejected points. Compact it by the rank of
-- each retained point, so the lower history reveals no rejected indices.
def idx (y : Times) : ℕ → ℕ
  | 0 => 0
  | n+1 => idx y n + if 0 < y n then 1 else 0

def pack (y : Times) : Times := fun k =>
  ∑' i, if 0 < y i ∧ idx y i = k then y i else 0

lemma idx_meas (n : ℕ) : Measurable (fun y => idx y n) := by
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    simp only [idx]
    exact ih.add (Measurable.ite (measurableSet_lt measurable_const
      (measurable_pi_apply n)) measurable_const measurable_const)

lemma pack_meas : Measurable pack := by
  refine measurable_pi_lambda _ fun k => Measurable.tsum fun i => ?_
  exact Measurable.ite ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_eq_fun (idx_meas i) measurable_const)) (measurable_pi_apply i) measurable_const

lemma idx_mono (y : Times) : Monotone (idx y) := by
  exact monotone_nat_of_le_succ fun n => by simp [idx]

lemma idx_lt {i j : ℕ} (hi : 0 < y i) (h : i < j) : idx y i < idx y j :=
  lt_of_lt_of_le (by simp [idx, hi] : idx y i < idx y (i+1)) (idx_mono y h)

lemma idx_le (y : Times) (i : ℕ) : idx y i ≤ i := by
  induction i with
  | zero => simp [idx]
  | succ n ih => rw [idx]; split <;> omega

lemma idx_hit {k i : ℕ} (h : k < idx y i) : ∃ j < i, 0 < y j ∧ idx y j = k := by
  induction i with
  | zero => simp [idx] at h
  | succ i ih =>
    by_cases hk : k < idx y i
    · obtain ⟨j,hj,hp,he⟩ := ih hk
      exact ⟨j, by omega, hp, he⟩
    · rw [idx] at h
      split at h
      · exact ⟨i, by omega, by assumption, by omega⟩
      · omega

lemma pack_at {i : ℕ} (hi : 0 < y i) : pack y (idx y i) = y i := by
  unfold pack
  rw [tsum_eq_single i, if_pos ⟨hi,rfl⟩]
  intro j hj
  refine if_neg fun ⟨hp,he⟩ => ?_
  rcases lt_or_gt_of_ne hj with h|h
  · exact (idx_lt hp h).ne he
  · exact (idx_lt hi h).ne he.symm

lemma pack_cases (y : Times) (k : ℕ) :
    pack y k = 0 ∨ ∃ i, 0 < y i ∧ idx y i = k := by
  by_cases h : ∃ i, 0 < y i ∧ idx y i = k
  · exact .inr h
  · left
    push Not at h
    simp [pack, show ∀ i, ¬(0 < y i ∧ idx y i = k) from fun i a => h i a.1 a.2]

def Sparse (y x : Times) := ∀ i, 0 < y i → y i = x i

lemma pack_incl (h : Sparse y x) : Included (pack y) x := by
  intro k hk
  rcases pack_cases y k with e | ⟨i,hi,rfl⟩
  · simp [e] at hk
  · exact ⟨i, (h i hi).symm.trans (pack_at hi).symm⟩

lemma pack_reg (hx : Regular x) (h : Sparse y x) : Regular (pack y) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    rcases pack_cases y k with e | ⟨i,hi,rfl⟩
    · simp [e]
    · exact (pack_at hi).symm ▸ hi.le
  · intro k hk l hl
    rcases pack_cases y k with e | ⟨i,hi,rfl⟩
    · simp [e] at hk
    obtain ⟨j,hj,hp,rfl⟩ := idx_hit hl
    rw [pack_at hi,pack_at hp,h i hi,h j hp]
    exact hx.2.1 i (by rwa [← h i hi]) j hj
  · intro T
    obtain ⟨n,hn⟩ := hx.2.2 T
    refine ⟨n,fun k hk hp => ?_⟩
    rcases pack_cases y k with e | ⟨i,hi,rfl⟩
    · simp [e] at hp
    rw [pack_at hi, h i hi]
    exact hn i (hk.trans (idx_le y i)) (by rwa [← h i hi])

lemma pack_sum (y : Times) (f : ℝ → ℝ≥0∞) (hf : f 0 = 0) :
    (∑' k, f (pack y k)) = ∑' i, if 0 < y i then f (y i) else 0 := by
  calc
    _ = ∑' k, ∑' i, if 0 < y i ∧ idx y i = k then f (y i) else 0 := by
      apply tsum_congr
      intro k
      by_cases h : ∃ i, 0 < y i ∧ idx y i = k
      · obtain ⟨i,hi,rfl⟩ := h
        rw [pack_at hi, tsum_eq_single i, if_pos ⟨hi,rfl⟩]
        intro j hj
        refine if_neg fun ⟨hp,he⟩ => ?_
        rcases lt_or_gt_of_ne hj with h|h
        · exact (idx_lt hp h).ne he
        · exact (idx_lt hi h).ne he.symm
      · push Not at h
        simp [pack, show ∀ i, ¬(0 < y i ∧ idx y i = k) from fun i a => h i a.1 a.2, hf]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro i
      rw [tsum_eq_single (idx y i)]
      · simp
      · intro k hk
        exact if_neg fun h => hk h.2.symm


lemma past_meas : Measurable (fun p : ℝ × Times => past p.2 p.1) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold past
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

lemma idx_past (hx : Regular x) (h : Sparse y x) {i : ℕ} {t : ℝ}
    (hp : 0 < y i) (ht : y i < t) : idx (past y t) i = idx y i := by
  have he : ∀ j < i, past y t j = y j ∨ y j ≤ 0 := by
    intro j hj
    by_cases hv : 0 < y j
    · left
      rw [past, if_pos]
      rw [h j hv]
      rw [h i hp] at ht
      exact (hx.2.1 i (by rwa [← h i hp]) j hj).2.trans ht
    · exact .inr (le_of_not_gt hv)
  suffices ∀ n ≤ i, idx (past y t) n = idx y n from this _ le_rfl
  intro n
  induction n with
  | zero => simp [idx]
  | succ n ih =>
    intro hn
    rw [idx,idx,ih (by omega)]
    rcases he n hn with he|he
    · rw [he]
    · have he' : past y t n ≤ 0 := by unfold past; split <;> simp [he]
      simp [not_lt.mpr he, not_lt.mpr he']

lemma pack_past (hx : Regular x) (h : Sparse y x) (t : ℝ) :
    pack (past y t) = past (pack y) t := by
  funext k
  by_cases ex : ∃ i, 0 < y i ∧ y i < t ∧ idx y i = k
  · obtain ⟨i,hi,ht,rfl⟩ := ex
    have he : past y t i = y i := if_pos ht
    have hp : 0 < past y t i := he.symm ▸ hi
    have e := pack_at hp
    rw [idx_past hx h hi ht,he] at e
    simp [past,pack_at hi,ht] at e ⊢
    exact e
  · have hz : pack (past y t) k = 0 := by
      rcases pack_cases (past y t) k with e|⟨i,hp,he⟩
      · exact e
      unfold past at hp
      split at hp
      next ht => exact False.elim (ex ⟨i,hp,ht,(idx_past hx h hp ht).symm.trans he⟩)
      · simp at hp
    rw [hz]
    rcases pack_cases y k with e|⟨i,hi,rfl⟩
    · simp [past,e]
    have hn : ¬y i < t := fun ht => ex ⟨i,hi,ht,rfl⟩
    simp [past,pack_at hi,hn]

def prob (a b : Rate) (t : ℝ) (l h : Times) : ℝ≥0 := a (t,l) / b (t,h)

def scan (a b : Rate) (x u : Times) : ℕ → Times
  | 0 => fun _ => 0
  | n+1 => fun j =>
    if j = n then
      if u n < (prob a b (x n) (pack (scan a b x u n)) (past x (x n)) : ℝ)
      then x n else 0
    else scan a b x u n j

def raw (a b : Rate) (x u : Times) : Times := fun n => scan a b x u (n+1) n
def thin (a b : Rate) (x u : Times) : Times := pack (raw a b x u)

lemma raw_at (x u : Times) (n : ℕ) :
    raw a b x u n = if u n < (prob a b (x n) (pack (scan a b x u n))
      (past x (x n)) : ℝ) then x n else 0 := by simp [raw, scan]

lemma raw_sparse (x u : Times) : Sparse (raw a b x u) x := by
  intro i hi
  rw [raw_at] at hi ⊢
  split <;> simp_all

lemma raw_zero (u : Times) {i : ℕ} (hi : x i = 0) : raw a b x u i = 0 := by
  rw [raw_at, hi]; simp

lemma scan_eq (x u : Times) (n j : ℕ) :
    scan a b x u n j = if j < n then raw a b x u j else 0 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    by_cases hj : j = n
    · subst j; simp [raw]
    · simp only [scan,if_neg hj,ih]
      simp [(show j < n + 1 ↔ j < n by omega)]

lemma scan_marks {u v : Times} (x : Times) {n : ℕ} (h : ∀ j < n, u j = v j) :
    scan a b x u n = scan a b x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,ih (fun j hj => h j (by omega)),h n (by omega)]

lemma past_at (hx : Regular x) {i : ℕ} (hi : 0 < x i) (j : ℕ) :
    past x (x i) j = if j < i then x j else 0 := by
  by_cases hj : j < i
  · simp [past,hj,(hx.2.1 i hi j hj).2]
  · by_cases hp : 0 < x j
    · have hl : x i ≤ x j := by
        rcases (le_of_not_gt hj).eq_or_lt with e|e
        · exact le_of_eq (congrArg x e)
        · exact (hx.2.1 j hp i e).2.le
      simp [past,hj,not_lt.mpr hl]
    · have hz := le_antisymm (le_of_not_gt hp) (hx.1 j)
      simp [past,hj,hz]

lemma raw_past (hx : Regular x) (u : Times) (t : ℝ) :
    raw a b (past x t) u = past (raw a b x u) t := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : 0 < x n
    · by_cases ht : x n < t
      · have hs : scan a b (past x t) u n = scan a b x u n := by
          funext j
          rw [scan_eq,scan_eq]
          split
          next hj =>
            rw [ih j hj]
            have hl := (hx.2.1 n hp j hj).2.trans ht
            unfold past
            rw [raw_at]
            split <;> simp [*]
          · rfl
        have he : past (past x t) (x n) = past x (x n) := by
          funext j
          unfold past
          split
          · rfl
          next hj => simp [not_lt.mpr (ht.le.trans (le_of_not_gt hj))]
        have hn : past x t n = x n := if_pos ht
        rw [raw_at,hs,hn,he]
        change _ = if raw a b x u n < t then raw a b x u n else 0
        rw [raw_at]
        split <;> simp [*]
      · rw [raw_zero u (show past x t n = 0 from if_neg ht)]
        unfold past
        rw [raw_at]
        split <;> simp
    · have hn := le_antisymm (le_of_not_gt hp) (hx.1 n)
      rw [raw_zero u (show past x t n = 0 by simp [past,hn])]
      simp [past,raw_zero u hn]

lemma thin_past (hx : Regular x) (u : Times) (t : ℝ) :
    thin a b (past x t) u = past (thin a b x u) t := by
  unfold thin
  rw [raw_past hx,pack_past hx (raw_sparse x u)]

lemma thin_at (hx : Regular x) (u : Times) {n : ℕ} (hn : 0 < x n) :
    thin a b (past x (x n)) u = pack (scan a b x u n) := by
  unfold thin
  rw [raw_past hx]
  congr 1
  funext j
  rw [scan_eq]
  unfold past
  rw [raw_at]
  have e := past_at hx hn j
  unfold past at e
  split
  · exact e
  · simp


section Measurability

variable {Ω : Type} [MeasurableSpace Ω] {t : Ω → ℝ} {l r : Ω → Times}
  {u : Ω → Times} {F : Test}

lemma mpast (hr : Measurable r) (ht : Measurable t) :
    Measurable (fun w => past (r w) (t w)) :=
  past_meas.comp (ht.prodMk hr)

lemma mprob (ha : Measurable a) (hb : Measurable b)
    (ht : Measurable t) (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun w => prob a b (t w) (l w) (r w)) :=
  (ha.comp (ht.prodMk hl)).div (hb.comp (ht.prodMk hr))

lemma mscan (ha : Measurable a) (hb : Measurable b)
    (hr : Measurable r) (hu : Measurable u) (n : ℕ) :
    Measurable (fun w => scan a b (r w) (u w) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine measurable_pi_lambda _ fun j => ?_
    simp only [scan]
    by_cases hj : j = n
    · simp only [if_pos hj]
      have hn := (measurable_pi_apply n).comp hr
      exact Measurable.ite (measurableSet_lt ((measurable_pi_apply n).comp hu)
        (mprob ha hb hn (pack_meas.comp ih) (mpast hr hn)).coe_nnreal_real)
        hn measurable_const
    · simp only [if_neg hj]
      exact (measurable_pi_apply j).comp ih

lemma mthin (ha : Measurable a) (hb : Measurable b)
    (hr : Measurable r) (hu : Measurable u) :
    Measurable (fun w => thin a b (r w) (u w)) :=
  pack_meas.comp (measurable_pi_lambda _ fun n =>
    (measurable_pi_apply n).comp (mscan ha hb hr hu (n+1)))

lemma mjumps (hF : Measurable F) : Measurable (jumps F) := by
  apply Measurable.tsum
  intro i
  have hi : Measurable (fun y : Times => y i) := measurable_pi_apply i
  exact Measurable.ite (measurableSet_lt measurable_const hi)
    (hF.comp (hi.prodMk (mpast measurable_id hi))) measurable_const

lemma mcomp (ha : Measurable a) (hF : Measurable F) : Measurable (compensator a F) := by
  let H : Times × ℝ → ℝ × Times := fun z => (z.2, past z.1 z.2)
  have mH : Measurable H := measurable_snd.prodMk (mpast measurable_fst measurable_snd)
  exact ((hF.comp mH).mul (ha.comp mH).coe_nnreal_ennreal).lintegral_prod_right'

end Measurability

def U : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure U where
  measure_univ := by simp [U,Real.volume_Ico]

def M : Measure Times := Measure.infinitePi (fun _ : ℕ => U)
instance : IsProbabilityMeasure M := by unfold M; infer_instance

lemma prob_le {p q : ℝ≥0} (h : p ≤ q) : p / q ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  exact (div_le_iff₀ (pos_of_ne_zero hq)).2 (by simpa)

lemma unif (p : ℝ≥0) (hp : p ≤ 1) (c : ℝ≥0∞) :
    (∫⁻ v, if v < (p : ℝ) then c else 0 ∂U) = c * p := by
  have h : Iio (p : ℝ) ∩ Ico 0 1 = Ico 0 (p : ℝ) := by
    have h' : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    ext v
    simp only [mem_inter_iff,mem_Iio,mem_Ico]
    exact ⟨fun a => ⟨a.2.1,a.1⟩,fun a => ⟨a.2,a.1,a.2.trans_le h'⟩⟩
  change (∫⁻ v in Ico (0 : ℝ) 1, (Iio (p : ℝ)).indicator (fun _ => c) v) = _
  rw [setLIntegral_indicator measurableSet_Iio,h,setLIntegral_const,Real.volume_Ico,
    sub_zero,ENNReal.ofReal_coe_nnreal]

-- The current label is independent of every statistic of earlier labels.
def truncate (n : ℕ) (u : Times) : Times := fun i => if i < n then u i else 0

lemma trunc_meas (n : ℕ) : Measurable (truncate n) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold truncate
  by_cases h : i < n <;> simp only [h, if_true, if_false] <;> fun_prop

lemma fresh (n : ℕ) : IndepFun (truncate n) (fun u => u n) M := by
  have hi : iIndepFun (fun (i : ℕ) (u : Times) => u i) M :=
    iIndepFun_infinitePi (P := fun _ : ℕ => U) (X := fun _ v => v) (by fun_prop)
  have hh := hi.indepFun_finset (Finset.range n) {n} (by simp) (by fun_prop)
  let f : (↥(Finset.range n) → ℝ) → Times :=
    fun v i => if h : i < n then v ⟨i,Finset.mem_range.mpr h⟩ else 0
  have mf : Measurable f := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold f
    by_cases h : i < n
    · simp only [dif_pos h]; fun_prop
    · simp only [dif_neg h]; fun_prop
  have H := hh.comp mf (measurable_pi_apply (⟨n, by simp⟩ : ↥({n} : Finset ℕ)))
  have he : (f ∘ fun u : Times => fun i : ↥(Finset.range n) => u i) = truncate n := by
    funext u i
    by_cases h : i < n <;> simp [f,truncate,h]
  rw [he] at H
  exact H

lemma integrate_mark (n : ℕ) (G : Times → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    (∫⁻ u, G (truncate n u) (u n) ∂M) =
      ∫⁻ u, ∫⁻ v, G (truncate n u) v ∂U ∂M := by
  have h1 := trunc_meas n
  have h2 : Measurable (fun u : Times => u n) := measurable_pi_apply n
  have e := (fresh n).map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable
  have ev : M.map (fun u => u n) = U := Measure.infinitePi_map_eval (fun _ : ℕ => U) n
  rw [ev] at e
  change (∫⁻ u, Function.uncurry G (truncate n u, u n) ∂M) = _
  rw [← lintegral_map hG (h1.prodMk h2), e, lintegral_prod _ hG.aemeasurable,
    lintegral_map hG.lintegral_prod_right' h1]
  rfl


variable {F : Test}

def weight (a b : Rate) (F : Test) (u : Times) : Test := fun p =>
  F (p.1,thin a b p.2 u) * prob a b p.1 (thin a b p.2 u) p.2

lemma mweight {Ω : Type} [MeasurableSpace Ω] {u : Ω → Times} {p : Ω → ℝ × Times}
    (ha : Measurable a) (hb : Measurable b) (hF : Measurable F)
    (hu : Measurable u) (hp : Measurable p) :
    Measurable (fun w => weight a b F (u w) (p w)) := by
  have hl := mthin ha hb hp.snd hu
  exact (hF.comp (hp.fst.prodMk hl)).mul
    (mprob ha hb hp.fst hl hp.snd).coe_nnreal_ennreal

lemma incl_past (h : Included y x) (t : ℝ) :
    Included (past y t) (past x t) := by
  intro i hi
  unfold past at hi ⊢
  split at hi
  next ht =>
    obtain ⟨j,hj⟩ := h i hi
    exact ⟨j,by rw [hj]⟩
  · simp at hi

lemma bound (ho : Ordered a b) (hx : Regular x) (u : Times) {t : ℝ} (ht : 0 < t) :
    a (t,thin a b (past x t) u) ≤ b (t,past x t) := by
  rw [thin_past hx]
  exact ho t ht _ _ (pack_reg hx (raw_sparse x u)) hx (incl_past (pack_incl (raw_sparse x u)) t)

lemma rate_mul {p q : ℝ≥0} (h : p ≤ q) : (↑(p / q) : ℝ≥0∞) * q = p := by
  rw [← ENNReal.coe_mul]
  by_cases hq : q = 0
  · have hp : p = 0 := le_antisymm (h.trans_eq hq) zero_le
    simp [hq,hp]
  rw [div_mul_cancel₀ _ hq]

lemma comp_eq (ho : Ordered a b) (hx : Regular x) (u : Times) :
    compensator b (weight a b F u) x = compensator a F (thin a b x u) := by
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change F (t,thin a b (past x t) u) * (↑(a (t,thin a b (past x t) u) /
    b (t,past x t)) : ℝ≥0∞) * b (t,past x t) = _
  rw [mul_assoc,rate_mul (bound ho hx u ht),thin_past hx]

-- Integrate a single decision, keeping the upper path fixed.
lemma single_mark (ha : Measurable a) (hb : Measurable b) (ho : Ordered a b)
    (hF : Measurable F) (hx : Regular x) (n : ℕ) :
    (∫⁻ u, if 0 < raw a b x u n then
      F (raw a b x u n, past (thin a b x u) (raw a b x u n)) else 0 ∂M) =
    (∫⁻ u, if 0 < x n then weight a b F u (x n,past x (x n)) else 0 ∂M) := by
  by_cases hn : 0 < x n
  case neg =>
    have hz := le_antisymm (le_of_not_gt hn) (hx.1 n)
    simp [raw_zero _ hz,hz]
  let l : Times → Times := fun u => pack (scan a b x u n)
  let p : Times → ℝ≥0 := fun u => prob a b (x n) (l u) (past x (x n))
  let c : Times → ℝ≥0∞ := fun u => F (x n,l u)
  have hl : Measurable l := pack_meas.comp (mscan ha hb measurable_const measurable_id n)
  have hp : Measurable p := mprob ha hb measurable_const hl measurable_const
  have hc : Measurable c := hF.comp (measurable_const.prodMk hl)
  have hlt (u : Times) : l (truncate n u) = l u := by
    unfold l
    rw [scan_marks (u := truncate n u) (v := u) x (n := n)
      (fun j hj => by simp [truncate,hj])]
  have hla (u : Times) : thin a b (past x (x n)) u = l u := thin_at hx u hn
  have hpt (u : Times) : p (truncate n u) = p u := by simp only [p,hlt]
  have hct (u : Times) : c (truncate n u) = c u := by simp only [c,hlt]
  let G : Times → ℝ → ℝ≥0∞ := fun u v => if v < (p u : ℝ) then c u else 0
  have hG : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_lt measurable_snd (hp.coe_nnreal_real.comp measurable_fst))
      (hc.comp measurable_fst) measurable_const
  calc
    _ = ∫⁻ u, G (truncate n u) (u n) ∂M := by
      apply lintegral_congr
      intro u
      simp only [G,hpt,hct]
      have hh : past (thin a b x u) (x n) = l u := (thin_past hx u _).symm.trans (hla u)
      rw [raw_at]
      change (if 0 < (if u n < (p u : ℝ) then x n else 0) then _ else _) = _
      by_cases hu : u n < (p u : ℝ)
      · simp only [p,l] at hu
        simp [p,c,l,hu,hn,hh]
      · simp only [p,l] at hu
        simp [p,l,hu]
    _ = _ := by
      rw [integrate_mark n G hG]
      apply lintegral_congr
      intro u
      have hp1 : p u ≤ 1 := by
        have he := bound ho hx u hn
        rw [hla] at he
        exact prob_le he
      simp only [G,hpt,hct,unif _ hp1,if_pos hn]
      simp only [weight,hla,c,p]

lemma avg_jumps (ha : Measurable a) (hb : Measurable b) (ho : Ordered a b)
    (hF : Measurable F) (hx : Regular x) :
    (∫⁻ u, jumps F (thin a b x u) ∂M) = ∫⁻ u, jumps (weight a b F u) x ∂M := by
  have eq (u : Times) : jumps F (thin a b x u) =
      ∑' n, if 0 < raw a b x u n then
        F (raw a b x u n,past (thin a b x u) (raw a b x u n)) else 0 := by
    exact pack_sum (raw a b x u) (fun t => if 0 < t then F (t,past (thin a b x u) t)
      else 0) (by simp) |>.trans (tsum_congr fun n => by split <;> simp_all)
  simp only [eq]
  unfold jumps
  rw [lintegral_tsum,lintegral_tsum]
  · exact tsum_congr (single_mark ha hb ho hF hx)
  · intro i
    by_cases hi : 0 < x i
    · simp only [if_pos hi]
      exact (mweight ha hb hF measurable_id measurable_const).aemeasurable
    · simp [hi]
  · intro i
    have mr : Measurable (fun u => raw a b x u i) :=
      (measurable_pi_apply i).comp (mscan ha hb measurable_const measurable_id (i+1))
    have mt : Measurable (fun u => thin a b x u) := mthin ha hb measurable_const measurable_id
    exact (Measurable.ite (measurableSet_lt measurable_const mr)
      (hF.comp (mr.prodMk (mpast mt mr))) measurable_const).aemeasurable


lemma mAll {Ω : Type} [MeasurableSpace Ω] {p : Ω → ℕ → Prop}
    (h : ∀ i, MeasurableSet {w | p w i}) : MeasurableSet {w | ∀ i, p w i} := by
  rw [ofPred_forall]; exact MeasurableSet.iInter h

lemma mEx {Ω : Type} [MeasurableSpace Ω] {p : Ω → ℕ → Prop}
    (h : ∀ i, MeasurableSet {w | p w i}) : MeasurableSet {w | ∃ i, p w i} := by
  rw [ofPred_exists]; exact MeasurableSet.iUnion h

lemma mImp {Ω : Type} [MeasurableSpace Ω] {p q : Ω → Prop}
    (hp : MeasurableSet {w | p w}) (hq : MeasurableSet {w | q w}) :
    MeasurableSet {w | p w → q w} := by
  simp only [imp_iff_not_or, ofPred_or]
  exact hp.compl.union hq

lemma mReg : MeasurableSet {x | Regular x} := by
  have hp (i : ℕ) : MeasurableSet {x : Times | 0 < x i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  unfold Regular
  rw [ofPred_and,ofPred_and]
  refine (mAll fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (MeasurableSet.inter ?_ ?_)
  · refine mAll fun n => mImp (hp n) (mAll fun i => mImp (.const (i < n)) ?_)
    exact (hp i).inter (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply n))
  · have he (x : Times) :
        (∀ T : ℝ, ∃ n : ℕ, ∀ i ≥ n, 0 < x i → T < x i) ↔
        (∀ m : ℕ, ∃ n : ℕ, ∀ i ≥ n, 0 < x i → (m : ℝ) < x i) := by
      refine ⟨fun h m => h m,fun h T => ?_⟩
      obtain ⟨m,hm⟩ := exists_nat_gt T
      obtain ⟨n,hn⟩ := h m
      exact ⟨n,fun i hi hi' => hm.trans (hn i hi hi')⟩
    simp only [he]
    exact mAll fun _ => mEx fun n => mAll fun i => mImp (.const (i ≥ n))
      (mImp (hp i) (measurableSet_lt measurable_const (measurable_pi_apply i)))

lemma mIncl : MeasurableSet {z : Times × Times | Included z.1 z.2} := by
  unfold Included
  refine mAll fun i => mImp (measurableSet_lt measurable_const (by fun_prop)) (mEx fun j => ?_)
  exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

def lower (a b : Rate) (z : Times × Times) : Times := thin a b z.1 z.2

lemma transfer {Q : Measure Times} (ha : Measurable a) (hb : Measurable b)
    (ho : Ordered a b) (hq : HasIntensity Q b) :
    HasIntensity ((Q.prod M).map (lower a b)) a := by
  let _ := hq.1
  have ml : Measurable (lower a b) := mthin ha hb measurable_fst measurable_snd
  have hr : ∀ᵐ z ∂Q.prod M, Regular z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hq.2.1
  refine ⟨Measure.isProbabilityMeasure_map ml.aemeasurable,?_,?_⟩
  · rw [ae_map_iff ml.aemeasurable mReg]
    exact hr.mono fun z hz => pack_reg hz (raw_sparse z.1 z.2)
  intro F hF
  let J : Times × Times → ℝ≥0∞ := fun z => jumps (weight a b F z.2) z.1
  let C : Times × Times → ℝ≥0∞ := fun z => compensator a F (lower a b z)
  have mJ : Measurable J := by
    apply Measurable.tsum
    intro i
    have mi : Measurable (fun z : Times × Times => z.1 i) := by fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const mi)
      (mweight ha hb hF measurable_snd (mi.prodMk (mpast measurable_fst mi))) measurable_const
  have mC : Measurable C := (mcomp ha hF).comp ml
  rw [lintegral_map (mjumps hF) ml,lintegral_map (mcomp ha hF) ml]
  calc
    _ = ∫⁻ z, J z ∂Q.prod M := by
      rw [lintegral_prod (fun z => jumps F (lower a b z)) ((mjumps hF).comp ml).aemeasurable,
        lintegral_prod J mJ.aemeasurable]
      exact lintegral_congr_ae (hq.2.1.mono fun _ hx => avg_jumps ha hb ho hF hx)
    _ = ∫⁻ z, C z ∂Q.prod M := by
      rw [lintegral_prod_symm J mJ.aemeasurable,lintegral_prod_symm C mC.aemeasurable]
      apply lintegral_congr
      intro u
      have mw : Measurable (weight a b F u) := mweight ha hb hF measurable_const measurable_id
      exact (hq.2.2 _ mw).trans (lintegral_congr_ae (hq.2.1.mono fun _ hx => comp_eq ho hx u))

end Thinning

open Thinning

theorem OMA.solution : type_of% @OMA.S_mo_446314_c2.main := by
  intro P Q a b ha hb _ hq unique ho
  let _ := hq.1
  let pair : Times × Times → Times × Times := fun z => (lower a b z,z.1)
  have ml : Measurable (lower a b) := mthin ha hb measurable_fst measurable_snd
  have mp : Measurable pair := ml.prodMk measurable_fst
  refine ⟨(Q.prod M).map pair,Measure.isProbabilityMeasure_map mp.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst mp]
    exact unique _ (transfer ha hb ho hq)
  · rw [Measure.map_map measurable_snd mp]
    change (Q.prod M).map Prod.fst = Q
    simp [Measure.map_fst_prod]
  · rw [ae_map_iff mp.aemeasurable mIncl]
    exact Filter.Eventually.of_forall fun z => pack_incl (raw_sparse z.1 z.2)

end
