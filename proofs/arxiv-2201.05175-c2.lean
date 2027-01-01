import OMAStatements.S_arxiv_2201_05175_c2
import Mathlib

namespace P2201
open OMA.S_arxiv_2201_05175_c2 MeasureTheory

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

def sh {A : Type} (n : ℤ → A) : ℤ → A := fun i => n (i + 1)

lemma sh_meas {A : Type} [MeasurableSpace A] : Measurable (sh (A := A)) := by unfold sh; fun_prop

lemma step_meas : Measurable fun p : (ℤ → ℕ) × (ℤ → Bool) => step p.1 p.2 := by
  rw [measurable_pi_iff]
  intro i
  have h : Measurable fun q : ℕ × ℕ × ℕ × Bool × Bool =>
      ((q.1 : ℤ) + flux q.2.1 q.1 q.2.2.2.1 - flux q.1 q.2.2.1 q.2.2.2.2).toNat := measurable_of_countable _
  exact h.comp (f := fun p : (ℤ → ℕ) × (ℤ → Bool) => (p.1 i, p.1 (i - 1), p.1 (i + 1), p.2 (i - 1), p.2 i))
    (by fun_prop)

lemma emb_meas (b : Bool) : Measurable (emb b) := by
  rw [measurable_pi_iff]; intro i
  exact (measurable_of_countable fun x : Fin 2 => (if (Even i ↔ b = true) then 2 else 0) + (x : ℕ)).comp
    (measurable_pi_apply i)

/-- the two phases -/
def S (b : Bool) : Set (ℤ → ℕ) := {n | ∀ i, n i / 2 = if (Even i ↔ b = true) then 1 else 0}

lemma S_meas (b : Bool) : MeasurableSet (S b) := by
  have : S b = ⋂ i, (fun n : ℤ → ℕ => n i) ⁻¹' {x | x / 2 = if (Even i ↔ b = true) then 1 else 0} := by
    ext n; simp [S]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (MeasurableSet.of_discrete)

def par (n : ℤ → ℕ) : ℤ → Fin 2 := fun i => ⟨n i % 2, Nat.mod_lt _ two_pos⟩

lemma par_meas : Measurable par := by
  rw [measurable_pi_iff]; intro i
  exact (measurable_of_countable fun x : ℕ => (⟨x % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)).comp (measurable_pi_apply i)

def sw (n : ℤ → ℕ) : ℤ → ℕ := fun i => n i % 2 + 2 * (1 - n i / 2)

lemma sw_meas : Measurable sw := by
  rw [measurable_pi_iff]; intro i
  exact (measurable_of_countable fun x : ℕ => x % 2 + 2 * (1 - x / 2)).comp (measurable_pi_apply i)

lemma alt {n : ℤ → ℕ} {b : Bool} (h : n ∈ S b) (i : ℤ) : n i / 2 + n (i + 1) / 2 = 1 := by
  have h1 := h i; have h2 := h (i + 1)
  rw [h1, h2]
  cases b <;> by_cases hi : Even i <;> simp [hi, Int.even_add_one]

lemma flip {P Q : Prop} [Decidable P] [Decidable Q] {b : Bool} {x y : ℕ} (e : Q ↔ ¬ P)
    (h : x = if (P ↔ b = true) then 1 else 0) (h2 : x + y = 1) : y = if (Q ↔ b = true) then 1 else 0 := by
  cases b <;> by_cases hp : P <;> simp [e, hp] at h ⊢ <;> omega

lemma alt' {n : ℤ → ℕ} (h : ∀ i, n i / 2 + n (i + 1) / 2 = 1) : n ∈ S true ∨ n ∈ S false := by
  have key : ∀ b : Bool, (n 0 / 2 = if b then 1 else 0) → n ∈ S b := by
    intro b h0 i
    induction i using Int.induction_on with
    | zero => simpa [eq_comm] using h0
    | succ k ih => exact flip Int.even_add_one ih (h k)
    | pred k ih =>
      have := h (-(k : ℤ) - 1)
      rw [sub_add_cancel] at this
      have e : Even (-(k : ℤ) - 1) ↔ ¬ Even (-(k : ℤ)) := by
        have := Int.even_add_one (n := -(k : ℤ) - 1)
        rw [sub_add_cancel] at this
        tauto
      exact flip e ih (by omega)
  have h0 := h 0
  rcases Nat.eq_zero_or_pos (n 0 / 2) with h1 | h1
  · right; exact key false (by simpa using h1)
  · left; exact key true (by simp; omega)

lemma step_eq {n : ℤ → ℕ} {b : Bool} (h : n ∈ S b) (c : ℤ → Bool) : step n c = sw n := by
  funext i
  have h1 := alt h i
  have h2 := alt h (i - 1)
  rw [sub_add_cancel] at h2
  simp only [step, sw, flux]
  split_ifs <;> omega

lemma sw_emb (b : Bool) (s : ℤ → Fin 2) : sw (emb b s) = emb (!b) s := by
  funext i
  have := (s i).isLt
  cases b <;> by_cases hi : Even i <;> simp [sw, emb, hi] <;> omega

lemma emb_mem (b : Bool) (s : ℤ → Fin 2) : emb b s ∈ S b := by
  intro i
  have := (s i).isLt
  simp only [emb]; split_ifs <;> omega

lemma emb_par {n : ℤ → ℕ} {b : Bool} (h : n ∈ S b) : emb b (par n) = n := by
  funext i
  have := h i
  simp only [emb, par]; split_ifs at this ⊢ <;> omega

lemma sh_emb (b : Bool) (s : ℤ → Fin 2) : sh (emb b s) = emb (!b) (sh s) := by
  funext i
  cases b <;> by_cases hi : Even i <;> simp [sh, emb, hi, Int.even_add_one]

lemma stat_map {m : Measure (ℤ → ℕ)} [IsProbabilityMeasure m] (h : ∀ᵐ n ∂m, n ∈ S true ∨ n ∈ S false) :
    (m.prod coins).map (fun p => step p.1 p.2) = m.map sw := by
  have h1 : (fun p : (ℤ → ℕ) × (ℤ → Bool) => step p.1 p.2) =ᵐ[m.prod coins] sw ∘ Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    rcases hp with hp | hp <;> exact step_eq hp _
  rw [Measure.map_congr h1, ← Measure.map_map sw_meas measurable_fst, Measure.map_fst_prod]
  simp

lemma marg {m : Measure (ℤ → ℕ)} (h : TransInv m) (f : ℕ → ENNReal) (k : ℤ) :
    ∫⁻ n, f (n k) ∂m = ∫⁻ n, f (n 0) ∂m := by
  have h' : m.map sh = m := h
  have s1 : ∀ k : ℤ, ∫⁻ n, f (n (k + 1)) ∂m = ∫⁻ n, f (n k) ∂m := by
    intro k
    have hf : Measurable fun n : ℤ → ℕ => f (n k) := (measurable_of_countable f).comp (measurable_pi_apply k)
    conv_rhs => rw [← h', lintegral_map hf sh_meas]
    rfl
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [s1, ih]
  | pred k ih => rw [← ih, ← s1, sub_add_cancel]

abbrev ev (x : ℕ) : ENNReal := ((2 * (x / 2) : ℕ) : ENNReal)

lemma two_le {n : ℤ → ℕ} (h : XStar n) (i : ℤ) : (2 : ENNReal) ≤ ev (n i) + ev (n (i + 1)) := by
  have h1 := h i
  have : 2 ≤ 2 * (n i / 2) + 2 * (n (i + 1) / 2) := by omega
  exact_mod_cast this

lemma ev_meas (i : ℤ) : Measurable fun n : ℤ → ℕ => ev (n i) :=
  (measurable_of_countable ev).comp (measurable_pi_apply i)

lemma sum_ev {m : Measure (ℤ → ℕ)} (h : TransInv m) (i : ℤ) :
    ∫⁻ n, (ev (n i) + ev (n (i + 1))) ∂m = evenDensity m + evenDensity m := by
  rw [lintegral_add_left (ev_meas i), marg h ev i, marg h ev (i + 1)]; rfl

lemma lower {m : Measure (ℤ → ℕ)} [IsProbabilityMeasure m] (h : TransInv m) (hX : ∀ᵐ n ∂m, XStar n) :
    1 ≤ evenDensity m := by
  have h1 : (2 : ENNReal) ≤ evenDensity m + evenDensity m := by
    rw [← sum_ev h 0]
    calc (2 : ENNReal) = ∫⁻ _, 2 ∂m := by simp
      _ ≤ _ := lintegral_mono_ae (by filter_upwards [hX] with n hn using two_le hn 0)
  by_contra h2
  push Not at h2
  have := ENNReal.add_lt_add h2 h2
  rw [one_add_one_eq_two] at this
  exact absurd h1 (not_le.2 this)

lemma phases {m : Measure (ℤ → ℕ)} [IsProbabilityMeasure m] (h : TransInv m) (hX : ∀ᵐ n ∂m, XStar n)
    (hd : evenDensity m = 1) : ∀ᵐ n ∂m, n ∈ S true ∨ n ∈ S false := by
  have h1 : ∀ i : ℤ, ∀ᵐ n ∂m, (2 : ENNReal) = ev (n i) + ev (n (i + 1)) := by
    intro i
    apply ae_eq_of_ae_le_of_lintegral_le (f := fun _ => (2 : ENNReal))
      (g := fun n : ℤ → ℕ => ev (n i) + ev (n (i + 1)))
    · filter_upwards [hX] with n hn using two_le hn i
    · simp
    · exact ((ev_meas i).add (ev_meas (i + 1))).aemeasurable
    · rw [sum_ev h, hd]; simp [one_add_one_eq_two]
  filter_upwards [ae_all_iff.2 h1] with n hn
  apply alt'
  intro i
  have h2 : 2 = 2 * (n i / 2) + 2 * (n (i + 1) / 2) := by exact_mod_cast hn i
  omega

lemma family_ae (q : Measure (ℤ → Fin 2)) : ∀ᵐ n ∂(family q), n ∈ S true ∨ n ∈ S false := by
  have hm : MeasurableSet {n | n ∈ S true ∨ n ∈ S false} := (S_meas true).union (S_meas false)
  unfold family
  rw [ae_add_measure_iff]
  constructor <;> apply Measure.ae_smul_measure <;> rw [ae_map_iff (emb_meas _).aemeasurable hm] <;>
    apply ae_of_all <;> intro s
  · exact Or.inl (emb_mem _ s)
  · exact Or.inr (emb_mem _ s)

lemma family_map {q : Measure (ℤ → Fin 2)} {F : (ℤ → ℕ) → (ℤ → ℕ)} (hF : Measurable F)
    {G : (ℤ → Fin 2) → (ℤ → Fin 2)} (hG : Measurable G) (hGq : q.map G = q)
    (h : ∀ b s, F (emb b s) = emb (!b) (G s)) : (family q).map F = family q := by
  have e : ∀ b, (q.map (emb b)).map F = q.map (emb (!b)) := by
    intro b
    rw [Measure.map_map hF (emb_meas b)]
    conv_rhs => rw [← hGq]
    rw [Measure.map_map (emb_meas _) hG]
    congr 1; funext s; exact h b s
  unfold family
  rw [Measure.map_add _ _ hF, Measure.map_smul, Measure.map_smul, e, e]
  simp [add_comm]

lemma family_int (q : Measure (ℤ → Fin 2)) (f : ℕ → ENNReal) :
    ∫⁻ n, f (n 0) ∂(family q) = 1 / 2 * ∫⁻ s, f (2 + (s 0 : ℕ)) ∂q + 1 / 2 * ∫⁻ s, f (s 0 : ℕ) ∂q := by
  have hf : Measurable fun n : ℤ → ℕ => f (n 0) := (measurable_of_countable f).comp (measurable_pi_apply 0)
  unfold family
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map hf (emb_meas _),
    lintegral_map hf (emb_meas _)]
  simp [emb]

lemma half2 : (1 / 2 : ENNReal) * 2 = 1 := by
  rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

lemma half_add (x : ENNReal) : 1 / 2 * x + 1 / 2 * x = x := by
  rw [← two_mul, ← mul_assoc, mul_comm 2, half2, one_mul]

lemma fwd {m : Measure (ℤ → ℕ)} [IsProbabilityMeasure m] (h : TransInv m) (hs : Stationary m)
    (hX : ∀ᵐ n ∂m, XStar n) (hd : evenDensity m = 1) :
    ∃ q : Measure (ℤ → Fin 2), IsProbabilityMeasure q ∧ TransInv q ∧ m = family q := by
  have hp := phases h hX hd
  have hsw : m.map sw = m := by rw [← stat_map hp]; exact hs
  refine ⟨m.map par, Measure.isProbabilityMeasure_map par_meas.aemeasurable, ?_, ?_⟩
  · show (m.map par).map sh = m.map par
    rw [Measure.map_map sh_meas par_meas]
    have h' : m.map sh = m := h
    conv_rhs => rw [← h', Measure.map_map par_meas sh_meas]
    rfl
  · have hsym : ∀ U : Set (ℤ → Fin 2), MeasurableSet U → m (par ⁻¹' U ∩ S true) = m (par ⁻¹' U ∩ S false) := by
      intro U hU
      conv_lhs => rw [← hsw, Measure.map_apply sw_meas ((par_meas hU).inter (S_meas true))]
      apply measure_congr
      filter_upwards [hp] with n hn
      have hpar : par (sw n) = par n := by
        funext i; apply Fin.ext; simp only [par, sw]; omega
      apply propext
      show (par (sw n) ∈ U ∧ sw n ∈ S true) ↔ (par n ∈ U ∧ n ∈ S false)
      rw [hpar]
      have h3 : sw n ∈ S true ↔ n ∈ S false := by
        constructor <;> intro h4 i
        · have h5 := h4 i
          have h6 : n i / 2 = 0 ∨ n i / 2 = 1 := by
            rcases hn with hn | hn <;> have h7 := hn i <;> split_ifs at h7 <;> omega
          simp only [sw] at h5
          by_cases hi : Even i <;> simp [hi] at h5 ⊢ <;> omega
        · have h5 := h4 i
          simp only [sw]
          by_cases hi : Even i <;> simp [hi] at h5 ⊢ <;> omega
      rw [h3]
    have hdis : Disjoint (S true) (S false) := by
      rw [Set.disjoint_left]; intro n h1 h2
      have h3 := h1 0; have h4 := h2 0
      simp at h3 h4; omega
    have hsplit : ∀ T : Set (ℤ → ℕ), MeasurableSet T → m T = m (T ∩ S true) + m (T ∩ S false) := by
      intro T hT
      rw [← measure_union (hdis.mono Set.inter_subset_right Set.inter_subset_right) (hT.inter (S_meas false))]
      apply measure_congr
      filter_upwards [hp] with n hn
      apply propext
      show n ∈ T ↔ (n ∈ T ∧ n ∈ S true) ∨ (n ∈ T ∧ n ∈ S false)
      tauto
    ext T hT
    have hb : ∀ b, T ∩ S b = par ⁻¹' (emb b ⁻¹' T) ∩ S b := by
      intro b; ext n
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by show emb b (par n) ∈ T; rwa [emb_par h2], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by have h1 : emb b (par n) ∈ T := h1; rwa [emb_par h2] at h1, h2⟩
    have hU : ∀ b, MeasurableSet (emb b ⁻¹' T) := fun b => emb_meas b hT
    have hh : ∀ b, 1 / 2 * m (par ⁻¹' (emb b ⁻¹' T)) = m (T ∩ S b) := by
      intro b
      rw [hsplit _ (par_meas (hU b)), hb b]
      cases b
      · rw [hsym _ (hU false), mul_add, half_add]
      · rw [← hsym _ (hU true), mul_add, half_add]
    rw [hsplit T hT, ← hh true, ← hh false]
    simp only [family, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (emb_meas _) hT, Measure.map_apply (emb_meas _) hT, Measure.map_apply par_meas (hU _),
      Measure.map_apply par_meas (hU _)]

lemma bwd {q : Measure (ℤ → Fin 2)} [IsProbabilityMeasure q] (h : TransInv q) [IsProbabilityMeasure (family q)] :
    TransInv (family q) ∧ Stationary (family q) ∧ (∀ᵐ n ∂(family q), XStar n) ∧ evenDensity (family q) = 1 := by
  refine ⟨family_map sh_meas sh_meas h sh_emb, ?_, ?_, ?_⟩
  · unfold Stationary
    rw [stat_map (family_ae q)]
    exact family_map sw_meas measurable_id Measure.map_id sw_emb
  · filter_upwards [family_ae q] with n hn i
    have := hn.elim (fun h => alt h i) (fun h => alt h i)
    omega
  · have h1 := family_int q ev
    have h2 : ∀ x : Fin 2, ev (2 + (x : ℕ)) = 2 ∧ ev (x : ℕ) = 0 := by
      intro x; fin_cases x <;> simp [ev]
    simp only [fun x => (h2 x).1, fun x => (h2 x).2] at h1
    refine h1.trans ?_
    simp [-one_div, half2]

lemma fam_prob (q : Measure (ℤ → Fin 2)) [IsProbabilityMeasure q] : IsProbabilityMeasure (family q) := by
  constructor
  have := family_int q (fun _ => 1)
  simpa [-one_div, half_add] using this

lemma dens (q : Measure (ℤ → Fin 2)) [IsProbabilityMeasure q] :
    ∫⁻ n, (n 0 : ENNReal) ∂(family q) = 1 + q {s | s 0 = 1} := by
  have h1 := family_int q (fun x => (x : ENNReal))
  have hm : MeasurableSet {s : ℤ → Fin 2 | s 0 = 1} := measurable_pi_apply 0 (measurableSet_singleton 1)
  have h2 : ∫⁻ s, (((s 0 : Fin 2) : ℕ) : ENNReal) ∂q = q {s | s 0 = 1} := by
    rw [← lintegral_indicator_one hm]
    congr 1; funext s
    have : ∀ x : Fin 2, ((x : ℕ) : ENNReal) = if x = 1 then 1 else 0 := by intro x; fin_cases x <;> simp
    rw [this]; simp [Set.indicator_apply]
  have h3 : ∫⁻ s, ((2 + ((s 0 : Fin 2) : ℕ) : ℕ) : ENNReal) ∂q = 2 + q {s | s 0 = 1} := by
    rw [← h2]
    simp only [Nat.cast_add]
    rw [lintegral_add_left measurable_const]; simp
  rw [h1, h2, h3, mul_add, half2, add_assoc, half_add]

end P2201

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175_c2.main := by
  refine ⟨fun m hm => ⟨fun h => P2201.fwd h.1 h.2.1 h.2.2.1 h.2.2.2, ?_⟩, fun m hm h hX => P2201.lower h hX,
    fun q hq => ⟨P2201.fam_prob q, P2201.dens q⟩⟩
  rintro ⟨q, hq, h, rfl⟩
  exact P2201.bwd h
