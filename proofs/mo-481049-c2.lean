import OMAStatements.S_mo_481049_c2

open Set MeasureTheory ProbabilityTheory OMA.S_mo_481049_c2
open scoped ENNReal

namespace GridProof

variable {T a : ℝ} {d n : ℕ} {q : ℕ → Time T}
  {P : Measure (Paths T d)} [IsProbabilityMeasure P]

private lemma sample_cont (t : Fin n → Time T) :
    Continuous (sample (d := d) t) := by
  unfold sample
  exact continuous_pi fun i => continuous_eval_const (t i)

private lemma survive_closed (t : Fin n → Time T) :
    IsClosed (survive d a t) := by
  unfold survive
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i).norm

private lemma pass_mono {m : ℕ} (hm : m ≤ n) {w : Paths T d}
    (hw : sample (grid q n) w ∈ survive d a (grid q n)) :
    sample (grid q m) w ∈ survive d a (grid q m) :=
  fun i => hw ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

private lemma pass_all (hq : DenseRange q) (w : Paths T d) :
    (∀ m, sample (grid q m) w ∈ survive d a (grid q m)) ↔ w ∈ growth T d a := by
  constructor
  · intro hw s
    refine hq.induction_on (p := fun u => a * u.val ≤ ‖w u‖) s ?_ ?_
    · exact isClosed_le (continuous_const.mul continuous_subtype_val) w.continuous.norm
    · exact fun i => hw (i+1) ⟨i, Nat.lt_succ_self i⟩
  · exact fun h m i => h (grid q m i)

private lemma match_mono {m : ℕ} (hm : m ≤ n) {v w : Paths T d}
    (h : sample (grid q n) v = sample (grid q n) w) :
    sample (grid q m) v = sample (grid q m) w :=
  funext fun i => congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

private lemma in_compact (hq : DenseRange q) {K : Set (Paths T d)} (hK : IsCompact K)
    (w : Paths T d) (hw : ∀ m, sample (grid q m) w ∈ sample (grid q m) '' K) :
    w ∈ K := by
  let F := fun m : ℕ => K ∩ {v | sample (grid q m) v = sample (grid q m) w}
  have hc (m : ℕ) : IsCompact (F m) :=
    hK.inter_right (isClosed_eq (sample_cont _) continuous_const)
  have hn (m : ℕ) : (F m).Nonempty := by
    obtain ⟨v, hv, he⟩ := hw m
    exact ⟨v, hv, he⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun i _ h => ⟨h.1, match_mono (Nat.le_succ i) h.2⟩) hn (hc 0) (fun i => (hc i).isClosed)
  have hall := mem_iInter.mp hv
  have he : (⇑v) = (⇑w) := by
    apply hq.equalizer v.continuous w.continuous
    exact funext fun i => congrFun (hall (i+1)).2 ⟨i, Nat.lt_succ_self i⟩
  exact (DFunLike.ext' he : v = w) ▸ (hall 0).1

private lemma grid_measure (hP : Wiener P) (q : ℕ → Time T)
    (B : ∀ m : ℕ, Set (Fin m → Vec d)) (hc : ∀ m, IsClosed (B m))
    (hm : Antitone fun m => sample (grid q m) ⁻¹' B m)
    (A : Set (Paths T d)) (ha : ∀ w, (∀ m, sample (grid q m) w ∈ B m) ↔ w ∈ A) :
    P A = ⨅ m, gaussianGrid d (grid q m) (B m) := by
  have he : A = ⋂ m, sample (grid q m) ⁻¹' B m :=
    Set.ext fun w => by rw [mem_iInter]; exact (ha w).symm
  rw [he, hm.measure_iInter (μ := P)
    (fun m => ((hc m).preimage (sample_cont _)).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact iInf_congr fun m => by
    rw [← hP m (grid q m), Measure.map_apply (sample_cont _).measurable (hc m).measurableSet]

private lemma compact_measure (hP : Wiener P) (hq : DenseRange q)
    {K : Set (Paths T d)} (hK : IsCompact K) :
    P (growth T d a ∩ K) = joint a q K := by
  refine grid_measure hP q
    (fun m => survive d a (grid q m) ∩ sample (grid q m) '' K)
    (fun m => (survive_closed _).inter (hK.image (sample_cont _)).isClosed) ?_ _ ?_
  · intro m n hmn w hw
    obtain ⟨v, hv, he⟩ := hw.2
    exact ⟨pass_mono hmn hw.1, v, hv, match_mono hmn he⟩
  · intro w
    exact ⟨fun h => ⟨(pass_all hq w).mp (fun m => (h m).1),
      in_compact hq hK w (fun m => (h m).2)⟩,
      fun h m => ⟨(pass_all hq w).mpr h.1 m, w, h.2, rfl⟩⟩

end GridProof

open GridProof

theorem OMA.solution : type_of% @OMA.S_mo_481049_c2.main := by
  intro d _ T a _ _ P inst hP q hq
  have he : P (growth T d a) = mass d a q :=
    grid_measure hP q (fun m => survive d a (grid q m)) (fun _ => survive_closed _)
      (fun _ _ h _ hw => pass_mono h hw) _ (pass_all hq)
  refine ⟨he, fun hz => cond_eq_zero_of_meas_eq_zero (he.trans hz), fun hp => ?_⟩
  have : IsProbabilityMeasure (cond P (growth T d a)) :=
    cond_isProbabilityMeasure (he ▸ hp)
  refine ⟨inferInstance, fun A hA => ?_⟩
  rw [hA.measure_eq_iSup_isCompact (cond P (growth T d a))]
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun K => iSup_congr fun _ => iSup_congr fun hK => ?_
  rw [cond_apply' hK.isClosed.measurableSet, he, compact_measure hP hq hK]
