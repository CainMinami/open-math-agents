import OMAStatements.S_mo_104812

noncomputable section

namespace Diagonal

open Filter Set Topology

abbrev Rate := ℕ → ℕ
def Dom (a b : Rate) : Prop := ∀ᶠ n in atTop, a n ≤ b n

lemma reflDom (b : Rate) : Dom b b := Eventually.of_forall (fun _ => le_rfl)
lemma transDom {a b c : Rate} (h : Dom a b) (j : Dom b c) : Dom a c := by
  filter_upwards [h,j] with n hn jn using le_trans hn jn

lemma dominate {ι : Type} [Encodable ι] (a : ι → Rate) :
    ∃ b : Rate, ∀ i, Dom (a i) b := by
  let b : Rate := fun n => (Finset.range (n+1)).sup fun j =>
    ((Encodable.decode (α := ι) j).map (fun i => a i n)).getD 0
  refine ⟨b, fun i => ?_⟩
  filter_upwards [eventually_ge_atTop (Encodable.encode i)] with n hn
  have hm : Encodable.encode i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  simpa [b] using Finset.le_sup (f := fun j =>
    ((Encodable.decode (α := ι) j).map (fun i => a i n)).getD 0) hm

inductive Side where
  | apex
  | branch (h : Rate)

instance : TopologicalSpace Side where
  IsOpen U := Side.apex ∈ U → ∃ b, ∀ h, Dom b h → Side.branch h ∈ U
  isOpen_univ := fun _ => ⟨fun _ => 0, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV ha
    obtain ⟨b,hb⟩ := hU ha.1
    obtain ⟨c,hc⟩ := hV ha.2
    refine ⟨fun n => max (b n) (c n), fun h hh => ⟨hb h ?_, hc h ?_⟩⟩
    · exact transDom (Eventually.of_forall fun n => le_max_left (b n) (c n)) hh
    · exact transDom (Eventually.of_forall fun n => le_max_right (b n) (c n)) hh
  isOpen_sUnion := by
    rintro F hF ⟨U, hUF, ha⟩
    obtain ⟨b,hb⟩ := hF U hUF ha
    exact ⟨b, fun h hh => ⟨U,hUF,hb h hh⟩⟩

def tail (b : Rate) : Set Side
  | .apex => True
  | .branch h => Dom b h

lemma clopenTail (b : Rate) : IsClopen (tail b) := by
  constructor
  · apply isOpen_compl_iff.mp
    exact fun h => (h trivial).elim
  · exact fun _ => ⟨b, fun _ hh => hh⟩

lemma stabilize {ι : Type} [Encodable ι] (c : ι → C(Side, ℝ)) :
    ∃ b : Rate, ∀ h, Dom b h → ∀ i, c i (.branch h) = c i .apex := by
  have ex (p : ι × ℕ) : ∃ b : Rate, ∀ h, Dom b h →
      dist (c p.1 (.branch h)) (c p.1 .apex) < 1 / ((p.2 : ℝ) + 1) := by
    have op : IsOpen ((c p.1) ⁻¹' Metric.ball (c p.1 .apex) (1 / ((p.2 : ℝ) + 1))) :=
      Metric.isOpen_ball.preimage (c p.1).continuous
    exact op (Metric.mem_ball_self (by positivity))
  choose a ha using ex
  obtain ⟨b,hb⟩ := dominate a
  refine ⟨b, fun h hh i => ?_⟩
  by_contra ne
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
  exact (not_lt_of_ge hm.le) (ha (i,m) h (transDom (hb (i,m)) hh))

abbrev X := ℕ × Side × ℝ
abbrev R := C(X, ℝ)

def epsilon (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

def witness : R := ⟨fun x => x.2.2, continuous_snd.comp continuous_snd⟩

def sample (s : Side) (n k : ℕ) : X := (n,s,epsilon k)

lemma constantOnTail (a : R) :
    ∃ b : Rate, ∀ h, Dom b h → ∀ n k,
      a (sample (.branch h) n k) = a (sample .apex n k) := by
  let c (p : ℕ × ℕ) : C(Side,ℝ) :=
    ⟨fun s => a (sample s p.1 p.2), a.continuous.comp (by unfold sample; fun_prop)⟩
  obtain ⟨b,hb⟩ := stabilize c
  exact ⟨b,fun h hh n k => hb h hh (n,k)⟩

lemma small (a : R) :
    ∃ b : Rate, ∀ h, Dom b h → ∀ᶠ n in atTop,
      a (sample (.branch h) n (h n)) * epsilon (h n) < 1/2 := by
  have he : Tendsto epsilon atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ex (n : ℕ) : ∃ N : ℕ, ∀ k ≥ N, a (sample .apex n k) * epsilon k < 1/2 := by
    have hc : Continuous (fun t : ℝ => a (n, Side.apex, t)) := by fun_prop
    have ht := (hc.continuousAt (x := 0)).tendsto.comp he
    have hlim : Tendsto (fun k => a (sample .apex n k) * epsilon k) atTop (𝓝 0) := by
      simpa [sample] using ht.mul he
    exact eventually_atTop.1 (hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))
  choose N hN using ex
  obtain ⟨b,hb⟩ := constantOnTail a
  refine ⟨fun n => max (b n) (N n), fun h hh => ?_⟩
  have hd : Dom b h := transDom (Eventually.of_forall fun n => le_max_left (b n) (N n)) hh
  filter_upwards [hh] with n hn
  rw [hb h hd n (h n)]
  exact hN n _ (le_trans (le_max_right _ _) hn)

abbrev G := Germ (atTop : Filter ℕ) ℝ

-- All eventual equalities along a diagonal become literal equalities in G.
def diagonal (s : Side) (h : Rate) : R →+* G :=
  (Germ.coeRingHom atTop).comp (RingHom.pi fun n =>
    (ContinuousMap.evalAlgHom ℝ ℝ (sample s n (h n))).toRingHom)

def vanishing (K : Ideal G) (pos : Rate → Side) : Ideal R :=
  ⨅ h : Rate, K.comap (diagonal (pos h) h)

lemma strong (K : Ideal G) [K.IsMaximal] (pos : Rate → Side) :
    OMA.S_mo_104812.IsInfOfMaximal (vanishing K pos) := by
  refine ⟨Set.range (fun h => K.comap (diagonal (pos h) h)), ?_,rfl⟩
  rintro _ ⟨h,rfl⟩
  apply Ideal.comap_isMaximal_of_surjective
  intro g
  induction g using Germ.inductionOn with
  | _ v => exact ⟨⟨fun x => v x.1, (continuous_of_discreteTopology (f := v)).comp continuous_fst⟩,rfl⟩

abbrev I (K : Ideal G) := vanishing K (fun _ => .apex)
abbrev J (K : Ideal G) := vanishing K Side.branch

lemma mem {K : Ideal G} {pos : Rate → Side} {a : R} :
    a ∈ vanishing K pos ↔ ∀ h, diagonal (pos h) h a ∈ K := by
  simp [vanishing, Ideal.mem_comap]

lemma outside (K : Ideal G) (hK : K.IsMaximal) : witness ∉ I K ⊔ J K := by
  rintro hm
  obtain ⟨g,hg,j,hj,heq⟩ := Submodule.mem_sup.mp hm
  obtain ⟨b,hb⟩ := constantOnTail g
  have eq : diagonal (.branch b) b g = diagonal .apex b g :=
    Germ.coe_eq.mpr (Eventually.of_forall fun n => hb b (reflDom _) n (b n))
  have unit : IsUnit (fun n => epsilon (b n)) := by
    apply Pi.isUnit_iff.mpr
    intro n
    apply isUnit_iff_ne_zero.mpr
    unfold epsilon
    positivity
  have inK : diagonal (.branch b) b witness ∈ K := by
    rw [← heq, map_add, eq]
    exact K.add_mem (mem.mp hg b) (mem.mp hj b)
  exact hK.ne_top (K.eq_top_of_isUnit_mem inK (unit.map (Germ.coeRingHom atTop)))

-- Cut the positive part off away from a clopen tail. It now vanishes
-- eventually on every branch and is unchanged at the apex.
lemma correction (K : Ideal G) (a : R) :
    (⟨fun x => 2 * max (a x * witness x - 1/2) 0, by fun_prop⟩ : R) ∈ I K ⊔ J K := by
  classical
  obtain ⟨b,hb⟩ := small a
  let v : R := ⟨fun x => 2 * max (a x * witness x - 1/2) 0, by fun_prop⟩
  let S := (fun x : X => x.2.1) ⁻¹' tail b
  let w : R := ⟨S.indicator v, ((clopenTail b).preimage
    (continuous_fst.comp continuous_snd)).continuous_indicator v.continuous⟩
  refine Submodule.mem_sup.mpr ⟨v-w,mem.mpr ?_,w,mem.mpr ?_,sub_add_cancel _ _⟩
  · intro h
    rw [map_sub, sub_eq_zero.mpr (show diagonal .apex h v = diagonal .apex h w from
      Germ.coe_eq.mpr (Eventually.of_forall fun n =>
        (Set.indicator_of_mem (s := S) (a := sample .apex n (h n)) trivial v).symm))]
    exact K.zero_mem
  · intro h
    suffices diagonal (.branch h) h w = 0 by rw [this]; exact K.zero_mem
    apply Germ.coe_eq.mpr
    by_cases hd : Dom b h
    · filter_upwards [hb h hd] with n hn
      let x := sample (.branch h) n (h n)
      change S.indicator v x = 0
      rw [Set.indicator_of_mem (show x ∈ S from hd)]
      change 2 * max (a x * witness x - 1/2) 0 = 0
      change a x * witness x < 1 / 2 at hn
      rw [max_eq_right (sub_nonpos.mpr hn.le), mul_zero]
    · exact Eventually.of_forall fun n =>
        Set.indicator_of_notMem (s := S) (a := sample (.branch h) n (h n)) hd v

end Diagonal

open Diagonal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104812.main) := by
  intro all
  obtain ⟨K, hm⟩ := Ideal.exists_maximal G
  let _ : K.IsMaximal := hm
  obtain ⟨S, hS, heq⟩ := all X (I K) (J K)
    (strong K (fun _ => .apex)) (strong K Side.branch)
  apply outside K hm
  rw [heq, Ideal.mem_sInf]
  intro M hM
  have h := hS M hM
  by_contra hn
  obtain ⟨a,i,hi,he⟩ := h.exists_inv hn
  have hv := correction K a
  rw [heq] at hv
  apply h.ne_top
  apply M.eq_top_of_isUnit_mem (M.add_mem hi (sInf_le hM hv))
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro x
  have e := congrArg (fun f : R => f x) he
  change a x * witness x + i x = 1 at e
  change i x + 2 * max (a x * witness x - 1/2) 0 ≠ 0
  linarith [le_max_left (a x * witness x - 1/2) 0, le_max_right (a x * witness x - 1/2) 0]
