import FormalConjectures.ErdosProblems.«573»

/-!
# A quantitative upper bound for the C₄,C₅-free variant of Erdős 573

The project credits @Genbox with the first proof. Keep the incumbent's cycle
witnesses and the disjoint good-path argument. Reindex around the second edge:
there are at least (d(v)-2)₊ (d(w)-2)₊ good paths per dart (v,w).
A supporting inequality for this product in terms of the inverse degrees
gives (n/2)^(3/2)+n for n ≥ 32.
-/
-- Source: https://www.erdosproblems.com/573
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b30a2461d03f943f0c574537237cf39e61aa3a4e/proofs/Erdos573.erdos_573.variants.c4_c5.lean (via LTS Wiki)
open Finset SimpleGraph
namespace OMA.C45
theorem c4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ⊑ G :=
  (cycleGraph_isContained_iff (by decide)).2 ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))),
    Walk.isCycle_iff_isPath_tail_and_le_length.2
      ⟨by simp [Walk.isPath_def, hab.ne, hbc.ne, hcd.ne, hda.ne, hac, hbd, ne_comm], by simp⟩, rfl⟩

theorem c5 {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hea : G.Adj e a) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hbe : b ≠ e) (hce : c ≠ e) : cycleGraph 5 ⊑ G :=
  (cycleGraph_isContained_iff (by decide)).2
    ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil)))),
    Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨by simp [Walk.isPath_def, hab.ne, hbc.ne, hcd.ne,
      hde.ne, hea.ne, hac, had, hbd, hbe, hce, ne_comm], by simp⟩, rfl⟩

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cm (u v : V) : Finset V :=
  (G.neighborFinset u).filter (G.Adj v)

omit [DecidableEq V] in
theorem mem_cm {u v w : V} : w ∈ cm G u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp [cm]

omit [DecidableEq V] in
theorem cm_le (h4 : (cycleGraph 4).Free G) {u v : V}
    (huv : u ≠ v) : #(cm G u v) ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨hua, hva⟩ := (mem_cm G).mp ha
  obtain ⟨hub, hvb⟩ := (mem_cm G).mp hb
  by_contra hab
  exact h4 (c4 hua hva.symm hvb hub.symm huv hab)

def opt (u v : V) := (G.neighborFinset v).filter fun w => w ≠ u ∧ ¬ G.Adj u w
def gd (u v : V) := (opt G u v).sigma fun w => (G.neighborFinset w).erase v

theorem mem_gd {u v : V} {p : Σ _ : V, V} :
    p ∈ gd G u v ↔
      G.Adj v p.1 ∧ G.Adj p.1 p.2 ∧ p.1 ≠ u ∧ p.2 ≠ v ∧ ¬ G.Adj u p.1 := by
  simp only [gd,opt,mem_sigma,mem_erase,mem_filter,mem_neighborFinset]
  tauto

theorem gd_pair (h4 : (cycleGraph 4).Free G) (h5 : (cycleGraph 5).Free G)
    {u v : V} (huv : G.Adj u v) :
    #(gd G u v) + #(gd G v u) ≤ Fintype.card V := by
  have hi (a b : V) : (gd G a b : Set (Σ _ : V, V)).InjOn Sigma.snd := by
    intro p hp q hq he
    obtain ⟨hvp, hpp, -, hpv, -⟩ := (mem_gd G).mp hp
    obtain ⟨hvq, hqq, -⟩ := (mem_gd G).mp hq
    refine Sigma.ext ?_ (heq_of_eq he)
    by_contra hne
    exact h4 (c4 hvp hpp (he.symm ▸ hqq.symm) hvq.symm hpv.symm hne)
  rw [← card_image_of_injOn (hi u v), ← card_image_of_injOn (hi v u), ← card_union_of_disjoint]
  · exact card_le_univ _
  refine disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨⟨a, y⟩, hya, rfl⟩ := mem_image.mp h₁
  obtain ⟨⟨b, z⟩, hzb, hz⟩ := mem_image.mp h₂
  change z = y at hz
  subst z
  obtain ⟨hva, hay, hau, hyv, hno⟩ := (mem_gd G).mp hya
  obtain ⟨hub, hby, hbv, hyu, -⟩ := (mem_gd G).mp hzb
  exact h5 (c5 huv hva hay hby.symm hub.symm hau.symm hyu.symm hyv.symm hbv.symm
    fun h => hno (h ▸ hub))

omit [DecidableEq V] in
theorem nb_comm {R : Type*} [AddCommMonoid R] (f : V → V → R) :
    (∑ u, ∑ v ∈ G.neighborFinset u, f u v) = ∑ v, ∑ u ∈ G.neighborFinset v, f u v :=
  sum_comm' fun _ _ => by simp [adj_comm]

theorem count (h4 : (cycleGraph 4).Free G) (h5 : (cycleGraph 5).Free G) :
    (∑ v, ∑ w ∈ G.neighborFinset v, (G.degree v-2) * (G.degree w-2)) ≤
      #G.edgeFinset * Fintype.card V := by
  have le {u v} (a : G.Adj v u) : G.degree v - 2 ≤ #(opt G u v) := by
    have sub : G.neighborFinset v ⊆ opt G u v ∪ insert u (cm G u v) := by
      intro w hw
      simp only [opt,mem_cm,mem_union,mem_insert,mem_filter,hw,(G.mem_neighborFinset _ _).mp hw]
      tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at this
    have := card_insert_le u (cm G u v)
    have := cm_le G h4 a.ne.symm
    omega
  have local_count (v : V) :
      (∑ w ∈ G.neighborFinset v, (G.degree v-2)*(G.degree w-2)) ≤
        ∑ u ∈ G.neighborFinset v, #(gd G u v) := by
    simp only [gd, card_sigma]
    refine le_trans ?_ (sum_comm' (s := G.neighborFinset v) (t' := G.neighborFinset v)
      (s' := fun w => opt G w v) (t := fun u => opt G u v) ?_).le
    · refine sum_le_sum fun w hw => ?_
      rw [sum_const,smul_eq_mul,card_erase_of_mem
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw).symm),card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul (le ((G.mem_neighborFinset _ _).mp hw)) (by omega)
    · intro w u
      simp [opt,adj_comm,ne_comm,and_comm,and_left_comm]
  have tot := sum_le_sum (s := univ) fun u _ => sum_le_sum fun v hv =>
    gd_pair G h4 h5 ((G.mem_neighborFinset u v).mp hv)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_neighborFinset_eq_degree,← sum_mul,
    sum_degrees_eq_twice_card_edges] at tot
  have swap := nb_comm G (fun u v => #(gd G u v))
  have low := sum_le_sum (s := univ) (fun v _ => local_count v)
  linarith

private lemma tangent {a b t p : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 4 ≤ t)
    (hp : 0 ≤ p) (eq : 2 ≤ a → 2 ≤ b → p = (a-2)*(b-2)) :
    t^2 + 2*t*(t+2) ≤ p + t*(t+2)^2 * (a⁻¹+b⁻¹) := by
  let z := 2*a*b/(a+b)
  have hz : 0 < z := by unfold z; positivity
  have id : z * (a⁻¹+b⁻¹) = 2 := by unfold z; field_simp; ring
  have h : 2*t*z - t^2 - 4*t ≤ p := by
    rcases le_total z 4 with lo|hi
    · nlinarith
    have key := (le_div_iff₀ (show 0 < a+b by positivity)).mp hi
    rw [eq (by nlinarith) (by nlinarith)]
    apply le_trans (show _ ≤ (z-2)^2 from by nlinarith [sq_nonneg (z-2-t)])
    unfold z
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr key) (sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add z p,mul_left_comm z,id]
  nlinarith [mul_le_mul_of_nonneg_left h hz.le,
    mul_nonneg (show 0 ≤ t by linarith) (sq_nonneg (z-t-2))]

theorem degree_estimate (h4 : (cycleGraph 4).Free G) (h5 : (cycleGraph 5).Free G)
    {t : ℝ} (ht : 4 ≤ t) (ht2 : t^2 = (Fintype.card V:ℝ)/2) :
    2*(#G.edgeFinset:ℝ) ≤ Fintype.card V * (t+2) := by
  let p (u v : V) := (((G.degree u - 2) * (G.degree v - 2) : ℕ) : ℝ)
  let r (v : V) := (G.degree v:ℝ)⁻¹
  have per {u v} (e : G.Adj u v) :
      t^2+2*t*(t+2) ≤ p u v + t*(t+2)^2*(r u+r v) := by
    apply tangent (Nat.cast_pos.mpr e.degree_pos_left) (Nat.cast_pos.mpr e.degree_pos_right)
      ht (by unfold p; positivity)
    intro a b
    simp [p,Nat.cast_sub (show 2 ≤ G.degree u by exact_mod_cast a),
      Nat.cast_sub (show 2 ≤ G.degree v by exact_mod_cast b)]
  have total := sum_le_sum (s := univ) fun u _ => sum_le_sum fun v hv =>
    per ((G.mem_neighborFinset u v).mp hv)
  have darts : (∑ u, ∑ _ ∈ G.neighborFinset u, (1:ℝ)) = 2 * #G.edgeFinset := by
    simp
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have cost : ∑ u, ∑ _ ∈ G.neighborFinset u, r u ≤ Fintype.card V :=
    (sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => by simp [r,mul_inv_le_one]).trans_eq (by simp)
  have other := nb_comm G fun _ v => r v
  have bound : (∑ u, ∑ v ∈ G.neighborFinset u, p u v) ≤
      (#G.edgeFinset:ℝ) * Fintype.card V := by
    unfold p
    exact_mod_cast count G h4 h5
  have L : (∑ u, ∑ _ ∈ G.neighborFinset u, (t^2+2*t*(t+2))) =
      2*(#G.edgeFinset:ℝ)*(t^2+2*t*(t+2)) := by rw [← darts]; simp only [sum_mul,one_mul]
  rw [L] at total
  simp only [sum_add_distrib, ← mul_sum] at total
  have cost2 := mul_le_mul_of_nonneg_left (add_le_add cost (other.trans_le cost))
    (show 0 ≤ t*(t+2)^2 by
      have : 0 < t := by linarith
      positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*t*(t+2) by nlinarith)
  nlinarith [total.trans (add_le_add bound cost2),
    congrArg (fun x => x * (#G.edgeFinset:ℝ)) ht2]

end OMA.C45

theorem OMA.solution : type_of% @Erdos573.erdos_573.variants.c4_c5 := by
  classical
  refine ⟨1,Filter.eventually_atTop.mpr ⟨32,fun n hn =>
    (Nat.le_floor_iff (by positivity)).mp (Finset.sup_le fun G hG => Nat.le_floor ?_)⟩⟩
  have h := (mem_filter.mp hG).2
  have ge : (32:ℝ) ≤ n := by exact_mod_cast hn
  have t : 4 ≤ Real.sqrt ((n:ℝ)/2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have b := OMA.C45.degree_estimate G (h 4 (by simp)) (h 5 (by simp)) t
    (by rw [Fintype.card_fin,Real.sq_sqrt (by positivity)])
  rw [Fintype.card_fin] at b
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add (by linarith),Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  nlinarith
