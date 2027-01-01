import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups
import Mathlib

/-!
# Diameter from partial coverage of one translated conjugacy class

For each generating set we ask for a ball containing a translate of most of
one noncentral class. The centre need not be short. The second input concerns
only the abstract group and bounds the mean number of normal generators.

Taking differences at two correlated conjugators cancels the centre and
produces conjugates of one fixed nonidentity element. Average the length of
a normal word after simultaneous conjugation, then average over its target.
Exceptional conjugators cost at most the unknown diameter. Their contribution
is absorbed on the left, without choosing a conjugator good for every letter.
-/

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R2

open BabaiSeressConjectures

/-- Most conjugates lie in one translated ball, with any prescribed inverse
logarithmic error. There is no length constraint on the translating element. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
    ∃ (x t z : G) (E : Finset G), t * x ≠ x * t ∧
      (E.card : ℝ) * (8 * Real.log (Fintype.card G) ^ k) ≤ Fintype.card G ∧
      ∀ g ∉ E, ∃ w : List G, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧
        (w.length : ℝ) ≤ Real.log (Fintype.card G) ^ A ∧
        w.prod = z⁻¹ * MulAut.conj g x

/-- Normal generation in mean, independently of any ordinary generating set. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ a b : G, a * b ≠ b * a) →
    ∀ y : G, y ≠ 1 → ∃ w : G → List G,
      (∀ u, (w u).prod = u ∧ ∀ s ∈ w u, ∃ a : G,
        s = MulAut.conj a y ∨ s = (MulAut.conj a y)⁻¹) ∧
      (∑ u, ((w u).length : ℝ)) ≤ (Fintype.card G : ℝ) * Real.log (Fintype.card G) ^ k

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
private theorem connected_of_generating {S : Set G} (hS : Subgroup.closure S = ⊤) :
    (cayleyGraph S).Connected := by
  constructor
  intro u v
  have h : u⁻¹ * v ∈ Subgroup.closure S := by rw [hS]; trivial
  suffices ∀ a : G, (cayleyGraph S).Reachable a (a * (u⁻¹ * v)) by
    simpa using this u
  generalize u⁻¹ * v = x at h ⊢
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    intro a
    by_cases e : a = a * x
    · rw [← e]
    · apply SimpleGraph.Adj.reachable
      rw [cayleyGraph, SimpleGraph.fromRel_adj]
      exact ⟨e, Or.inl (by simpa using hx)⟩
  | one => intro a; rw [mul_one]
  | mul x y _ _ ih jh =>
    intro a
    rw [← mul_assoc]
    exact (ih a).trans (jh (a*x))
  | inv x _ ih =>
    intro a
    simpa using (ih (a*x⁻¹)).symm

private noncomputable def cost (S : Set G) (x : G) : ℝ :=
  ↑(Finset.univ.sup fun a : G => (cayleyGraph S).dist a (a*x))

private theorem cost_spec (S : Set G) (x a : G) :
    ((cayleyGraph S).dist a (a*x) : ℝ) ≤ cost S x :=
  Nat.cast_le.mpr (Finset.le_sup (f := fun b => (cayleyGraph S).dist b (b*x))
    (Finset.mem_univ a))

private theorem cost_le {S : Set G} {x : G} {r : ℝ}
    (h : ∀ a : G, ((cayleyGraph S).dist a (a*x) : ℝ) ≤ r) : cost S x ≤ r := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun b : G => (cayleyGraph S).dist b (b*x))
  unfold cost
  rw [ha]
  exact h a

private theorem cost_inv (S : Set G) (x : G) : cost S x⁻¹ = cost S x := by
  have aux (y : G) : cost S y⁻¹ ≤ cost S y := by
    apply cost_le
    intro a
    rw [SimpleGraph.dist_comm]
    simpa using cost_spec S y (a*y⁻¹)
  exact le_antisymm (aux x) (by simpa using aux x⁻¹)

private theorem cost_mul {S : Set G} (hc : (cayleyGraph S).Connected) (x y : G) :
    cost S (x*y) ≤ cost S x + cost S y := by
  apply cost_le
  intro a
  rw [← mul_assoc]
  refine le_trans ?_ (add_le_add (cost_spec S x a) (cost_spec S y (a*x)))
  exact_mod_cast hc.dist_triangle

private theorem cost_word {S : Set G} (hc : (cayleyGraph S).Connected)
    (w : List G) (hw : ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) : cost S w.prod ≤ w.length := by
  induction w with
  | nil => apply cost_le; simp
  | cons s w ih =>
    have hs : cost S s ≤ 1 := by
      apply cost_le
      intro a
      by_cases e : a = a*s
      · rw [← e]; simp
      have hadj : (cayleyGraph S).Adj a (a*s) := by
        rw [cayleyGraph, SimpleGraph.fromRel_adj]
        exact ⟨e, by simpa [mul_assoc] using hw s List.mem_cons_self⟩
      have hle := SimpleGraph.dist_le hadj.toWalk
      exact_mod_cast (show (cayleyGraph S).dist a (a*s) ≤ 1 by simpa using hle)
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact (cost_mul hc _ _).trans (add_le_add hs (ih fun a ha => hw a (List.mem_cons_of_mem _ ha)))

private noncomputable def total (S : Set G) (y : G) : ℝ :=
  ∑ g : G, cost S (MulAut.conj g y)

omit [Fintype G] in
private theorem conj_twice (a b x : G) :
    MulAut.conj a (MulAut.conj b x) = MulAut.conj (a*b) x := by
  simp [MulAut.conj_apply, mul_assoc]

private theorem total_conj (S : Set G) (a y : G) :
    total S (MulAut.conj a y) = total S y := by
  unfold total
  simp_rw [conj_twice]
  exact Equiv.sum_comp (Equiv.mulRight a) (fun g => cost S (MulAut.conj g y))

private theorem total_word {S : Set G} (hc : (cayleyGraph S).Connected) (y : G)
    (w : List G) (hw : ∀ s ∈ w, ∃ a : G,
      s = MulAut.conj a y ∨ s = (MulAut.conj a y)⁻¹) :
    total S w.prod ≤ (w.length : ℝ) * total S y := by
  induction w with
  | nil =>
    have h0 : cost S 1 = 0 := le_antisymm (cost_le (by simp)) (by unfold cost; positivity)
    simp [total, h0]
  | cons s w ih =>
    have he : total S s = total S y := by
      obtain ⟨a, rfl | rfl⟩ := hw s List.mem_cons_self
      · exact total_conj S a y
      · rw [← total_conj S a y]
        simp only [total, map_inv, cost_inv]
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    refine le_trans (b := total S s + total S w.prod) ?_ ?_
    · unfold total
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul]
      exact cost_mul hc _ _
    · rw [he]
      exact add_le_add le_rfl (ih fun a ha => hw a (List.mem_cons_of_mem _ ha))

/-- Comparing two conjugates eliminates the common translation. -/
private theorem total_difference {S : Set G} (hc : (cayleyGraph S).Connected)
    (x t z : G) :
    total S (x⁻¹ * MulAut.conj t x) ≤ 2 * ∑ g : G, cost S (z⁻¹ * MulAut.conj g x) := by
  let f (g : G) := z⁻¹ * MulAut.conj g x
  have h (g : G) : MulAut.conj g (x⁻¹ * MulAut.conj t x) = (f g)⁻¹ * f (g*t) := by
    rw [map_mul, map_inv, conj_twice]
    simp [f, mul_assoc]
  have reindex : ∑ g : G, cost S (f (g*t)) = ∑ g : G, cost S (f g) :=
    Equiv.sum_comp (Equiv.mulRight t) (fun g => cost S (f g))
  calc
    _ ≤ ∑ g : G, (cost S (f g) + cost S (f (g*t))) := by
      apply Finset.sum_le_sum
      intro g _
      rw [h]
      exact (cost_mul hc _ _).trans (by rw [cost_inv])
    _ = _ := by rw [Finset.sum_add_distrib, reindex, two_mul]

private theorem global_total (S : Set G) :
    ∑ u : G, total S u = (Fintype.card G : ℝ) * ∑ u : G, cost S u := by
  unfold total
  rw [Finset.sum_comm]
  have h (g : G) : ∑ u : G, cost S (MulAut.conj g u) = ∑ u : G, cost S u :=
    (MulAut.conj g).toEquiv.sum_comp (cost S)
  simp_rw [h]
  simp

private theorem pointwise_of_mean {S : Set G} (hc : (cayleyGraph S).Connected) (x : G) :
    (Fintype.card G : ℝ) * cost S x ≤ 2 * ∑ u : G, cost S u := by
  have reindex : ∑ u : G, cost S (u*x) = ∑ u : G, cost S u :=
    Equiv.sum_comp (Equiv.mulRight x) (cost S)
  calc
    _ = ∑ _ : G, cost S x := by simp
    _ ≤ ∑ u : G, (cost S u + cost S (u*x)) := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [inv_mul_cancel_left, cost_inv] using cost_mul hc u⁻¹ (u*x)
    _ = _ := by rw [Finset.sum_add_distrib, reindex, two_mul]

private theorem mean_of_normal_words {S : Set G} (hc : (cayleyGraph S).Connected)
    {y : G} {K : ℝ} (w : G → List G)
    (hw : ∀ u, (w u).prod = u ∧ ∀ s ∈ w u, ∃ a : G,
      s = MulAut.conj a y ∨ s = (MulAut.conj a y)⁻¹)
    (hK : (∑ u, ((w u).length : ℝ)) ≤ (Fintype.card G : ℝ) * K) :
    ∑ u : G, cost S u ≤ K * total S y := by
  have hn : (0 : ℝ) < Fintype.card G := by positivity
  have hpos : 0 ≤ total S y := by unfold total cost; positivity
  apply le_of_mul_le_mul_left _ hn
  rw [← global_total, ← mul_assoc]
  calc
    _ ≤ ∑ u : G, ((w u).length : ℝ) * total S y := by
      apply Finset.sum_le_sum
      intro u _
      have h := total_word hc y (w u) (hw u).2
      rwa [(hw u).1] at h
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hK hpos

/-- A finite-group estimate with independent radius, mean width and error budget. -/
theorem diameter_of_partial_class {S : Set G} (hS : Subgroup.closure S = ⊤)
    (x t z : G) (ht : t*x ≠ x*t) (E : Finset G) (K R : ℝ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (herr : (E.card : ℝ) * (8*K) ≤ Fintype.card G)
    (hball : ∀ g ∉ E, ∃ w : List G, (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧
      (w.length : ℝ) ≤ R ∧ w.prod = z⁻¹ * MulAut.conj g x)
    (hwidth : ∀ y : G, y ≠ 1 → ∃ w : G → List G,
      (∀ u, (w u).prod = u ∧ ∀ s ∈ w u, ∃ a : G,
        s = MulAut.conj a y ∨ s = (MulAut.conj a y)⁻¹) ∧
      (∑ u, ((w u).length : ℝ)) ≤ (Fintype.card G : ℝ) * K) :
    ((cayleyGraph S).diam : ℝ) ≤ 8 * K * R := by
  classical
  have hc := connected_of_generating hS
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (cost S) Finset.univ_nonempty
  let D := cost S b
  let N : ℝ := Fintype.card G
  have hn : 0 < N := by unfold N; positivity
  have hd : 0 ≤ D := by unfold D cost; positivity
  have hsum : ∑ g : G, cost S (z⁻¹ * MulAut.conj g x) ≤ N*R + E.card*D := by
    calc
      _ ≤ ∑ g : G, (R + if g ∈ E then D else 0) := by
        apply Finset.sum_le_sum
        intro g _
        split_ifs with hg
        · exact (hb _ (Finset.mem_univ _)).trans (le_add_of_nonneg_left hR)
        · obtain ⟨w,hw,hl,he⟩ := hball g hg
          rw [← he, add_zero]
          exact (cost_word hc w hw).trans hl
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem Finset.univ E (fun _ => D)]
        simp [N]
  let y := x⁻¹ * MulAut.conj t x
  have hy : y ≠ 1 := by
    intro he
    have he' := inv_mul_eq_one.mp he
    apply ht
    simpa [MulAut.conj_apply, mul_assoc] using congrArg (fun a => a * t) he'.symm
  obtain ⟨w,hw,hwK⟩ := hwidth y hy
  have htotal : total S y ≤ 2 * (N*R + E.card*D) :=
    (total_difference hc x t z).trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hbound : N*D ≤ 4*K*N*R + D/2*N := by
    calc
      _ ≤ 2 * ∑ u : G, cost S u := pointwise_of_mean hc b
      _ ≤ 2 * (K * (2 * (N*R + E.card*D))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (mean_of_normal_words hc w hw hwK).trans (mul_le_mul_of_nonneg_left htotal hK)
      _ = 4*K*N*R + D/2*(E.card * (8*K)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨u,v,huv⟩ := (cayleyGraph S).exists_dist_eq_diam
  have hdiam : ((cayleyGraph S).diam : ℝ) ≤ D := by
    rw [← huv]
    simpa using (cost_spec S (u⁻¹*v) u).trans (hb _ (Finset.mem_univ _))
  apply hdiam.trans
  apply le_of_mul_le_mul_left _ hn
  linarith

private theorem log_lower (hnc : ∃ a b : G, a*b ≠ b*a) :
    (1.38 : ℝ) ≤ Real.log (Fintype.card G) := by
  classical
  obtain ⟨a,b,h⟩ := hnc
  have ha : a ≠ 1 := by rintro rfl; simp at h
  have hb : b ≠ 1 := by rintro rfl; simp at h
  have hab : a ≠ b := by rintro rfl; exact h rfl
  have h1 : a*b ≠ 1 := fun e => h (e.trans (mul_eq_one_comm.mp e).symm)
  have h2 : a*b ≠ a := by simpa using hb
  have h3 : a*b ≠ b := by simpa using ha
  have h4 : 4 ≤ Fintype.card G := by
    simpa [ha,hb,hab,h1,h2,h3] using Finset.card_le_univ ({a*b,a,b,1} : Finset G)
  have h4' : (2:ℝ)*2 ≤ Fintype.card G := by norm_num; exact_mod_cast h4
  apply le_trans _ (Real.log_le_log (by norm_num) h4')
  rw [Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

theorem main : H1 → H2 → type_of% @BabaiSeressConjectures.babai_seress_conjecture := by
  rintro hball ⟨k,hwidth⟩
  obtain ⟨A,hA⟩ := hball k
  refine ⟨7+k+A, ?_⟩
  intro G _ _ _ hnc
  let L := Real.log (Fintype.card G)
  have hL : 1.38 ≤ L := log_lower hnc
  have hp : 0 ≤ L := by linarith
  have h7 : 8 ≤ L^7 :=
    le_trans (by norm_num : (8:ℝ) ≤ 1.38^7) (pow_le_pow_left₀ (by norm_num) hL 7)
  change (groupDiam G : ℝ) ≤ L ^ (7+k+A)
  apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ L ^ (7+k+A)))
  apply Nat.cast_le.mpr
  unfold groupDiam
  apply csSup_le
  · exact ⟨_, Set.univ, Subgroup.closure_univ, rfl⟩
  · rintro d ⟨S,hS,rfl⟩
    obtain ⟨x,t,z,E,ht,hE,hw⟩ := hA G hnc S hS
    apply Nat.le_floor
    refine (diameter_of_partial_class hS x t z ht E (L^k) (L^A)
      (by positivity) (by positivity) hE hw (hwidth G hnc)).trans ?_
    rw [pow_add, pow_add]
    gcongr

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R2
