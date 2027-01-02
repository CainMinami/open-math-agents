import OMAStatements.S_mo_385043
import Mathlib

-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/385043

/-!
We work directly with the singular chains and cochains of the statement.
The alternating boundary sums split at the shared vertex. Two middle
terms cancel, giving the Alexander–Whitney formula. This proves that
CapRel is the graph of a linear map without assuming duality.

The geometry is left to H2–H4. On the positive side one cycle detecting
nonzero cohomology classes suffices with a one-sided rank bound. On the
negative side a difference of ranks excludes duality, and the top rank
prevents shifting to another formal dimension.
-/

namespace OMA.R_mo_385043_R1
open OMA.S_mo_385043
open Finset
variable {X : Type} [TopologicalSpace X]

/-- Construct the actual rational linear cap map for the given chain model. -/
def H1 : Prop := ∀ (Y : Type) [TopologicalSpace Y] (n k : ℕ) (hk : k ≤ n)
  (μ : SingHomology Y n), ∃ T : SingCohomology Y k →ₗ[ℚ] SingHomology Y (n-k),
    ∀ α β, CapRel hk μ α β ↔ T α = β

/-- The geometric input for a simplicial fan needs only a cycle detecting
nonzero classes and one side of the complementary dimension bound. -/
def H2 : Prop := ∀ (d : ℕ) (F : CompleteFan d), (∀ σ ∈ F.cones, σ.IsSimplicial) →
    let Y := ToricVariety F
    let n := 2*d
    (∀ k : ℕ, n < k → Subsingleton (SingHomology Y k) ∧ Subsingleton (SingCohomology Y k)) ∧
    ∃ z : SingCycles Y n, ∀ k : ℕ, ∀ hk : k ≤ n,
      FiniteDimensional ℚ (SingHomology Y (n-k)) ∧
      Module.finrank ℚ (SingHomology Y (n-k)) ≤ Module.finrank ℚ (SingCohomology Y k) ∧
      ∀ φ : SingCocycles Y k, capChain hk φ.val z.val ∈ SingBoundaries Y (n-k) →
        φ.val ∈ SingCoboundaries Y k

/-- The divisor obstruction in a nonsimplicial complete fan. -/
def H3 : Prop := ∀ (d : ℕ) (F : CompleteFan d), (∃ σ ∈ F.cones, ¬ σ.IsSimplicial) →
    2 ≤ 2*d ∧ Module.finrank ℚ (SingCohomology (ToricVariety F) 2) <
      Module.finrank ℚ (SingHomology (ToricVariety F) (2*d-2))

/-- Fourfold data suggested by the quadric cone times an elliptic curve
and its diagonal quotient in Cameron-Lyons's notes on this problem. -/
def H4 : Prop :=
  ∃ (Y Z : Type) (tY : TopologicalSpace Y) (tZ : TopologicalSpace Z),
    letI := tY
    letI := tZ
    CompactSpace Y ∧ T2Space Y ∧ ConnectedSpace Y ∧
    CompactSpace Z ∧ T2Space Z ∧ ConnectedSpace Z ∧
    ∃ (A : LocallyToricCompactification 4 Y) (B : LocallyToricCompactification 4 Z),
      Set.range A.localCone = Set.range B.localCone ∧
      Module.finrank ℚ (SingCohomology Z 0) = 1 ∧
      Module.finrank ℚ (SingHomology Z 8) = 1 ∧
      (∀ j, 8 < j → Module.finrank ℚ (SingHomology Z j) = 0) ∧
      Module.finrank ℚ (SingCohomology Z 2) = 2 ∧
      Module.finrank ℚ (SingHomology Z 6) = 3 ∧
      let n := 8
      (∀ k : ℕ, n < k → Subsingleton (SingHomology Y k) ∧ Subsingleton (SingCohomology Y k)) ∧
      ∃ z : SingCycles Y n, ∀ k : ℕ, ∀ hk : k ≤ n,
        FiniteDimensional ℚ (SingHomology Y (n-k)) ∧
        Module.finrank ℚ (SingHomology Y (n-k)) ≤ Module.finrank ℚ (SingCohomology Y k) ∧
        ∀ φ : SingCocycles Y k, capChain hk φ.val z.val ∈ SingBoundaries Y (n-k) →
          φ.val ∈ SingCoboundaries Y k

lemma face_comp {a b c : ℕ} (f : Fin (b+1) → Fin (c+1)) (g : Fin (a+1) → Fin (b+1)) :
    (simplexMap f).comp (simplexMap g) = simplexMap (f ∘ g) := by
  ext t j
  change (∑ i ∈ univ.filter (fun i => f i = j),
    ∑ s ∈ univ.filter (fun s => g s = i), t.val s) =
    ∑ s ∈ univ.filter (fun s => f (g s) = j), t.val s
  simp_rw [sum_filter]
  rw [show (∑ i : Fin (b+1), if f i = j then
      ∑ s, if g s = i then t.val s else 0 else 0) =
    ∑ i : Fin (b+1), ∑ s, if g s = i then (if f i = j then t.val s else 0) else 0 by
      apply sum_congr rfl
      intro i _
      by_cases h : f i = j <;> simp [h]]
  rw [sum_comm]
  simp

lemma skip_val {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

lemma split_at {V : Type} [AddCommMonoid V] {n k b : ℕ} (h : n = k+b)
    (f : Fin (n+2) → V) :
    ∑ i, f i = (∑ i : Fin (k+1), f ⟨i.val, by omega⟩) +
      ∑ j : Fin (b+1), f ⟨k+1+j.val, by omega⟩ := by
  have aux : ∀ (r : ℕ) (e : r = k+1+(b+1)) (g : Fin r → V),
      ∑ i, g i = (∑ i : Fin (k+1), g ⟨i.val, by omega⟩) +
        ∑ j : Fin (b+1), g ⟨k+1+j.val, by omega⟩ := by
    rintro _ rfl g
    exact Fin.sum_univ_add g
  exact aux _ (by omega) f

/- Alexander–Whitney on a simplex. Keeping b explicit
avoids transports between chains indexed by different subtractions. -/
set_option maxHeartbeats 1600000 in
lemma face_boundary {n k b : ℕ} (h : n = k+b)
    (φ : SingCochain X k) (σ : SingSimplex X (n+1)) :
    let f := fun i : Fin (k+1) => (⟨i.val, by omega⟩ : Fin (n+1))
    let g := fun j : Fin (b+1) => (⟨k+j.val, by omega⟩ : Fin (n+1))
    let F := fun i : Fin (k+1) => (⟨i.val, by omega⟩ : Fin (n+2))
    let G := fun j : Fin (b+2) => (⟨k+j.val, by omega⟩ : Fin (n+2))
    let front := fun i : Fin (k+2) => (⟨i.val, by omega⟩ : Fin (n+2))
    let back := fun j : Fin (b+1) => (⟨k+1+j.val, by omega⟩ : Fin (n+2))
    let v := fun τ : SingSimplex X n =>
      φ (τ.comp (simplexMap f)) • Finsupp.single (τ.comp (simplexMap g)) (1 : ℚ)
    (∑ i : Fin (n+2), ((-1 : ℚ)^i.val) • v (σ.comp (simplexMap i.succAbove))) =
      (singCoboundary X k φ) (σ.comp (simplexMap front)) •
        Finsupp.single (σ.comp (simplexMap back)) (1 : ℚ) +
      ((-1 : ℚ)^k) • singBoundary X b
        (φ (σ.comp (simplexMap F)) • Finsupp.single (σ.comp (simplexMap G)) 1) := by
  intro f g F G front back v
  let A := fun i : Fin (k+2) => ((-1 : ℚ)^i.val *
    φ ((σ.comp (simplexMap front)).comp (simplexMap i.succAbove))) •
      Finsupp.single (σ.comp (simplexMap back)) (1 : ℚ)
  let B := fun j : Fin (b+2) => ((-1 : ℚ)^k) •
    (φ (σ.comp (simplexMap F)) • (((-1 : ℚ)^j.val) •
      Finsupp.single ((σ.comp (simplexMap G)).comp (simplexMap j.succAbove)) (1 : ℚ)))
  have hA : ∑ i, A i = (singCoboundary X k φ) (σ.comp (simplexMap front)) •
        Finsupp.single (σ.comp (simplexMap back)) (1 : ℚ) := by
    dsimp only [A]
    rw [← sum_smul]
    rfl
  have mid : A (Fin.last (k+1)) = - B 0 := by
    have e : front ∘ (Fin.last (k+1)).succAbove = F := by
      funext i
      apply Fin.ext
      change ((Fin.last (k+1)).succAbove i).val = i.val
      rw [skip_val]; simp; omega
    have d : G ∘ (0 : Fin (b+2)).succAbove = back := by
      funext j
      apply Fin.ext
      change k + ((0 : Fin (b+2)).succAbove j).val = k+1+j.val
      rw [skip_val]; simp; omega
    dsimp only [A,B]
    rw [ContinuousMap.comp_assoc, face_comp, e, ContinuousMap.comp_assoc, face_comp, d]
    simp [pow_succ,mul_smul]
  have left : ∀ i : Fin (k+1), ((-1 : ℚ)^i.val) •
      v (σ.comp (simplexMap (front i.castSucc).succAbove)) = A i.castSucc := by
    intro i
    have e : (front i.castSucc).succAbove ∘ f = front ∘ i.castSucc.succAbove := by
      funext t
      apply Fin.ext
      simp only [Function.comp_apply, skip_val, front, f, Fin.val_castSucc]
    have d : (front i.castSucc).succAbove ∘ g = back := by
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, skip_val, front, g, back, Fin.val_castSucc]
      split <;> omega
    dsimp only [v,A]
    simp only [ContinuousMap.comp_assoc, face_comp, e, d, mul_smul, Fin.val_castSucc]
  have right : ∀ j : Fin (b+1), ((-1 : ℚ)^(k+1+j.val)) •
      v (σ.comp (simplexMap (back j).succAbove)) = B j.succ := by
    intro j
    have e : (back j).succAbove ∘ f = F := by
      funext t
      apply Fin.ext
      simp only [Function.comp_apply, skip_val, back, f, F]
      split <;> omega
    have d : (back j).succAbove ∘ g = G ∘ j.succ.succAbove := by
      funext t
      apply Fin.ext
      simp only [Function.comp_apply, skip_val, back, g, G, Fin.val_succ]
      split <;> split <;> omega
    dsimp only [v,B]
    rw [ContinuousMap.comp_assoc, face_comp, e, ContinuousMap.comp_assoc, face_comp, d,
      ContinuousMap.comp_assoc, face_comp, Fin.val_succ, show k+1+j.val=k+(j.val+1) by omega,
      pow_add, mul_smul, smul_comm ((-1 : ℚ)^(j.val+1))]
  rw [split_at h, map_smul, singBoundary, Finsupp.linearCombination_single, one_smul,
    Finset.smul_sum, Finset.smul_sum]
  rw [← hA]
  change _ = (∑ i, A i) + ∑ j, B j
  rw [Fin.sum_univ_succ B, Fin.sum_univ_castSucc A, mid,
    add_assoc _ (-B 0), neg_add_cancel_left]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => left i) (sum_congr rfl fun j _ => right j)

set_option maxHeartbeats 1200000 in
lemma aw_chain {n k b : ℕ} (h : n = k+b) (φ : SingCochain X k) (z : SingChain X (n+1)) :
    let f := fun i : Fin (k+1) => (⟨i.val, by omega⟩ : Fin (n+1))
    let g := fun j : Fin (b+1) => (⟨k+j.val, by omega⟩ : Fin (n+1))
    let F := fun i : Fin (k+1) => (⟨i.val, by omega⟩ : Fin (n+2))
    let G := fun j : Fin (b+2) => (⟨k+j.val, by omega⟩ : Fin (n+2))
    let front := fun i : Fin (k+2) => (⟨i.val, by omega⟩ : Fin (n+2))
    let back := fun j : Fin (b+1) => (⟨k+1+j.val, by omega⟩ : Fin (n+2))
    let V : SingChain X n →ₗ[ℚ] SingChain X b := Finsupp.linearCombination ℚ
      (fun τ => φ (τ.comp (simplexMap f)) • Finsupp.single (τ.comp (simplexMap g)) 1)
    let W : SingChain X (n+1) →ₗ[ℚ] SingChain X (b+1) := Finsupp.linearCombination ℚ
      (fun σ => φ (σ.comp (simplexMap F)) • Finsupp.single (σ.comp (simplexMap G)) 1)
    let D : SingChain X (n+1) →ₗ[ℚ] SingChain X b := Finsupp.linearCombination ℚ
      (fun σ => singCoboundary X k φ (σ.comp (simplexMap front)) •
        Finsupp.single (σ.comp (simplexMap back)) 1)
    (V (singBoundary X n z) = D z + ((-1 : ℚ)^k) • singBoundary X b (W z)) ∧
    (φ ∈ SingCocycles X k → D z = 0) := by
  intro f g F G front back V W D
  constructor
  · induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, smul_add]
      abel
    | single σ r =>
      simp only [V, W, D, singBoundary, Finsupp.linearCombination_single, map_smul,
        map_sum, one_smul]
      rw [smul_comm ((-1 : ℚ)^k) r, ← smul_add]
      have hh := face_boundary h φ σ
      simp only [singBoundary, map_smul, Finsupp.linearCombination_single, one_smul] at hh
      exact congrArg (r • ·) hh
  · intro hc
    have he : singCoboundary X k φ = 0 := LinearMap.mem_ker.mp hc
    simp [D, he, Finsupp.linearCombination_apply]

/- The two cut lengths are independent parameters with n = k + b. -/
set_option maxHeartbeats 1200000 in
lemma cycles_aux {n k b : ℕ} (h : n = k+b) (φ : SingCocycles X k) (z : SingCycles X n) :
    let F := fun i : Fin (k+1) => (⟨i.val, by omega⟩ : Fin (n+1))
    let G := fun j : Fin (b+1) => (⟨k+j.val, by omega⟩ : Fin (n+1))
    (Finsupp.linearCombination ℚ (fun σ : SingSimplex X n =>
      φ.val (σ.comp (simplexMap F)) • Finsupp.single (σ.comp (simplexMap G)) (1 : ℚ)))
      z.val ∈ SingCycles X b := by
  cases b with
  | zero => exact LinearMap.mem_ker.mpr rfl
  | succ b =>
    cases n with
    | zero => omega
    | succ n =>
      intro F G
      have e : n = k+b := by omega
      obtain ⟨hh,hd⟩ := aw_chain e φ.val z.val
      have hz : singBoundary X n z.val = 0 := LinearMap.mem_ker.mp z.property
      rw [hz, map_zero, hd φ.property, zero_add] at hh
      apply LinearMap.mem_ker.mpr
      exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)

theorem cap_cycles {n k : ℕ} (hk : k ≤ n) (φ : SingCocycles X k) (z : SingCycles X n) :
    capChain hk φ.val z.val ∈ SingCycles X (n-k) :=
  cycles_aux (show n = k+(n-k) by omega) φ z

lemma cap_boundary {n k : ℕ} (hk : k ≤ n) (φ : SingCocycles X k)
    (w : SingChain X n) (hw : w ∈ SingBoundaries X n) :
    capChain hk φ.val w ∈ SingBoundaries X (n-k) := by
  obtain ⟨z,rfl⟩ := hw
  obtain ⟨hh,hd⟩ := aw_chain (show n = k+(n-k) by omega) φ.val z
  rw [hd φ.property, zero_add] at hh
  exact hh.symm ▸ (SingBoundaries X (n-k)).smul_mem _ (LinearMap.mem_range_self _ _)

lemma cap_coboundary {n k : ℕ} (hk : k ≤ n) (φ : SingCochain X k)
    (hφ : φ ∈ SingCoboundaries X k) (z : SingCycles X n) :
    capChain hk φ z.val ∈ SingBoundaries X (n-k) := by
  obtain ⟨ψ,rfl⟩ := hφ
  cases k with
  | zero =>
    have h0 : singCoboundaryTo X 0 ψ = 0 := rfl
    simp [h0, capChain, Finsupp.linearCombination_apply]
  | succ k =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hh,-⟩ := aw_chain (show n = k+(n+1-(k+1)) by omega) ψ z.val
      have hz : singBoundary X n z.val = 0 := LinearMap.mem_ker.mp z.property
      rw [hz, map_zero] at hh
      have eq := eq_neg_of_add_eq_zero_left hh.symm
      rw [show capChain hk (singCoboundaryTo X (k+1) ψ) z.val = _ from eq]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))

lemma cochain_add {n k : ℕ} (hk : k ≤ n) (φ ψ : SingCochain X k) :
    capChain hk (φ+ψ) = capChain hk φ + capChain hk ψ := by
  apply Finsupp.lhom_ext
  intro σ r
  simp only [LinearMap.add_apply, capChain, Finsupp.linearCombination_single, Pi.add_apply,
    add_smul, smul_add]

lemma cochain_smul {n k : ℕ} (hk : k ≤ n) (r : ℚ) (φ : SingCochain X k) :
    capChain hk (r • φ) = r • capChain hk φ := by
  apply Finsupp.lhom_ext
  intro σ t
  simp only [LinearMap.smul_apply, capChain, Finsupp.linearCombination_single, Pi.smul_apply,
    smul_eq_mul, mul_smul]
  rw [smul_comm r t]

/- Lift in the cochain variable, and then check the result against every
choice of cycle representative in the problem's existential definition. -/
set_option maxHeartbeats 1200000 in
theorem cap_graph : H1 := by
  intro Y inst n k hk μ
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ μ
  let P := (SingCoboundaries Y k).comap (SingCocycles Y k).subtype
  let Q := (SingBoundaries Y (n-k)).comap (SingCycles Y (n-k)).subtype
  let U : SingCocycles Y k →ₗ[ℚ] SingCycles Y (n-k) :=
    { toFun := fun φ => ⟨_,cap_cycles hk φ z⟩
      map_add' := by
        intro φ ψ
        apply Subtype.ext
        change capChain hk (φ.val+ψ.val) z.val = _
        rw [cochain_add]
        rfl
      map_smul' := by
        intro r φ
        apply Subtype.ext
        change capChain hk (r • φ.val) z.val = _
        rw [cochain_smul]
        rfl }
  let V := Q.mkQ.comp U
  have hker : P ≤ LinearMap.ker V := by
    intro φ hφ
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero Q).mpr (cap_coboundary hk φ.val hφ z)
  refine ⟨P.liftQ V hker, ?_⟩
  intro α β
  constructor
  · rintro ⟨z',φ,w,hz,rfl,rfl,hw⟩
    change Submodule.Quotient.mk (U φ) = (Submodule.Quotient.mk w : SingHomology Y (n-k))
    apply (Submodule.Quotient.eq Q).mpr
    change capChain hk φ.val z.val - w.val ∈ SingBoundaries Y (n-k)
    have hd : z.val - z'.val ∈ SingBoundaries Y n :=
      (Submodule.Quotient.eq ((SingBoundaries Y n).comap (SingCycles Y n).subtype)).mp hz.symm
    have hb := cap_boundary hk φ _ hd
    rw [map_sub] at hb
    simpa only [sub_add_sub_cancel] using (SingBoundaries Y (n-k)).add_mem hb hw
  · obtain ⟨φ,rfl⟩ := Submodule.Quotient.mk_surjective P α
    intro ht
    refine ⟨z,φ,U φ,rfl,rfl,ht,?_⟩
    change capChain hk φ.val z.val - capChain hk φ.val z.val ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _

theorem dual_rank (n : ℕ) (h : IsRationalPDSpace X n) (k : ℕ) (hk : k ≤ n) :
    Module.finrank ℚ (SingCohomology X k) = Module.finrank ℚ (SingHomology X (n-k)) := by
  obtain ⟨μ,hμ⟩ := h.1
  obtain ⟨T,hT⟩ := cap_graph X n k hk μ
  have hi : Function.Injective T := by
    intro a b hab
    exact ((hμ k hk).2 (T b)).unique ((hT a _).mpr hab) ((hT b _).mpr rfl)
  have hs : Function.Surjective T := by
    intro b
    obtain ⟨a,ha,-⟩ := (hμ k hk).2 b
    exact ⟨a,(hT a b).mp ha⟩
  exact (LinearEquiv.ofBijective T ⟨hi,hs⟩).finrank_eq

theorem pd_of_kernel (hg : H1) (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (hv : ∀ k : ℕ, n < k → Subsingleton (SingHomology Y k) ∧ Subsingleton (SingCohomology Y k))
    (hm : ∃ z : SingCycles Y n, ∀ k : ℕ, ∀ hk : k ≤ n,
      FiniteDimensional ℚ (SingHomology Y (n-k)) ∧
      Module.finrank ℚ (SingHomology Y (n-k)) ≤ Module.finrank ℚ (SingCohomology Y k) ∧
      ∀ φ : SingCocycles Y k, capChain hk φ.val z.val ∈ SingBoundaries Y (n-k) →
        φ.val ∈ SingCoboundaries Y k) : IsRationalPDSpace Y n := by
  obtain ⟨z,hz⟩ := hm
  let μ : SingHomology Y n := Submodule.Quotient.mk z
  refine ⟨⟨μ,?_⟩,hv⟩
  intro k hk
  obtain ⟨T,hT⟩ := hg Y n k hk μ
  obtain ⟨hf,hd,hker⟩ := hz k hk
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    obtain ⟨φ,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    let w : SingCycles Y (n-k) := ⟨_,cap_cycles hk φ z⟩
    have hc : CapRel hk μ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk w) :=
      ⟨z,φ,w,rfl,rfl,rfl,by
        change capChain hk φ.val z.val - capChain hk φ.val z.val ∈ _
        rw [sub_self]; exact Submodule.zero_mem _⟩
    have hw := (Submodule.Quotient.mk_eq_zero _).mp (((hT _ _).mp hc).symm.trans ha)
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hker φ hw)
  have : FiniteDimensional ℚ (SingCohomology Y k) := FiniteDimensional.of_injective T hi
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hd
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
  constructor
  · intro a
    exact ⟨T a,(hT a _).mpr rfl,fun b hb => ((hT a b).mp hb).symm⟩
  · intro b
    obtain ⟨a,ha⟩ := hs b
    exact ⟨a,(hT a b).mpr ha,fun a' h => hi (((hT a' b).mp h).trans ha.symm)⟩

/-- In any formal dimension, degree zero forces top rank one. Together
with vanishing above the formal dimension this rules out moving the
duality dimension to evade a complementary rank defect. -/
lemma dimension_forced (m n : ℕ) (h : IsRationalPDSpace X m)
    (h0 : Module.finrank ℚ (SingCohomology X 0) = 1)
    (ht : Module.finrank ℚ (SingHomology X n) ≠ 0)
    (hv : ∀ j, n < j → Module.finrank ℚ (SingHomology X j) = 0) :
    m = n := by
  rcases lt_trichotomy m n with hl|he|hr
  · have : Subsingleton (SingHomology X n) := (h.2 n hl).1
    exact (ht Module.finrank_zero_of_subsingleton).elim
  · exact he
  · have hd := dual_rank m h 0 (Nat.zero_le m)
    rw [Nat.sub_zero, h0, hv m hr] at hd
    exact (one_ne_zero hd).elim

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_385043.main := by
  intro hg hs hn hp
  constructor
  · intro d F
    constructor
    · intro h σ hσ
      by_contra bad
      obtain ⟨hd,hr⟩ := hn d F ⟨σ,hσ,bad⟩
      exact hr.ne (dual_rank (2*d) h 2 hd)
    · intro h
      exact pd_of_kernel hg _ _ (hs d F h).1 (hs d F h).2
  · obtain ⟨Y,Z,tY,tZ,cy,ty,uy,cz,tz,uz,A,B,he,h0,h8,hv,h2,h6,hy⟩ := hp
    let _ := tY
    let _ := tZ
    refine ⟨4,Y,Z,tY,tZ,cy,ty,uy,cz,tz,uz,A,B,he,pd_of_kernel hg Y 8 hy.1 hy.2,?_⟩
    intro m hm
    have eq := dimension_forced m 8 hm h0 (by rw [h8]; decide) hv
    subst m
    have hh := dual_rank 8 hm 2 (by decide)
    change Module.finrank ℚ (SingCohomology Z 2) = Module.finrank ℚ (SingHomology Z 6) at hh
    rw [h2,h6] at hh
    exact (by decide : (2 : ℕ) ≠ 3) hh

end OMA.R_mo_385043_R1

