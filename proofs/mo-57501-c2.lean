import OMAStatements.S_mo_57501_c2
open OMA.S_mo_57501_c2 Projectivization Topology
open scoped Topology
noncomputable section
namespace Curve
variable {n : ℕ}

lemma overlap (q : H) (hq : q ≠ 0) : back n q = front n q⁻¹ := by
  unfold back front
  apply (mk_eq_mk_iff ..).2
  refine ⟨Units.mk0 (q ^ n) (pow_ne_zero n hq), ?_⟩
  funext i
  change q ^ n * (q⁻¹ ^ i.val) = q ^ (n - i.val)
  rw [inv_pow, pow_sub₀ q hq (Nat.le_of_lt_succ i.isLt)]

lemma cover (x : HP 1) : (∃ q, x = front 1 q) ∨ x = back 1 0 := by
  induction x using Projectivization.ind with
  | h v hv =>
    by_cases h : v 0 = 0
    · right
      unfold back
      apply (mk_eq_mk_iff ..).2
      have hn : v 1 ≠ 0 := by
        intro he
        apply hv
        funext i
        fin_cases i <;> simp [h, he]
      refine ⟨Units.mk0 (v 1) hn, ?_⟩
      funext i
      fin_cases i <;> simp [Units.smul_def, h]
    · left
      refine ⟨(v 0)⁻¹ * v 1, ?_⟩
      unfold front
      apply (mk_eq_mk_iff ..).2
      refine ⟨Units.mk0 (v 0) h, ?_⟩
      funext i
      fin_cases i <;> simp [Units.smul_def, mul_inv_cancel_left₀ h]

def patch (i j : Fin (n+1)) (s : Set H) : Set (HP n) :=
  {x | Projectivization.lift (K := H) (V := V n)
    (fun v => v.val i ≠ 0 ∧ (v.val i)⁻¹ * v.val j ∈ s) (by
      intro a b t e
      have ht : t ≠ 0 := by
        intro h
        exact a.property (by rw [e, h, zero_smul])
      rw [e]
      apply propext
      change (t * b.val i ≠ 0 ∧ (t * b.val i)⁻¹ * (t * b.val j) ∈ s) ↔ _
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ht]
      simp [ht]) x}

lemma patch_open (i j : Fin (n+1)) {s : Set H} (hs : IsOpen s) :
    IsOpen (patch i j s) := by
  let A := {v : V n // v ≠ 0}
  change IsOpen {v : A | v.val i ≠ 0 ∧ (v.val i)⁻¹ * v.val j ∈ s}
  have hc (k : Fin (n+1)) : Continuous (fun v : A => v.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨hi, hj⟩
  have ht : ContinuousAt (fun w : A => (w.val i)⁻¹ * w.val j) v :=
    ((hc i).continuousAt.inv₀ hi).mul (hc j).continuousAt
  exact Filter.inter_mem ((hc i).continuousAt (isOpen_ne.mem_nhds hi))
    (ht (hs.mem_nhds hj))

def left (h : 0 < n) (s : Set H) : Set (HP n) := patch 0 ⟨1, by omega⟩ s
def right (h : 0 < n) (s : Set H) : Set (HP n) := patch (Fin.last n) ⟨n-1, by omega⟩ s

@[simp] lemma lf (h : 0 < n) (q : H) (s : Set H) :
    front n q ∈ left h s ↔ q ∈ s := by
  simp [front, left, patch, Projectivization.lift_mk]
@[simp] lemma rb (h : 0 < n) (q : H) (s : Set H) :
    back n q ∈ right h s ↔ q ∈ s := by
  have e : n - (n - 1) = 1 := by omega
  simp [back, right, patch, Projectivization.lift_mk, e]
@[simp] lemma lb (h : 0 < n) (s : Set H) : back n 0 ∉ left h s := by
  simp [back, left, patch, Projectivization.lift_mk, zero_pow h.ne']
@[simp] lemma rf (h : 0 < n) (s : Set H) : front n 0 ∉ right h s := by
  simp [front, right, patch, Projectivization.lift_mk, zero_pow h.ne']

lemma distinct (h : 0 < n) (q : H) : front n q ≠ back n 0 := by
  intro e
  exact lb h Set.univ (e ▸ (lf h q Set.univ).2 (Set.mem_univ q) : back n 0 ∈ left h Set.univ)

lemma inject (h : 0 < n) : Function.Injective (front n) := by
  intro a b e
  have ha := (lf h a {b}).mp
  apply ha
  rw [e, lf]
  exact rfl

def curve (n : ℕ) (x : HP 1) : HP n := by
  classical
  exact if h : ∃ q, x = front 1 q then front n h.choose else back n 0

lemma cf (q : H) : curve n (front 1 q) = front n q := by
  have h : ∃ t, front 1 q = front 1 t := ⟨q, rfl⟩
  unfold curve
  rw [dif_pos h, ← inject (by decide : 0 < 1) h.choose_spec]

lemma cb (q : H) : curve n (back 1 q) = back n q := by
  by_cases h : q = 0
  · subst q
    unfold curve
    rw [dif_neg]
    rintro ⟨a, e⟩
    exact distinct (by decide) a e.symm
  rw [overlap q h, cf, overlap q h]

lemma cinj (h : 0 < n) : Function.Injective (curve n) := by
  intro x y e
  rcases cover x with ⟨a, rfl⟩ | rfl <;> rcases cover y with ⟨b, rfl⟩ | rfl <;>
    simp only [cf, cb] at e
  · rw [inject h e]
  · exact (distinct h a e).elim
  · exact (distinct h b e.symm).elim
  · rfl

lemma front_cont (n : ℕ) : Continuous (front n) := by
  let g : H → {v : V n // v ≠ 0} := fun q =>
    ⟨fun i => q ^ i.val, by intro e; simpa using congrFun e 0⟩
  have hc : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_id.pow i.val
  exact (show Continuous (mk' H (V := V n)) from continuous_coinduced_rng).comp hc

lemma back_cont (n : ℕ) : Continuous (back n) := by
  let g : H → {v : V n // v ≠ 0} := fun q =>
    ⟨fun i => q ^ (n - i.val), by intro e; simpa using congrFun e (Fin.last n)⟩
  have hc : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_id.pow (n - i.val)
  exact (show Continuous (mk' H (V := V n)) from continuous_coinduced_rng).comp hc

lemma trace_open (h : 0 < n) (g : HP 1 → HP n)
    (hf : ∀ q, g (front 1 q) = front n q)
    (hb : ∀ q, g (back 1 q) = back n q)
    (s : Set (HP 1)) (a : IsOpen (front 1 ⁻¹' s)) (b : IsOpen (back 1 ⁻¹' s)) :
    ∃ t, IsOpen t ∧ g ⁻¹' t = s := by
  refine ⟨left h (front 1 ⁻¹' s) ∪ right h (back 1 ⁻¹' s),
    (patch_open _ _ a).union (patch_open _ _ b), ?_⟩
  ext x
  rcases cover x with ⟨q, rfl⟩ | rfl
  · rw [Set.mem_preimage, hf, Set.mem_union, lf, Set.mem_preimage]
    refine or_iff_left_of_imp ?_
    by_cases hq : q = 0
    · subst q
      exact fun hm => (rf h _ hm).elim
    have he (m : ℕ) : front m q = back m q⁻¹ := by
      rw [overlap _ (inv_ne_zero hq), inv_inv]
    rw [he n, rb, Set.mem_preimage, he 1]
    exact id
  · simp only [Set.mem_preimage, hb, Set.mem_union, lb, false_or, rb]

end Curve
open Curve
theorem OMA.solution : type_of% @OMA.S_mo_57501_c2.main := by
  intro n h
  refine ⟨curve n, (isEmbedding_iff _).2 ⟨?_, cinj h⟩, cf, cb⟩
  apply (isInducing_iff _).2
  apply TopologicalSpace.ext
  funext s
  apply propext
  rw [isOpen_induced_iff]
  constructor
  · intro hs
    exact trace_open h _ cf cb s (hs.preimage (front_cont 1)) (hs.preimage (back_cont 1))
  · rintro ⟨t, ht, rfl⟩
    have a : curve n ∘ front 1 = front n := funext cf
    have b : curve n ∘ back 1 = back n := funext cb
    obtain ⟨u, hu, e⟩ := trace_open (by decide : 0 < 1) id (fun _ => rfl) (fun _ => rfl)
      (curve n ⁻¹' t) (by rw [← Set.preimage_comp, a]; exact ht.preimage (front_cont n))
        (by rw [← Set.preimage_comp, b]; exact ht.preimage (back_cont n))
    rw [← e]
    exact hu
