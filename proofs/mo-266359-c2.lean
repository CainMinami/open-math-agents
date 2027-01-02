import OMAStatements.S_mo_266359_c2

/-!
Two tangent conics in projective three-space. On the patch w = 1 the
singular locus consists of the origin. The first nonempty center is forced,
and the proper transforms of all remaining centers are empty. Two explicit
arcs in the blow-up give independent tangents above the origin.
-/
open OMA.S_mo_266359_c2 Set Filter Topology

namespace TangentConics
noncomputable section

variable {I K : Type}

lemma incl {S : Set (Pt I)} {x} (hx : x ∈ S) : x ∈ zcl S :=
  fun _ _ h => h x hx

lemma polyCont {f : Pt I → ℂ} (h : Poly f) : Continuous f := by
  induction h with
  | const => exact continuous_const
  | coord i => exact continuous_apply i
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

lemma limitPoint {S : Set (Pt I)} (a : ℂ → Pt I) (hc : Continuous a)
    (ha : ∀ t, t ≠ 0 → a t ∈ S) : a 0 ∈ zcl S := by
  intro f hf h
  have ht : Tendsto (fun t => f (a t)) (𝓝[≠] (0 : ℂ)) (𝓝 (f (a 0))) :=
    ((polyCont hf).comp hc).continuousWithinAt
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht'
  exact (h _ (ha t ht')).symm

/-- Polynomial functions have the same first derivative on arcs with equal
value and velocity. This lets us test the entire vanishing ideal at once. -/
lemma jet {a b : ℂ → Pt I} (hab : a 0 = b 0)
    (hv : ∀ i, ∃ u, HasDerivAt (fun t => a t i) u 0 ∧ HasDerivAt (fun t => b t i) u 0)
    {f : Pt I → ℂ} (hf : Poly f) :
    ∃ u, HasDerivAt (fun t => f (a t)) u 0 ∧ HasDerivAt (fun t => f (b t)) u 0 := by
  induction hf with
  | const c => exact ⟨0, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | coord i => exact hv i
  | add _ _ ih ig =>
    obtain ⟨u, hu, hu'⟩ := ih
    obtain ⟨v, hv, hv'⟩ := ig
    exact ⟨u + v, hu.add hv, hu'.add hv'⟩
  | @mul f g _ _ ih ig =>
    obtain ⟨u, hu, hu'⟩ := ih
    obtain ⟨v, hv, hv'⟩ := ig
    refine ⟨u * g (a 0) + f (a 0) * v, hu.mul hv, ?_⟩
    rw [hab]
    exact hu'.mul hv'

lemma tangentOfArc {S : Set (Pt I)} (a : ℂ → Pt I) {p v : Pt I}
    (hp : a 0 = p) (ha : ∀ t, a t ∈ S)
    (hv : ∀ i, HasDerivAt (fun t => a t i) (v i) 0) : Tangent S p v := by
  intro f hf hz
  have he : a 0 = p + (0 : ℂ) • v := by simp [hp]
  obtain ⟨u, h, h'⟩ := jet (a := a) (b := fun t => p + t • v) he
    (fun i => ⟨v i, hv i, by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (p i))⟩) hf
  have hf0 : (fun t => f (a t)) = fun _ => (0 : ℂ) := funext fun t => hz _ (ha t)
  rw [hf0] at h
  have hu := h.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  exact hu ▸ h'

def diff (p : Pt I) (i : I) (x : Pt I) := x i - p i

lemma polyDiff (p : Pt I) (i : I) : Poly (diff p i) := by
  change Poly (fun x : Pt I => x i - p i)
  simp only [sub_eq_add_neg]
  exact Poly.add (.coord i) (.const (-p i))

lemma subtractValue (p : Pt I) {f : Pt I → ℂ} (hf : Poly f) :
    InIdeal (diff p) (fun x => f x - f p) := by
  induction hf with
  | const => simp only [sub_self]; exact .zero
  | coord i => exact .gen i
  | @add f g _ _ ih ig =>
    convert InIdeal.add ih ig using 1
    funext x
    ring
  | @mul f g hf _ ih ig =>
    convert InIdeal.add (InIdeal.mul hf ig) (InIdeal.mul (.const (g p)) ih) using 1
    funext x
    ring

lemma generatesPoint (p : Pt I) : Generates {p} (diff p) := by
  constructor
  · intro i
    exact ⟨polyDiff p i, by simp [diff]⟩
  · intro f hf h
    simpa only [h p (mem_singleton p), sub_zero] using subtractValue p hf

lemma swallowed {p : Pt I} {C : Set (Pt I)} (h : C ⊆ {p}) (k : I) :
    strictTransform (diff p) k C = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have h1 := hy (fun _ => 1) (.const 1) (by
    intro z hz
    have he : (fun i => z (.inl i)) = p := h hz.1
    exact (hz.2.1 (by rw [he]; simp [diff])).elim)
  exact one_ne_zero h1

lemma noCenters {d n : ℕ} {X : Set (Pt I)} {C : ℕ → Set (Pt I)}
    (hc : ∀ m < n, C m = ∅) (hr : Resolves d n X C) : Smooth d X := by
  induction n generalizing C with
  | zero => exact hr
  | succ n ih =>
    rw [Resolves] at hr
    exact ih (C := fun m => C (m+1)) (fun m hm => hc _ (Nat.succ_lt_succ hm))
      (hr.1 (hc 0 (Nat.zero_lt_succ n)))

lemma forcedBlowup [Fintype I] {d n : ℕ} {X : Set (Pt I)} {C : ℕ → Set (Pt I)}
    {p : Pt I} (hc : ∀ m < n, C m ⊆ {p}) (hp : ∃ m < n, p ∈ C m)
    (hr : Resolves d n X C) (k : I) : Smooth d (strictTransform (diff p) k X) := by
  induction n generalizing C with
  | zero => obtain ⟨m, hm, _⟩ := hp; exact (Nat.not_lt_zero m hm).elim
  | succ n ih =>
    rw [Resolves] at hr
    by_cases h : C 0 = ∅
    · apply ih (C := fun m => C (m+1)) (fun m hm => hc _ (Nat.succ_lt_succ hm)) _ (hr.1 h)
      obtain ⟨m, hm, hpm⟩ := hp
      cases m with
      | zero => simp [h] at hpm
      | succ m => exact ⟨m, Nat.lt_of_succ_lt_succ hm, hpm⟩
    · have eq : C 0 = {p} := by
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
        have he : x = p := hc 0 (Nat.zero_lt_succ n) hx
        exact Set.Subset.antisymm (hc 0 (Nat.zero_lt_succ n)) (singleton_subset_iff.mpr (he ▸ hx))
      have hb := hr.2 h I (diff p) (eq.symm ▸ generatesPoint p) k
      exact noCenters (fun m hm => swallowed (hc _ (Nat.succ_lt_succ hm)) k) hb

abbrev A := Fin 4
abbrev V := Pt A

def Q : Fin 2 → V → ℂ :=
  ![fun x => x 1 * x 3 - x 0 * x 0, fun x => x 2 * x 2 - x 1 * x 1]

def P : V := ![0, 0, 0, 1]

lemma equations (x : V) : x ∈ cone Q ↔
    x ≠ 0 ∧ x 1 * x 3 = x 0 * x 0 ∧ x 2 * x 2 = x 1 * x 1 := by
  simp [cone, Q, Fin.forall_fin_two, sub_eq_zero]

lemma badPoint : P ∈ singular Q := by
  refine ⟨(equations _).mpr ⟨?_, by simp [P], by simp [P]⟩,
    ![0, 1], ?_, ?_⟩
  · intro h
    simpa [P] using congrFun h 3
  · intro h
    simpa using congrFun h 1
  · intro v
    simp [Fin.sum_univ_two, Q, P]
    exact sub_self _

lemma singY {x : V} (hx : x ∈ singular Q) : x 1 = 0 := by
  obtain ⟨hcone, a, ha, hv⟩ := hx
  by_contra hy
  have hz : x 2 ≠ 0 := by
    intro he
    have heq := ((equations x).mp hcone).2.2
    rw [he, zero_mul] at heq
    exact (mul_ne_zero hy hy) heq.symm
  have ha0 : a 0 = 0 := by
    apply (mul_eq_zero.mp (show a 0 * x 1 = 0 from by
      have h := hv ![0, 0, 0, 1]
      rw [Fin.sum_univ_two] at h
      change a 0 * ((x 1 + 0) * (x 3 + 1) - (x 0 + 0) * (x 0 + 0) -
        (x 1 * x 3 - x 0 * x 0) - (0 * 1 - 0 * 0)) +
        a 1 * ((x 2 + 0) * (x 2 + 0) - (x 1 + 0) * (x 1 + 0) -
        (x 2 * x 2 - x 1 * x 1) - (0 * 0 - 0 * 0)) = 0 at h
      linear_combination h)).resolve_right hy
  have ha1 : a 1 = 0 := by
    apply (mul_eq_zero.mp (show a 1 * (2 * x 2) = 0 from by
      have h := hv ![0, 0, 1, 0]
      rw [Fin.sum_univ_two, ha0, zero_mul, zero_add] at h
      change a 1 * ((x 2 + 1) * (x 2 + 1) - (x 1 + 0) * (x 1 + 0) -
        (x 2 * x 2 - x 1 * x 1) - (1 * 1 - 0 * 0)) = 0 at h
      linear_combination h)).resolve_right (mul_ne_zero (by norm_num) hz)
  exact ha (by funext i; fin_cases i <;> assumption)

lemma axis {x : V} (hx : x ∈ cone Q) (hy : x 1 = 0) :
    x = ![0, 0, 0, x 3] := by
  obtain ⟨_, he, hz⟩ := (equations x).mp hx
  rw [hy, zero_mul] at he hz
  have h0 : x 0 = 0 := (mul_eq_zero.mp he.symm).elim id id
  have h2 : x 2 = 0 := (mul_eq_zero.mp hz).elim id id
  funext i
  fin_cases i <;> simp [h0, hy, h2]

lemma uniqueSing : patch 3 (singular Q) ⊆ {P} := by
  rintro x ⟨hx, hw⟩
  change x = P
  exact (axis hx.1 (singY hx)).trans (by rw [hw]; rfl)

def arc (w t : ℂ) : V := ![w*t, w*t*t, w*t*t, w]

lemma genericPoint {w t : ℂ} (hw : w ≠ 0) (ht : t ≠ 0) :
    arc w t ∈ cone Q \ singular Q := by
  constructor
  · apply (equations _).mpr
    refine ⟨fun h => hw (congrFun h 3), ?_, rfl⟩
    simp [arc]
    ring
  · exact fun h => mul_ne_zero (mul_ne_zero hw ht) ht (singY h)

lemma complete : CompleteIntersection Q := by
  refine ⟨?_, by simp [A], ⟨P, badPoint.1⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Quad.sub (.term 1 3) (.term 0 0)
    · exact Quad.sub (.term 2 2) (.term 1 1)
  · intro x hx
    by_cases hs : x ∈ singular Q
    · have he := axis hx (singY hs)
      have hw : x 3 ≠ 0 := by
        intro hw
        apply hx.1
        refine he.trans ?_
        rw [hw]
        funext i
        fin_cases i <;> rfl
      have he' : arc (x 3) 0 = x := by simpa [arc] using he.symm
      rw [← he']
      apply limitPoint (arc (x 3)) _ (fun t ht => genericPoint hw ht)
      apply continuous_pi
      intro i
      fin_cases i <;> simp [arc] <;> fun_prop
    · exact incl ⟨hx, hs⟩

abbrev W := Pt (A ⊕ A)

def chart : Set W := strictTransform (diff P) 0 (patch 3 (cone Q))

def liftArc (s t : ℂ) : W :=
  Sum.elim ![t, t*t, s*(t*t), 1] ![1, t, s*t, 0]

def E : W := Sum.elim P ![1, 0, 0, 0]

def velocity (s : ℂ) : W := Sum.elim ![1, 0, 0, 0] ![0, 1, s, 0]

lemma liftZero (s : ℂ) : liftArc s 0 = E := by
  simp [liftArc, E, P]

lemma liftCont (s : ℂ) : Continuous (liftArc s) := by
  apply continuous_pi
  rintro (i | i) <;> fin_cases i <;> simp [liftArc] <;> fun_prop

lemma liftMem {s : ℂ} (hs : s * s = 1) (t : ℂ) : liftArc s t ∈ chart := by
  let G := diff P
  let S : Set W := {y | let x := fun i => y (.inl i)
                       x ∈ patch 3 (cone Q) ∧ G 0 x ≠ 0 ∧ ∀ j, y (.inr j) * G 0 x = G j x}
  have h : ∀ u, u ≠ 0 → liftArc s u ∈ S := by
    intro u hu
    let x : V := ![u, u*u, s*(u*u), 1]
    change (x ∈ cone Q ∧ x 3 = 1) ∧ G 0 x ≠ 0 ∧
      ∀ j, ![1, u, s*u, 0] j * G 0 x = G j x
    refine ⟨⟨(equations _).mpr ⟨?_, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
    · exact fun he => hu (congrFun he 0)
    · simp [x]
    · change s*(u*u) * (s*(u*u)) = u*u * (u*u)
      linear_combination (u*u*u*u) * hs
    · simpa [G, x, P, diff] using hu
    · intro j
      fin_cases j <;> simp [G, x, P, diff]
      ring
  by_cases ht : t = 0
  · subst t
    exact limitPoint _ (liftCont s) h
  · exact incl (h t ht)

lemma liftTangent {s : ℂ} (hs : s * s = 1) : Tangent chart E (velocity s) := by
  apply tangentOfArc (liftArc s) (liftZero s) (liftMem hs)
  have ht := hasDerivAt_id' (0 : ℂ)
  have hsq : HasDerivAt (fun t : ℂ => t*t) 0 0 := by
    have h := ht.mul ht
    simp only [mul_zero, zero_mul, add_zero] at h
    exact h
  have hss : HasDerivAt (fun t : ℂ => s*(t*t)) 0 0 := by
    simpa using hsq.const_mul s
  have hst : HasDerivAt (fun t : ℂ => s*t) s 0 := by
    simpa using ht.const_mul s
  rintro (i | i) <;> fin_cases i <;>
    first | exact ht | exact hsq | exact hss | exact hst | exact hasDerivAt_const _ _

lemma stillSingular : ¬ Smooth 1 chart := by
  intro h
  have he : E ∈ chart := liftZero 1 ▸ liftMem (s := 1) (by norm_num) 0
  apply h E he ![velocity 1, velocity (-1)]
  · intro j
    fin_cases j
    · exact liftTangent (s := 1) (by norm_num)
    · exact liftTangent (s := -1) (by norm_num)
  · apply linearIndependent_fin2.mpr
    constructor
    · intro hz
      exact one_ne_zero (show (1 : ℂ) = 0 from congrFun hz (.inl 0))
    · intro a ha
      have h0 : a * 1 = (1 : ℂ) := congrFun ha (.inl 0)
      have h2 : a * (-1) = (1 : ℂ) := congrFun ha (.inr 2)
      rw [mul_one] at h0
      norm_num [h0] at h2

end
end TangentConics

open TangentConics

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266359_c2.main) := by
  intro h
  obtain ⟨n, C, hf, hr⟩ := h A (Fin 2) Q complete
  obtain ⟨m, hm, hpm⟩ := hf.2.2 P badPoint
  have hc : ∀ l < n, patch 3 (C l) ⊆ {P} :=
    fun l hl _ hx => uniqueSing ⟨(hf.1 l hl).1 hx.1, hx.2⟩
  have hpatch := hr 3
  have hd : Fintype.card A - 1 - Fintype.card (Fin 2) = 1 := by simp [A]
  rw [hd] at hpatch
  exact stillSingular (forcedBlowup (C := fun l => patch 3 (C l))
    hc ⟨m, hm, hpm, rfl⟩ hpatch 0)
