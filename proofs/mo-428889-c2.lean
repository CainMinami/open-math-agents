import OMAStatements.S_mo_428889_c2
namespace OMA.S_mo_428889_c2
noncomputable section
open scoped Classical
variable {I : Type}
abbrev Row (I : Type) := Fock I →L[ℂ] ℂ
def ev (w : List I) : Row I := lp.evalCLM ℂ (fun _ : List I => ℂ) 2 w

lemma liftRows (r : List I → Row I) (h : ∀ x, Memℓp (fun w => r w x) 2) :
    ∃ T : Op I, ∀ x w, T x w = r w x := by
  let L : Fock I →ₗ[ℂ] Fock I :=
    { toFun := fun x => ⟨_, h x⟩
      map_add' := by
        intro x y
        ext w
        exact map_add (r w) x y
      map_smul' := by
        intro c x
        ext w
        exact map_smul (r w) c x }
  have hc : Continuous L := by
    apply L.continuous_of_isClosed_graph
    have he : (L.graph : Set (Fock I × Fock I)) =
        ⋂ w, {p | r w p.1 = ev w p.2} := by
      ext p
      rw [Set.mem_iInter]
      change p.2 = L p.1 ↔ ∀ w, L p.1 w = p.2 w
      exact ⟨fun e w => by rw [e], fun e => by symm; ext w; exact e w⟩
    rw [he]
    exact isClosed_iInter fun w => isClosed_eq ((r w).continuous.comp continuous_fst)
      ((ev w).continuous.comp continuous_snd)
  exact ⟨⟨L, hc⟩, fun _ _ => rfl⟩

def shiftRow (i : I) : List I → Row I
  | [] => 0
  | j :: w => if j = i then ev w else 0

lemma shiftRow_eq (i : I) (x : Fock I) (w : List I) :
    shiftRow i w x = shift i x w := by
  cases w with
  | nil => rfl
  | cons j w => by_cases h : j = i <;> simp [shiftRow, shift, h, ev]; rfl

lemma makeShift (i : I) : ∃ R : Op I, ∀ x w, R x w = shift i x w := by
  simp_rw [← shiftRow_eq]
  apply liftRows
  intro x
  simp_rw [shiftRow_eq]
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply (memℓp_gen_iff hp).mpr
  have hi : Function.Injective (List.cons i) := fun _ _ e => (List.cons.inj e).2
  refine (hi.summable_iff ?_).mp ?_
  · intro w hw
    have hz : shift i x w = 0 := by
      cases w with
      | nil => rfl
      | cons j w =>
        have hn : j ≠ i := by rintro rfl; exact hw ⟨w, rfl⟩
        simp [shift, hn]
    simp [hz]
  · simpa [Function.comp_def, shift] using (memℓp_gen_iff hp).mp x.property

def rows (a : Fock I) (X : List I → Row I) : List I → Row I
  | [] => a [] • X []
  | i :: w => a (i :: w) • X [] + rows a (fun v => X (i :: v)) w

lemma rows_eq (a x : Fock I) (X : List I → Row I) (w : List I) :
    rows a X w x = conv a (fun v => X v x) w := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih => simp [rows, conv, ih]

lemma row_eq (a x : Fock I) (w : List I) : rows a ev w x = conv a x w :=
  rows_eq a x ev w


lemma conv_zero (a : Fock I) (w : List I) : conv a (fun _ => 0) w = 0 := by
  induction w <;> simp_all [conv]

lemma conv_shift (a x : Fock I) (i : I) (j : I) (w : List I) :
    conv a (shift i x) (j :: w) = if j = i then conv a x w else 0 := by
  by_cases h : j = i
  · simp [conv, shift, h]
  · simp [conv, shift, h, conv_zero]

def delta (v : List I) (c : ℂ) : Fock I := lp.single 2 v c

lemma delta_apply (v w : List I) (c : ℂ) :
    delta v c w = if w = v then c else 0 := by
  simp [delta, Pi.single_apply]

lemma conv_empty (a : Fock I) (c : ℂ) (w : List I) :
    conv a (delta [] c) w = a w * c := by
  cases w <;> simp [conv, delta_apply, conv_zero]

variable {R : I → Op I}
lemma delta_cons (hR : ∀ i x w, R i x w = shift i x w) (i : I) (v : List I) (c : ℂ) :
    delta (i :: v) c = R i (delta v c) := by
  ext w
  cases w with
  | nil => simp [hR, shift, delta_apply]
  | cons j w => by_cases h : j = i <;> simp [hR, shift, delta_apply, h]

lemma on_delta (hR : ∀ i x w, R i x w = shift i x w)
    (T : Op I) (hT : T ∈ commutant R) (v : List I) (c : ℂ) (w : List I) :
    T (delta v c) w = conv (T (vacuum I)) (delta v c) w := by
  induction v generalizing w with
  | nil =>
    rw [conv_empty]
    have hd : delta ([] : List I) c = c • vacuum I := by
      change delta [] c = c • delta [] 1
      ext u
      change delta [] c u = c * delta [] 1 u
      simp [delta_apply]
    rw [hd, map_smul, mul_comm]
    rfl
  | cons i v ih =>
    have hc : R i * T = T * R i :=
      hT (R i) ⟨i, rfl⟩
    have he : T (R i (delta v c)) = R i (T (delta v c)) :=
      DFunLike.congr_fun hc.symm _
    rw [delta_cons hR, he, hR, show ⇑(R i (delta v c)) = shift i (delta v c) from
      funext (hR i _)]
    cases w with
    | nil => simp [shift, conv]
    | cons j w => rw [conv_shift, shift, ih]


lemma action (hR : ∀ i x w, R i x w = shift i x w)
    (T : Op I) (hT : T ∈ commutant R) (x : Fock I) (w : List I) :
    T x w = conv (T (vacuum I)) x w := by
  have he : (ev w).comp T = rows (T (vacuum I)) ev w := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro v
    apply ContinuousLinearMap.ext
    intro c
    change T (delta v c) w = rows (T (vacuum I)) ev w (delta v c)
    rw [row_eq, on_delta hR T hT]
  rw [← row_eq, ← he]
  rfl

lemma realize (hR : ∀ i x w, R i x w = shift i x w)
    (a : Fock I) (ha : a ∈ multipliers I) :
    ∃ T ∈ commutant R, T (vacuum I) = a := by
  have hm : ∀ x, Memℓp (fun w => rows a ev w x) 2 := by
    intro x
    simp_rw [row_eq]
    exact ha x
  obtain ⟨T, ht⟩ := liftRows _ hm
  simp_rw [row_eq] at ht
  refine ⟨T, ?_, ?_⟩
  · change ∀ U ∈ Set.range R, U * T = T * U
    rintro _ ⟨i, rfl⟩
    ext x w
    change R i (T x) w = T (R i x) w
    rw [hR, ht, show ⇑(R i x) = shift i x from funext (hR i x)]
    cases w with
    | nil => simp [shift, conv]
    | cons j w => rw [conv_shift, shift, ht]
  · ext w
    rw [ht]
    exact (conv_empty a 1 w).trans (mul_one _)

end
end OMA.S_mo_428889_c2

open OMA.S_mo_428889_c2

theorem OMA.solution : type_of% @OMA.S_mo_428889_c2.main := by
  intro I
  choose R hR using (makeShift (I := I))
  have hc : IsClosed (commutant R : Set (Op I)) :=
    Set.isClosed_centralizer (Set.range R)
  refine ⟨R, hR, hc, hc.completeSpace_coe, ?_, action hR, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro T hT x
      have he : conv (T (vacuum I)) x = ⇑(T x) := (funext (action hR T hT x)).symm
      rw [he]
      exact (T x).property
    · intro T hT S hS he
      change T (vacuum I) = S (vacuum I) at he
      ext x w
      rw [action hR T hT, action hR S hS, he]
    · intro a ha
      exact realize hR a ha
  · intro T hT S _ w
    exact action hR T hT (S (vacuum I)) w
