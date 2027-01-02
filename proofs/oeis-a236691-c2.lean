import OMAStatements.S_oeis_a236691_c2

namespace A236691Transfer

open OMA.S_oeis_a236691_c2 Equiv
open scoped Classical

variable {d n : ℕ}

def raisePt (x : Fin d → Fin n) : Fin d → Fin (n + 1) :=
  Fin.castSucc ∘ x

/-- 去掉所有含最大坐标的点。 -/
def inner (S : SymBox 4 (n + 1)) : SymBox 4 n :=
  ⟨.filter (fun x => raisePt x ∈ S.val) .univ, by
    simp only [Finset.mem_filter_univ]
    exact ⟨fun x hx y hy => S.2.1 _ hx _ hy, fun σ x hx => S.2.2 σ _ hx⟩⟩

lemma mem_inner (S : SymBox 4 (n + 1)) (x : Fin 4 → Fin n) :
    x ∈ (inner S).val ↔ raisePt x ∈ S.val :=
  Finset.mem_filter_univ _

/-- 取第一坐标方向整条线都在盒中分拆内的三元组。这也涵盖空盒。 -/
def face (S : SymBox 4 n) : SymBox 3 n :=
  ⟨.filter (fun x => ∀ t, Fin.cons t x ∈ S.val) .univ, by
    simp only [Finset.mem_filter_univ]
    refine ⟨fun x hx y hy t => S.2.1 _ (hx t) _ (Fin.cons_le_cons.2 ⟨le_rfl, hy⟩),
      fun σ x hx t => ?_⟩
    convert S.2.2 (Perm.decomposeFin.symm (0, σ)) _ (hx t) using 1
    funext i
    cases i using Fin.cases <;> simp⟩

lemma mem_face (S : SymBox 4 n) (x : Fin 3 → Fin n) :
    x ∈ (face S).val ↔ ∀ t, Fin.cons t x ∈ S.val :=
  Finset.mem_filter_univ _

lemma mem_face_last (S : SymBox 4 (n + 1)) (x : Fin 3 → Fin (n + 1)) :
    x ∈ (face S).val ↔ Fin.cons (Fin.last n) x ∈ S.val :=
  (mem_face _ _).trans ⟨fun h => h _, fun h t =>
    S.2.1 _ h _ (Fin.cons_le_cons.2 ⟨t.le_last, le_rfl⟩)⟩

abbrev Fits (T : SymBox 3 (n + 1)) (U : SymBox 3 n) : Prop :=
  ∀ x : Fin 3 → Fin n, raisePt x ∈ T.val → x ∈ U.val

lemma fits_inner (S : SymBox 4 (n + 1)) : Fits (face S) (face (inner S)) := by
  intro x hx
  simp only [mem_face] at hx ⊢
  exact fun t => (mem_inner _ _).2 (by simpa only [raisePt, Fin.comp_cons] using hx _)

/-- 内部点须满足旧盒的限制。每种把最大坐标移到首位的方式都须满足新面的限制。 -/
def Valid (S : SymBox 4 n) (T : SymBox 3 (n + 1)) (x : Fin 4 → Fin (n + 1)) : Prop :=
  (∀ y : Fin 4 → Fin n, (∀ i, raisePt y i ≤ x i) → y ∈ S.val) ∧
  (∀ σ : Perm (Fin 4), x (σ 0) = Fin.last n → (fun i : Fin 3 => x (σ i.succ)) ∈ T.val)

noncomputable def glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) : SymBox 4 (n + 1) :=
  ⟨.filter (Valid S T) .univ, by
    simp only [Finset.mem_filter_univ]
    refine ⟨fun x hx y hy => ⟨fun z hz => hx.1 z fun i => (hz i).trans (hy i), fun σ hσ =>
        T.2.1 _ (hx.2 σ (Fin.last_le_iff.1 (hσ ▸ hy _))) _ fun _ => hy _⟩,
      fun σ x hx => ⟨fun z hz => ?_, fun τ hτ => hx.2 (τ.trans σ) hτ⟩⟩
    simpa using S.2.2 σ _ (hx.1 (z ∘ σ.symm) fun i => by simpa [raisePt] using hz (σ.symm i))⟩

lemma mem_glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) (x : Fin 4 → Fin (n + 1)) :
    x ∈ (glue S T).val ↔ Valid S T x :=
  Finset.mem_filter_univ _

lemma inner_glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) : inner (glue S T) = S := by
  refine Subtype.ext <| Finset.ext fun x => ?_
  simp only [inner, glue, Finset.mem_filter_univ]
  exact ⟨fun h => h.1 x fun _ => le_rfl, fun hx => ⟨fun y hy => S.2.1 x hx y hy,
    fun σ h => ((Fin.castSucc_lt_last _).ne h).elim⟩⟩

lemma face_glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) (h : Fits T (face S)) :
    face (glue S T) = T := by
  refine Subtype.ext <| Finset.ext fun x => ?_
  rw [mem_face_last, mem_glue]
  refine ⟨fun hx => hx.2 1 rfl, fun hx => ⟨fun y hy => ?_, fun σ hσ => ?_⟩⟩
  · have := (mem_face _ _).1 (h (Fin.tail y) (T.2.1 x hx _ fun i => hy i.succ)) (y 0)
    rwa [Fin.cons_self_tail] at this
  /- 若最大坐标出现多次，换一个最大坐标放在首位只会置换剩下的三元组。 -/
  obtain ⟨⟨p, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  rw [Perm.decomposeFin_symm_apply_zero] at hσ
  simp only [Perm.decomposeFin_symm_apply_succ,
    apply_swap_eq_self (v := (Fin.cons (Fin.last n) x : Fin 4 → _)) (i := 0) hσ.symm, Fin.cons_succ]
  exact T.2.2 τ x hx

lemma glue_inner_face (S : SymBox 4 (n + 1)) : glue (inner S) (face S) = S := by
  refine Subtype.ext <| Finset.ext fun x => ?_
  rw [mem_glue]
  refine ⟨fun hx => ?_, fun hx => ⟨fun y hy => (mem_inner _ _).2 (S.2.1 _ hx _ hy),
    fun σ hσ => ?_⟩⟩
  · by_cases h : ∀ i, x i ≠ Fin.last n
    · exact (mem_inner _ _).1 (hx.1 (fun i => (x i).castPred (h i)) fun _ => le_rfl)
    push Not at h
    obtain ⟨i, hi⟩ := h
    have : x ∘ swap 0 i ∈ S.val := by
      rw [← Fin.cons_self_tail (x ∘ swap 0 i)]
      exact (mem_face _ _).1 (hx.2 (swap 0 i) (by simpa)) _
    simpa [Function.comp_def] using S.2.2 (swap 0 i) _ this
  · rw [mem_face_last, ← hσ]
    convert S.2.2 σ _ hx
    exact congrFun (Fin.cons_self_tail (x ∘ σ)) _

local instance (d n : ℕ) : Fintype (SymBox d n) := inferInstance

/-- 向量的每个分量恰好数出具有指定面的四维分拆。 -/
lemma fiber_card (n : ℕ) (T : SymBox 3 n) :
    Fintype.card {S : SymBox 4 n // face S = T} = weights n T := by
  induction n with
  | zero =>
    exact Fintype.card_eq_one_of_forall_eq (i := ⟨⟨∅, by simp⟩, Subsingleton.elim _ _⟩)
      fun _ => Subtype.ext (Subsingleton.elim _ _)
  | succ n ih =>
    calc
      _ = Fintype.card {R : SymBox 4 n // Fits T (face R)} := Fintype.card_congr
        { toFun := fun ⟨S, h⟩ => ⟨inner S, h ▸ fits_inner S⟩
          invFun := fun R => ⟨glue R.1 T, face_glue _ _ R.2⟩
          left_inv := fun ⟨S, h⟩ => by subst h; exact Subtype.ext (glue_inner_face S)
          right_inv := fun R => Subtype.ext (inner_glue _ _) }
      _ = ∑ R : SymBox 4 n, transfer n T (face R) :=
        (Fintype.card_subtype _).trans (Finset.card_filter _ _)
      _ = _ := by
        rw [← Fintype.sum_fiberwise' face]
        simp [ih, weights, Matrix.mulVec, dotProduct, mul_comm]

end A236691Transfer

theorem OMA.solution : type_of% @OMA.S_oeis_a236691_c2.main := by
  intro n
  simpa [S_oeis_a236691_c2.a, A236691Transfer.fiber_card] using
    (Fintype.sum_fiberwise' (A236691Transfer.face (n := n)) fun _ => (1 : ℕ)).symm
