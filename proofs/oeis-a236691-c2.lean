import OMAStatements.S_oeis_a236691_c2

open OMA.S_oeis_a236691_c2
open Equiv

namespace A236691Transfer

open scoped Classical

variable {d n : ℕ}

def front (t : Fin n) (x : Fin 3 → Fin n) : Fin 4 → Fin n :=
  Fin.cons (α := fun _ : Fin 4 => Fin n) t x

@[simp] lemma front_zero (t : Fin n) (x : Fin 3 → Fin n) :
    front t x 0 = t := by simp [front]

@[simp] lemma front_succ (t : Fin n) (x : Fin 3 → Fin n) (i : Fin 3) :
    front t x i.succ = x i := by simp [front]

lemma front_eta (x : Fin 4 → Fin n) :
    front (x 0) (fun i => x i.succ) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

def raisePt (x : Fin d → Fin n) : Fin d → Fin (n + 1) :=
  fun i => (x i).castSucc

/-- 去掉所有含最大坐标的点。 -/
def inner (S : SymBox 4 (n + 1)) : SymBox 4 n := by
  refine ⟨Finset.univ.filter (fun x => raisePt x ∈ S.val), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro x hx y hy
    exact S.property.1 _ hx _ (fun i => Fin.castSucc_le_castSucc_iff.mpr (hy i))
  · intro σ x hx
    exact S.property.2 σ _ hx

lemma mem_inner (S : SymBox 4 (n + 1)) (x : Fin 4 → Fin n) :
    x ∈ (inner S).val ↔ raisePt x ∈ S.val := by simp [inner]

/-- 取第一坐标方向整条线都在盒中分拆内的三元组。这也涵盖空盒。 -/
def face (S : SymBox 4 n) : SymBox 3 n := by
  refine ⟨Finset.univ.filter (fun x => ∀ t, front t x ∈ S.val), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro x hx y hy t
    apply S.property.1 _ (hx t)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using hy j
  · intro σ x hx t
    have h := S.property.2 (Perm.decomposeFin.symm (0, σ)) _ (hx t)
    have he : (fun i => front t x (Perm.decomposeFin.symm (0, σ) i)) =
        front t (fun i => x (σ i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rwa [he] at h

lemma mem_face (S : SymBox 4 n) (x : Fin 3 → Fin n) :
    x ∈ (face S).val ↔ ∀ t, front t x ∈ S.val := by simp [face]

lemma mem_face_last (S : SymBox 4 (n + 1)) (x : Fin 3 → Fin (n + 1)) :
    x ∈ (face S).val ↔ front (Fin.last n) x ∈ S.val := by
  rw [mem_face]
  refine ⟨fun h => h _, fun h t => S.property.1 _ h _ ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using Fin.le_last t
  · simp

def Fits (T : SymBox 3 (n + 1)) (U : SymBox 3 n) : Prop :=
  ∀ x : Fin 3 → Fin n, raisePt x ∈ T.val → x ∈ U.val

lemma fits_inner (S : SymBox 4 (n + 1)) : Fits (face S) (face (inner S)) := by
  intro x hx
  rw [mem_face]
  intro t
  rw [mem_inner]
  have h : raisePt (front t x) = front t.castSucc (raisePt x) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [raisePt]
  rw [h]
  exact (mem_face S _).mp hx _

/-- 内部点须满足旧盒的限制。每种把最大坐标移到首位的方式都须满足新面的限制。 -/
def Valid (S : SymBox 4 n) (T : SymBox 3 (n + 1)) (x : Fin 4 → Fin (n + 1)) : Prop :=
  (∀ y : Fin 4 → Fin n, (∀ i, raisePt y i ≤ x i) → y ∈ S.val) ∧
  (∀ σ : Perm (Fin 4), x (σ 0) = Fin.last n → (fun i : Fin 3 => x (σ i.succ)) ∈ T.val)

noncomputable def glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) : SymBox 4 (n + 1) := by
  refine ⟨Finset.univ.filter (Valid S T), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro x hx y hy
    constructor
    · intro z hz
      exact hx.1 z (fun i => (hz i).trans (hy i))
    · intro σ hσ
      have htop : x (σ 0) = Fin.last n :=
        le_antisymm (Fin.le_last _) (hσ ▸ hy (σ 0))
      exact T.property.1 _ (hx.2 σ htop) _ (fun i => hy (σ i.succ))
  · intro σ x hx
    constructor
    · intro z hz
      have hz' : (fun i => z (σ.symm i)) ∈ S.val := by
        apply hx.1
        intro i
        simpa [raisePt] using hz (σ.symm i)
      simpa using S.property.2 σ _ hz'
    · intro τ hτ
      exact hx.2 (τ.trans σ) hτ

lemma mem_glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) (x : Fin 4 → Fin (n + 1)) :
    x ∈ (glue S T).val ↔ Valid S T x := by
  simp [glue]

lemma inner_glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) : inner (glue S T) = S := by
  apply Subtype.ext
  ext x
  rw [mem_inner, mem_glue]
  refine ⟨fun h => h.1 x (fun _ => le_rfl), fun hx => ⟨?_, ?_⟩⟩
  · intro y hy
    exact S.property.1 x hx y (fun i => Fin.castSucc_le_castSucc_iff.mp (hy i))
  · intro σ h
    exact ((Fin.castSucc_lt_last (x (σ 0))).ne h).elim

/-- 若最大坐标出现多次，换一个最大坐标放在首位只会置换剩下的三元组。 -/
lemma other_face (T : SymBox 3 (n + 1)) (x : Fin 3 → Fin (n + 1)) (hx : x ∈ T.val)
    (σ : Perm (Fin 4)) (hσ : front (Fin.last n) x (σ 0) = Fin.last n) :
    (fun i : Fin 3 => front (Fin.last n) x (σ i.succ)) ∈ T.val := by
  obtain ⟨⟨p, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  rw [Perm.decomposeFin_symm_apply_zero] at hσ
  have hswap (i : Fin 4) :
      front (Fin.last n) x (swap 0 p i) = front (Fin.last n) x i := by
    by_cases hi : i = 0
    · subst i
      simp [hσ]
    by_cases hp : i = p
    · subst i
      simp [hσ]
    simp [swap_apply_def, hi, hp]
  simp only [Perm.decomposeFin_symm_apply_succ, hswap, front_succ]
  exact T.property.2 τ x hx

lemma face_glue (S : SymBox 4 n) (T : SymBox 3 (n + 1)) (h : Fits T (face S)) :
    face (glue S T) = T := by
  apply Subtype.ext
  ext x
  rw [mem_face_last, mem_glue]
  constructor
  · intro hx
    simpa using hx.2 (Equiv.refl _) (front_zero _ _)
  · intro hx
    refine ⟨?_, other_face T x hx⟩
    intro y hy
    have ht : raisePt (fun i : Fin 3 => y i.succ) ∈ T.val := by
      apply T.property.1 x hx
      intro i
      simpa [raisePt] using hy i.succ
    have hs := (mem_face S _).mp (h _ ht) (y 0)
    rwa [front_eta] at hs

lemma glue_inner_face (S : SymBox 4 (n + 1)) : glue (inner S) (face S) = S := by
  apply Subtype.ext
  ext x
  rw [mem_glue]
  constructor
  · intro hx
    by_cases h : ∃ i, x i = Fin.last n
    · obtain ⟨i, hi⟩ := h
      let σ : Perm (Fin 4) := swap 0 i
      have hσ : x (σ 0) = Fin.last n := by simp [σ, hi]
      have htop := (mem_face S _).mp (hx.2 σ hσ) (x (σ 0))
      have hperm : (fun j => x (σ j)) ∈ S.val := by
        rw [← front_eta (fun j => x (σ j))]
        exact htop
      simpa using S.property.2 σ.symm _ hperm
    · push Not at h
      let y : Fin 4 → Fin n := fun i => ⟨(x i).val, Fin.val_lt_last (h i)⟩
      have he : raisePt y = x := by funext i; rfl
      have hy := (mem_inner S y).mp (hx.1 y (fun i => (congrFun he i).le))
      rwa [he] at hy
  · intro hx
    constructor
    · intro y hy
      exact (mem_inner S y).mpr (S.property.1 _ hx _ hy)
    · intro σ hσ
      rw [mem_face_last, ← hσ]
      have hp := S.property.2 σ _ hx
      rw [← front_eta (fun i => x (σ i))] at hp
      exact hp

/-- 固定新面 T 后，所有原像与相容的旧盒分拆一一对应。 -/
noncomputable def fiberEquiv (T : SymBox 3 (n + 1)) :
    {S : SymBox 4 (n + 1) // face S = T} ≃ {R : SymBox 4 n // Fits T (face R)} where
  toFun S := ⟨inner S.val, by simpa only [S.property] using fits_inner S.val⟩
  invFun R := ⟨glue R.val T, face_glue _ _ R.property⟩
  left_inv S := by
    apply Subtype.ext
    change glue (inner S.val) T = S.val
    simpa only [S.property] using glue_inner_face S.val
  right_inv R := Subtype.ext (inner_glue R.val T)

local instance boxFintype (d n : ℕ) : Fintype (SymBox d n) := inferInstance

/-- 按最大坐标面分组，一组中每个分拆的权重相同。 -/
lemma by_face (f : SymBox 3 n → ℕ) :
    (∑ S : SymBox 4 n, f (face S)) =
      ∑ T : SymBox 3 n, f T * Fintype.card {S : SymBox 4 n // face S = T} := by
  rw [← Fintype.sum_fiberwise face (fun S : SymBox 4 n => f (face S))]
  refine Finset.sum_congr rfl ?_
  intro T _
  calc
    _ = ∑ _ : {S : SymBox 4 n // face S = T}, f T := by
      refine Finset.sum_congr rfl ?_
      intro S _
      exact congrArg f S.property
    _ = _ := by simp [Nat.mul_comm]

lemma empty_unique {m : ℕ} (S R : SymBox (m + 1) 0) : S = R := by
  apply Subtype.ext
  ext x
  exact Fin.elim0 (x 0)

/-- 向量的每个分量恰好数出具有指定面的四维分拆。 -/
lemma fiber_card (n : ℕ) (T : SymBox 3 n) :
    Fintype.card {S : SymBox 4 n // face S = T} = weights n T := by
  induction n with
  | zero =>
    rw [weights, Fintype.card_eq_one_iff]
    let E : SymBox 4 0 := ⟨∅, by simp⟩
    exact ⟨⟨E, empty_unique _ _⟩, fun S => Subtype.ext (empty_unique S.val E)⟩
  | succ n ih =>
    rw [Fintype.card_congr (fiberEquiv T)]
    calc
      _ = ∑ R : SymBox 4 n, transfer n T (face R) := by
        rw [Fintype.card_subtype]
        simp [transfer]
        apply congrArg Finset.card
        ext R
        simp only [Finset.mem_filter]
        exact Iff.rfl
      _ = ∑ U : SymBox 3 n, transfer n T U * Fintype.card {R : SymBox 4 n // face R = U} :=
        by_face (transfer n T)
      _ = weights (n + 1) T := by simp only [ih, weights, Matrix.mulVec, dotProduct]

end A236691Transfer

theorem OMA.solution : type_of% @OMA.S_oeis_a236691_c2.main := by
  intro n
  simpa [a, A236691Transfer.fiber_card] using
    (A236691Transfer.by_face (fun _ : SymBox 3 n => 1))
