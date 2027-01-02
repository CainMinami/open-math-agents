import OMAStatements.S_mo_479885_c2
import Mathlib

namespace P479885
open OMA.S_mo_479885_c2

abbrev g (P : Pres) (i : ℕ) : Grp P := PresentedGroup.of i

theorem g_big {P : Pres} {i : ℕ} (h : P.1 ≤ i) : g P i = 1 :=
  PresentedGroup.one_of_mem (Or.inl ⟨i, h, rfl⟩)

theorem val_comm (P : Pres) (i j : ℕ) : val P (comm i j) = 1 ↔ g P i * g P j = g P j * g P i := by
  have h : val P (comm i j) = g P i * g P j * (g P i)⁻¹ * (g P j)⁻¹ := rfl
  rw [h, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

theorem abelian_of_gen (P : Pres) (h : ∀ i j, g P i * g P j = g P j * g P i) : IsAbelian P := by
  have hc := PresentedGroup.closure_range_of (rels P)
  have h1 : Subgroup.closure (Set.range (g P)) ≤ Subgroup.centralizer (Set.range (g P)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact h j i
  have h2 : Subgroup.closure (Set.range (g P)) ≤ Subgroup.centralizer (⊤ : Subgroup (Grp P)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro x _
    have hx : x ∈ Subgroup.closure (Set.range (g P)) := by rw [hc]; trivial
    exact (Subgroup.mem_centralizer_iff.1 (h1 hx) _ ⟨i, rfl⟩).symm
  intro a b
  have hb : b ∈ Subgroup.closure (Set.range (g P)) := by rw [hc]; trivial
  exact Subgroup.mem_centralizer_iff.1 (h2 hb) a trivial

theorem abelian_iff (P : Pres) : IsAbelian P ↔ ∀ i < P.1, ∀ j < P.1, val P (comm i j) = 1 := by
  constructor
  · intro h i _ j _
    exact (val_comm P i j).2 (h _ _)
  · intro h
    refine abelian_of_gen P fun i j => ?_
    rcases lt_or_ge i P.1 with hi | hi
    · rcases lt_or_ge j P.1 with hj | hj
      · exact (val_comm P i j).1 (h i hi j hj)
      · rw [g_big hj]; simp
    · rw [g_big hi]; simp

/-- add one free generator, in front of the old ones -/
def shift (P : Pres) : Pres := (P.1 + 1, P.2.map (List.map fun p => (p.1 + 1, p.2)))

theorem shift_comp : Computable shift := by
  refine Primrec.to_comp (Primrec.pair (Primrec.succ.comp Primrec.fst) ?_)
  have h : Primrec (List.map fun p : ℕ × Bool => (p.1 + 1, p.2)) := by
    refine Primrec.list_map Primrec.id ?_
    exact ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_map Primrec.snd (h.comp Primrec.snd).to₂

/-- the old group maps to the new one -/
def incl (P : Pres) : Grp P →* Grp (shift P) :=
  PresentedGroup.toGroup (f := fun i => g (shift P) (i + 1)) (by
    have key : ∀ x, FreeGroup.lift (fun i => g (shift P) (i + 1)) x =
        PresentedGroup.mk (rels (shift P)) (FreeGroup.map (· + 1) x) := by
      intro x
      have : FreeGroup.lift (fun i => g (shift P) (i + 1)) =
          (PresentedGroup.mk (rels (shift P))).comp (FreeGroup.map (· + 1)) := by
        ext i; simp [g, PresentedGroup.of]
      rw [this]; rfl
    rintro _ (⟨i, hi, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [FreeGroup.lift_apply_of]
      exact g_big (Nat.succ_le_succ hi)
    · rw [key, FreeGroup.map.mk]
      exact PresentedGroup.one_of_mem (Or.inr ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, rfl⟩))

theorem incl_g (P : Pres) (i : ℕ) : incl P (g P i) = g (shift P) (i + 1) :=
  PresentedGroup.toGroup.of _

/-- the old group acting on itself, with one more point fixed -/
def act (P : Pres) : Grp P →* Equiv.Perm (Grp P ⊕ Unit) :=
  (Equiv.Perm.sumCongrHom (Grp P) Unit).comp
    ((MonoidHom.inl _ _).comp (MulAction.toPermHom (Grp P) (Grp P)))

noncomputable def imgs (P : Pres) : ℕ → Equiv.Perm (Grp P ⊕ Unit)
  | 0 => letI := Classical.decEq (Grp P ⊕ Unit); Equiv.swap (Sum.inl 1) (Sum.inr ())
  | i + 1 => act P (g P i)

noncomputable def toPerm (P : Pres) : Grp (shift P) →* Equiv.Perm (Grp P ⊕ Unit) :=
  PresentedGroup.toGroup (f := imgs P) (by
    have key : ∀ x, FreeGroup.lift (imgs P) (FreeGroup.map (· + 1) x) =
        act P (PresentedGroup.mk (rels P) x) := by
      intro x
      have : (FreeGroup.lift (imgs P)).comp (FreeGroup.map (· + 1)) =
          (act P).comp (PresentedGroup.mk (rels P)) := by
        ext1 i
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
        rfl
      exact DFunLike.congr_fun this x
    rintro _ (⟨i, hi, rfl⟩ | ⟨w, hw, rfl⟩)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have : P.1 + 1 ≤ i := hi; omega⟩
      rw [FreeGroup.lift_apply_of]
      change act P (g P k) = 1
      rw [g_big (Nat.le_of_succ_le_succ hi), map_one]
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
      have e : FreeGroup.mk (List.map (fun p => (p.1 + 1, p.2)) w) = FreeGroup.map (· + 1) (FreeGroup.mk w) :=
        FreeGroup.map.mk.symm
      rw [e, key]
      have : PresentedGroup.mk (rels P) (FreeGroup.mk w) = 1 :=
        PresentedGroup.one_of_mem (Or.inr ⟨w, hw', rfl⟩)
      rw [this, map_one])

theorem toPerm_g (P : Pres) (i : ℕ) : toPerm P (g (shift P) i) = imgs P i :=
  PresentedGroup.toGroup.of _

theorem red (P : Pres) : IsTrivial P ↔ IsAbelian (shift P) := by
  classical
  constructor
  · intro h
    have h1 : ∀ i, g (shift P) (i + 1) = 1 := fun i => by rw [← incl_g, h (g P i), map_one]
    refine abelian_of_gen _ fun i j => ?_
    rcases i with _ | i
    · rcases j with _ | j
      · rfl
      · rw [h1]; simp
    · rw [h1]; simp
  · intro h
    have h1 : ∀ i, g P i = 1 := by
      intro i
      by_contra hne
      have h2 := congrArg (toPerm P) (h (g (shift P) 0) (g (shift P) (i + 1)))
      rw [map_mul, map_mul, toPerm_g, toPerm_g] at h2
      have h3 := DFunLike.congr_fun h2 (Sum.inl 1)
      have h4 : act P (g P i) (Sum.inl 1) = Sum.inl (g P i) := by
        change Sum.inl (g P i * 1) = _
        rw [mul_one]
      have h5 : imgs P 0 (Sum.inl 1) = Sum.inr () :=
        @Equiv.swap_apply_left _ (Classical.decEq _) _ _
      have h6 : imgs P 0 (Sum.inl (g P i)) = Sum.inl (g P i) := by
        exact @Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) _ _ _ (fun h => hne (Sum.inl_injective h)) (by simp)
      have h7 : act P (g P i) (Sum.inr ()) = Sum.inr () := rfl
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h5] at h3
      change imgs P 0 (act P (g P i) (Sum.inl 1)) = act P (g P i) (Sum.inr ()) at h3
      rw [h4, h6, h7] at h3
      cases h3
    have h2 : MonoidHom.id (Grp P) = 1 := PresentedGroup.ext fun i => h1 i
    exact fun a => DFunLike.congr_fun h2 a

/-- check the first `k` commutators -/
def chk (W : Pres × Word → Bool) (P : Pres) (k : ℕ) : Bool :=
  Nat.rec true (fun y b => b && W (P, comm y.unpair.1 y.unpair.2)) k

theorem chk_iff (W : Pres × Word → Bool) (P : Pres) (k : ℕ) :
    chk W P k = true ↔ ∀ y < k, W (P, comm y.unpair.1 y.unpair.2) = true := by
  induction k with
  | zero => simp [chk]
  | succ k ih =>
    have : chk W P (k + 1) = (chk W P k && W (P, comm k.unpair.1 k.unpair.2)) := rfl
    rw [this, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

theorem comm_prim : Primrec fun y : ℕ => comm y.unpair.1 y.unpair.2 := by
  have h1 : Primrec fun y : ℕ => y.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun y : ℕ => y.unpair.2 := Primrec.snd.comp Primrec.unpair
  exact Primrec.list_cons.comp (h1.pair (Primrec.const true))
    (Primrec.list_cons.comp (h2.pair (Primrec.const true))
      (Primrec.list_cons.comp (h1.pair (Primrec.const false))
        (Primrec.list_cons.comp (h2.pair (Primrec.const false)) (Primrec.const []))))

theorem chk_comp {W : Pres × Word → Bool} (hW : Computable W) :
    Computable fun P : Pres => chk W P ((P.1 + 1) ^ 2) := by
  have hb : Computable fun P : Pres => (P.1 + 1) ^ 2 := by
    have h1 : Primrec fun P : Pres => P.1 + 1 := Primrec.succ.comp Primrec.fst
    exact ((Primrec.nat_mul.comp h1 h1).of_eq fun P => (sq _).symm).to_comp
  refine Computable.nat_rec (h := fun P q => q.2 && W (P, comm q.1.unpair.1 q.1.unpair.2)) hb
    (Computable.const true) ?_
  refine Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) (hW.comp ?_)
  exact Computable.fst.pair (comm_prim.to_comp.comp (Computable.fst.comp Computable.snd))

theorem decide_ab (C : Set Pres)
    (h : ∃ W : Pres × Word → Bool, Computable W ∧ ∀ P ∈ C, ∀ w, W (P, w) = true ↔ val P w = 1) :
    ∃ B : Pres → Bool, Computable B ∧ ∀ P ∈ C, (B P = true ↔ IsAbelian P) := by
  obtain ⟨W, hW, h⟩ := h
  refine ⟨_, chk_comp hW, fun P hP => ?_⟩
  rw [chk_iff]
  constructor
  · intro H
    rw [abelian_iff]
    intro i hi j hj
    have := H (Nat.pair i j) ((Nat.pair_lt_max_add_one_sq i j).trans_le
      (Nat.pow_le_pow_left (by omega) 2))
    rw [Nat.unpair_pair] at this
    exact (h P hP _).1 this
  · intro H y _
    exact (h P hP _).2 ((val_comm P _ _).2 (H _ _))

end P479885

theorem OMA.solution : type_of% @OMA.S_mo_479885_c2.main := by
  have hr : OMA.S_mo_479885_c2.IsTrivial ≤₀ OMA.S_mo_479885_c2.IsAbelian :=
    ⟨P479885.shift, P479885.shift_comp, P479885.red⟩
  exact ⟨hr, fun h h' => h (ComputablePred.computable_of_manyOneReducible hr h'), P479885.abelian_iff,
    P479885.decide_ab⟩
