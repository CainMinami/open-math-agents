import OMAStatements.S_mo_428596_c2
import Mathlib

namespace MO428596

open QuaternionGroup OMA.S_mo_428596_c2

def fQ (x y : QuaternionGroup 2) : Fin 4 ⊕ Fin 4 → QuaternionGroup 2 :=
  Sum.elim (fun i => (x * y) ^ (i : ℕ)) (fun j => (x * y) ^ (j : ℕ) * x)

def goodQ (x y : QuaternionGroup 2) : Prop :=
  Function.Injective (fQ x y) ∧ ∀ i j : Fin 4,
    ((x * y) ^ (i : ℕ))⁻¹ * ((x * y) ^ (j : ℕ) * x) ∈ ({x, x⁻¹, y, y⁻¹} : Finset _)

instance (x y) : Decidable (goodQ x y) := by unfold goodQ; infer_instance

theorem tA : ∀ x y : QuaternionGroup 2, x ≠ 1 → x ≠ a 2 → ¬ goodQ x y →
    ∃ k : Fin 4, y = x ^ (k : ℕ) := by decide

theorem tB : ∀ y : QuaternionGroup 2, y = 1 ∨ y = a 2 → ∃ k : Fin 4, y = (a 1) ^ (k : ℕ) := by
  decide

theorem tC : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide

lemma zpowers_ne_top (x : QuaternionGroup 2) : Subgroup.zpowers x ≠ ⊤ := by
  intro h
  have h1 : Nat.card (Subgroup.zpowers x) = orderOf x := Nat.card_zpowers x
  have h2 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one (tC x)
  have h3 : Nat.card (Subgroup.zpowers x) = 8 := by
    rw [h, Subgroup.card_top, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have := Nat.le_of_dvd (by norm_num) h2
  omega

lemma exists_good (S : Set (QuaternionGroup 2)) (hS : Subgroup.closure S = ⊤) :
    ∃ x ∈ S, ∃ y ∈ S, goodQ x y := by
  by_contra hno
  push Not at hno
  have key : ∃ x : QuaternionGroup 2, S ⊆ Subgroup.zpowers x := by
    by_cases hx : ∃ x ∈ S, x ≠ 1 ∧ x ≠ a 2
    · obtain ⟨x, hxS, hx1, hx2⟩ := hx
      refine ⟨x, fun y hy => ?_⟩
      obtain ⟨k, rfl⟩ := tA x y hx1 hx2 (hno x hxS y hy)
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _
    · push Not at hx
      refine ⟨a 1, fun y hy => ?_⟩
      have : y = 1 ∨ y = a 2 := by
        by_cases h1 : y = 1
        · exact Or.inl h1
        · exact Or.inr (hx y hy h1)
      obtain ⟨k, rfl⟩ := tB y this
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨x, hx⟩ := key
  have : Subgroup.closure S ≤ Subgroup.zpowers x := (Subgroup.closure_le _).mpr hx
  rw [hS, top_le_iff] at this
  exact zpowers_ne_top x this

lemma cay_adj_of (S : Set (QuaternionGroup 2)) (x y : QuaternionGroup 2) (hx : x ∈ S)
    (hy : y ∈ S) (g h : QuaternionGroup 2) (hne : g ≠ h)
    (hm : g⁻¹ * h ∈ ({x, x⁻¹, y, y⁻¹} : Finset _)) : (cay S).Adj g h := by
  unfold cay
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h1 | h1 | h1 | h1
  · left; rw [h1]; exact hx
  · right; rw [show h⁻¹ * g = (g⁻¹ * h)⁻¹ by group, h1, inv_inv]; exact hx
  · left; rw [h1]; exact hy
  · right; rw [show h⁻¹ * g = (g⁻¹ * h)⁻¹ by group, h1, inv_inv]; exact hy

lemma partQ (S : Set (QuaternionGroup 2)) (hS : Subgroup.closure S = ⊤) :
    ∃ f : Fin 4 ⊕ Fin 4 → QuaternionGroup 2, Function.Injective f ∧
      ∀ u v, (completeBipartiteGraph (Fin 4) (Fin 4)).Adj u v → (cay S).Adj (f u) (f v) := by
  obtain ⟨x, hx, y, hy, hinj, hedge⟩ := exists_good S hS
  refine ⟨fQ x y, hinj, ?_⟩
  intro u v huv
  have hne : fQ x y u ≠ fQ x y v := fun h => huv.ne (hinj h)
  rcases u with i | i <;> rcases v with j | j
  · simp at huv
  · exact cay_adj_of S x y hx hy _ _ hne (hedge i j)
  · exact (cay_adj_of S x y hx hy _ _ hne.symm (hedge j i)).symm
  · simp at huv

def fZ (x y : ZMod 3 × ZMod 3) : Fin 3 × Fin 3 → ZMod 3 × ZMod 3 :=
  fun p => (p.1 : ℕ) • x + (p.2 : ℕ) • y

instance (x y) : Decidable (Function.Injective (fZ x y)) := by infer_instance

theorem tD : ∀ x y : ZMod 3 × ZMod 3, x ≠ 0 → ¬ Function.Injective (fZ x y) →
    ∃ k : Fin 3, y = (k : ℕ) • x := by decide

theorem tE : ∀ x : ZMod 3 × ZMod 3, 3 • x = 0 := by decide

/-- differences along a row or column of the grid are `±x` or `±y`. -/
theorem tF : ∀ x : ZMod 3 × ZMod 3, ∀ i i' : Fin 3, i ≠ i' →
    (i' : ℕ) • x - (i : ℕ) • x = x ∨ (i : ℕ) • x - (i' : ℕ) • x = x := by decide

lemma zmult_ne_top (x : ZMod 3 × ZMod 3) : AddSubgroup.zmultiples x ≠ ⊤ := by
  intro h
  have h1 : Nat.card (AddSubgroup.zmultiples x) = addOrderOf x := Nat.card_zmultiples x
  have h2 : addOrderOf x ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero (tE x)
  have h3 : Nat.card (AddSubgroup.zmultiples x) = 9 := by
    rw [h, AddSubgroup.card_top, Nat.card_eq_fintype_card]; rfl
  have := Nat.le_of_dvd (by norm_num) h2
  omega

lemma partZ (S : Set (ZMod 3 × ZMod 3)) (hS : AddSubgroup.closure S = ⊤) :
    ∃ f : Fin 3 × Fin 3 → ZMod 3 × ZMod 3, Function.Bijective f ∧
      ∀ u v, ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj u v →
        (addCay S).Adj (f u) (f v) := by
  have hgood : ∃ x ∈ S, ∃ y ∈ S, Function.Injective (fZ x y) := by
    by_contra hno
    push Not at hno
    have key : ∃ x : ZMod 3 × ZMod 3, S ⊆ AddSubgroup.zmultiples x := by
      by_cases hx : ∃ x ∈ S, x ≠ 0
      · obtain ⟨x, hxS, hx0⟩ := hx
        refine ⟨x, fun y hy => ?_⟩
        obtain ⟨k, rfl⟩ := tD x y hx0 (hno x hxS y hy)
        exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) _
      · push Not at hx
        refine ⟨0, fun y hy => ?_⟩
        rw [hx y hy]; exact AddSubgroup.zero_mem _
    obtain ⟨x, hx⟩ := key
    have : AddSubgroup.closure S ≤ AddSubgroup.zmultiples x := (AddSubgroup.closure_le _).mpr hx
    rw [hS, top_le_iff] at this
    exact zmult_ne_top x this
  obtain ⟨x, hx, y, hy, hinj⟩ := hgood
  refine ⟨fZ x y, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩, ?_⟩
  intro u v huv
  have hne : fZ x y u ≠ fZ x y v := fun h => huv.ne (hinj h)
  unfold addCay
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  rw [SimpleGraph.boxProd_adj] at huv
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [SimpleGraph.top_adj] at huv
  simp only [fZ]
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2
    rcases tF x u1 v1 h1 with h | h
    · left
      have e : (v1 : ℕ) • x + (u2 : ℕ) • y - ((u1 : ℕ) • x + (u2 : ℕ) • y) = x :=
        calc _ = (v1 : ℕ) • x - (u1 : ℕ) • x := by abel
          _ = x := h
      rw [e]; exact hx
    · right
      have e : (u1 : ℕ) • x + (u2 : ℕ) • y - ((v1 : ℕ) • x + (u2 : ℕ) • y) = x :=
        calc _ = (u1 : ℕ) • x - (v1 : ℕ) • x := by abel
          _ = x := h
      rw [e]; exact hx
  · subst h2
    rcases tF y u2 v2 h1 with h | h
    · left
      have e : (u1 : ℕ) • x + (v2 : ℕ) • y - ((u1 : ℕ) • x + (u2 : ℕ) • y) = y :=
        calc _ = (v2 : ℕ) • y - (u2 : ℕ) • y := by abel
          _ = y := h
      rw [e]; exact hy
    · right
      have e : (u1 : ℕ) • x + (u2 : ℕ) • y - ((u1 : ℕ) • x + (v2 : ℕ) • y) = y :=
        calc _ = (u2 : ℕ) • y - (v2 : ℕ) • y := by abel
          _ = y := h
      rw [e]; exact hy

end MO428596

open MO428596 in
theorem OMA.solution : type_of% @OMA.S_mo_428596_c2.main :=
  ⟨partQ, partZ⟩
