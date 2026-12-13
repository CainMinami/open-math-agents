import OMAReductions.R_erdos_576_R1
import Mathlib

/-!
A table may contain many copies of the off-diagonal four by four pattern.
It suffices to mark a linear number of conflicting pairs of cells so that
every copy contains a marked pair. The same mark may cover many copies.
The two obligations are to build such tables on a geometric sequence of
scales and to extract an independent set from a sparse conflict graph.

Below we prove the transfer to the cube, including the two orientations of
its bipartition, the edge count after padding, and interpolation in the
number of vertices.
-/

namespace OMA.R_erdos_576_R1_H2_R1

open OMA.S_erdos_576 Filter
open scoped Classical

private abbrev Cell (m : ℕ) := Fin m × Fin m

/-- The twelve required cells. The four diagonal cells are unrestricted. -/
private def pattern {m : ℕ} (E : Finset (Cell m)) (x y : Fin 4 → Fin m) : Prop :=
  ∀ i j, i ≠ j → (x i, y j) ∈ E

private abbrev Corner := Fin 3 → Bool

private def evenRow : Fin 4 → Corner :=
  ![![false,false,false], ![false,true,true], ![true,false,true], ![true,true,false]]

private def oddRow (i : Fin 4) : Corner := fun j => !(evenRow i j)

private lemma cubeRows :
    Function.Injective evenRow ∧ Function.Injective oddRow ∧
      ∀ i j, i ≠ j → Q3.Adj (evenRow i) (oddRow j) := by
  unfold Function.Injective Q3
  decide

section Table

variable {m n : ℕ} (L R : Fin m → Fin n) (D : Finset (Cell m))

private def incidence (a b : Fin n) : Prop :=
  ∃ i j, a = L i ∧ b = R j ∧ (i,j) ∈ D

private def graph := SimpleGraph.fromRel (incidence L R D)

private lemma oriented {f g : Fin 4 → Fin n}
    (injL : Function.Injective L) (injR : Function.Injective R)
    (sep : ∀ i j, L i ≠ R j)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (edges : ∀ i j, i ≠ j → (graph L R D).Adj (f i) (g j))
    (start : ∃ i a, f i = L a) :
    ∃ x y, Function.Injective x ∧ Function.Injective y ∧ pattern D x y := by
  have stepR (i j : Fin 4) (h : i ≠ j) (hL : ∃ a, f i = L a) : ∃ b, g j = R b := by
    obtain ⟨a, ha⟩ := hL
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp (edges i j h)).2 with
      ⟨_, b, _, hb, _⟩ | ⟨_, b, _, hb, _⟩
    · exact ⟨b, hb⟩
    · exact (sep a b (ha.symm.trans hb)).elim
  have stepL (i j : Fin 4) (h : i ≠ j) (hR : ∃ b, g j = R b) : ∃ a, f i = L a := by
    obtain ⟨b, hb⟩ := hR
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp (edges i j h)).2 with
      ⟨a, _, ha, _, _⟩ | ⟨a, _, ha, _, _⟩
    · exact ⟨a, ha⟩
    · exact (sep a b (ha.symm.trans hb)).elim
  have left (i : Fin 4) : ∃ a, f i = L a := by
    obtain ⟨u, a, ha⟩ := start
    have aux : ∀ u i : Fin 4, ∃ j, u ≠ j ∧ i ≠ j := by decide
    obtain ⟨j, huj, hij⟩ := aux u i
    exact stepL i j hij (stepR u j huj ⟨a, ha⟩)
  have right (j : Fin 4) : ∃ b, g j = R b := by
    by_cases hj : j = 0
    · exact stepR 1 j (by omega) (left 1)
    · exact stepR 0 j (Ne.symm hj) (left 0)
  choose x hx using left
  choose y hy using right
  refine ⟨x, y, fun i j h => hf ((hx i).trans ((congrArg L h).trans (hx j).symm)),
    fun i j h => hg ((hy i).trans ((congrArg R h).trans (hy j).symm)), ?_⟩
  intro i j hij
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp (edges i j hij)).2 with
    ⟨a, b, ha, hb, hab⟩ | ⟨a, _, ha, _, _⟩
  · have xa := (hx i).symm.trans ha
    have yb := (hy j).symm.trans hb
    rw [injL xa, injR yb]
    exact hab
  · exact (sep a (y j) (ha.symm.trans (hy j))).elim

private lemma ofCube (injL : Function.Injective L) (injR : Function.Injective R)
    (sep : ∀ i j, L i ≠ R j) (hc : ContainsQ3 (graph L R D)) :
    ∃ x y, Function.Injective x ∧ Function.Injective y ∧ pattern D x y := by
  obtain ⟨e, he, hadj⟩ := hc
  obtain ⟨heven, hodd, hcross⟩ := cubeRows
  let f := e ∘ evenRow
  let g := e ∘ oddRow
  have edges (i j : Fin 4) (h : i ≠ j) : (graph L R D).Adj (f i) (g j) :=
    hadj _ _ (hcross i j h)
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp (edges 0 1 (by decide))).2 with
    ⟨a, _, ha, _, _⟩ | ⟨a, _, ha, _, _⟩
  · exact oriented L R D injL injR sep (he.comp heven) (he.comp hodd) edges ⟨0, a, ha⟩
  · exact oriented L R D injL injR sep (he.comp hodd) (he.comp heven)
      (fun i j h => (edges j i h.symm).symm) ⟨1, a, ha⟩

private lemma edgeLower (injL : Function.Injective L) (injR : Function.Injective R)
    (sep : ∀ i j, L i ≠ R j) :
    D.card ≤ Nat.card (graph L R D).edgeSet := by
  let f : D → (graph L R D).edgeSet := fun p =>
    ⟨s(L p.val.1, R p.val.2), (SimpleGraph.mem_edgeSet _).mpr
      ((SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨sep _ _, Or.inl ⟨_, _, rfl, rfl, p.property⟩⟩)⟩
  have hf : Function.Injective f := by
    intro p q hpq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hpq) with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Subtype.ext (Prod.ext (injL h₁) (injR h₂))
    · exact (sep _ _ h₁).elim
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective f hf

private lemma transfer (size : 2 * m ≤ n)
    (free : ∀ x y, Function.Injective x → Function.Injective y → ¬ pattern D x y) :
    D.card ≤ ex n := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m ⊕ Fin m) (β := Fin n) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let l : Fin m → Fin n := fun i => e (.inl i)
  let r : Fin m → Fin n := fun i => e (.inr i)
  have il : Function.Injective l := fun _ _ h => Sum.inl.inj (e.injective h)
  have ir : Function.Injective r := fun _ _ h => Sum.inr.inj (e.injective h)
  have sep (i j) : l i ≠ r j := fun h => Sum.inl_ne_inr (e.injective h)
  have noCube : ¬ ContainsQ3 (graph l r D) := by
    intro hc
    obtain ⟨x, y, ix, iy, h⟩ := ofCube l r D il ir sep hc
    exact free x y ix iy h
  refine (edgeLower l r D il ir sep).trans (le_csSup ?_ ⟨graph l r D, noCube, rfl⟩)
  refine ⟨Nat.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, rfl⟩
  exact Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun e => e ∈ G.edgeSet))

end Table

private lemma scale {n k₀ : ℕ} (hn : 2 * 32 ^ k₀ ≤ n) :
    ∃ k ≥ k₀, 2 * (2 ^ k) ^ 5 ≤ n ∧ n ≤ 64 * (2 ^ k) ^ 5 := by
  have hp : 0 < (32 : ℕ) ^ k₀ := by positivity
  have h : 32 ^ k₀ ≤ n / 2 := by omega
  let k := Nat.log 32 (n / 2)
  have lo : 32 ^ k ≤ n / 2 := Nat.pow_log_le_self _ (by omega)
  have hi : n / 2 < 32 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hi
  have he : (2 ^ k) ^ 5 = (32 : ℕ) ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (2 : ℕ) ^ 5 = 32 by decide]
  refine ⟨k, Nat.le_log_of_pow_le (by decide) h, ?_⟩
  rw [he]
  omega

private lemma interpolate {q n d : ℕ} (h : n ≤ 64 * q ^ 5) (hd : q ^ 8 ≤ d * ex n) :
    (n : ℝ) ^ ((8 : ℝ) / 5) ≤ (64 ^ ((8 : ℝ) / 5) * (d : ℝ)) * (ex n : ℝ) := by
  have hp : ((q : ℝ) ^ 5) ^ ((8 : ℝ) / 5) = (q : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  calc
    _ ≤ ((64 : ℝ) * (q : ℝ) ^ 5) ^ ((8 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
    _ = 64 ^ ((8 : ℝ) / 5) * (q : ℝ) ^ 8 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), hp]
    _ ≤ 64 ^ ((8 : ℝ) / 5) * ((d : ℝ) * ex n) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- At scale q = 2^k, seek order q^8 incidences on two parts of size q^5.
Every pattern on distinct rows and distinct columns must use a conflict. -/
def H1 : Prop :=
  ∃ A C k₀ : ℕ, 0 < A ∧ ∀ k ≥ k₀,
    let m := (2 ^ k) ^ 5
    ∃ (E : Finset ((Fin m × Fin m))) (F : Finset ((Fin m × Fin m) × (Fin m × Fin m))),
      (2 ^ k) ^ 8 ≤ A * E.card ∧ F.card ≤ C * E.card ∧
      (∀ p ∈ F, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2) ∧
      ∀ x y : Fin 4 → Fin m, Function.Injective x → Function.Injective y →
        (∀ i j, i ≠ j → (x i, y j) ∈ E) →
        ∃ i j u v : Fin 4, i ≠ j ∧ u ≠ v ∧ ((x i, y j), (x u, y v)) ∈ F

/-- Average degree bound for independence, allowing ordered pairs. -/
def H2 : Prop :=
  ∀ (α : Type) (E : Finset α) (F : Finset (α × α)) (C : ℕ),
    F.card ≤ C * E.card → (∀ p ∈ F, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2) →
    ∃ D ⊆ E, E.card ≤ (2 * C + 1) * D.card ∧
      ∀ a ∈ D, ∀ b ∈ D, (a, b) ∉ F

theorem main : H1 → H2 → OMA.R_erdos_576_R1.H2 := by
  rintro ⟨A, C, k₀, hA, tables⟩ extract
  let d := A * (2 * C + 1)
  have hd : 0 < d := by unfold d; positivity
  let K : ℝ := 64 ^ ((8 : ℝ) / 5) * (d : ℝ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * 32 ^ k₀)] with n hn
  obtain ⟨k, hk, lo, hi⟩ := scale hn
  obtain ⟨E, F, dense, sparse, valid, hit⟩ := tables k hk
  obtain ⟨D, sub, big, avoid⟩ := extract _ E F C sparse valid
  have free : ∀ x y, Function.Injective x → Function.Injective y → ¬ pattern D x y := by
    intro x y ix iy h
    obtain ⟨i, j, u, v, hij, huv, marked⟩ :=
      hit x y ix iy (fun i j ne => sub (h i j ne))
    exact avoid _ (h i j hij) _ (h u v huv) marked
  apply (inv_mul_le_iff₀ hK).mpr
  apply interpolate hi
  calc
    _ ≤ A * E.card := dense
    _ ≤ A * ((2 * C + 1) * D.card) := Nat.mul_le_mul_left _ big
    _ = d * D.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ d * ex n := Nat.mul_le_mul_left _ (transfer D lo free)

end OMA.R_erdos_576_R1_H2_R1
