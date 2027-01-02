import OMAStatements.S_mo_265111_c2

namespace OMA.S_mo_265111_c2
open Finset
variable {p r : ℕ}
abbrev Columns (p r : ℕ) := Fin r → Finset (Fin p)

def Good (q : ℕ) (u : Columns p r) : Prop :=
  (∑ x, inc (u x)) = (fun _ => q) ∧ ∀ x, (u x).card * r = p * q

lemma expandProd (u : Columns p r) (w : Fin r → ℤ) (t : Finset (Fin r)) :
    (∏ x ∈ t, AddMonoidAlgebra.single (inc (u x)) (w x) :
      AddMonoidAlgebra ℤ (Row p)) =
    AddMonoidAlgebra.single (∑ x ∈ t, inc (u x)) (∏ x ∈ t, w x) := by
  induction t using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a t ha ih =>
    rw [prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, sum_insert ha, prod_insert ha]

def hit (u : Columns p r) (e : Edge p) : Prop :=
  ∃ x, e.1 ∈ u x ∧ e.2 ∈ u x

open scoped Classical in
lemma formula (p q r : ℕ) :
    count p q r = ∑ u : Columns p r,
      if Good q u ∧ (∀ e ∈ edges p, hit u e) then (1 : ℤ) else 0 := by
  let f := fun (E : Finset (Edge p)) (_ : Fin r) (s : Finset (Fin p)) =>
    AddMonoidAlgebra.single (inc s) (weight q r E s)
  have power (E : Finset (Edge p)) :
      (∑ s : Finset (Fin p), AddMonoidAlgebra.single (inc s) (weight q r E s) :
        AddMonoidAlgebra ℤ (Row p)) ^ r =
      ∑ u : Columns p r, ∏ x, f E x (u x) := by
    rw [← Fintype.prod_sum (f E)]
    simp [f]
  unfold count
  simp only [power, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let g := fun e : Edge p => if ¬ hit u e then (1 : ℤ) else 0
  have eqn : (∏ e ∈ edges p, (1 - g e)) =
      ∑ E ∈ (edges p).powerset, (-1 : ℤ)^E.card * ∏ e ∈ E, g e := by
    simpa using prod_sub (fun _ => (1 : ℤ)) g (edges p)
  have hg (e : Edge p) : 1 - g e = if hit u e then 1 else 0 := by
    by_cases h : hit u e <;> simp [g, h]
  simp only [hg, prod_boole] at eqn
  have aux (a b : Prop) [Decidable a] [Decidable b] [Decidable (a ∧ b)] :
      (if a ∧ b then (1 : ℤ) else 0) = (if b then 1 else 0) * (if a then 1 else 0) := by
    by_cases h : a <;> simp [h]
  rw [aux]
  have eqn2 : (if ∀ e ∈ edges p, hit u e then (1 : ℤ) else 0) =
      ∑ E ∈ (edges p).powerset, (-1 : ℤ)^E.card * ∏ e ∈ E, g e := by
    rw [← eqn]
    split_ifs <;> rfl
  rw [eqn2, sum_mul]
  refine sum_congr rfl fun E _ => ?_
  rw [mul_assoc]
  congr 1
  dsimp only [f]
  rw [expandProd u (fun x => weight q r E (u x)), AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  simp only [weight, g, prod_boole, mem_univ, forall_const]
  have cond : (∀ x, (u x).card * r = p * q ∧
      ∀ e ∈ E, ¬ (e.1 ∈ u x ∧ e.2 ∈ u x)) ↔
      (∀ x, (u x).card * r = p * q) ∧ ∀ e ∈ E, ¬ hit u e := by
    simp only [hit, not_exists]
    exact ⟨fun h => ⟨fun x => (h x).1, fun e he x => (h x).2 e he⟩,
      fun h x => ⟨h.1 x, fun e he => h.2 e he x⟩⟩
  simp only [cond, Good]
  by_cases a : (∑ x, inc (u x)) = (fun _ => q)
  · by_cases b : ∀ x, (u x).card * r = p * q <;> simp [a,b]
  · simp [a]

def rows (u : Columns p r) (i : Fin p) : Finset (Fin r) :=
  univ.filter fun x => i ∈ u x

lemma sizeEq (u : Columns p r) (q : ℕ) :
    (∑ x, inc (u x)) = (fun _ => q) ↔ ∀ i, (rows u i).card = q := by
  simp [funext_iff, Finset.sum_apply, inc, rows, sum_boole]

lemma characterization (p q r : ℕ) :
    family p q r ↔ ∃ u : Columns p r, Good q u ∧ ∀ e ∈ edges p, hit u e := by
  constructor
  · rintro ⟨A, ha, hb, hc⟩
    let u : Columns p r := fun x => univ.filter fun i => x ∈ A i
    have hu (i : Fin p) : rows u i = A i := by ext; simp [rows, u]
    refine ⟨u, ⟨(sizeEq u q).mpr (fun i => by rw [hu, ha]), hb⟩, ?_⟩
    rintro ⟨i,j⟩ he
    obtain ⟨x,hx,hy⟩ := hc i j (ne_of_lt (show i < j from (mem_filter.mp he).2))
    exact ⟨x, by simp [u,hx], by simp [u,hy]⟩
  · rintro ⟨u, ⟨ha,hb⟩, hc⟩
    refine ⟨rows u, (sizeEq u q).mp ha, ?_, ?_⟩
    · intro x
      have h : (univ.filter fun i => x ∈ rows u i) = u x := by ext; simp [rows]
      rw [h, hb]
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨x,hx,hy⟩ := hc (i,j) (by simp [edges,h])
        exact ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩, mem_filter.mpr ⟨mem_univ _,hy⟩⟩
      · obtain ⟨x,hx,hy⟩ := hc (j,i) (by simp [edges,h])
        exact ⟨x, mem_filter.mpr ⟨mem_univ _,hy⟩, mem_filter.mpr ⟨mem_univ _,hx⟩⟩

end OMA.S_mo_265111_c2

open OMA.S_mo_265111_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_265111_c2.main := by
  classical
  intro p q r _
  rw [characterization, formula, Finset.sum_boole]
  simp [Finset.card_pos, Finset.Nonempty]
