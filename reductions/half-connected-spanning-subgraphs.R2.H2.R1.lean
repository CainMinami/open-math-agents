import OMAReductions.R_half_connected_spanning_subgraphs_R2

/-!
Source: https://mathoverflow.net/questions/516850 (Philip Weiss).
Credit: @djinyus. Builds on the signed counting formula of @Magicalliuning in R2.

Index the new vertices directly, allowing repeated neighborhoods. In each block
of a partition, a new vertex can use any nonempty subset of its neighbors there.
The rank sum in R2 is exactly the sum of those counts, including for empty blocks.

H1 isolates the relabeling identity for arbitrary invariant integer weights.
H2 asks for witnesses using only one coloring per set partition, with no global
factorial and no neighborhood multiplicity function. It remains a construction
problem for all k.
-/

namespace OMA.R_half_connected_spanning_subgraphs_R2_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Fin n) → ℤ),
    (∀ c d : Fin n → Fin n, (∀ x y, c x = c y ↔ d x = d y) → f c = f d) →
    let reps := (univ : Finset (Fin n → Fin n)).filter fun c =>
      ∀ x, c (c x) = c x ∧ ∀ y, c y = c x → c x ≤ y
    (∑ c, ((n - (univ.image c).card).factorial : ℤ) * f c) =
      (n.factorial : ℤ) * ∑ c ∈ reps, f c

def H2 : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (E : Finset (Sym2 (Fin n))) (V : Fin k → Finset (Fin n)),
    0 < n ∧ (∀ p ∈ E, ¬p.IsDiag) ∧ (∀ i, k < (V i).card) ∧
    let reps := (univ : Finset (Fin n → Fin n)).filter fun c =>
      ∀ x, c (c x) = c x ∧ ∀ y, c y = c x → c x ≤ y
    2 * (∑ c ∈ reps,
      let l := (univ.image c).card
      let e := (E.filter (fun p => (p.map c).IsDiag)).card
      let W := fun S : Finset (Fin n) =>
        ∑ b : Fin n, ((2 : ℕ)^(S.filter (fun y => c y = b)).card - 1)
      ((-1 : ℤ)^(l-1) * (l-1).factorial * 2^e * ∏ i, (W (V i) : ℤ))) =
      2^(E.card + ∑ i, (V i).card)

theorem ranks {n : ℕ} (D : Finset (Fin n)) :
    (∑ x ∈ D, (2 : ℕ)^(D.filter (fun y => y < x)).card) + 1 = 2^D.card := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have top : (insert a s).filter (fun y => y < a) = s := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem h]
    rw [sum_insert ha, top, card_insert_of_notMem ha, pow_succ]
    have old : (∑ x ∈ s, (2 : ℕ)^((insert a s).filter (fun y => y < x)).card) =
        ∑ x ∈ s, (2 : ℕ)^(s.filter (fun y => y < x)).card := by
      refine sum_congr rfl fun x hx => ?_
      rw [filter_insert, if_neg (not_lt.mpr (h x hx).le)]
    rw [old]
    omega

theorem blocks {n : ℕ} (c : Fin n → Fin n) (S : Finset (Fin n)) :
    (∑ x ∈ S, (2 : ℕ)^(S.filter (fun y => y < x ∧ c y = c x)).card) =
      ∑ b : Fin n, ((2 : ℕ)^(S.filter (fun y => c y = b)).card - 1) := by
  rw [← sum_fiberwise S c]
  refine sum_congr rfl fun b _ => ?_
  rw [← ranks (S.filter (fun y => c y = b)), Nat.add_sub_cancel]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2, filter_filter]
  simp only [and_comm]

theorem colors {n : ℕ} (c d : Fin n → Fin n) (eq : ∀ x y, c x = c y ↔ d x = d y) :
    (univ.image c).card = (univ.image d).card := by
  suffices le : ∀ a b : Fin n → Fin n, (∀ x y, a x = a y → b x = b y) →
      (univ.image b).card ≤ (univ.image a).card from
    le_antisymm (le d c fun x y => (eq x y).mpr) (le c d fun x y => (eq x y).mp)
  intro a b h
  have pre : ∀ i ∈ univ.image b, ∃ x, b x = i := by
    intro i hi
    obtain ⟨x, _, hx⟩ := mem_image.mp hi
    exact ⟨x, hx⟩
  choose g hg using pre
  refine card_le_card_of_injOn (fun i => a (if hi : i ∈ univ.image b then g i hi else i))
    (fun i _ => mem_image.mpr ⟨_, mem_univ _, rfl⟩) ?_
  intro i hi j hj hij
  simp only [dif_pos (show i ∈ univ.image b from hi), dif_pos (show j ∈ univ.image b from hj)] at hij
  exact (hg i hi).symm.trans ((h _ _ hij).trans (hg j hj))

theorem main : H1 → H2 → OMA.R_half_connected_spanning_subgraphs_R2.H2 := by
  intro relabel build k
  obtain ⟨n, E, V, hn, he, sizes, hit⟩ := build k
  let u := fun S : Finset (Fin n) => (univ.filter fun i => V i = S).card
  refine ⟨n, E, u, hn, he, ?_, ?_, ?_⟩
  · simpa [u] using sum_fiberwise' univ V (fun _ => (1 : ℕ))
  · intro S h
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    rw [← (mem_filter.mp hi).2]
    exact sizes i
  have edges : (∑ S, u S * S.card) = ∑ i, (V i).card := by
    simpa only [u, sum_const, smul_eq_mul] using sum_fiberwise' univ V (fun S => S.card)
  let W := fun (c : Fin n → Fin n) (S : Finset (Fin n)) =>
    ∑ x ∈ S, (2 : ℕ)^(S.filter (fun y => y < x ∧ c y = c x)).card
  let f := fun c : Fin n → Fin n =>
    let l := (univ.image c).card
    let e := (E.filter (fun p => (p.map c).IsDiag)).card
    (-1 : ℤ)^(l-1) * (l-1).factorial * 2^e * ∏ i, (W c (V i) : ℤ)
  have inv : ∀ c d : Fin n → Fin n, (∀ x y, c x = c y ↔ d x = d y) → f c = f d := by
    intro c d h
    have same : E.filter (fun p => (p.map c).IsDiag) = E.filter (fun p => (p.map d).IsDiag) := by
      ext p
      induction p using Sym2.ind with
      | _ x y => simp only [mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff, h]
    simp only [f, W, colors c d h, same, h]
  have weights (c : Fin n → Fin n) :
      (∏ S, (W c S : ℤ)^u S) = ∏ i, (W c (V i) : ℤ) := by
    simpa only [u, prod_const] using prod_fiberwise' univ V (fun S => (W c S : ℤ))
  dsimp only [W] at weights
  simp only [weights, edges]
  change 2 * (∑ c, ((n - (univ.image c).card).factorial : ℤ) * f c) = _
  rw [relabel n f inv, mul_left_comm]
  apply congrArg (fun z : ℤ => (n.factorial : ℤ) * z)
  simpa only [f, W, blocks] using hit

end OMA.R_half_connected_spanning_subgraphs_R2_H2_R1
