import OMAReductions.R_Erdos627_erdos_627_R1_H2_R1_H1_R1
import Mathlib

/-! An elementary lower bound for diagonal Ramsey numbers by counting the two
possible monochromatic restrictions to each vertex set. We also prove finiteness
to ensure the natural-number infimum defining the Ramsey number is attained. -/
open SimpleGraph Finset
namespace DiagonalBound

lemma ramsey {α : Type} [DecidableEq α] (G : SimpleGraph α) (r s : ℕ) (U : Finset α)
    (hu : 2^(r+s) ≤ U.card) :
    (∃ A ⊆ U, G.IsNClique r A) ∨ ∃ B ⊆ U, Gᶜ.IsNClique s B := by
  classical
  induction r generalizing s U with
  | zero => exact Or.inl ⟨∅,empty_subset _, by simp⟩
  | succ r ihr =>
    induction s generalizing U with
    | zero => exact Or.inr ⟨∅,empty_subset _, by simp⟩
    | succ s ihs =>
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hu)
      let A := (U.erase x).filter (G.Adj x)
      let B := (U.erase x).filter (fun y => ¬G.Adj x y)
      have ha : A ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
      have hb : B ⊆ U := (filter_subset _ _).trans (erase_subset _ _)
      have he : A.card + B.card = U.card - 1 := by
        rw [← card_erase_of_mem hx]
        exact card_filter_add_card_filter_not (G.Adj x)
      rw [← Nat.add_assoc, pow_succ] at hu
      by_cases hl : 2^(r+(s+1)) ≤ A.card
      · rcases ihr (s+1) A hl with ⟨t,ht,h⟩ | ⟨t,ht,h⟩
        · exact Or.inl ⟨insert x t,insert_subset hx (ht.trans ha),
            h.insert (fun y hy => (mem_filter.mp (ht hy)).2)⟩
        · exact Or.inr ⟨t,ht.trans ha,h⟩
      · have hr : 2^(r+1+s) ≤ B.card := by
          rw [show r+(s+1) = r+1+s by omega] at hl
          omega
        rcases ihs B hr with ⟨t,ht,h⟩ | ⟨t,ht,h⟩
        · exact Or.inl ⟨t,ht.trans hb,h⟩
        · exact Or.inr ⟨insert x t,insert_subset hx (ht.trans hb),
            h.insert (fun y hy => by
              obtain ⟨hy',hne⟩ := mem_filter.mp (ht hy)
              exact ⟨(mem_erase.mp hy').1.symm,hne⟩)⟩

def forces (r n : ℕ) := ∀ G : SimpleGraph (Fin n),
  completeGraph (Fin r) ⊑ G ∨ completeGraph (Fin r) ⊑ Gᶜ

lemma attained (r : ℕ) : forces r (diagonalRamsey r) := by
  apply Nat.sInf_mem (s := {n | forces r n})
  refine ⟨2^(r+r), ?_⟩
  intro G
  rcases ramsey G r r univ (by simp) with ⟨t,_,h⟩ | ⟨t,_,h⟩
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp (fun hf => hf t h))
  · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp (fun hf => hf t h))

def graph {n : ℕ} (T : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ({x,y} : Finset _) ∈ T
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- Either omit the whole prescribed edge set or include it in full.
def bad {α : Type} [DecidableEq α] (E F : Finset α) :=
  (E \ F).powerset ∪ (E \ F).powerset.image (fun t => t ∪ F)

lemma bad_size {α : Type} [DecidableEq α] {E F : Finset α} (h : F ⊆ E) :
    (bad E F).card * 2^F.card ≤ 2 * 2^E.card := by
  have hc : (bad E F).card ≤ 2 * (E \ F).powerset.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [card_powerset, mul_assoc, ← pow_add, card_sdiff_of_subset h,
    Nat.sub_add_cancel (card_le_card h)]

lemma cover {n r : ℕ} (h : forces r n) :
    let U : Finset (Fin n) := univ
    let E := U.powersetCard 2
    E.powerset ⊆ (U.powersetCard r).biUnion (fun s => bad E (s.powersetCard 2)) := by
  intro U E T ht
  have sub := mem_powerset.mp ht
  rcases h (graph T) with hc | hc
  · have hh := hc.not_cliqueFree
    unfold CliqueFree at hh
    push Not at hh
    obtain ⟨s,hs⟩ := hh
    have hF : s.powersetCard 2 ⊆ T := by
      intro e he
      obtain ⟨he,hcard⟩ := mem_powersetCard.mp he
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
      exact (hs.isClique (he (by simp : x ∈ ({x,y} : Finset _)))
        (he (by simp : y ∈ ({x,y} : Finset _))) hxy).2
    refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs.card_eq⟩,
      mem_union.mpr (Or.inr (mem_image.mpr ⟨T \ s.powersetCard 2,?_,?_⟩))⟩
    · exact mem_powerset.mpr (sdiff_subset_sdiff sub (Subset.refl _))
    · exact sdiff_union_of_subset hF
  · have hh := hc.not_cliqueFree
    unfold CliqueFree at hh
    push Not at hh
    obtain ⟨s,hs⟩ := hh
    refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs.card_eq⟩,
      mem_union.mpr (Or.inl (mem_powerset.mpr ?_))⟩
    intro e he
    refine mem_sdiff.mpr ⟨sub he,fun hh => ?_⟩
    obtain ⟨hsu,hcard⟩ := mem_powersetCard.mp hh
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
    exact (hs.isClique (hsu (by simp : x ∈ ({x,y} : Finset _)))
      (hsu (by simp : y ∈ ({x,y} : Finset _))) hxy).2 ⟨hxy,he⟩

lemma necessary {n r : ℕ} (h : forces r n) : 2^(r.choose 2) ≤ 2 * n.choose r := by
  let U : Finset (Fin n) := univ
  let E := U.powersetCard 2
  let S := U.powersetCard r
  let B := fun s : Finset (Fin n) => bad E (s.powersetCard 2)
  have hc : E.powerset.card ≤ ∑ s ∈ S, (B s).card :=
    (card_le_card (cover h)).trans card_biUnion_le
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^E.card)
  calc
    _ = E.powerset.card * 2^(r.choose 2) := by rw [card_powerset,mul_comm]
    _ ≤ (∑ s ∈ S, (B s).card) * 2^(r.choose 2) := Nat.mul_le_mul_right _ hc
    _ ≤ ∑ _s ∈ S, 2 * 2^E.card := by
      rw [sum_mul]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hsu,hcard⟩ := mem_powersetCard.mp hs
      have hh := bad_size (powersetCard_mono (n := 2) hsu)
      rw [card_powersetCard 2 s,hcard] at hh
      exact hh
    _ = _ := by simp [S,U, mul_comm, mul_assoc]

lemma factorial_bound (r : ℕ) (hr : 7 ≤ r) : 2^(r+1) < r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ',Nat.factorial_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide))
      (Nat.mul_le_mul_right _ (by omega))

lemma lower (k : ℕ) (hk : 3 ≤ k) : 2^(k+1) < diagonalRamsey (2*k+1) := by
  let r := 2*k+1
  let n := diagonalRamsey r
  have he : r.choose 2 = k*r := by
    rw [Nat.choose_two_right,show r-1 = 2*k by unfold r; omega,
      show r*(2*k) = k*r*2 by ring,Nat.mul_div_cancel _ (by decide)]
  have hn := necessary (attained r)
  by_contra! h
  change n ≤ 2^(k+1) at h
  have hu := Nat.descFactorial_le_pow n r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hu
  have : r.factorial * 2^(r.choose 2) < r.factorial * 2^(r.choose 2) := calc
    _ ≤ r.factorial * (2 * n.choose r) := Nat.mul_le_mul_left _ hn
    _ = 2 * (r.factorial * n.choose r) := by ring
    _ ≤ 2 * (2^(k+1))^r := Nat.mul_le_mul_left _ (hu.trans (Nat.pow_le_pow_left h _))
    _ = 2^(r+1) * 2^(r.choose 2) := by
      rw [he, ← pow_mul, ← pow_succ', ← pow_add,show (k+1)*r+1 = r+1+k*r by ring]
    _ < _ := Nat.mul_lt_mul_of_pos_right (factorial_bound r (by unfold r; omega)) (by positivity)
  exact lt_irrefl _ this

end DiagonalBound

theorem OMA.solution : OMA.R_Erdos627_erdos_627_R1_H2_R1_H1_R1.H1 :=
  ⟨3, DiagonalBound.lower⟩


