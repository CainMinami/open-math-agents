import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1

-- Reduction Erdos1178.erdos_1178.R1.H3.R2.H2.R1.H1.R1
-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/1178

namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1_H1_R1

open Filter Finset

/-!
Use triples as vertices of an auxiliary hypergraph and loose triangles as
its edges. A minimal violation of the bound

  2tn q(S) ≤ |S|² + n² |S|

gives both linear triangle participation per triple and many crossing
triangles across every cut. Here q(S) counts triangles supported on S.
A counterexample to (7,4) also forces every one of these triangles to
be closed. The expansion is on sets of triples, not on the ground set.
-/

/-- The standard supersaturation input from the Ruzsa–Szemerédi argument.
In the pair shadow each triple gives an edge-disjoint triangle. Triangle
removal gives cubically many triangles, of which only quadratically many
are original triples. The others lift to loose triangles by linearity.
See Conlon and Fox, https://www.its.caltech.edu/~dconlon/RemSurvey.pdf. -/
def H1 : Prop :=
  ∀ k : ℕ, 27 ≤ 2*k → ∃ t : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ T : Finset (Finset (Fin n)), (∀ A ∈ T, A.card = 3) →
      (∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1) →
      n^2 < k*T.card → 27*T.card ≤ n*(2*n+3) →
      ∃ Q : Finset (Finset (Finset (Fin n))), n^3 < t*Q.card ∧
        ∀ F ∈ Q, F ⊆ T ∧ F.card = 3 ∧ (F.biUnion id).card = 6

/-- The remaining structural problem. Find a fourth triple meeting a
triangle in at least two points in a system satisfying both expansion
inequalities. The first counts the triangles lost on deleting a block,
the second discounts triangles internal to that block as well. -/
def H2 : Prop :=
  ∀ t : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset (Finset (Fin n)), (∀ A ∈ S, A.card = 3) →
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card ≤ 1) →
      ∀ Q : Finset (Finset (Finset (Fin n))),
      (∀ F ∈ Q, F ⊆ S ∧ F.card = 3 ∧ (F.biUnion id).card = 6) →
      S.card^2 + n^2*S.card < 2*t*n*Q.card →
      (∀ B ⊂ S, S.card^2 + n^2*S.card + 2*t*n*(Q.filter (· ⊆ B)).card <
        2*t*n*Q.card + B.card^2 + n^2*B.card) →
      (∀ B ⊂ S, B.Nonempty →
        2*B.card*(S \ B).card +
          2*t*n*((Q.filter (· ⊆ B)).card + (Q.filter (· ⊆ S \ B)).card) <
        2*t*n*Q.card) →
      ∃ F ∈ Q, ∃ A ∈ S, A ∉ F ∧ 2 ≤ (A ∩ F.biUnion id).card

/-- A minimal dense restriction, with a penalty linear in its size. -/
theorem extract {α : Type} (T : Finset α) (q : Finset α → ℕ) (c d : ℕ)
    (ht : T.card^2 + d*T.card < c*q T) :
    ∃ S ⊆ T, S.card^2 + d*S.card < c*q S ∧
      ∀ B ⊂ S, c*q B ≤ B.card^2 + d*B.card := by
  let L := T.powerset.filter fun S => S.card^2 + d*S.card < c*q S
  have hm : T ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl T), ht⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image L card ⟨T,hm⟩
  obtain ⟨hst,hd⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hst
  refine ⟨S,hs,hd,?_⟩
  intro B hB
  by_contra! h
  have hL : B ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (hB.1.trans hs),h⟩
  exact (not_lt_of_ge (hmin B hL)) (card_lt_card hB)

/-- Subtract both internal budgets from the strict lower bound. -/
theorem crossing {α : Type} [DecidableEq α] (S : Finset α) (q : Finset α → ℕ)
    (c d : ℕ) (hs : S.card^2 + d*S.card < c*q S)
    (hmin : ∀ B ⊂ S, c*q B ≤ B.card^2 + d*B.card)
    (B : Finset α) (hb : B ⊂ S) (hne : B.Nonempty) :
    2*B.card*(S \ B).card + c*(q B + q (S \ B)) < c*q S := by
  have hc : S \ B ⊂ S := by
    refine ⟨sdiff_subset, ?_⟩
    obtain ⟨x,hx⟩ := hne
    exact fun h => (mem_sdiff.mp (h (hb.1 hx))).2 hx
  have he : B.card + (S \ B).card = S.card := by
    rw [card_sdiff_of_subset hb.1]
    exact Nat.add_sub_of_le (card_le_card hb.1)
  apply lt_of_le_of_lt _ hs
  rw [← he, mul_add c]
  exact (Nat.add_le_add_left (Nat.add_le_add (hmin B hb) (hmin _ hc)) _).trans
    (by apply le_of_eq; ring)

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1.H1 := by
  intro h₁ h₂ k hk
  obtain ⟨t,ht⟩ := h₁ k hk
  filter_upwards [ht, h₂ t, eventually_ge_atTop 1] with n hsup hcore hn
  intro T h3 hlin hd hu _
  obtain ⟨Q,hq,hQ⟩ := hsup T h3 hlin hd hu
  let q := fun S : Finset (Finset (Fin n)) => (Q.filter (· ⊆ S)).card
  have hfull : q T = Q.card := by
    unfold q
    rw [filter_eq_self.mpr (fun F hF => (hQ F hF).1)]
  have hm : T.card ≤ n^2 := by nlinarith
  have hstart : T.card^2 + n^2*T.card < 2*t*n*q T := by
    rw [hfull]
    calc
      _ ≤ (n^2)^2 + n^2*n^2 :=
        Nat.add_le_add (Nat.pow_le_pow_left hm _) (Nat.mul_le_mul_left _ hm)
      _ = 2*n*n^3 := by ring
      _ < 2*n*(t*Q.card) := Nat.mul_lt_mul_of_pos_left hq (by positivity)
      _ = _ := by ring
  obtain ⟨S,hst,hs,hmin⟩ := extract T q (2*t*n) (n^2) hstart
  let R := Q.filter (· ⊆ S)
  have he (B : Finset (Finset (Fin n))) (hb : B ⊆ S) :
      (R.filter (· ⊆ B)).card = q B := by
    unfold R q
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro F _
    exact ⟨And.right, fun h => ⟨h.trans hb,h⟩⟩
  have hr : ∀ F ∈ R, F ⊆ S ∧ F.card = 3 ∧ (F.biUnion id).card = 6 := by
    intro F hF
    obtain ⟨hf,hsub⟩ := mem_filter.mp hF
    exact ⟨hsub,(hQ F hf).2⟩
  have hl (B) (hb : B ⊂ S) :
      S.card^2 + n^2*S.card + 2*t*n*(R.filter (· ⊆ B)).card <
        2*t*n*R.card + B.card^2 + n^2*B.card := by
    rw [he B hb.1, add_assoc (2*t*n*R.card)]
    exact Nat.add_lt_add_of_lt_of_le hs (hmin B hb)
  have hc (B) (hb : B ⊂ S) (hne : B.Nonempty) :
      2*B.card*(S \ B).card +
        2*t*n*((R.filter (· ⊆ B)).card + (R.filter (· ⊆ S \ B)).card) <
      2*t*n*R.card := by
    rw [he B hb.1, he _ sdiff_subset]
    exact crossing S q _ _ hs hmin B hb hne
  obtain ⟨F,hF,A,ha,hout,hi⟩ := hcore S (fun A h => h3 A (hst h))
    (fun A h B g => hlin A (hst h) B (hst g)) R hr hs hl hc
  obtain ⟨hf,hc₁,hc₂⟩ := hr F hF
  refine ⟨insert A F,insert_subset (hst ha) (hf.trans hst),?_,?_⟩
  · rw [card_insert_of_notMem hout,hc₁]
  · rw [biUnion_insert,id_eq]
    have h := card_union_add_card_inter A (F.biUnion id)
    rw [h3 A (hst ha),hc₂] at h
    omega

end OMA.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1_H1_R1
