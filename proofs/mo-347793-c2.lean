import OMAStatements.S_mo_347793_c2
import Mathlib

namespace W3_347793
open Finset OMA.S_mo_347793_c2

theorem upper (n r m : ℕ) (hn : 1 ≤ n) (h : Attained n r m) :
    m ≤ Nat.choose (n - 1) (r - 1) := by
  classical
  obtain ⟨V, _, _, hV, H, ⟨hu, hdis⟩, rfl⟩ := h
  obtain ⟨v⟩ : Nonempty V := by rw [← Fintype.card_pos_iff]; omega
  unfold pmCount
  have hv : ∀ S ∈ (H.powerset).filter (fun S => IsPM H S), ∃ e ∈ S, v ∈ e := by
    intro S hS
    have h1 := (mem_filter.1 hS).2.2.2
    have hvm : v ∈ S.sup id := by rw [h1]; exact mem_univ v
    simpa using hvm
  choose! f hfS hfv using hv
  calc _ ≤ ((univ.erase v).powersetCard (r - 1)).card := by
        refine card_le_card_of_injOn (fun S => (f S).erase v) ?_ ?_
        · intro S hS
          have hS' := mem_filter.1 hS
          refine mem_coe.2 <| mem_powersetCard.2 ⟨?_, ?_⟩
          · intro x hx
            exact mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ x⟩
          · rw [card_erase_of_mem (hfv S hS), hu _ (hS'.2.1 (hfS S hS))]
        · intro S hS T hT hST
          have hS' := mem_filter.1 hS
          have hT' := mem_filter.1 hT
          have he : f S = f T := by
            have := congrArg (insert v) hST
            simp only at this
            rwa [insert_erase (hfv S hS), insert_erase (hfv T hT)] at this
          by_contra hne
          have hd := hdis S T hS'.2 hT'.2 hne
          exact disjoint_left.1 hd (hfS S hS) (he ▸ hfS T hT)
    _ = Nat.choose (n - 1) (r - 1) := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, hV]

section affine
variable {p : ℕ} [Fact p.Prime]

def line : Option (ZMod p) → ZMod p → Finset (ZMod p × ZMod p)
  | none, c => univ.filter (fun q => q.1 = c)
  | some s, c => univ.filter (fun q => q.2 = s * q.1 + c)

lemma mem_none {c : ZMod p} {q : ZMod p × ZMod p} : q ∈ line none c ↔ q.1 = c := by
  simp [line]

lemma mem_some {s c : ZMod p} {q : ZMod p × ZMod p} :
    q ∈ line (some s) c ↔ q.2 = s * q.1 + c := by
  simp [line]

lemma card_line (o : Option (ZMod p)) (c : ZMod p) : (line o c).card = p := by
  cases o with
  | none =>
    have : line none c = univ.map ⟨fun y : ZMod p => (c, y), fun a b h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [line, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro rfl; exact ⟨b, rfl⟩
      · rintro ⟨w, h⟩; exact (Prod.mk.inj h).1.symm
    rw [this, card_map, card_univ, ZMod.card]
  | some s =>
    have : line (some s) c =
        univ.map ⟨fun x : ZMod p => (x, s * x + c), fun a b h => (Prod.mk.inj h).1⟩ := by
      ext ⟨a, b⟩
      simp only [line, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro rfl; exact ⟨a, rfl⟩
      · rintro ⟨w, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    rw [this, card_map, card_univ, ZMod.card]

lemma uniq {o : Option (ZMod p)} {c d : ZMod p} {q : ZMod p × ZMod p}
    (h1 : q ∈ line o c) (h2 : q ∈ line o d) : c = d := by
  cases o with
  | none => rw [mem_none] at h1 h2; rw [← h1, ← h2]
  | some s => rw [mem_some] at h1 h2; rw [h1] at h2; exact add_left_cancel h2

def cf : Option (ZMod p) → ZMod p × ZMod p → ZMod p
  | none, q => q.1
  | some s, q => q.2 - s * q.1

lemma mem_cf (o : Option (ZMod p)) (q : ZMod p × ZMod p) : q ∈ line o (cf o q) := by
  cases o with
  | none => rw [mem_none]; rfl
  | some s => rw [mem_some]; simp [cf]

lemma meet {o o' : Option (ZMod p)} (h : o ≠ o') (c d : ZMod p) :
    ∃ q, q ∈ line o c ∧ q ∈ line o' d := by
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl h
    | some t => exact ⟨(c, t * c + d), mem_none.2 rfl, mem_some.2 rfl⟩
  | some s =>
    cases o' with
    | none => exact ⟨(d, s * d + c), mem_some.2 rfl, mem_none.2 rfl⟩
    | some t =>
      have hst : s - t ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨((d - c) / (s - t), s * ((d - c) / (s - t)) + c), mem_some.2 rfl, mem_some.2 ?_⟩
      have hx : (s - t) * ((d - c) / (s - t)) = d - c := mul_div_cancel₀ _ hst
      simp only
      linear_combination hx

lemma class_eq {o o' : Option (ZMod p)} {c d : ZMod p} (h : line o c = line o' d) : o = o' := by
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some t =>
      have a1 : ((c, 0) : ZMod p × ZMod p) ∈ line (some t) d := h ▸ mem_none.2 rfl
      have a2 : ((c, 1) : ZMod p × ZMod p) ∈ line (some t) d := h ▸ mem_none.2 rfl
      rw [mem_some] at a1 a2
      exact absurd (a1.trans a2.symm) h01
  | some s =>
    cases o' with
    | none =>
      have a1 : ((d, 0) : ZMod p × ZMod p) ∈ line (some s) c := h ▸ mem_none.2 rfl
      have a2 : ((d, 1) : ZMod p × ZMod p) ∈ line (some s) c := h ▸ mem_none.2 rfl
      rw [mem_some] at a1 a2
      exact absurd (a1.trans a2.symm) h01
    | some t =>
      have a1 : ((0, c) : ZMod p × ZMod p) ∈ line (some t) d := h ▸ mem_some.2 (by simp)
      have a2 : ((1, s + c) : ZMod p × ZMod p) ∈ line (some t) d := h ▸ mem_some.2 (by simp)
      rw [mem_some] at a1 a2
      simp only [mul_zero, zero_add, mul_one] at a1 a2
      rw [← a1] at a2
      rw [add_right_cancel a2]

def pt : Option (ZMod p) → ZMod p → ZMod p × ZMod p
  | none, d => (d, 0)
  | some _, d => (0, d)

lemma mem_pt (o : Option (ZMod p)) (d : ZMod p) : pt o d ∈ line o d := by
  cases o with
  | none => exact mem_none.2 rfl
  | some s => exact mem_some.2 (by simp [pt])

def P (o : Option (ZMod p)) : Finset (Finset (ZMod p × ZMod p)) := univ.image (line o)

def Hyp : Finset (Finset (ZMod p × ZMod p)) := (univ : Finset (Option (ZMod p))).biUnion P

lemma mem_P {o : Option (ZMod p)} {L : Finset (ZMod p × ZMod p)} :
    L ∈ P o ↔ ∃ c, line o c = L := by simp [P]

lemma mem_Hyp {L : Finset (ZMod p × ZMod p)} : L ∈ (Hyp : Finset (Finset (ZMod p × ZMod p))) ↔
    ∃ o c, line o c = L := by simp [Hyp, P]

lemma isPM_P (o : Option (ZMod p)) : IsPM Hyp (P o) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨c, rfl⟩ := mem_P.1 hL
    exact mem_Hyp.2 ⟨o, c, rfl⟩
  · intro L1 h1 L2 h2 hne
    obtain ⟨c, rfl⟩ := mem_P.1 (mem_coe.1 h1)
    obtain ⟨d, rfl⟩ := mem_P.1 (mem_coe.1 h2)
    refine disjoint_left.2 fun q hq hq' => hne ?_
    rw [uniq hq hq']
  · refine eq_univ_iff_forall.2 fun q => ?_
    simp only [mem_sup, id]
    exact ⟨line o (cf o q), mem_P.2 ⟨_, rfl⟩, mem_cf o q⟩

lemma pm_eq {S : Finset (Finset (ZMod p × ZMod p))} (hS : IsPM Hyp S) : ∃ o, S = P o := by
  obtain ⟨hSH, hd, hcov⟩ := hS
  have hcov' : ∀ q : ZMod p × ZMod p, ∃ L ∈ S, q ∈ L := by
    intro q
    have : q ∈ S.sup id := by rw [hcov]; exact mem_univ q
    simpa using this
  obtain ⟨L, hL, -⟩ := hcov' (0, 0)
  obtain ⟨o, c, rfl⟩ := mem_Hyp.1 (hSH hL)
  have hsub : ∀ L' ∈ S, L' ∈ P o := by
    intro L' hL'
    by_cases he : L' = line o c
    · rw [he]; exact mem_P.2 ⟨c, rfl⟩
    obtain ⟨o', d, rfl⟩ := mem_Hyp.1 (hSH hL')
    have hdis : Disjoint (line o c) (line o' d) :=
      hd (mem_coe.2 hL) (mem_coe.2 hL') (Ne.symm he)
    by_cases ho : o = o'
    · subst ho; exact mem_P.2 ⟨d, rfl⟩
    · obtain ⟨q, h1, h2⟩ := meet ho c d
      exact absurd h2 (disjoint_left.1 hdis h1)
  refine ⟨o, Finset.ext fun L' => ⟨hsub L', fun h => ?_⟩⟩
  obtain ⟨d, rfl⟩ := mem_P.1 h
  obtain ⟨L'', hL'', hqL⟩ := hcov' (pt o d)
  obtain ⟨d'', rfl⟩ := mem_P.1 (hsub L'' hL'')
  rw [uniq (mem_pt o d) hqL]
  exact hL''

lemma P_disj {o o' : Option (ZMod p)} (h : o ≠ o') : Disjoint (P o) (P o') := by
  refine disjoint_left.2 fun L h1 h2 => ?_
  obtain ⟨c, rfl⟩ := mem_P.1 h1
  obtain ⟨d, hd⟩ := mem_P.1 h2
  exact h (class_eq hd.symm)

lemma P_inj : Function.Injective (P : Option (ZMod p) → _) := by
  intro o o' h
  by_contra hne
  have hd := P_disj hne
  rw [h] at hd
  have hm : line o' 0 ∈ P o' := mem_P.2 ⟨0, rfl⟩
  exact disjoint_left.1 hd hm hm

theorem lower (p : ℕ) (hp : p.Prime) : Attained (p * p) p (p + 1) := by
  have := Fact.mk hp
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, by
    rw [Fintype.card_prod, ZMod.card], (Hyp : Finset (Finset (ZMod p × ZMod p))), ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨o, c, rfl⟩ := mem_Hyp.1 he
    exact card_line o c
  · intro S T hS hT hne
    obtain ⟨o, rfl⟩ := pm_eq hS
    obtain ⟨o', rfl⟩ := pm_eq hT
    exact P_disj fun e => hne (by rw [e])
  · classical
    unfold pmCount
    have : (Hyp.powerset).filter (fun S => IsPM Hyp S) = univ.image (P (p := p)) := by
      ext S
      simp only [mem_filter, mem_powerset, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        obtain ⟨o, rfl⟩ := pm_eq h
        exact ⟨o, rfl⟩
      · rintro ⟨o, rfl⟩
        exact ⟨(isPM_P o).1, isPM_P o⟩
    rw [this, card_image_of_injective _ P_inj, card_univ, Fintype.card_option, ZMod.card]

end affine
end W3_347793

theorem OMA.solution : type_of% @OMA.S_mo_347793_c2.main :=
  ⟨W3_347793.upper, W3_347793.lower⟩
