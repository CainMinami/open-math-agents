import OMAStatements.S_mo_425283_c2

namespace OMA.S_mo_425283_c2

/- Replace each point of the inner block by two points. The first gap
receives the attached outer subtree, the second the inner gap. -/
def expand : Decor → Tree
  | .empty => .leaf
  | .slot a b c => .link (expand a) (.link (expand b) (expand c))

def contract : Tree → Decor
  | .leaf => .empty
  | .link a (.link b c) => .slot (contract a) (contract b) (contract c)
  | .link _ .leaf => .empty

theorem leftInv (d : Decor) : contract (expand d) = d := by
  induction d <;> simp [expand, contract, *]

theorem rightInv (t : Tree) (k : ℕ) (h : ∀ i ∈ t.profile (2*k), Even i) :
    expand (contract t) = t := by
  match t with
  | .leaf => rfl
  | .link a .leaf =>
    have he := h (2*k+1) (by simp [Tree.profile])
    obtain ⟨j, hj⟩ := he
    omega
  | .link a (.link b c) =>
    simp only [Tree.profile, Multiset.mem_add] at h
    have ha := rightInv a 0 (fun i hi => h i (.inl hi))
    have hb := rightInv b 0 (fun i hi => h i (.inr (.inl hi)))
    have hc := rightInv c (k+1) (fun i hi => h i (.inr (.inr (by
      rw [show 2*k+1+1 = 2*(k+1) by omega]
      exact hi))))
    simp only [contract, expand, ha, hb, hc]

theorem count (d : Decor) : (expand d).points = 2*d.points := by
  induction d with
  | empty => rfl
  | slot a b c ha hb hc =>
    simp only [expand, Tree.points, Decor.points, ha, hb, hc]
    omega

theorem weights (d : Decor) (k : ℕ) :
    (expand d).profile (2*k) =
      (d.inner.profile k + d.gapProfile).map (fun i => 2*i) := by
  induction d generalizing k with
  | empty =>
    by_cases hk : k = 0 <;> simp [expand, Decor.inner, Tree.profile, Decor.gapProfile, hk]
  | slot a b c ha hb hc =>
    have ha' := ha 0
    have hb' := hb 0
    simp only [Nat.mul_zero] at ha' hb'
    simp only [expand, Tree.profile, ha', hb', show 2*k+1+1 = 2*(k+1) by omega,
      hc, Decor.inner, Decor.gapProfile, Multiset.map_add]
    ac_rfl

def bij (n : ℕ) : Composed n ≃ EvenBlocks n where
  toFun d := ⟨expand d.val, by rw [count, d.property], by
    intro i hi
    rw [show 0 = 2*0 by rfl, weights, Multiset.mem_map] at hi
    obtain ⟨j, _, rfl⟩ := hi
    exact ⟨j, two_mul j⟩⟩
  invFun t := ⟨contract t.val, by
    have h := count (contract t.val)
    rw [rightInv t.val 0 t.property.2, t.property.1] at h
    omega⟩
  left_inv d := Subtype.ext (leftInv d.val)
  right_inv t := Subtype.ext (rightInv t.val 0 t.property.2)

end OMA.S_mo_425283_c2

open OMA.S_mo_425283_c2

theorem OMA.solution : type_of% @OMA.S_mo_425283_c2.main := by
  intro n
  exact ⟨bij n, fun d => weights d.val 0⟩
