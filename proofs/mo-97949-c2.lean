import OMAStatements.S_mo_97949_c2

namespace OMA.S_mo_97949_c2
variable {A : Type} {S : Finset (List A)}

private theorem same (hf : FactorFree S) {x : ℤ → A} {i : ℤ} {u v : S}
    (hu : Occ x i u.val) (hv : Occ x i v.val) : u = v := by
  rcases le_total u.val.length v.val.length with h | h
  · exact (hf x i i v u hv hu le_rfl (by omega)).symm
  · exact hf x i i u v hu hv le_rfl (by omega)

private theorem along (hf : FactorFree S) (x : ℤ → A) (d : ℕ)
    (i j : ℤ) (u v : S) (hu : Occ x i u.val) (hv : Occ x j v.val)
    (hij : i ≤ j) (hd : j ≤ i + d) : ∃ n ≤ d, Walk u v n := by
  classical
  induction d using Nat.strong_induction_on generalizing i u with
  | h d ih =>
    by_cases e : i = j
    · subst i
      exact ⟨0, Nat.zero_le _, same hf hu hv ▸ Walk.nil u⟩
    let P := fun t : ℕ => ∃ w : S, Occ x (i + t + 1) w.val
    have ex : ∃ t, P t := by
      refine ⟨(j-i-1).toNat, v, ?_⟩
      rwa [show i + (↑(j-i-1).toNat : ℤ) + 1 = j by omega]
    let t := Nat.find ex
    have ht : t ≤ (j-i-1).toNat := by
      apply Nat.find_min' ex
      refine ⟨v, ?_⟩
      rwa [show i + (↑(j-i-1).toNat : ℤ) + 1 = j by omega]
    obtain ⟨w, hw⟩ : P t := Nat.find_spec ex
    have a : Adj u w := by
      refine ⟨x, i, i + t + 1, hu, hw, by omega, ?_⟩
      intro k hk hl z hz
      apply Nat.find_min ex (show (k-i-1).toNat < t by omega)
      refine ⟨z, ?_⟩
      rwa [show i + (↑(k-i-1).toNat : ℤ) + 1 = k by omega]
    obtain ⟨n, hn, p⟩ := ih (d-1) (by omega) (i+t+1) w hw (by omega) (by omega)
    exact ⟨n+1, by omega, Walk.cons a p⟩

private theorem short [Nonempty A] (hf : FactorFree S) (u v : S) :
    ∃ n ≤ u.val.length, Walk u v n := by
  classical
  let x : ℤ → A := fun i =>
    if h : i.toNat < u.val.length then u.val[i.toNat]
    else if g : (i.toNat - u.val.length) < v.val.length then
      v.val[i.toNat - u.val.length] else Classical.arbitrary A
  apply along hf x u.val.length 0 u.val.length u v _ _ (by omega) (by omega)
  · intro k h
    simp [x, h]
  · intro k h
    simp [x, Int.toNat_add, h]

private theorem joinWalk {u v w : S} {m n : ℕ} (p : Walk u v m) (q : Walk v w n) :
    Walk u w (m+n) := by
  induction p with
  | nil => simpa using q
  | cons a _ ih => simpa [Nat.add_right_comm] using Walk.cons a (ih q)

end OMA.S_mo_97949_c2

open OMA.S_mo_97949_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_97949_c2.main := by
  intro A _ ha S hf hc u v
  refine ⟨short hf u v, ?_⟩
  intro n hn
  let a : A := Classical.choice ha
  obtain ⟨i, w, hw, _, _⟩ := hc (fun _ => a) 0
  have loop : Adj w w := by
    refine ⟨fun _ => a, i, i+1, hw, fun k h => hw k h, by omega, ?_⟩
    intro k h g
    omega
  have pad : ∀ t, Walk w w t := by
    intro t
    induction t with
    | zero => exact Walk.nil w
    | succ t ih => exact Walk.cons loop ih
  obtain ⟨r, hr, p⟩ := short hf u w
  obtain ⟨s, hs, q⟩ := short hf w v
  have bound : w.val.length ≤ S.sup List.length := Finset.le_sup (f := List.length) w.property
  have path := joinWalk p (joinWalk (pad (n-r-s)) q)
  rwa [show r + (n-r-s+s) = n by omega] at path
