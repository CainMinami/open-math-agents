import OMAStatements.S_mo_335693_c2

open Finset OMA.S_mo_335693_c2

namespace TripleCount
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {α : K} {N : ℕ}

private theorem uniqueStart
    (ha : α ∉ Set.range (algebraMap (ZMod p) K))
    (inj : Set.InjOn (fun i : ℕ => α ^ i) (Set.Icc 1 N))
    {a b c d : ℕ} {y z : K}
    (ha₁ : a ∈ Set.Icc 1 N) (hb : b ∈ Set.Icc 1 N) (hne : a ≠ b)
    (A : hit (p := p) α y a) (B : hit (p := p) α y b)
    (C : hit (p := p) α z c) (D : hit (p := p) α z d)
    (e : a + d = b + c) : α ^ a * z = α ^ c * y := by
  let f := algebraMap (ZMod p) K
  have h0 : α ≠ 0 := fun h => ha ⟨0, (map_zero f).trans h.symm⟩
  obtain ⟨u, hu⟩ := A
  obtain ⟨v, hv⟩ := B
  obtain ⟨w, hw⟩ := C
  obtain ⟨t, ht⟩ := D
  have hy : y ≠ 0 := by
    intro h
    exact pow_ne_zero a h0 (by rw [hu, h, zero_mul])
  have hz : z ≠ 0 := by
    intro h
    exact pow_ne_zero c h0 (by rw [hw, h, zero_mul])
  have h : (α + f u) * (α + f t) = (α + f v) * (α + f w) := by
    apply mul_left_cancel₀ (mul_ne_zero hy hz)
    calc
      _ = α^a * α^d := by rw [hu, ht]; unfold f; ring
      _ = α^b * α^c := by rw [← pow_add, ← pow_add, e]
      _ = _ := by rw [hv, hw]; unfold f; ring
  have lin : α * f (u + t - v - w) = f (v*w - u*t) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination h
  have l : f (u + t - v - w) = 0 := by
    by_contra hn
    exact ha ⟨(v*w - u*t) / (u+t-v-w), by
      change f _ = _
      rw [map_div₀, ← lin, mul_div_cancel_right₀ _ hn]⟩
  have uv : f u ≠ f v := by
    intro he
    apply hne
    apply inj ha₁ hb
    change α^a = α^b
    rw [hu,hv]
    change y * (α + f u) = y * (α + f v)
    rw [he]
  simp only [map_sub, map_add] at l
  have uw : f u = f w := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (f u - f v) * (f u - f w) = 0 by
      linear_combination (α + f u) * l - h)).resolve_left (sub_ne_zero.mpr uv)
  rw [hu, hw]
  change y * (α + f u) * z = z * (α + f w) * y
  rw [uw]
  ring

private theorem bound
    (ha : α ∉ Set.range (algebraMap (ZMod p) K))
    (inj : Set.InjOn (fun i : ℕ => α ^ i) (Set.Icc 1 N))
    (y : K) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i ∈ Set.Icc 1 N ∧ hit (p := p) α y i) :
    s.card ≤ Nat.sqrt (2*N) + 1 := by
  have aux := card_le_card_of_injOn (s := s.offDiag)
    (t := Icc (1 - (N : ℤ)) ((N : ℤ) - 1))
    (fun q : ℕ × ℕ => (q.1 : ℤ) - q.2) (by
      rintro ⟨a,b⟩ h
      obtain ⟨i,j,_⟩ := mem_offDiag.mp h
      obtain ⟨⟨_,_⟩,_⟩ := hs a i
      obtain ⟨⟨_,_⟩,_⟩ := hs b j
      simp only [mem_coe, mem_Icc]
      omega) (by
      rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
      obtain ⟨i,j,n⟩ := mem_offDiag.mp h
      obtain ⟨u,v,_⟩ := mem_offDiag.mp k
      change (a : ℤ) - b = (c : ℤ) - d at eq
      obtain ⟨ia,A⟩ := hs a i
      obtain ⟨ib,B⟩ := hs b j
      obtain ⟨ic,C⟩ := hs c u
      have hy : y ≠ 0 := by
        obtain ⟨x,hx⟩ := A
        intro h'
        have h0 : α ≠ 0 := fun he => ha ⟨0, (map_zero _).trans he.symm⟩
        exact pow_ne_zero a h0 (by rw [hx,h',zero_mul])
      have ac := inj ia ic (mul_right_cancel₀ hy
        (uniqueStart ha inj ia ib n A B C (hs d v).2 (by omega)))
      exact Prod.ext ac (show b = d by omega))
  rw [offDiag_card, Int.card_Icc] at aux
  suffices s.card - 1 ≤ Nat.sqrt (2*N) by omega
  apply Nat.le_sqrt.mpr
  have q : s.card * s.card ≤ 2*N + s.card := by omega
  generalize s.card = m at q ⊢
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    nlinarith

end TripleCount

open TripleCount

theorem OMA.solution : type_of% @OMA.S_mo_335693_c2.main := by
  classical
  intro p hp K hK ft alg _ α prim ha N hN
  have h0 : α ≠ 0 := fun he => ha ⟨0, (map_zero _).trans he.symm⟩
  have inj : Set.InjOn (fun i : ℕ => α ^ i) (Set.Icc 1 N) := by
    intro i hi j hj e
    obtain ⟨_,_⟩ := hi
    obtain ⟨_,_⟩ := hj
    change α^i = α^j at e
    have eq : α^(i-1) = α^(j-1) := by
      apply mul_right_cancel₀ h0
      rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i),
        Nat.sub_add_cancel (by omega : 1 ≤ j), e]
    have := prim.pow_inj (by omega : i-1 < p^2-1) (by omega : j-1 < p^2-1) eq
    omega
  let S := incidences (p := p) α N
  let f := fun q : ℕ × ℕ × ℕ × K => (q.1,q.2.1)
  have info : ∀ a b c y, (a,b,c,y) ∈ S →
      a ∈ Set.Icc 1 N ∧ b ∈ Set.Icc 1 N ∧ c ∈ Set.Icc 1 N ∧ a < b ∧
      hit (p := p) α y a ∧ hit (p := p) α y b ∧ hit (p := p) α y c := by
    intro a b c y h
    simp only [S, incidences, mem_filter, mem_product, mem_Icc] at h
    exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2.1,h.2.2.2⟩
  have maps : ∀ q ∈ S, f q ∈ Icc 1 N ×ˢ Icc 1 N := by
    rintro ⟨a,b,c,y⟩ h
    have H := info a b c y h
    exact mem_product.mpr ⟨mem_Icc.mpr H.1,mem_Icc.mpr H.2.1⟩
  have cap := card_le_mul_card_image_of_maps_to maps (Nat.sqrt (2*N)+1)
  rw [card_product, Nat.card_Icc] at cap
  simp only [Nat.add_sub_cancel] at cap
  rw [sq, mul_comm]
  apply cap
  rintro ⟨a,b⟩ _
  let T := S.filter (fun q => f q = (a,b))
  by_cases h : T.Nonempty
  · obtain ⟨⟨i,j,k,y⟩,hy⟩ := h
    obtain ⟨hs,he⟩ := mem_filter.mp hy
    change (i,j) = (a,b) at he
    obtain ⟨ei,ej⟩ := Prod.mk.inj he
    subst a b
    obtain ⟨ia,ib,_,lt,A,B,_⟩ := info _ _ _ _ hs
    let g := fun q : ℕ × ℕ × ℕ × K => q.2.2.1
    have key : ∀ q ∈ T, q = (i,j,g q,y) ∧ g q ∈ Set.Icc 1 N ∧ hit (p := p) α y (g q) := by
      rintro ⟨r,s,t,z⟩ hm
      obtain ⟨hh,ee⟩ := mem_filter.mp hm
      change (r,s) = (i,j) at ee
      obtain ⟨er,es⟩ := Prod.mk.inj ee
      subst r s
      obtain ⟨_,_,it,_,C,D,E⟩ := info _ _ _ _ hh
      have yz := mul_left_cancel₀ (pow_ne_zero i h0)
        (uniqueStart ha inj ia ib lt.ne A B C D (Nat.add_comm i j))
      subst z
      exact ⟨rfl,it,E⟩
    have gi : Set.InjOn g ↑T := by
      intro x hx z hz e
      exact (key x hx).1.trans ((congrArg (fun t => (i,j,t,y)) e).trans (key z hz).1.symm)
    change T.card ≤ _
    rw [← card_image_of_injOn gi]
    apply bound ha inj y
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (key x hx).2
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _
