import OMAStatements.S_mo_180011_c2

open OMA.S_mo_180011_c2 SimpleGraph

namespace CycleProof
variable {G : Type} [Group G] {a b c : G} {L : ℕ}

private lemma noncomm (ha : orderOf a = 2) (hb : orderOf b = 3)
    (hc : (graph a (b*a*b⁻¹) (b⁻¹*a*b)).Connected) : a*b ≠ b*a := by
  intro h
  have h₁ : b*a*b⁻¹ = a := by rw [← h]; group
  have h₂ : b⁻¹*a*b = a := by rw [mul_assoc, h]; group
  rw [h₁,h₂] at hc
  have aa : a*a = 1 := by rw [← sq, ← ha, pow_orderOf_eq_one]
  have step : ∀ {u v : G}, (graph a a a).Adj u v → u = v*a := by
    intro u v e
    obtain ⟨_,g,hg,hg'⟩ := (mulCayley_adj' _ _ _).mp e
    have : g = a := by simpa using hg
    subst g
    rcases hg' with rfl | h'
    · rw [mul_assoc, aa, mul_one]
    · exact h'
  have aux : ∀ {u v : G}, (graph a a a).Walk u v → u = v ∨ u = v*a := by
    intro u v p
    induction p with
    | nil => exact Or.inl rfl
    | cons e _ ih =>
      rw [step e]
      rcases ih with h' | h' <;> simp [h', mul_assoc, aa]
  obtain ⟨p⟩ := hc b 1
  have ht := aux p
  simp only [one_mul] at ht
  rcases ht with h' | h' <;> rw [h'] at hb <;> simp [ha] at hb

private lemma phase (hb : orderOf b = 3) (i : ℕ) :
    b^i = 1 ∨ b^i = b ∨ b^i = b⁻¹ := by
  have h : b^3 = 1 := hb ▸ pow_orderOf_eq_one b
  have e : b^2 = b⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    rcases ih with hi | hi | hi <;> simp [hi, ← sq, e]

private lemma period (hb : orderOf b = 3) (hn : a*b ≠ b*a)
    {d : ℕ} (hd : (a*b)^d = b^d) : Nat.lcm (orderOf (a*b)) 3 ∣ d := by
  have comm : Commute (a*b) (b^d) := hd ▸ (Commute.refl (a*b)).pow_right d
  have bad : ¬ Commute (a*b) b := by
    intro he
    exact hn (mul_right_cancel (show a*b*b = b*a*b by rw [he.eq, mul_assoc b]))
  have e : b^d = 1 := by
    rcases phase hb d with h | h | h
    · exact h
    · rw [h] at comm
      exact (bad comm).elim
    · rw [h] at comm
      exact (bad (by simpa using comm.inv_right)).elim
  exact Nat.lcm_dvd (orderOf_dvd_iff_pow_eq_one.mpr (hd.trans e))
    (hb ▸ orderOf_dvd_iff_pow_eq_one.mpr e)

private lemma cycles [Finite G] (ha : orderOf a = 2) (hb : orderOf b = 3)
    (hc : (graph a (b*a*b⁻¹) (b⁻¹*a*b)).Connected) (x : G) :
    cycleAt (graph a (b*a*b⁻¹) (b⁻¹*a*b)) (Nat.lcm (orderOf (a*b)) 3) x := by
  let l := Nat.lcm (orderOf (a*b)) 3
  let p := fun i : ℕ => x * (a*b)^i * (b^i)⁻¹
  have hl : 3 ≤ l := Nat.le_of_dvd (Nat.lcm_pos (orderOf_pos _) (by decide))
    (Nat.dvd_lcm_right _ _)
  have endp : p l = x := by
    have h : b^l = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hb]; exact Nat.dvd_lcm_right _ _)
    have h' : (a*b)^l = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    simp [p,h,h']
  have gap : ∀ i j, i < j → j ≤ l → p i = p j → l ≤ j-i := by
    intro i j hij _ he
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    simp only [p, pow_add, mul_inv_rev] at he
    have hd : (a*b)^d = b^d := by
      apply mul_right_cancel (b := (b^d)⁻¹)
      rw [mul_inv_cancel]
      apply mul_left_cancel (a := x * (a*b)^i)
      apply mul_right_cancel (b := (b^i)⁻¹)
      rw [mul_one]
      simpa only [mul_assoc] using he.symm
    rw [Nat.add_sub_cancel_left]
    exact Nat.le_of_dvd (by omega) (period hb (noncomm ha hb hc) hd)
  refine ⟨hl,p,by simp [p],endp,?_,?_⟩
  · intro i hi j hj he
    change i < l at hi
    change j < l at hj
    rcases lt_trichotomy i j with h | h | h
    · have := gap i j h hj.le he
      omega
    · exact h
    · have := gap j i h hi.le he.symm
      omega
  · intro i hi
    change i < l at hi
    apply (mulCayley_adj' _ _ _).mpr
    refine ⟨fun he => ?_, b^i*a*(b^i)⁻¹, ?_, Or.inl ?_⟩
    · have := gap i (i+1) (by omega) hi he
      omega
    · rcases phase hb i with h | h | h <;> simp [h]
    · dsimp [p]
      rw [pow_succ, pow_succ]
      group

private lemma forward (hs : ∀ g ∈ ({a,b,c} : Set G), g*g = 1)
    {x y : G} (e : (graph a b c).Adj x y) :
    y = x*a ∨ y = x*b ∨ y = x*c := by
  obtain ⟨_,g,hg,h⟩ := (mulCayley_adj' _ _ _).mp e
  have eq : y = x*g := by
    rcases h with h | h
    · exact h.symm
    · rw [h,mul_assoc,hs g hg,mul_one]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp [eq]

omit [Group G] in
private lemma ball {Γ : SimpleGraph G} (hc : Γ.Connected)
    {p : ℕ → G} (e : ∀ i < L, Γ.Adj (p i) (p (i+1)))
    (i j : ℕ) (hi : i ≤ j) (hj : j ≤ L) : Γ.dist (p i) (p j) ≤ j-i := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have h' := ih (by omega)
    refine hc.dist_triangle (v := p j) |>.trans ?_
    rw [dist_eq_one_iff_adj.mpr (e j hj)]
    omega

private def Good (Γ : SimpleGraph G) (x : G) (l : ℕ) (s : Finset G) : Prop :=
  x ∈ s ∧ s.card = l ∧ (∀ z ∈ s, 2 * Γ.dist x z ≤ l) ∧
  ∀ z ∈ s, ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ Γ.Adj z u ∧ Γ.Adj z v

private lemma pack {Γ : SimpleGraph G} (hc : Γ.Connected) {x : G}
    (h : cycleAt Γ L x) : ∃ s, Good Γ x L s := by
  classical
  obtain ⟨hl,p,h₀,hL,inj,e⟩ := h
  let s := (Finset.range L).image p
  have mem (i : ℕ) (hi : i < L) : p i ∈ s :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have m₀ := mem 0 (by omega)
  refine ⟨s,h₀ ▸ m₀,?_,?_,?_⟩
  · unfold s
    rw [Finset.card_image_of_injOn, Finset.card_range]
    simpa using inj
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    replace hi := Finset.mem_range.mp hi
    have h₁ := ball hc e 0 i (by omega) hi.le
    have h₂ := ball hc e i L hi.le le_rfl
    rw [h₀] at h₁
    rw [hL,dist_comm] at h₂
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    replace hi := Finset.mem_range.mp hi
    have ne (j k : ℕ) (hj : j < L) (hk : k < L) (hne : j ≠ k) : p j ≠ p k :=
      fun he => hne (inj hj hk he)
    by_cases iz : i = 0
    · subst i
      refine ⟨p 1,mem _ (by omega),p (L-1),mem _ (by omega),
        ne _ _ (by omega) (by omega) (by omega),e 0 (by omega),?_⟩
      have ht := (e (L-1) (by omega)).symm
      rwa [show L-1+1 = L by omega,hL,← h₀] at ht
    have hp := (e (i-1) (by omega)).symm
    rw [show i-1+1 = i by omega] at hp
    refine ⟨p (i-1),mem _ (by omega),?v,?_,?_,hp,?_⟩
    case v => exact p (if i+1 = L then 0 else i+1)
    · apply mem
      split <;> omega
    · apply ne <;> (try split_ifs) <;> omega
    · have ht := e i hi
      split
      next he => rwa [he,hL,← h₀] at ht
      next => exact ht

omit [Group G] in
private lemma inside {Γ : SimpleGraph G} {x y : G} {s t : Finset G}
    (hc : Γ.Connected) (hs : Good Γ x L s) (ht : Good Γ y L t)
    (far : L+1 < Γ.dist x y) {z : G} (hz : z ∈ s) :
    z ∉ t ∧ ∀ w, Γ.Adj z w → w ∉ t := by
  have sep (w : G) (hw : Γ.dist z w ≤ 1) (hm : w ∈ t) : False := by
    have h₁ := hs.2.2.1 z hz
    have h₂ := ht.2.2.1 w hm
    rw [dist_comm] at h₂
    have h₃ := hc.dist_triangle (u := x) (v := z) (w := y)
    have h₄ := hc.dist_triangle (u := z) (v := w) (w := y)
    omega
  exact ⟨sep z (by simp),fun w e => sep w (dist_eq_one_iff_adj.mpr e).le⟩


private lemma localSum (hsq : ∀ g ∈ ({a,b,c} : Set G), g*g = 1)
    (hc : (graph a b c).Connected) {x y : G} {s t : Finset G}
    (hs : Good (graph a b c) x L s) (ht : Good (graph a b c) y L t)
    (far : L+1 < (graph a b c).dist x y) {z : G} (hz : z ∈ s)
    [DecidableEq G] (f : G → ℝ) (hf : ∀ w, w ∉ t → f w = if w ∈ s then 1 else 0)
    : 2 ≤ adjacency a b c f z := by
  obtain ⟨_,sep⟩ := inside hc hs ht far hz
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := hs.2.2.2 z hz
  have fu : f u = 1 := by rw [hf u (sep _ eu), if_pos hu]
  have fv : f v = 1 := by rw [hf v (sep _ ev), if_pos hv]
  have pos (g : G) (hg : g ∈ ({a,b,c} : Set G)) : 0 ≤ f (z*g) := by
    by_cases h : z = z*g
    · rw [← h,hf z (inside hc hs ht far hz).1, if_pos hz]
      norm_num
    have e : (graph a b c).Adj z (z*g) :=
      (mulCayley_adj' _ _ _).mpr ⟨h,g,hg,Or.inl rfl⟩
    rw [hf _ (sep _ e)]
    split <;> norm_num
  have pa := pos a (by simp)
  have pb := pos b (by simp)
  have pc := pos c (by simp)
  unfold adjacency
  rcases forward hsq eu with rfl | rfl | rfl <;>
    rcases forward hsq ev with rfl | rfl | rfl <;> first | contradiction | linarith


private lemma diameter [Fintype G] (hsq : ∀ g ∈ ({a,b,c} : Set G), g*g = 1)
    (hc : (graph a b c).Connected) (cy : ∀ x, cycleAt (graph a b c) L x)
    (r : ℝ) (hr : secondLE a b c r) (lt : r < 2) (x y : G) :
    (graph a b c).dist x y ≤ L+1 := by
  classical
  by_contra! far
  obtain ⟨s,hs⟩ := pack hc (cy x)
  obtain ⟨t,ht⟩ := pack hc (cy y)
  let f : G → ℝ := fun z => (if z ∈ s then 1 else 0) - (if z ∈ t then 1 else 0)
  have zero : (∑ z, f z) = 0 := by
    simp [f, Finset.sum_sub_distrib, hs.2.1,ht.2.1]
  have fx : f x = 1 := by simp [f,hs.1,(inside hc hs ht far hs.1).1]
  have pos : 0 < ∑ z, f z ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x,Finset.mem_univ _,by rw [fx]; norm_num⟩
  apply (not_lt_of_ge (hr f zero))
  refine (mul_lt_mul_of_pos_right lt pos).trans_le ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ s
  · have hf : f z = 1 := by simp [f,hz,(inside hc hs ht far hz).1]
    have h := localSum hsq hc hs ht far hz f (by intro w hw; simp [f,hw])
    simpa [hf] using h
  by_cases hzt : z ∈ t
  · have hf : f z = -1 := by simp [f,hz,hzt]
    have far' := far
    rw [dist_comm] at far'
    have h := localSum hsq hc ht hs far' hzt (fun w => -f w)
      (by intro w hw; simp [f,hw])
    unfold adjacency at *
    rw [hf]
    linarith
  · simp [f,hz,hzt]


private lemma leastBound (hsq : ∀ g ∈ ({a,b,c} : Set G), g*g = 1)
    (cy : ∀ x, cycleAt (graph a b c) L x) (ho : Odd L)
    (r : ℝ) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (hm : ∃ x, f x = 1)
    (eq : ∀ x, adjacency a b c f x = r * f x) :
    4 ≤ (r + 3) * (3 ^ L - 1) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨_,p,h₀,hL,_,e⟩ := cy x
  unfold adjacency at eq
  have hr : 0 ≤ r + 3 := by
    have he := eq x
    rw [hx] at he
    linarith [(abs_le.mp (hf (x*a))).1,(abs_le.mp (hf (x*b))).1,
      (abs_le.mp (hf (x*c))).1]
  have upper (i : ℕ) (z : G) : (-1:ℝ)^i * f z ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hf z
  have est (i : ℕ) (hi : i ≤ L) :
      2 * (1 - (-1:ℝ)^i * f (p i)) ≤ (r+3) * (3^i-1) := by
    induction i with
    | zero => simp [h₀,hx]
    | succ i ih =>
      specialize ih (by omega)
      have he := congrArg (fun w : ℝ => (-1:ℝ)^i * w) (eq (p i))
      have hh : (-1:ℝ)^i * f (p (i+1)) ≤ (-1:ℝ)^i * (r * f (p i)) + 2 := by
        have ha := upper (i+1) (p i*a)
        have hb := upper (i+1) (p i*b)
        have hc := upper (i+1) (p i*c)
        rw [pow_succ] at ha hb hc
        rcases forward hsq (e i hi) with h | h | h <;> rw [h] <;> linarith
      have hpos := mul_nonneg hr (sub_nonneg.mpr (upper i (p i)))
      rw [pow_succ, pow_succ]
      linarith
  have h := est L le_rfl
  rw [hL,hx,ho.neg_one_pow] at h
  linarith

end CycleProof

open CycleProof

theorem OMA.solution : type_of% @OMA.S_mo_180011_c2.main := by
  intro F _ _ _ _ A B n ha hb hn _ _
  subst n
  intro b c Γ L hc
  have hsq : ∀ g ∈ ({A,b,c} : Set _), g*g = 1 := by
    have aa : A*A = 1 := by simpa only [ha, sq] using pow_orderOf_eq_one A
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact aa
    · change B*A*B⁻¹*(B*A*B⁻¹) = 1
      calc
        _ = B*(A*A)*B⁻¹ := by group
        _ = 1 := by rw [aa]; group
    · change B⁻¹*A*B*(B⁻¹*A*B) = 1
      calc
        _ = B⁻¹*(A*A)*B := by group
        _ = 1 := by rw [aa]; group
  have cy : ∀ x, cycleAt Γ L x := cycles ha hb hc
  exact ⟨cy, diameter hsq hc cy, leastBound hsq cy⟩
