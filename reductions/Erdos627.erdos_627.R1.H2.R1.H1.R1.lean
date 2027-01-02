import OMAReductions.R_Erdos627_erdos_627_R1_H2_R1

/-!
# A numerical dyadic Ramsey criterion for the quarter grid

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/627
-- Source: https://arxiv.org/abs/2512.16062 (Ramsey product viewpoint)

We target the specific grid point p = floor(r/4), which is stronger
than an unspecified grid point. The diagonal lower bound has the
classical first-moment scale. The off-diagonal upper bound is a strong
open hypothesis. Both statements are purely numerical. The proof pays
for the discarded vertices with an exponential factor while retaining
enough of the logarithm to fit inside the next grid point.
-/

namespace OMA.R_Erdos627_erdos_627_R1_H2_R1_H1_R1

open SimpleGraph Finset

private theorem cubic (d : ℕ) (hd : 11 ≤ d) : (d+1)^3 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    have h : (d+1+1)^3 ≤ (d+1)^3 * 2 := by
      nlinarith [Nat.mul_le_mul_right (d^2) hd, Nat.mul_le_mul_right d hd]
    exact h.trans (Nat.mul_le_mul_right 2 ih)

private theorem budget (r s k : ℕ) (hs : 0 < s) (hk : (11 + r*s^2)*s ≤ k) :
    r*k^2 ≤ 2^(k/s) := by
  have large := (Nat.le_div_iff_mul_le hs).mpr hk
  have le : k ≤ (k/s+1)*s := by
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _))
  calc
    _ ≤ r*((k/s+1)*s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = r*s^2*(k/s+1)^2 := by ring
    _ ≤ (k/s+1)*(k/s+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (k/s+1)^3 := by ring
    _ ≤ 2^(k/s) := cubic _ (by omega)

private theorem grid (r s k m x y : ℕ) (hs : s = 4*(r+1))
    (hm : m + k/s = k) (h : 4*s*m^2 ≤ (s+1)*x*y) :
    r*k^2 ≤ (r/4+1)*x*y := by
  have hd : s * (k/s) ≤ k := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have gap : s*k^2 ≤ s*m^2 + 2*k^2 := by
    have e : s*(k/s)*k ≤ k*k := Nat.mul_le_mul_right _ hd
    have id : s*k^2 + s*(k/s)^2 = s*m^2 + 2*(s*(k/s)*k) := by
      generalize k/s = d at hm ⊢
      rw [← hm]
      ring
    nlinarith only [e, id, Nat.zero_le (s*(k/s)^2)]
  have pay : (s+1)*(r*k^2) ≤ (r+1)*(s*m^2) := by
    have f : r + 2*(r+1) ≤ s := by omega
    nlinarith only [Nat.mul_le_mul_left (r+1) gap, Nat.mul_le_mul_right (k^2) f]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s + 1 by omega)
  calc
    _ ≤ _ := pay
    _ ≤ (4*(r/4+1))*(s*m^2) := Nat.mul_le_mul_right _ (by omega)
    _ = (r/4+1)*(4*s*m^2) := by ring
    _ ≤ (r/4+1)*((s+1)*x*y) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private theorem avoid {n b : ℕ} (h : n < diagonalRamsey (b+1)) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree (b+1) ∧ Gᶜ.CliqueFree (b+1) := by
  by_contra! none
  apply h.not_ge
  unfold diagonalRamsey classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro G
  by_cases hf : G.CliqueFree (b+1)
  · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp (none G hf))
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp hf)

private theorem free_bound {n b : ℕ} {G : SimpleGraph (Fin n)}
    (hf : G.CliqueFree (b+1)) {A : Finset (Fin n)} (hA : G.IsClique A) :
    A.card ≤ b := by
  by_contra! h
  exact CliqueFree.mono h hf A ⟨hA,rfl⟩

private theorem attainment (s : Set ℕ) (h : 0 < sInf s) : sInf s ∈ s := by
  apply Nat.sInf_mem
  by_contra ho
  rw [Set.not_nonempty_iff_eq_empty.mp ho,Nat.sInf_empty] at h
  omega

private theorem maximum {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hu : U.Nonempty) :
    ∃ A : Finset (Fin n), A ⊆ U ∧ G.IsClique A ∧ 1 ≤ A.card ∧
      ∀ C : Finset (Fin n), C ⊆ U → G.IsClique C → C.card ≤ A.card := by
  classical
  obtain ⟨x,hx⟩ := hu
  let T := U.powerset.filter fun S : Finset (Fin n) => G.IsClique (S : Set (Fin n))
  have one : ({x} : Finset (Fin n)) ∈ T := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),by simp⟩
  obtain ⟨A,hA,hmax⟩ := T.exists_max_image Finset.card ⟨_,one⟩
  obtain ⟨ha,hc⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp ha,hc,by simpa using hmax _ one,
    fun C hC h => hmax C (mem_filter.mpr ⟨mem_powerset.mpr hC,h⟩)⟩

private theorem restrict_free {n b t : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)) (f : Fin t → Fin n) (hin : Function.Injective f)
    (hu : ∀ i, f i ∈ U) (hc : ∀ C : Finset (Fin n), C ⊆ U → G.IsClique C → C.card ≤ b) :
    (G.comap f).CliqueFree (b+1) := by
  intro C hC
  have sub : C.image f ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hu i
  have cl : G.IsClique (C.image f) := by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hC.isClique hi hj (fun h => ne (congrArg f h))
  have := hc _ sub cl
  rw [card_image_of_injective _ hin,hC.card_eq] at this
  omega

private theorem product_barrier {n w a : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (Fin n))
    (hc : ∀ C : Finset (Fin n), C ⊆ U → G.IsClique C → C.card ≤ w)
    (hi : ∀ C : Finset (Fin n), C ⊆ U → Gᶜ.IsClique C → C.card ≤ a)
    (hp : 0 < classicalRamsey (w+1) (a+1)) :
    U.card < classicalRamsey (w+1) (a+1) := by
  by_contra! h
  let t := classicalRamsey (w+1) (a+1)
  let e : Fin t → U := fun i => U.equivFin.symm (Fin.castLE h i)
  let f : Fin t → Fin n := fun i => (e i).val
  have inj : Function.Injective f := by
    intro i j he
    have hh : e i = e j := Subtype.ext he
    have eq := congrArg Fin.val (U.equivFin.symm.injective hh)
    exact Fin.ext eq
  have inside (i) : f i ∈ U := (e i).property
  have h₁ := restrict_free G U f inj inside hc
  have h₂ := restrict_free Gᶜ U f inj inside hi
  have com : Gᶜ.comap f = (G.comap f)ᶜ := by
    ext x y
    simp [compl_adj,inj.eq_iff]
  rw [com] at h₂
  unfold classicalRamsey graphRamsey at hp
  have force := attainment _ hp
  rcases force (G.comap f) with c|c
  · exact c.not_cliqueFree h₁
  · exact c.not_cliqueFree h₂

/-- The diagonal lower bound at odd clique sizes. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, 2^(k+1) < diagonalRamsey (2*k+1)

/-- A uniform upper estimate on the Ramsey numbers of pairs with small product. -/
def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ M : ℕ, ∀ m ≥ M, ∀ w a : ℕ, 1 ≤ w → 1 ≤ a →
    (s+1)*w*a < 4*s*m^2 →
      0 < classicalRamsey (w+1) (a+1) ∧ classicalRamsey (w+1) (a+1) ≤ 2^m

theorem main : H1 → H2 → OMA.R_Erdos627_erdos_627_R1_H2_R1.H1 := by
  intro lower upper r hr
  let s := 4*(r+1)
  have hs : 2 ≤ s := by unfold s; omega
  obtain ⟨K,hK⟩ := lower
  obtain ⟨M,hM⟩ := upper s (by omega)
  let L := K + 2*M + (11+r*s^2)*s + 1
  refine ⟨r/4,2^L,?_⟩
  intro n hn
  let k := Nat.log 2 n
  let m := k - k/s
  have large : L ≤ k := Nat.le_log_of_pow_le (by decide) hn
  unfold L at large
  have km : m + k/s = k := Nat.sub_add_cancel (Nat.div_le_self _ _)
  have mm : M ≤ m := by
    have := (Nat.mul_le_mul_left (k/s) hs).trans (Nat.div_mul_le_self k s)
    omega
  refine ⟨2^m,?_,?_,?_⟩
  · have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
    calc
      _ ≤ 2^(k/s) * 2^m := Nat.mul_le_mul_right _ (budget r s k (by omega) (by omega))
      _ = 2^k := by rw [← pow_add,Nat.add_comm,km]
      _ ≤ n := Nat.pow_log_le_self _ hn'.ne'
  · intro G U hu
    have nonempty : U.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hu)
    obtain ⟨A,hA,cA,pA,bA⟩ := maximum G U nonempty
    obtain ⟨B,hB,cB,pB,bB⟩ := maximum Gᶜ U nonempty
    have low : 4*s*m^2 ≤ (s+1)*A.card*B.card := by
      by_contra! h
      obtain ⟨pos,lim⟩ := hM m mm _ _ pA pB h
      exact (product_barrier G U bA bB pos).not_ge (lim.trans hu.le)
    refine ⟨A,B,hA,hB,fun _ hx _ hy ne => cA hx hy ne,?_,grid r s k m _ _ rfl km low⟩
    intro x hx y hy adj
    exact ((G.compl_adj x y).mp (cB hx hy adj.ne)).2 adj
  · have bound : n < diagonalRamsey (2*k+1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans (hK k (by omega))
    obtain ⟨G,hG,hC⟩ := avoid bound
    refine ⟨G,2*k,2*k,by omega,by omega,?_,?_,?_⟩
    · intro A hA
      exact free_bound hG (A := A) (fun _ hx _ hy ne => hA _ hx _ hy ne)
    · intro B hB
      exact free_bound hC (A := B) (fun x hx y hy ne =>
        (G.compl_adj x y).mpr ⟨ne,hB x hx y hy⟩)
    · calc
        _ = (r/4*4)*k^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

end OMA.R_Erdos627_erdos_627_R1_H2_R1_H1_R1
