import OMAReductions.R_Erdos323_erdos_323_parts_i_R2

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/323 (first question)
/-
A thin additive complement formulation of Erdős 323(i).

On the scale X = t^(2j), ask for O(t²) shifts of the represented sums
up to X that cover every integer in [X,2X). We prove the interpolation
lemma and also the converse. Double counting gives a shift hitting a
fixed fraction of the current uncovered set. A block of 2Ct² shifts
shrinks it by a factor t. After 2j+1 blocks it is empty.
-/

namespace OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R3
open Finset

/-- It suffices to obtain the cardinality estimate on perfect powers. -/
def H1 : Prop :=
  ∀ k j C N : ℕ, 0 < j →
    (∀ t ≥ N, t^(2*j) ≤ C*t^2*Erdos323.f k k (t^(2*j))) →
    ∃ B M : ℕ, ∀ x ≥ M, x^j ≤ B^j * Erdos323.f k k x ^ j * x

/-- Nonnegative shifts with complete coverage, including both extreme integers. -/
def H2 : Prop :=
  ∀ k ≥ 1, ∀ j : ℕ, 0 < j → ∃ C N : ℕ, ∀ t ≥ N,
    let X := t^(2*j)
    ∃ D : Finset ℕ, D.card ≤ C*t^2 ∧
      ∀ n ∈ Ico X (2*X), ∃ d ∈ D, ∃ a : ℕ, a ≤ X ∧
        (∃ v : Fin k → ℕ, a = ∑ i, v i ^ k) ∧ n = d+a

theorem interpolate : H1 := by
  intro k j C N hj h
  refine ⟨2^(2*j)*C,(N+1)^(2*j),?_⟩
  intro x hx
  have ex : ∃ t : ℕ, x < (t+1)^(2*j) :=
    ⟨x,lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_self_pow (by omega : 2*j ≠ 0) _)⟩
  let t := Nat.find ex
  have hi : x < (t+1)^(2*j) := Nat.find_spec ex
  have nt : N < t := by
    by_contra! hle
    exact hi.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_succ hle) _).trans hx)
  have lo : t^(2*j) ≤ x := by
    have low := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel (by omega)] at low
    exact le_of_not_gt low
  have mono : Erdos323.f k k (t^(2*j)) ≤ Erdos323.f k k x := by
    unfold Erdos323.f
    apply Set.ncard_le_ncard _ ((Set.finite_Iic x).subset (fun _ hv => hv.1))
    exact fun _ hv => ⟨hv.1.trans lo,hv.2⟩
  have b : x ≤ (2^(2*j)*C)*Erdos323.f k k x*t^2 := by
    calc
      x ≤ (2*t)^(2*j) := hi.le.trans (Nat.pow_le_pow_left (by omega) _)
      _ = 2^(2*j)*t^(2*j) := mul_pow _ _ _
      _ ≤ 2^(2*j)*(C*t^2*Erdos323.f k k x) :=
        Nat.mul_le_mul_left _ ((h t nt.le).trans (Nat.mul_le_mul_left _ mono))
      _ = _ := by ring
  have step := Nat.pow_le_pow_left b j
  rw [mul_pow,mul_pow (2^(2*j)*C),← pow_mul t] at step
  exact step.trans (Nat.mul_le_mul_left _ lo)

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R2.H2 := by
  classical
  intro bridge covers k hk j hj
  obtain ⟨C,N,h⟩ := covers k hk j hj
  apply bridge k j C N hj
  intro t ht
  let X := t^(2*j)
  let A := (range (X+1)).filter fun a => ∃ v : Fin k → ℕ, a = ∑ i, v i ^ k
  obtain ⟨D,size,cover⟩ := h t ht
  have ac : A.card = Erdos323.f k k X := by
    rw [← Set.ncard_coe_finset,Erdos323.f]
    congr 1
    ext a
    simp [A]
  have sub : Ico X (2*X) ⊆ (D ×ˢ A).image (fun z => z.1+z.2) := by
    intro n hn
    obtain ⟨d,hd,a,ha,rep,eq⟩ := cover n hn
    exact mem_image.mpr ⟨(d,a),mem_product.mpr ⟨hd,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),rep⟩⟩,eq.symm⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico,card_product,ac,show 2*X-X = X by omega] at bound
  exact bound.trans (Nat.mul_le_mul_right _ size)

theorem one_shift (X : ℕ) (hx : 0 < X) (A S : Finset ℕ)
    (ha : ∀ a ∈ A, a ≤ X) (hs : S ⊆ Ico X (2*X)) :
    ∃ (d : ℕ) (U : Finset ℕ), U ⊆ S ∧
      (∀ n ∈ S, n ∈ U ∨ ∃ a ∈ A, n = d+a) ∧
      S.card*A.card + 2*X*U.card ≤ 2*X*S.card := by
  let g (z : ℕ × ℕ) := z.1 - z.2
  let P := S ×ˢ A
  let B (d : ℕ) := P.filter fun z => g z = d
  have maps (z : ℕ × ℕ) (hz : z ∈ P) : g z ∈ range (2*X) := by
    have := (mem_Ico.mp (hs (mem_product.mp hz).1)).2
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) this)
  obtain ⟨d,_,maxi⟩ := exists_max_image (range (2*X)) (fun d => (B d).card)
    (nonempty_range_iff.mpr (by omega))
  have mass : S.card*A.card ≤ 2*X*(B d).card := by
    calc
      S.card*A.card = P.card := (card_product _ _).symm
      _ = (P.filter fun z => g z ∈ range (2*X)).card := by
        rw [filter_eq_self.mpr maps]
      _ = ∑ i ∈ range (2*X), (B i).card :=
        (sum_card_fiberwise_eq_card_filter P _ g).symm
      _ ≤ ∑ _i ∈ range (2*X), (B d).card := sum_le_sum maxi
      _ = _ := by simp
  have spec (z : ℕ × ℕ) (hz : z ∈ B d) : z.1 ∈ S ∧ z.2 ∈ A ∧ z.1 = d+z.2 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    obtain ⟨hn,hb⟩ := mem_product.mp hp
    have := (mem_Ico.mp (hs hn)).1
    have := ha _ hb
    dsimp only [g] at he
    exact ⟨hn,hb,by omega⟩
  let T := (B d).image Prod.fst
  have sub : T ⊆ S := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    exact (spec z hz).1
  have tc : T.card = (B d).card := by
    apply card_image_of_injOn
    intro z hz w hw eq
    have := (spec z hz).2.2
    have := (spec w hw).2.2
    exact Prod.ext eq (by omega)
  refine ⟨d,S \ T,sdiff_subset,?_,?_⟩
  · intro n hn
    by_cases h : n ∈ T
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨z.2,(spec z hz).2⟩
    exact Or.inl (mem_sdiff.mpr ⟨hn,h⟩)
  · have eq : T.card + (S \ T).card = S.card := by
      rw [card_sdiff_of_subset sub]
      have := card_le_card sub
      omega
    rw [← tc] at mass
    exact (Nat.add_le_add_right mass _).trans (by rw [← mul_add,eq])

theorem block (X : ℕ) (hx : 0 < X) (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ X)
    (m : ℕ) (S : Finset ℕ) (hs : S ⊆ Ico X (2*X)) :
    ∃ D U : Finset ℕ, D.card ≤ m ∧ U ⊆ S ∧
      (∀ n ∈ S, n ∈ U ∨ ∃ d ∈ D, ∃ a ∈ A, n = d+a) ∧
      m*U.card*A.card + 2*X*U.card ≤ 2*X*S.card := by
  induction m generalizing S with
  | zero => exact ⟨∅,S,by simp,Subset.rfl,fun _ hn => Or.inl hn,by simp⟩
  | succ m ih =>
    obtain ⟨d,T,sub,hit,one⟩ := one_shift X hx A S ha hs
    obtain ⟨D,U,size,ut,cover,many⟩ := ih T (sub.trans hs)
    refine ⟨insert d D,U,(card_insert_le _ _).trans (by omega),ut.trans sub,?_,?_⟩
    · intro n hn
      rcases hit n hn with ht | hit'
      · rcases cover n ht with hu | ⟨e,he,h⟩
        · exact Or.inl hu
        exact Or.inr ⟨e,mem_insert_of_mem he,h⟩
      exact Or.inr ⟨d,mem_insert_self _ _,hit'⟩
    · have h := Nat.mul_le_mul_right A.card (card_le_card (ut.trans sub))
      linarith

theorem rounds (X : ℕ) (hx : 0 < X) (A : Finset ℕ) (ha : ∀ a ∈ A, a ≤ X)
    (t C : ℕ) (mass : X ≤ C*A.card*t) (b : ℕ) :
    ∃ D U : Finset ℕ, D.card ≤ b*(2*C*t^2) ∧ U ⊆ Ico X (2*X) ∧
      (∀ n ∈ Ico X (2*X), n ∈ U ∨ ∃ d ∈ D, ∃ a ∈ A, n = d+a) ∧ t^b*U.card ≤ X := by
  induction b with
  | zero =>
    exact ⟨∅,Ico X (2*X),by simp,Subset.rfl,fun _ hn => Or.inl hn,by
      rw [pow_zero,one_mul,Nat.card_Ico]; omega⟩
  | succ b ih =>
    obtain ⟨D,S,size,sub,hit,low⟩ := ih
    obtain ⟨E,U,num,us,cover,cost⟩ := block X hx A ha (2*C*t^2) S sub
    refine ⟨D ∪ E,U,?_,us.trans sub,?_,?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add size num)
    · intro n hn
      rcases hit n hn with hs | ⟨d,hd,h⟩
      · rcases cover n hs with hu | ⟨d,hd,g⟩
        · exact Or.inl hu
        exact Or.inr ⟨d,mem_union_right _ hd,g⟩
      exact Or.inr ⟨d,mem_union_left _ hd,h⟩
    · have shrunk : t*U.card ≤ S.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*X by omega)
        calc
          _ = X * (2*t*U.card) := by ring
          _ ≤ (C*A.card*t) * (2*t*U.card) := Nat.mul_le_mul_right _ mass
          _ = 2*C*t^2*U.card*A.card := by ring
          _ ≤ _ := (Nat.le_add_right _ _).trans cost
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ shrunk).trans low

theorem necessary (h : OMA.R_Erdos323_erdos_323_parts_i_R2.H2) : H2 := by
  classical
  intro k hk j hj
  obtain ⟨C,N,hC⟩ := h k hk (2*j) (by omega)
  refine ⟨(2*j+1)*(2*C),N+2,?_⟩
  intro t ht
  let X := t^(2*j)
  have tp : 1 < t := by omega
  have hx : 0 < X := pow_pos (by omega) _
  have nx := (show N ≤ t by omega).trans (Nat.le_self_pow (by omega : 2*j ≠ 0) _)
  let A := (range (X+1)).filter fun a => ∃ v : Fin k → ℕ, a = ∑ i, v i ^ k
  have ac : A.card = Erdos323.f k k X := by
    rw [← Set.ncard_coe_finset,Erdos323.f]
    congr 1
    ext a
    simp [A]
  have mass : X ≤ C*A.card*t := by
    rw [ac]
    apply (Nat.pow_le_pow_iff_left (by omega : 2*j ≠ 0)).mp
    rw [mul_pow,mul_pow C]
    exact hC X nx
  have ha (a : ℕ) (h : a ∈ A) : a ≤ X :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  obtain ⟨D,U,size,_,cover,left⟩ := rounds X hx A ha t C mass (2*j+1)
  refine ⟨D,by rw [mul_assoc (2*j+1)]; exact size,?_⟩
  intro n hn
  rcases cover n hn with hu | ⟨d,hd,a,ha',eq⟩
  · have one := card_pos.mpr (show U.Nonempty from ⟨n,hu⟩)
    have le := (Nat.le_mul_of_pos_right _ one).trans left
    rw [pow_succ] at le
    exact False.elim ((show X < X*t by exact lt_mul_of_one_lt_right hx tp).not_ge le)
  · exact ⟨d,hd,a,ha a ha',(mem_filter.mp ha').2,eq⟩

end OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R3
