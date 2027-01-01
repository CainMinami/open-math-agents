import OMAReductions.R_oeis_a360931_c2_R2_H2_R1_H1_R1

-- Credit: @al5ar8
-- Source: https://oeis.org/A360931
-- The imported orbit conversion credits @PythonProgrammer77 and @samyycX.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424524

/-!
Prime links in A360931 and the number of labels above the cutoff.

Consider primes in (n + floor(n/16), 2n]. If there are few high labels,
most such primes must occur before time n. A composite source then
requires a fully occupied residue class. A prime source with a short
next step gives a pair of primes in an affine relation.

The key exclusion concerns six successive terms in (2n/3,2n]. If the
second and fourth are prime and the fourth exceeds n, an upward jump
leaves too little room for the next prime jump. A downward jump forces
the first term to be divisible by the fourth, which is impossible.

Thus the remaining prime links must be early. The four estimates below
concern early long links, old omissions, saturated composite sources,
and short affine pairs. Only the first sees prime pairs in order.
-/

namespace OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a360931_c2

/-- An eventual gap between the prime supply and the number of early
long prime links. No count of missing labels is used. -/
def H1 : Prop :=
  ∃ k b : ℕ, 1 ≤ k ∧ ∀ n ≥ b,
    let f := fun i => a (i+1)
    let s := 3*n/4
    let D := Nat.sqrt (Nat.log 2 n)
    let P := (Ioc (n+n/16) (2*n)).filter Nat.Prime
    let L := (range (n-2)).filter fun i => i ≤ s ∧ (f i).Prime ∧ f i ≤ 2*n ∧
      f (i+2) ∈ P ∧ (f i+D < f (i+1) ∨ f (i+1)+D < f i)
    (n:ℝ) + (k:ℝ)*L.card*Real.log (2*n+1:ℕ) ≤ (k:ℝ)*P.card*Real.log (2*n+1:ℕ)

/-- Few old omissions, uniformly in the earlier time s, whenever at
most a small fixed proportion of the final prefix lies above 2n. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c b : ℕ, 1 ≤ c ∧ ∀ n ≥ b,
    let f := fun i => a (i+1)
    let H := (range (2*n)).filter fun i => 2*n < f i
    c*H.card ≤ n → ∀ s ≤ n,
      (k:ℝ)*(Icc 2 (s-n/16) \ (range s).image f).card*Real.log (2*n+1:ℕ) ≤ n

/-- Only the unordered prefix of length n enters this saturation test. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ b : ℕ, ∀ n ≥ b,
    let S := (range n).image (fun i => a (i+1))
    ∀ C : Finset ℕ,
      (∀ x ∈ C, 2 ≤ x ∧ x ≤ 2*n ∧ ¬ x.Prime ∧
        ∃ u < x.minFac, ∀ m ∈ Icc 2 (n+n/16), m % x.minFac = u → m ∈ S) →
      (k:ℝ)*C.card*Real.log (2*n+1:ℕ) ≤ n

/-- A purely arithmetic estimate. A short displacement from q makes
the second prime z a multiple of q plus or minus a small nonzero d. -/
def H4 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ b : ℕ, ∀ n ≥ b,
    let D := Nat.sqrt (Nat.log 2 n)
    ∀ Q : Finset ℕ,
      (∀ q ∈ Q, q.Prime ∧ q ≤ 2*n ∧ ∃ y z : ℕ, z.Prime ∧ n < z ∧ z ≤ 2*n ∧
        y ≠ q ∧ y ≤ q+D ∧ q ≤ y+D ∧ y ≡ z [MOD q]) →
      (k:ℝ)*Q.card*Real.log (2*n+1:ℕ) ≤ n

theorem prime_escape {f : ℕ → ℕ} (inj : Function.Injective f)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {i N r : ℕ} (hp : Nat.Prime (f i)) (hb : N-r < f i) :
    f (i+1) ≤ r ∨ N < f (i+1) ∨ f (i+2) ≤ r ∨ N < f (i+2) := by
  obtain ⟨p,hp',hd,h⟩ := valid i
  have he := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hd
  subst p
  by_contra! ht
  have : f (i+1) = f (i+2) := h.eq_of_abs_lt (by rw [abs_lt]; omega)
  have hne := inj this
  omega

/-- A six-term exclusion. The large prime at the fourth site cannot be
the successor of another prime if the entire window is in the top two
thirds. -/
theorem exclude {f : ℕ → ℕ} (inj : Function.Injective f)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {n r j : ℕ} (hr : 2*n ≤ 3*r)
    (hq : (f (j+1)).Prime) (hz : (f (j+3)).Prime) (hzn : n < f (j+3))
    (hb : ∀ d < 6, r < f (j+d) ∧ f (j+d) ≤ 2*n) : False := by
  have h₀ : r < f j ∧ f j ≤ 2*n := hb 0 (by decide)
  have h₁ := hb 1 (by decide)
  have h₂ := hb 2 (by decide)
  have h₃ := hb 3 (by decide)
  have h₄ := hb 4 (by decide)
  have h₅ := hb 5 (by decide)
  have hgap : f (j+3) ≤ 2*n-r := by
    by_contra! he
    have hh := prime_escape inj valid (N:=2*n) (r:=r) hz he
    change f (j+4) ≤ r ∨ 2*n < f (j+4) ∨ f (j+5) ≤ r ∨ 2*n < f (j+5) at hh
    omega
  obtain ⟨p,hp,hd,he⟩ := valid (j+1)
  have ep := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  subst p
  change f (j+2) ≡ f (j+3) [MOD f (j+1)] at he
  have hsum : f (j+2) = f (j+3)+f (j+1) := by
    have hne : f (j+2) ≠ f (j+3) := fun e => by have := inj e;omega
    have hlo : f (j+3)+f (j+1) ≤ f (j+2) := by
      by_contra! hn
      exact hne (he.eq_of_abs_lt (by rw [abs_lt];omega))
    have hm : f (j+2) ≡ f (j+3)+f (j+1) [MOD f (j+1)] :=
      he.trans (by
        symm
        show (f (j+3)+f (j+1)) % f (j+1) = f (j+3) % f (j+1)
        rw [Nat.add_mod_right])
    exact hm.eq_of_abs_lt (by rw [abs_lt];omega)
  obtain ⟨p,hp,hd,he⟩ := valid j
  rw [hsum] at he
  have hv : 0 + f (j+1) ≡ f (j+3) + f (j+1) [MOD p] := by
    rw [zero_add]
    exact he
  have hz' : p ∣ f (j+3) := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel' (f (j+1)) hv.symm)
  have heq := (Nat.prime_dvd_prime_iff_eq hp hz).mp hz'
  subst p
  obtain ⟨m,hm⟩ := hd
  have hm' : 2 ≤ m := by
    by_contra! he
    interval_cases m
    · rw [mul_zero] at hm; omega
    · rw [mul_one] at hm; have := inj hm;omega
  have := Nat.mul_le_mul_left (f (j+3)) hm'
  omega

theorem missed_size {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i) (N : ℕ) :
    let S := (range N).image f
    let H := (range N).filter fun i => N < f i
    (Icc 1 N \ S).card = H.card ∧ N-(S.filter fun x => x ≤ N).card = H.card := by
  intro S H
  have he : S ∩ Icc 1 N = S.filter fun x => x ≤ N := by
    ext x
    simp only [mem_inter,mem_filter,mem_Icc]
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    rintro ⟨hx,hu⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨mem_image.mpr ⟨_,hi,rfl⟩,by have := pos i;omega,hu⟩
  have hi : (S.filter fun x => x ≤ N) = ((range N).filter fun i => f i ≤ N).image f := by
    ext x
    simp only [S,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,h⟩
      exact ⟨i,⟨hi,h⟩,rfl⟩
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,h⟩
  have hs : (S.filter fun x => x ≤ N).card + H.card = N := by
    rw [hi,card_image_of_injective _ inj]
    simpa [H] using card_filter_add_card_filter_not (s:=range N) (fun i => f i ≤ N)
  rw [card_sdiff,he,Nat.card_Icc]
  omega

theorem small_after {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i) (N s r : ℕ) :
    ((range N).filter fun i => s ≤ i ∧ f i ≤ r).card ≤
      (Icc 2 r \ (range s).image f).card := by
  rw [←card_image_of_injective _ inj]
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hi
  obtain ⟨_,hs,hr⟩ := mem_filter.mp hi
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨pos i,hr⟩,?_⟩
  intro h
  obtain ⟨j,hj,eq⟩ := mem_image.mp h
  have := inj eq
  have := mem_range.mp hj
  omega

theorem activated {f : ℕ → ℕ} (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    {n N i : ℕ} (hi : i+2 < n) (ho : N < f (i+2)) :
    ∃ u < (f i).minFac, ∀ m ∈ Icc 2 N, m % (f i).minFac = u → m ∈ (range n).image f := by
  have hp := Nat.minFac_prime (show f i ≠ 1 by have := pos i;omega)
  refine ⟨f (i+1) % (f i).minFac, Nat.mod_lt _ hp.pos,?_⟩
  intro x hx he
  by_contra hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  have fresh : ∀ j ≤ i+1, f j ≠ x := fun j hj e =>
    hm (mem_image.mpr ⟨j,mem_range.mpr (by omega),e⟩)
  exact (not_le.mpr ho) ((choose i x hl fresh
    ⟨_,hp,Nat.minFac_dvd _,he.symm⟩).trans hu)

theorem output_cover {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    {n : ℕ} {P : Finset ℕ} (hP : P ⊆ Icc 1 (2*n)) :
    let H := (range (2*n)).filter fun i => 2*n < f i
    let A := (range (2*n-4)).filter fun i => f (i+2) ∈ P
    P.card ≤ H.card + A.card + 4 := by
  intro H A
  let W := Icc 1 (2*n) \ (range (2*n)).image f
  let J := range 2 ∪ Ico (2*n-2) (2*n)
  have hw : W.card = H.card := (missed_size inj pos (2*n)).1
  have hj : J.card ≤ 4 := by
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Ico]
    omega
  have inc : P ⊆ W ∪ (A.image (fun i => f (i+2)) ∪ J.image f) := by
    intro x hx
    by_cases he : x ∈ (range (2*n)).image f
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      apply mem_union_right
      have hi' := mem_range.mp hi
      by_cases h : i < 2 ∨ 2*n-2 ≤ i
      · refine mem_union_right _ (mem_image.mpr ⟨i,?_,rfl⟩)
        rcases h with h|h
        · exact mem_union_left _ (mem_range.mpr h)
        · exact mem_union_right _ (mem_Ico.mpr ⟨h,hi'⟩)
      have he : i-2+2=i := by omega
      exact mem_union_left _ (mem_image.mpr ⟨i-2,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by rw [he];exact hx⟩,congrArg f he⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hP hx,he⟩)
  have h := (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  omega

set_option maxHeartbeats 2000000 in
theorem window_count {f : ℕ → ℕ} (inj : Function.Injective f) (pos : ∀ i, 2 ≤ f i)
    (choose : ∀ i z, 2 ≤ z → (∀ j ≤ i+1, f j ≠ z) →
      (∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ z [MOD p]) → f (i+2) ≤ z)
    (valid : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ f (i+1) ≡ f (i+2) [MOD p])
    {n : ℕ} (hn : 48 ≤ n) :
    let s := 3*n/4
    let d := n/16
    let D := Nat.sqrt (Nat.log 2 n)
    let P := (Ioc (n+d) (2*n)).filter Nat.Prime
    let L := (range (n-2)).filter fun i => i ≤ s ∧ (f i).Prime ∧ f i ≤ 2*n ∧
      f (i+2) ∈ P ∧ (f i+D < f (i+1) ∨ f (i+1)+D < f i)
    let H := (range (2*n)).filter fun i => 2*n < f i
    let U := Icc 2 (s-d) \ (range s).image f
    let V := Icc 2 (n-d) \ (range n).image f
    ∃ C Q : Finset ℕ,
      (∀ x ∈ C, 2 ≤ x ∧ x ≤ 2*n ∧ ¬ x.Prime ∧
        ∃ u < x.minFac, ∀ m ∈ Icc 2 (n+d), m % x.minFac = u → m ∈ (range n).image f) ∧
      (∀ q ∈ Q, q.Prime ∧ q ≤ 2*n ∧ ∃ y z : ℕ, z.Prime ∧ n < z ∧ z ≤ 2*n ∧
        y ≠ q ∧ y ≤ q+D ∧ q ≤ y+D ∧ y ≡ z [MOD q]) ∧
      P.card ≤ L.card + C.card + Q.card + 7*H.card + 6*(U.card+V.card) + 4 := by
  intro s d D P L H U V
  let A := (range (2*n-4)).filter fun i => f (i+2) ∈ P
  let B := (range (2*n)).filter fun i => s ≤ i ∧ f i ≤ s-d
  let R := (range (2*n)).filter fun i => n ≤ i ∧ f i ≤ n-d
  let E := H ∪ (B ∪ R)
  let X := (E ×ˢ range 6).image fun v => v.1+1-v.2
  let C := A.filter fun i => i+2 < n ∧ f i ≤ 2*n ∧ ¬ (f i).Prime
  let Q := A.filter fun i => (f i).Prime ∧ f i ≤ 2*n ∧
    f (i+1) ≤ f i+D ∧ f i ≤ f (i+1)+D
  have hB : B.card ≤ U.card := small_after inj pos (2*n) s (s-d)
  have hR : R.card ≤ V.card := small_after inj pos (2*n) n (n-d)
  have hE : E.card ≤ H.card+(U.card+V.card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add hB hR)) _)
  have hX : X.card ≤ (H.card+(U.card+V.card))*6 := by
    apply card_image_le.trans
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hE
  have hP : ∀ z ∈ P, n+d < z ∧ z ≤ 2*n ∧ z.Prime := by
    intro z h
    obtain ⟨h,he⟩ := mem_filter.mp h
    exact ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2,he⟩
  have hA : P.card ≤ H.card + A.card + 4 :=
    output_cover inj pos (fun z h => mem_Icc.mpr ⟨by have := hP z h;omega,(hP z h).2.1⟩)
  refine ⟨C.image f,Q.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hi',hu,hc⟩ := mem_filter.mp hi
    have hz := hP _ (mem_filter.mp ha).2
    exact ⟨pos i,hu,hc,activated pos choose hi' hz.1⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hq,hu,h₁,h₂⟩ := mem_filter.mp hi
    have hz := hP _ (mem_filter.mp ha).2
    obtain ⟨p,hp,hd,he⟩ := valid i
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    subst p
    exact ⟨hq,hu,f (i+1),f (i+2),hz.2.2,by omega,hz.2.1,
      fun e => by have := inj e;omega,h₁,h₂,he⟩
  · have hr : 2*n ≤ 3*(s-d) := by unfold s d;omega
    have inc : A ⊆ (L ∪ (C ∪ Q)) ∪ X := by
      intro i hi
      by_cases hx : i ∈ X
      · exact mem_union_right _ hx
      apply mem_union_left
      obtain ⟨hi',hp⟩ := mem_filter.mp hi
      have hlt := mem_range.mp hi'
      have hz := hP _ hp
      have safe (j : ℕ) (hj : i ≤ j+1) (hj' : j ≤ i+4) :
          f j ≤ 2*n ∧ (s ≤ j → s-d < f j) ∧ (n ≤ j → n-d < f j) := by
        have he : j ∉ E := by
          intro he
          exact hx (mem_image.mpr ⟨(j,j+1-i),mem_product.mpr
            ⟨he,mem_range.mpr (by omega)⟩,by dsimp;omega⟩)
        have hjN : j ∈ range (2*n) := mem_range.mpr (by omega)
        refine ⟨le_of_not_gt (fun h => he (mem_union_left _ (mem_filter.mpr ⟨hjN,h⟩))),
          fun h => lt_of_not_ge (fun hh => he (mem_union_right _
            (mem_union_left _ (mem_filter.mpr ⟨hjN,h,hh⟩)))),
          fun h => lt_of_not_ge (fun hh => he (mem_union_right _
            (mem_union_right _ (mem_filter.mpr ⟨hjN,h,hh⟩))))⟩
      have hiN : i+2 < n := by
        by_contra! h
        have h₁ := safe (i+3) (by omega) (by omega)
        have h₂ := safe (i+4) (by omega) (by omega)
        have he := prime_escape inj valid (N:=2*n) (r:=n-d) hz.2.2
          (by unfold d at *;omega)
        change f (i+3) ≤ n-d ∨ 2*n < f (i+3) ∨ f (i+4) ≤ n-d ∨ 2*n < f (i+4) at he
        omega
      have hu := (safe i (by omega) (by omega)).1
      by_cases hq : (f i).Prime
      · by_cases hshort : f (i+1) ≤ f i+D ∧ f i ≤ f (i+1)+D
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hi,hq,hu,hshort⟩))
        have he : i ≤ s := by
          by_contra! hs
          obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
          apply exclude inj valid (j:=j) hr hq hz.2.2 ((Nat.le_add_right n d).trans_lt hz.1)
          intro u hu
          have h := safe (j+u) (by omega) (by omega)
          exact ⟨h.2.1 (by omega),h.1⟩
        exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),he,hq,hu,hp,by omega⟩)
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hiN,hu,hq⟩))
    have hh := (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) hX))
    rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
    omega

theorem absorb {N k P L C Q H U V t : ℝ}
    (hk : 0 < k) (ht : 0 < t) (ht' : 1024*k ≤ t) (ht₂ : t^2 ≤ 8*N)
    (hgap : N + k*L*t ≤ k*P*t)
    (hcount : P ≤ L+C+Q+7*H+6*(U+V)+4)
    (hC : 64*k*C*t ≤ N) (hQ : 64*k*Q*t ≤ N)
    (hU : 64*k*U*t ≤ N) (hV : 64*k*V*t ≤ N) :
    2*N ≤ 28*k*H*t := by
  have h := mul_le_mul_of_nonneg_right hcount (show 0 ≤ k*t by positivity)
  have h' := mul_le_mul_of_nonneg_right ht' ht.le
  rw [←sq] at h'
  have hN : 0 ≤ N := by linarith [sq_nonneg t]
  linarith

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨k,b,hk,hgap⟩ := h₁
  obtain ⟨c,b₂,_,hmiss⟩ := h₂ (64*k) (by omega)
  obtain ⟨b₃,hsat⟩ := h₃ (64*k) (by omega)
  obtain ⟨b₄,hshort⟩ := h₄ (64*k) (by omega)
  obtain ⟨b₅,_,hlog⟩ := OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.log_start (1024*(k:ℝ))
  refine ⟨28*k+2*c,b+b₂+b₃+b₄+b₅+48,?_⟩
  intro n hn
  let f := fun i => a (i+1)
  let s := 3*n/4
  let d := n/16
  let D := Nat.sqrt (Nat.log 2 n)
  let P := (Ioc (n+d) (2*n)).filter Nat.Prime
  let L := (range (n-2)).filter fun i => i ≤ s ∧ (f i).Prime ∧ f i ≤ 2*n ∧
      f (i+2) ∈ P ∧ (f i+D < f (i+1) ∨ f (i+1)+D < f i)
  let H := (range (2*n)).filter fun i => 2*n < f i
  let U := Icc 2 (s-d) \ (range s).image f
  let V := Icc 2 (n-d) \ (range n).image f
  let t := Real.log (2*n+1:ℕ)
  obtain ⟨inj,pos,choose,valid,_⟩ := OMA.R_oeis_a360931_c2_R2_H2_R1.orbit_facts
  have he : 2*n - (((range (2*n)).image f).filter fun x => x ≤ 2*n).card = H.card :=
    (missed_size inj pos (2*n)).2
  change ((2*n:ℕ):ℝ) ≤ ((28*k+2*c:ℕ):ℝ)*
    ((2*n - (((range (2*n)).image f).filter fun x => x ≤ 2*n).card:ℕ):ℝ)*t
  rw [he]
  push_cast
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : 1024*(k:ℝ) < t := hlog (2*n) (by omega)
  have ht : 1 ≤ t := by linarith
  by_cases hh : c*H.card ≤ n
  · obtain ⟨C,Q,hC,hQ,hcount⟩ := window_count inj pos choose valid (by omega : 48 ≤ n)
    have hg : (n:ℝ) + (k:ℝ)*L.card*t ≤ (k:ℝ)*P.card*t := hgap n (by omega)
    have hcount' : (P.card:ℝ) ≤ L.card+(C.card:ℝ)+Q.card+7*H.card+
        6*((U.card:ℝ)+V.card)+4 := by
      exact_mod_cast (show P.card ≤ L.card+C.card+Q.card+7*H.card+6*(U.card+V.card)+4 from hcount)
    have hc := hsat n (by omega) C hC
    have hq := hshort n (by omega) Q hQ
    have hu := hmiss n (by omega) hh s (by unfold s;omega)
    have hv := hmiss n (by omega) hh n le_rfl
    rw [Nat.cast_mul (64:ℕ) k,Nat.cast_ofNat] at hc hq hu hv
    have ht₂ : t^2 ≤ 8*(n:ℝ) := by
      have h := OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1.log_square (2*n)
      rw [Nat.cast_mul (2:ℕ) n,Nat.cast_ofNat] at h
      change t^2 ≤ _ at h
      linarith
    have hb : 2*(n:ℝ) ≤ 28*(k:ℝ)*H.card*t :=
      absorb (by linarith) (by linarith) ht'.le ht₂ hg hcount' hc hq hu hv
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have h : (n:ℝ) ≤ (c:ℝ)*H.card := by exact_mod_cast (lt_of_not_ge hh).le
    calc
      _ ≤ 2*((c:ℝ)*H.card) := by gcongr
      _ = (2*(c:ℝ))*H.card*1 := by ring
      _ ≤ _ := by
        apply mul_le_mul _ ht (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end OMA.R_oeis_a360931_c2_R2_H2_R1_H1_R1_H2_R1
