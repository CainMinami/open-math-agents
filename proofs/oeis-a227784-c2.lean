import OMAStatements.S_oeis_a227784_c2
open Finset
open scoped Pointwise
open OMA.S_oeis_a227784_c2

private def FourRep (n k : ℕ) := ∃ x : Fin k → ZMod n, ∑ i, (x i)^4 = -1

private lemma extendFourRep {n k l : ℕ} (h : FourRep n k) (hl : k ≤ l) : FourRep n l := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨Fin.cons 0 x, ?_⟩
    simp [Fin.sum_univ_succ, hx]

private lemma sqCard {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (hz : 0 ∈ s) :
    #s + 1 ≤ 2 * #(s.image fun x => x^2) := by
  classical
  let f := fun x : ZMod p => x^2
  let g := Function.invFun f
  let t := (s.image f).image g
  have hg (x : ZMod p) (hx : x ∈ s) : g (f x) ∈ t ∧ (g (f x))^2 = x^2 :=
    ⟨mem_image_of_mem _ (mem_image_of_mem _ hx), Function.invFun_eq ⟨x,rfl⟩⟩
  have sub : s ⊆ t ∪ -t := by
    intro x hx
    obtain ⟨hm,he⟩ := hg x hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e
    · exact mem_union_left _ (e ▸ hm : x ∈ t)
    · exact mem_union_right _ (mem_neg.mpr ⟨_,hm,by rw [e, neg_neg]⟩)
  obtain ⟨hm,he⟩ := hg 0 hz
  have z : 0 ∈ t := by
    have e : g (f 0) = 0 := by simpa using he
    rwa [← e]
  have hi := card_pos.mpr (show (t ∩ -t).Nonempty from ⟨0, by simp [z]⟩)
  have hu := card_union_add_card_inter t (-t)
  rw [card_neg] at hu
  have hc : #t ≤ #(s.image f) := card_image_le
  change #s + 1 ≤ 2 * #(s.image f)
  have := card_le_card sub
  omega

private lemma primeFourRep {p : ℕ} (hp : p.Prime) : FourRep p 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let s := (univ : Finset (ZMod p)).image fun x => x^2
  let t := s.image fun x => x^2
  have hs : 0 ∈ s := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have ht : t.Nonempty := ⟨_, mem_image_of_mem _ hs⟩
  have h1 : p + 1 ≤ 2 * #s := by
    simpa [ZMod.card, s] using sqCard (univ : Finset (ZMod p)) (mem_univ 0)
  have h2 : #s + 1 ≤ 2 * #t := sqCard s hs
  have h3 := ZMod.cauchy_davenport hp ht ht
  have h4 := ZMod.cauchy_davenport hp (ht.add ht) (ht.add ht)
  have hall : t + t + (t + t) = univ := eq_univ_of_card _ (by
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]
    simp only [min_def] at h3 h4
    have := hp.two_le
    split_ifs at h3 h4 <;> omega
    )
  have h : (-1 : ZMod p) ∈ t + t + (t + t) := hall.symm ▸ mem_univ _
  have get (y) (hy : y ∈ t) : ∃ x : ZMod p, x^4 = y := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact ⟨x, by ring⟩
  obtain ⟨u,hu,v,hv,e⟩ := mem_add.mp h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp hv
  obtain ⟨w,rfl⟩ := get a ha
  obtain ⟨x,rfl⟩ := get b hb
  obtain ⟨y,rfl⟩ := get c hc
  obtain ⟨z,rfl⟩ := get d hd
  exact ⟨![w,x,y,z], by simp [Fin.sum_univ_succ, add_assoc] at e ⊢; exact e⟩

private lemma oddFourRep {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (k : ℕ) :
    FourRep (p^k) 4 := by
  let : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    have hh := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (show ¬p ∣ 2 from fun h => hne (by have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hp.two_le; omega))
    simpa using hh
  have hf : (4 : ZMod p) ≠ 0 := by convert mul_ne_zero ht ht using 1; norm_num
  let t : ℤ := ((4 : ZMod p)⁻¹).val
  have hd : (p : ℤ) ∣ 1 - 4*t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp [t, mul_inv_cancel₀ hf]
  obtain ⟨b,hb⟩ := hd
  have lift (m : ℕ) : ∃ x : Fin 4 → ℤ, (p : ℤ)^(m+1) ∣ (∑ i, (x i)^4) + 1 := by
    induction m with
    | zero =>
      obtain ⟨x,hx⟩ := primeFourRep hp
      refine ⟨fun i => (x i).val, ?_⟩
      rw [pow_one]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simp [hx]
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih
      let E := (∑ i, (x i)^4) + 1
      have hdv : (p : ℤ) ∣ E := dvd_trans (dvd_pow_self _ (by omega : m+1 ≠ 0)) hx
      refine ⟨fun i => (1+t*E)*x i, ?_⟩
      simp only [mul_pow, ← mul_sum]
      have he : (∑ i, (x i)^4) = E - 1 := by unfold E; ring
      rw [he, pow_succ (p : ℤ) (m+1)]
      let Q := 4*t - 6*t^2 + (6*t^2-4*t^3)*E + (4*t^3-t^4)*E^2 + t^4*E^3
      have eq : (1+t*E)^4*(E-1)+1 = E*((1-4*t)+E*Q) := by unfold Q; ring
      rw [eq,hb]
      exact mul_dvd_mul hx (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdv _))
  obtain ⟨x,hx⟩ := lift k
  refine ⟨fun i => (x i : ZMod (p^k)), ?_⟩
  have hh : ((p^k : ℕ) : ℤ) ∣ (∑ i, (x i)^4) + 1 := by
    rw [Nat.cast_pow]
    exact dvd_trans (pow_dvd_pow _ (by omega : k ≤ k+1)) hx
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
  push_cast at e
  exact eq_neg_of_add_eq_zero_left e

private lemma twoLift (m : ℕ) : ∃ a q : ℤ,
    (1+2*a)^4+15 = 16*2^m*q := by
  induction m with
  | zero => exact ⟨0,1,by norm_num⟩
  | succ m ih =>
    obtain ⟨a,q,h⟩ := ih
    let d : ℤ := 2^m
    let x := 1+2*a
    refine ⟨a+2*d*q, q*(1+3*a+6*a^2+4*a^3) + 3*x^2*d*q^2 +
      8*x*d^2*q^3 + 8*d^3*q^4, ?_⟩
    rw [pow_succ]
    unfold x d
    linear_combination h

private lemma twoFourRep (m : ℕ) : FourRep (2^(m+4)) 15 := by
  obtain ⟨a,q,h⟩ := twoLift m
  have hd : ((2^(m+4) : ℕ) : ℤ) ∣ (1+2*a)^4+15 := by
    refine ⟨q, ?_⟩
    rw [h]
    push_cast
    ring
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at he
  refine ⟨Fin.cons (1+2*(a : ZMod (2^(m+4)))) (fun _ : Fin 14 => 1), ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_pow, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  linear_combination he

private lemma ones {n k : ℕ} (hd : n ∣ k+1) : FourRep n k := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  exact ⟨fun _ => 1, by simpa using eq_neg_of_add_eq_zero_left h⟩

private lemma allFourRep (n k : ℕ) (hn : 0 < n) (hk : 4 ≤ k)
    (h8 : 8 ∣ n → 7 ≤ k) (h16 : 16 ∣ n → 15 ≤ k) : FourRep n k := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p m hp =>
    by_cases e : p = 2
    · subst p
      by_cases hm : 4 ≤ m
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [Nat.add_comm 4 r] at h16 ⊢
        exact extendFourRep (twoFourRep r) (h16 (pow_dvd_pow 2 (by omega : 4 ≤ r+4)))
      by_cases he : m = 3
      · subst m
        exact extendFourRep (ones (n := 2^3) (k := 7) (by decide)) (h8 (by decide))
      exact extendFourRep (ones (n := 2^m) (k := 3)
        (pow_dvd_pow 2 (by omega : m ≤ 2))) (by omega)
    exact extendFourRep (oddFourRep hp e m) hk
  | coprime a b ha hb hc ia ib =>
    obtain ⟨x,hx⟩ := ia (by omega) (fun h => h8 (dvd_mul_of_dvd_left h _))
      (fun h => h16 (dvd_mul_of_dvd_left h _))
    obtain ⟨y,hy⟩ := ib (by omega) (fun h => h8 (dvd_mul_of_dvd_right h _))
      (fun h => h16 (dvd_mul_of_dvd_right h _))
    let f := ZMod.chineseRemainder hc
    refine ⟨fun i => f.symm (x i,y i), f.injective ?_⟩
    simp only [map_sum, map_pow, RingEquiv.apply_symm_apply, map_neg, map_one]
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, hx, hy]

private lemma lowerBound {n d : ℕ} [NeZero d] (hd : d ∣ n)
    (small : ∀ x : ZMod d, (x^4).val ≤ 1) {k : ℕ} (h : FourRep n k) :
    d ≤ k+1 := by
  obtain ⟨x,hx⟩ := h
  let f := ZMod.castHom hd (ZMod d)
  have he := congrArg f hx
  simp only [map_sum, map_pow, map_neg, map_one] at he
  have hv : d ∣ (∑ i, ((f (x i))^4).val)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [he]
  have hs := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => small (f (x i)))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  exact (Nat.le_of_dvd (by omega) hv).trans (Nat.add_le_add_right hs _)

theorem OMA.solution : type_of% @OMA.S_oeis_a227784_c2.main := by
  intro n hn
  have bounds (k : ℕ) (h : FourRep n k) : a n ≤ k ∧ FourRep n (a n) :=
    ⟨Nat.sInf_le (s := {l | FourRep n l}) h, Nat.sInf_mem (s := {l | FourRep n l}) ⟨k,h⟩⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h j => ?_⟩
  · obtain ⟨hu,hr⟩ := bounds 15 (allFourRep n 15 hn (by decide) (by simp) (by simp))
    have := lowerBound (d := 16) (by omega : 16 ∣ n) (by decide) hr
    omega
  · obtain ⟨hu,hr⟩ := bounds 7 (allFourRep n 7 hn (by decide) (by simp) (by omega))
    have := lowerBound (d := 8) (by omega : 8 ∣ n) (by decide) hr
    omega
  · exact (bounds 4 (allFourRep n 4 hn (by decide) (by omega) (by omega))).1
