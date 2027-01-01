import OMAStatements.S_oeis_a048270

/-! Prime powers in chained Pythagorean triples for OEIS A048270.
Use the classical parametrization of Dubner and Forbes (2001).
The chain formulation is also in @perturbedmuffin's R1 proposal #305168.
Here all three residues have order 210 modulo 211, giving a sparse
error term when replacing primes with arbitrary prime powers. -/
-- Credit: @kumagi
namespace OMA.R_oeis_a048270_R2
open Finset
open scoped Classical

/-- A lower bound for the first two prime powers. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let f := fun p : ℕ => (p^2+1)/2
    let A := (range (2^(11*k)+1)).filter fun p =>
      p%422 = 17 ∧ IsPrimePow p ∧ IsPrimePow (f p)
    2^(8*k) ≤ A.card

/-- On arbitrarily large scales at least a fraction 2^(-2k)
of these starts survive the second iteration. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let f := fun p : ℕ => (p^2+1)/2
    let A := (range (2^(11*k)+1)).filter fun p =>
      p%422 = 17 ∧ IsPrimePow p ∧ IsPrimePow (f p)
    A.card ≤ 2^(2*k) * (A.filter fun p => IsPrimePow (f (f p))).card

lemma large_exp {a e : ℕ} (he : 2 ≤ e)
    (hr : a^e % 211 = 17 ∨ a^e % 211 = 145 ∨ a^e % 211 = 174) :
    11 ≤ e := by
  have small : ∀ u : Fin 211, ∀ j : Fin 11, 2 ≤ j.val →
      u.val^j.val % 211 ≠ 17 ∧ u.val^j.val % 211 ≠ 145 ∧ u.val^j.val % 211 ≠ 174 := by
    decide +kernel
  by_contra! h
  have bad := small ⟨a%211, Nat.mod_lt _ (by decide)⟩ ⟨e,h⟩ he
  rw [Nat.pow_mod] at hr
  exact hr.elim bad.1 (fun h => h.elim bad.2.1 bad.2.2)

lemma sparse {x k : ℕ} (hx : x ≤ 2^(44*k)) (h : IsPrimePow x)
    (hr : x%211 = 17 ∨ x%211 = 145 ∨ x%211 = 174) (hn : ¬ x.Prime) :
    x ∈ (range (2^(4*k)+1) ×ˢ range (44*k+1)).image (fun z => z.1^z.2) := by
  obtain ⟨a,e,ha,he,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have he1 : e ≠ 1 := by rintro rfl; simp [ha] at hn
  have hl := large_exp (by omega : 2 ≤ e) hr
  have hu : e ≤ 44*k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left ha.two_le e).trans hx)
  have hb : a ≤ 2^(4*k) := by
    by_contra! hg
    have hh : (2^(4*k))^11 < a^11 := Nat.pow_lt_pow_left hg (by decide)
    rw [← pow_mul, show 4*k*11 = 44*k by omega] at hh
    exact hh.not_ge ((Nat.pow_le_pow_right ha.pos hl).trans hx)
  exact mem_image.mpr ⟨(a,e),mem_product.mpr ⟨mem_range.mpr (by simpa using hb),
    mem_range.mpr (by simpa using hu)⟩,rfl⟩

lemma next_data (p : ℕ) (ho : p%2 = 1) :
    2*((p^2+1)/2) = p^2+1 ∧ ((p^2+1)/2)%2 = 1 ∧
    (p^2+1)/2 ≤ p^2 := by
  have hh : p^2%4 = 1 := by
    rcases show p%4 = 1 ∨ p%4 = 3 by omega with he|he <;> rw [Nat.pow_mod,he]
  omega

lemma residues {p : ℕ} (hp : p%422 = 17) :
    let f := fun z : ℕ => (z^2+1)/2
    p%211 = 17 ∧ f p%211 = 145 ∧ f (f p)%211 = 174 := by
  intro f
  have h := next_data p (by omega)
  have h' := next_data (f p) h.2.1
  have h1 : p%211 = 17 := by omega
  have h2 : p^2%211 = 78 := by rw [Nat.pow_mod,h1]
  have h3 : f p%211 = 145 := by unfold f; omega
  have h4 : (f p)^2%211 = 136 := by rw [Nat.pow_mod,h3]
  exact ⟨h1,h3,by change ((f p)^2+1)/2%211 = 174; omega⟩

lemma next_injective : Function.Injective (fun p : ℕ => (p^2+1)/2) := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro p
  by_cases h : p = 0
  · subst p; decide
  rw [show (p+1)^2+1 = p^2+1+2*p+1 by ring]
  omega

lemma bad_count (k : ℕ) (A : Finset ℕ) (g : ℕ → ℕ) (hg : Function.Injective g)
    (h : ∀ p ∈ A, g p ≤ 2^(44*k) ∧ IsPrimePow (g p) ∧
      (g p%211 = 17 ∨ g p%211 = 145 ∨ g p%211 = 174)) :
    (A.filter fun p => ¬ (g p).Prime).card ≤ (2^(4*k)+1)*(44*k+1) := by
  rw [← card_image_of_injective _ hg]
  let T := range (2^(4*k)+1) ×ˢ range (44*k+1)
  apply le_trans _ (show (T.image fun z => z.1^z.2).card ≤ (2^(4*k)+1)*(44*k+1) by
    simpa [T] using (card_image_le (s := T) (f := fun z => z.1^z.2)))
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hn⟩ := mem_filter.mp hp
  obtain ⟨hu,hw,hr⟩ := h p ha
  exact sparse hu hw hr hn

lemma error_bound (k : ℕ) (hk : 12 ≤ k) :
    k + 3*((2^(4*k)+1)*(44*k+1)) < 2^(6*k) := by
  have h : 300*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have h' : 300*(k+1) ≤ 2^(2*k) := h.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hm := Nat.mul_le_mul_left (2^(4*k)) h'
  have hl : 1 ≤ (2:ℕ)^(4*k) := Nat.one_le_pow _ _ (by decide)
  rw [show 6*k = 4*k + 2*k by omega,pow_add]
  nlinarith [Nat.mul_le_mul_right k hl]

lemma triangle (p : ℕ) (hp : 2 ≤ p) (ho : p%2 = 1) :
    let q := (p^2+1)/2
    0 < q-1 ∧ p^2+(q-1)^2 = q^2 := by
  intro q
  have h : 2*q = p^2+1 := (next_data p ho).1
  have hq : 2 ≤ q := by nlinarith
  refine ⟨by omega,?_⟩
  have he := Nat.sub_add_cancel (show 1 ≤ q by omega)
  nlinarith

/-- No fixed finite sieve can exclude the chosen progression.
Take m to be the product of the sieving primes other than 211.
The three residues at 211 are already nonzero. -/
lemma local_survival (m L : ℕ) (hm : ¬ 211 ∣ m) :
    ∃ p : ℕ, L < p ∧ p%422 = 17 ∧
      let f := fun x : ℕ => (x^2+1)/2
      ∀ r : ℕ, r.Prime → r ∣ m → ¬ r ∣ p * f p * f (f p) := by
  have : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have h : (m : ZMod 211) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hm
  have he : m^210 ≡ 1 [MOD 211] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one h
  let p := 1 + (16+422*L)*m^210
  have hp : p%422 = 17 := by
    have eq : 16*m^210 ≡ 16*1 [MOD 422] := by
      exact (he.mul_left' 16).of_dvd (by decide)
    unfold Nat.ModEq at eq
    unfold p
    rw [add_mul,show 422*L*m^210 = 422*(L*m^210) by ring]
    omega
  have hpos : 0 < m := Nat.pos_of_ne_zero fun hz => hm (by rw [hz]; exact dvd_zero _)
  have ht := Nat.mul_le_mul_left (16+422*L) (Nat.one_le_pow 210 m hpos)
  refine ⟨p,by unfold p; omega,hp,?_⟩
  intro f r hr hd
  have ep : p ≡ 1 [MOD 2*r] := by
    have hdiv : 2*r ∣ (16+422*L)*m^210 :=
      Nat.mul_dvd_mul (by omega) (hd.trans (dvd_pow_self m (by decide)))
    exact (Nat.modEq_iff_dvd' (by unfold p; omega : 1 ≤ p)).mpr
      (by simpa [p] using hdiv) |>.symm
  have hc : ∀ z : ℕ, z ≡ 1 [MOD 2*r] → f z ≡ 1 [MOD r] := by
    intro z hz
    have ho : z%2 = 1 := (hz.of_dvd (dvd_mul_right 2 r))
    apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
    rw [show 2*f z = z^2+1 from (next_data z ho).1]
    simpa using (hz.pow 2).add_right 1
  have hq := hc p ep
  have hp' := ep.of_dvd (dvd_mul_left r 2)
  have hrs : f (f p) ≡ 1 [MOD r] := by
    by_cases h2 : r = 2
    · subst r
      exact (next_data (f p) (next_data p (by omega)).2.1).2.1
    have ho := (next_data p (by omega)).2.1
    apply Nat.ModEq.cancel_left_of_coprime (c := 2) (hr.coprime_iff_not_dvd.mpr
      (fun heq => h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp heq)))
    rw [show 2*f (f p) = (f p)^2+1 from (next_data _ ho).1]
    simpa using (hq.pow 2).add_right 1
  have hprod := (hp'.mul hq).mul hrs
  rw [one_mul,one_mul] at hprod
  intro hb
  have hh : p*f p*f (f p)%r = 1%r := hprod
  rw [Nat.mod_eq_zero_of_dvd hb,Nat.mod_eq_of_lt hr.one_lt] at hh
  omega

lemma clean (k : ℕ) (hk : 12 ≤ k) :
    let f := fun p : ℕ => (p^2+1)/2
    let A := (range (2^(11*k)+1)).filter fun p =>
      p%422 = 17 ∧ IsPrimePow p ∧ IsPrimePow (f p)
    let T := A.filter fun p => IsPrimePow (f (f p))
    2^(6*k) ≤ T.card →
    k < (T.filter fun p => p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime).card := by
  intro f A T ht
  let E := (2^(4*k)+1)*(44*k+1)
  have bounds (p : ℕ) (h : p ∈ T) :
      p ≤ 2^(44*k) ∧ f p ≤ 2^(44*k) ∧ f (f p) ≤ 2^(44*k) := by
    obtain ⟨hr,hs,_⟩ := mem_filter.mp (mem_filter.mp h).1
    have h1 : p ≤ 2^(11*k) := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have ha := next_data p (by omega)
    have hb := next_data (f p) ha.2.1
    have h2 : f p ≤ 2^(22*k) := by
      have hle := ha.2.2.trans (Nat.pow_le_pow_left h1 2)
      rw [← pow_mul,show 11*k*2 = 22*k by omega] at hle
      exact hle
    have h3 := hb.2.2.trans (Nat.pow_le_pow_left h2 2)
    rw [← pow_mul,show 22*k*2 = 44*k by omega] at h3
    exact ⟨h1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      h2.trans (Nat.pow_le_pow_right (by decide) (by omega)),h3⟩
  let B := fun g : ℕ → ℕ => T.filter fun p => ¬(g p).Prime
  have b1 : (B id).card ≤ E := by
    apply bad_count k T id Function.injective_id
    intro p hp
    obtain ⟨hs,hh,_⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
    exact ⟨(bounds p hp).1,hh,Or.inl (residues hs).1⟩
  have b2 : (B f).card ≤ E := by
    apply bad_count k T f next_injective
    intro p hp
    obtain ⟨hs,_,hh⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
    exact ⟨(bounds p hp).2.1,hh,Or.inr (Or.inl (residues hs).2.1)⟩
  have b3 : (B (f ∘ f)).card ≤ E := by
    apply bad_count k T (f ∘ f) (next_injective.comp next_injective)
    intro p hp
    have hs := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact ⟨(bounds p hp).2.2,(mem_filter.mp hp).2,Or.inr (Or.inr (residues hs).2.2)⟩
  let G := T.filter fun p => p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime
  have sub : T ⊆ G ∪ (B id ∪ B f ∪ B (f ∘ f)) := by
    intro p hp
    simp only [G,B,mem_union,mem_filter,Function.comp_apply,id_eq,hp,true_and]
    tauto
  have hsize : T.card ≤ G.card + ((B id).card + (B f).card + (B (f ∘ f)).card) :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have herr : k + 3*E < 2^(6*k) := error_bound k hk
  change k < G.card
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048270.main := by
  rintro ⟨K,h⟩ h2 hf
  let W := hf.toFinset.image Prod.fst
  obtain ⟨k,hk,hb⟩ := h2 (12+K+W.card)
  let f := fun p : ℕ => (p^2+1)/2
  let A := (range (2^(11*k)+1)).filter fun p =>
    p%422 = 17 ∧ IsPrimePow p ∧ IsPrimePow (f p)
  let T := A.filter fun p => IsPrimePow (f (f p))
  have ht : 2^(6*k) ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(2*k))
    rw [← pow_add,show 2*k+6*k = 8*k by omega]
    exact (h k (by omega)).trans hb
  have many := clean k (by omega) ht
  have sub : (T.filter fun p => p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime) ⊆ W := by
    intro p hp
    obtain ⟨hm,hp,hq,hr⟩ := mem_filter.mp hp
    have hs : p%422 = 17 := (mem_filter.mp (mem_filter.mp hm).1).2.1
    have ho : p%2 = 1 := by omega
    obtain ⟨hb,he⟩ := triangle p hp.two_le ho
    obtain ⟨hc,he'⟩ := triangle (f p) hq.two_le (next_data p ho).2.1
    refine mem_image.mpr ⟨(p,f p-1,f p,f (f p)-1,f (f p)),?_,rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hp,hq,hr,hb,hc,he,he'⟩
  exact (not_lt_of_ge (by omega : W.card ≤ k)) (many.trans_le (card_le_card sub))

end OMA.R_oeis_a048270_R2
