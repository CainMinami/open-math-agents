import OMAStatements.S_mo_355623_c2

open OMA.S_mo_355623_c2

namespace SiegelCalc

variable {p f : ℕ} [Fact p.Prime] [Fact f.Prime] {D : ℤ}

lemma symbols (hp : p % 4 = 3) (hf : f % 4 = 1)
    {n r v : ℤ} (hs : 4*n = r^2 + (p : ℤ)*v^2)
    {u : ℤ} (hu : legendreSym f n = u)
    (m : ℕ) (hm : n = (m : ℤ)) (ho : Odd m) (hn : (m : ZMod p) ≠ 0) :
    jacobiSym f m = u ∧ jacobiSym ((f : ℤ) * (-(p : ℤ))) m = u := by
  subst n
  have h4 : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hsq : (4 : ZMod p)*m = (r : ZMod p)^2 := by
    have h := congrArg (Int.castRingHom (ZMod p)) hs
    simpa using h
  have hleg : legendreSym p (m : ℤ) = 1 := by
    apply (legendreSym.eq_one_iff p (by simpa using hn : ((m : ℤ) : ZMod p) ≠ 0)).mpr
    push_cast
    refine ⟨(r : ZMod p) / 2, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h4 h4)]
    linear_combination hsq
  have h1 : jacobiSym f m = u := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hf ho, ← jacobiSym.legendreSym.to_jacobiSym, hu]
  refine ⟨h1, ?_⟩
  have hop : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mul_left, h1, ← neg_one_mul (p : ℤ), jacobiSym.mul_left,
    jacobiSym.at_neg_one ho, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ho),
    jacobiSym.quadratic_reciprocity hop ho, pow_mul,
    ZMod.neg_one_pow_div_two_of_three_mod_four hp, ← jacobiSym.legendreSym.to_jacobiSym, hleg,
    mul_one, ← sq, ← pow_mul, mul_comm (m / 2), pow_mul]
  norm_num

omit [Fact p.Prime] in
lemma charFormula (hf : f % 4 = 1) (hd : 4*D = ((f : ℤ)*p)^2 + p)
    (hi : ¬ IsSquare (-(p : ZMod f))) (k : ℤ) :
    ((k : ZMod f)^2 + D ≠ 0) ∧
    chi f D (-k) 1 = legendreSym f (4*k^2+p) ∧ (chi f D (-k) 1)^2 = 1 := by
  have h : 4*(D : ZMod f) = p := by
    simpa using congrArg (Int.castRingHom (ZMod f)) hd
  have hn : (k : ZMod f)^2 + D ≠ 0 := by
    intro he
    apply hi
    refine ⟨2*(k : ZMod f), ?_⟩
    linear_combination h - 4*he
  have h2 : (2 : ZMod f) ≠ 0 := by
    have hf' : 1 < f := (Fact.out : f.Prime).one_lt
    have hh : ¬ f ∣ 2 := fun hh => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 f).mp hh
  refine ⟨hn, ?_⟩
  simp only [chi, neg_sq, one_pow, mul_one]
  refine ⟨?_, quadraticChar_sq_one hn⟩
  unfold legendreSym
  push_cast
  rw [show (4 : ZMod f)*k^2+p = 2^2*((k : ZMod f)^2+D) by linear_combination -h,
    map_mul, quadraticChar_sq_one' h2, one_mul]

variable {K : Type} [Field K] {w : K}

omit [Fact p.Prime] [Fact f.Prime] in
lemma coords (hw : w^2 = (f : K)*p*w - D)
    (hb : ∀ a b c d : ℤ, (a : K) + b*w = c + d*w → a = c ∧ b = d)
    (a b c d k : ℤ)
    (he : (a + b * (f : K) * w) * (w-k) = (c + d * (f : K) * w) * f) :
    -a*k-b*f*D = c*f ∧ a+b*f*((f : ℤ)*p-k) = d*f*f := by
  apply hb
  push_cast
  linear_combination he - b*(f : K)*hw

lemma finiteValue (hp : p % 4 = 3) (hf : f % 4 = 1)
    (hd : 4*D = ((f : ℤ)*p)^2 + p) (hw : w^2 = (f : K)*p*w - D)
    (hb : ∀ a b c d : ℤ, (a : K) + b*w = c + d*w → a = c ∧ b = d)
    (k : ℤ) (hn : (k : ZMod f)^2 + D ≠ 0) :
    Value p f w f (w-k) (chi f D (-k) 1) := by
  let T : ℤ := (f : ℤ)*p
  change 4*D = T^2 + p at hd
  constructor
  · have hfp : (f : ZMod p) ≠ 0 := by
      intro he
      have hpf := (ZMod.natCast_eq_zero_iff f p).mp he
      have heq := ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
        (Fact.out : f.Prime)).mp hpf)
      omega
    have h2p : (2 : ZMod p) ≠ 0 := by
      have h : ¬ p ∣ 2 := fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
    have h2f : (2 : ZMod f) ≠ 0 := by
      have hf' := (Fact.out : f.Prime).one_lt
      have h : ¬ f ∣ 2 := fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 f).mp h
    /- Use the multiplier r-T+2w. Its norm is r²+p. Choosing either
       sign of f in r gives even r, and at least one avoids p. -/
    obtain ⟨d,ho,hr⟩ : ∃ d : ℤ, Odd d ∧
        (d : ZMod p)*f+2*k ≠ 0 := by
      by_cases h : (f : ZMod p)+2*k = 0
      · refine ⟨-1, ⟨-1, by decide⟩, ?_⟩
        push_cast
        intro h'
        apply mul_ne_zero h2p hfp
        linear_combination h - h'
      · exact ⟨1, ⟨0, by decide⟩, by simpa using h⟩
    let r : ℤ := d*f+2*k-T
    let n : ℤ := r^2+p
    have hnn : 0 ≤ n := by dsimp [n]; positivity
    have hodd : Odd n := by
      have hfo : Odd (f : ℤ) := by exact_mod_cast (Nat.odd_iff.mpr (by omega) : Odd f)
      have hpo : Odd (p : ℤ) := by exact_mod_cast (Nat.odd_iff.mpr (by omega) : Odd p)
      have hre : Even r := by
        dsimp [r,T]
        exact ((ho.mul hfo).add_even (even_two_mul k)).sub_odd (hfo.mul hpo)
      exact (hre.pow_of_ne_zero (by decide : 2 ≠ 0)).add_odd hpo
    refine ⟨n.toNat, ?_, ?_, ?_⟩
    · rw [← Int.odd_coe_nat, Int.toNat_of_nonneg hnn]
      exact hodd
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      simpa [n,r,T] using pow_ne_zero 2 hr
    rw [Int.toNat_of_nonneg hnn]
    let A := r-T
    refine ⟨?_, (f : ℤ)*A, 2, -A*k-2*D, d, ?_, ?_⟩
    · have hD : (4 : ZMod f)*D = p := by
        simpa [T] using congrArg (Int.castRingHom (ZMod f)) hd
      have hm : (n : ZMod f) = 2^2*((k : ZMod f)^2+D) := by
        simp [n,r,T]
        linear_combination -hD
      rw [hm]
      exact mul_ne_zero (pow_ne_zero 2 h2f) hn
    · dsimp [A,r,T]
      push_cast
      linear_combination 2*(f : K)*hw
    · dsimp [n,A,r]
      linear_combination -hd
  rintro n ⟨hnz,a,b,c,d,he,rfl⟩
  obtain ⟨hx,hy⟩ := coords hw hb a b c d k he
  /- For any integral representative the first column is f(A+bw).
     The second column forces A ≡ bk mod f, so the index reduces
     to b² times the norm of w-k. -/
  let A := d*(f : ℤ)-b*(T-k)
  have ha : a = f*A := by
    dsimp [A,T]
    linear_combination hy
  have hc : c = -A*k-b*D := by
    apply mul_left_cancel₀ (show (f : ℤ) ≠ 0 by exact_mod_cast (Fact.out : f.Prime).ne_zero)
    linear_combination -hx - k*ha
  have hnorm : a*d-b*c = A^2+T*A*b+D*b^2 := by
    rw [ha,hc]
    dsimp [A]
    ring
  have hmod : ((a*d-b*c : ℤ) : ZMod f) = ((k : ZMod f)^2+D)*b^2 := by
    rw [hnorm]
    simp [A,T]
    ring
  have hb0 : (b : ZMod f) ≠ 0 := by
    intro h
    apply hnz
    rw [hmod,h]
    ring
  have hval : legendreSym f (a*d-b*c) = chi f D (-k) 1 := by
    unfold legendreSym chi
    rw [hmod, map_mul, quadraticChar_sq_one' hb0]
    simp
  refine ⟨hval, symbols hp hf (r := 2*A+T*b) (v := b) ?_ hval⟩
  rw [hnorm]
  linear_combination b^2*hd

lemma infinityValue (hp : p % 4 = 3) (hf : f % 4 = 1)
    (hd : 4*D = ((f : ℤ)*p)^2 + p) (hw : w^2 = (f : K)*p*w - D)
    (hb : ∀ a b c d : ℤ, (a : K) + b*w = c + d*w → a = c ∧ b = d) :
    Value p f w 1 (f*w) (chi f D 1 0) := by
  constructor
  · exact ⟨1,by decide,by simp,by simp,1,0,0,1,by simp,by simp⟩
  rintro n ⟨hnz,a,b,c,d,he,rfl⟩
  have h : -b*f*f*D = c ∧ a*f+b*f*f*((f : ℤ)*p) = d*f := by
    apply hb
    push_cast
    linear_combination he - b*(f : K)^2*hw
  have hc := h.1.symm
  have hd' : d = a+b*f*((f : ℤ)*p) := by
    apply mul_left_cancel₀ (show (f : ℤ) ≠ 0 by exact_mod_cast (Fact.out : f.Prime).ne_zero)
    linear_combination -h.2
  have hmod : ((a*d-b*c : ℤ) : ZMod f) = (a : ZMod f)^2 := by
    simp [hc,hd',pow_two]
  have ha0 : (a : ZMod f) ≠ 0 := by
    intro h0
    apply hnz
    simp [hmod,h0]
  have hval : legendreSym f (a*d-b*c) = chi f D 1 0 := by
    unfold legendreSym chi
    rw [hmod,quadraticChar_sq_one' ha0]
    simp
  refine ⟨hval, symbols hp hf (r := 2*a+((f : ℤ)*p)*(b*f)) (v := b*f) ?_ hval⟩
  rw [hc,hd']
  linear_combination (b*(f : ℤ))^2*hd

end SiegelCalc

open SiegelCalc

theorem OMA.solution : type_of% @OMA.S_mo_355623_c2.main := by
  intro K _ _ p f _ _ w D hp hf _ _ hi hd hw hb _
  refine ⟨?_, ?_, ?_, infinityValue hp hf hd hw hb, ?_, ?_⟩
  · intro a b t ht
    unfold chi
    rw [show (t*a)^2+D*(t*b)^2 = t^2*(a^2+D*b^2) by ring,
      map_mul, quadraticChar_sq_one' ht, one_mul]
  · intro a b c d
    unfold chi
    rw [← map_mul]
    congr 1
    ring
  · intro k
    obtain ⟨hn,hs⟩ := charFormula hf hd hi k
    exact ⟨finiteValue hp hf hd hw hb k hn, hs⟩
  · simp [chi]
  · have hh : ¬ IsSquare (p : ZMod f) := by
      intro h
      apply hi
      simpa using (ZMod.exists_sq_eq_neg_one_iff.mpr (show f % 4 ≠ 3 by omega)).mul h
    have h0 := (charFormula hf hd hi 0).2.1
    simpa using h0.trans ((legendreSym.eq_neg_one_iff f).mpr (by simpa using hh))
