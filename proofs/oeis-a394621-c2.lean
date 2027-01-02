import OMAStatements.S_oeis_a394621_c2
import Mathlib

/-!
Pass to natural squares and use the two-square criterion. Parity forces the
first prime to be two for odd terms. Even terms other than four are two
modulo four, and the even outputs of the index map have unique preimages.
-/

open OMA.S_oeis_a394621_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a394621_c2.main := by
  have rep (k : ℕ) : IsTerm k ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k = p + q ∧
      ∃ x y : ℕ, k = x^2 + y^2 + p^2 := by
    constructor
    · rintro ⟨p,q,hp,hq,e,x,y,h⟩
      refine ⟨p,q,hp,hq,e,x.natAbs,y.natAbs,?_⟩
      have ha (z : ℤ) : (z.natAbs : ℤ)^2 = z^2 :=
        Int.natAbs_eq_iff_sq_eq.mp (Int.natAbs_natCast _)
      rw [← ha x, ← ha y] at h
      exact_mod_cast h
    · rintro ⟨p,q,hp,hq,e,x,y,h⟩
      exact ⟨p,q,hp,hq,e,x,y,by exact_mod_cast h⟩
  have sq (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x % 4 <;> decide
  have oddcase (k : ℕ) (hk : Odd k) :
      (IsTerm k ↔ InA079739 (k - 2)) ∧
      (IsTerm k ↔ (k - 2).Prime ∧ InA001481 (k - 4)) ∧
      (IsTerm k ↔ k % 4 = 1 ∧ (k - 2).Prime ∧ EvenExponents (k - 4)) := by
    rw [Nat.odd_iff] at hk
    have mid : IsTerm k ↔ (k - 2).Prime ∧ InA001481 (k - 4) := by
      rw [rep]
      constructor
      · rintro ⟨p,q,hp,hq,e,x,y,h⟩
        have ep : p = 2 := by
          by_contra hn
          have eq : q = 2 := by
            have := hp.eq_two_or_odd.resolve_left hn
            have := hq.eq_two_or_odd
            omega
          have hl : 3 ≤ p := by have := hp.two_le; omega
          nlinarith
        subst p
        rw [show k - 2 = q by omega]
        exact ⟨hq,x,y,by norm_num at h; omega⟩
      · rintro ⟨hp,x,y,h⟩
        have := hp.two_le
        exact ⟨2,k-2,Nat.prime_two,hp,by omega,x,y,by norm_num; omega⟩
    refine ⟨mid.trans ?_,mid,mid.trans ?_⟩
    · constructor <;> rintro ⟨hp,x,y,h⟩ <;> have := hp.two_le <;> exact ⟨hp,x,y,by omega⟩
    · unfold EvenExponents
      rw [← Nat.eq_sq_add_sq_iff]
      refine ⟨fun ⟨hp,h⟩ => ⟨?_,hp,h⟩, fun h => h.2⟩
      obtain ⟨x,y,h⟩ := h
      have := hp.two_le
      have := sq x
      have := sq y
      omega
  have four : IsTerm 4 := (rep 4).mpr ⟨2,2,Nat.prime_two,Nat.prime_two,rfl,0,0,rfl⟩
  have build (n : ℕ) (ht : IndexTest n) : IsTerm (2*n+4) := by
    obtain ⟨p,hp,pr,qr,h⟩ := ht
    have hl := Nat.le_sqrt'.mp (Finset.mem_Icc.mp hp).2
    obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_iff.mpr h
    have : p ≤ 2*n+4 := by nlinarith
    exact (rep _).mpr ⟨p,_,pr,qr,by omega,x,y,by omega⟩
  have classify (k : ℕ) (hk : Even k) (ht : IsTerm k) :
      k = 4 ∨ ∃ n, Odd n ∧ k = 2*n+4 ∧ IndexTest n := by
    rw [Nat.even_iff] at hk
    obtain ⟨p,q,hp,hq,e,x,y,h⟩ := (rep k).mp ht
    rcases hp.eq_two_or_odd with ep | ep
    · have := hq.eq_two_or_odd
      left
      omega
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hl : p^2 ≤ k := by omega
    have hp4 : p^2 % 4 = 1 := by
      have hh : p^2 % 2 = 1 := by rw [Nat.pow_mod, ep]
      have := sq p
      omega
    have hk4 : k % 4 = 2 := by
      have := sq x
      have := sq y
      omega
    have : 9 ≤ k := by nlinarith
    let n := (k-4)/2
    have en : k = 2*n+4 := by unfold n; omega
    right
    refine ⟨n,Nat.odd_iff.mpr (by unfold n; omega),en,?_⟩
    unfold IndexTest
    rw [← en]
    refine ⟨p,Finset.mem_Icc.mpr ⟨h3,Nat.le_sqrt'.mpr hl⟩,hp,?_,?_⟩
    · rwa [show k-p = q by omega]
    · exact Nat.eq_sq_add_sq_iff.mp ⟨x,y,by omega⟩
  have idx (n : ℕ) : (Odd n → A145979 n = 2*n+4) ∧
      (Even (A145979 n) → Odd n ∨ (n % 4 = 2 ∧ A145979 n = n+2)) := by
    unfold A145979
    simp only [Nat.odd_iff,Nat.even_iff]
    rw [Nat.gcd_comm, Nat.gcd_rec 4]
    rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h | h | h | h
    · rw [h,show Nat.gcd 0 4 = 4 by decide]
      omega
    · rw [h,show Nat.gcd 1 4 = 1 by decide]
      omega
    · rw [h,show Nat.gcd 2 4 = 2 by decide]
      omega
    · rw [h,show Nat.gcd 3 4 = 1 by decide]
      omega
  refine ⟨oddcase,?_,?_⟩
  · intro k hk
    constructor
    · intro h
      have unique (m : ℕ) (hm : A145979 m = k) :
          (Odd m ∧ k = 2*m+4) ∨ (m % 4 = 2 ∧ k = m+2) := by
        rcases (idx m).2 (hm.symm ▸ hk) with ho | he
        · exact Or.inl ⟨ho,hm.symm.trans ((idx m).1 ho)⟩
        · exact Or.inr ⟨he.1,hm.symm.trans he.2⟩
      rcases classify k hk h with rfl | ⟨n,ho,rfl,ht⟩
      · refine ⟨2,by decide,?_,Or.inl rfl⟩
        intro m hm
        have hu := unique m hm
        simp only [Nat.odd_iff] at hu
        omega
      · refine ⟨n,(idx n).1 ho,?_,Or.inr ⟨ho,ht⟩⟩
        intro m hm
        have := unique m hm
        rw [Nat.odd_iff] at ho
        omega
    · rintro ⟨n,rfl,_,rfl | ⟨ho,ht⟩⟩
      · exact four
      · rw [(idx n).1 ho]
        exact build n ht
  · intro k
    constructor
    · rintro ⟨h,h'⟩
      rcases Nat.even_or_odd k with he | ho
      · have hk := ((oddcase (k+1) (by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega)).2.2.mp h').1
        rcases classify k he h with e | ⟨n,hn,en,_⟩
        · exact Or.inl e
        · rw [Nat.odd_iff] at hn
          omega
      · have hh := (oddcase k ho).2.2.mp h
        rcases classify (k+1) (by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega) h' with e | ⟨n,hn,en,ht⟩
        · omega
        · rw [show k-2 = 2*n+1 by omega, show k-4 = 2*n-1 by omega] at hh
          exact Or.inr ⟨n,hn,by omega,ht,hh.2⟩
    · rintro (rfl | ⟨n,hn,rfl,ht,hp,he⟩)
      · exact ⟨four,(rep 5).mpr ⟨2,3,Nat.prime_two,by decide,rfl,1,0,rfl⟩⟩
      · refine ⟨(oddcase _ (Nat.odd_iff.mpr (by omega))).2.2.mpr ?_,build n ht⟩
        rw [show 2*n+3-2 = 2*n+1 by omega, show 2*n+3-4 = 2*n-1 by omega]
        exact ⟨by rw [Nat.odd_iff] at hn; omega,hp,he⟩
