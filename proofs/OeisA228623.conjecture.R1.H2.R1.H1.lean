import OMAReductions.R_OeisA228623_conjecture_R1_H2_R1

/-!
# Step H1: the case `n = 701`

`a 701` is the determinant of the symmetric Toeplitz prime-pattern matrix of size `701`.
A solution `x` of `A x = e₀` modulo the prime `31` with `x₀ ≠ 0` shows the matrix is nonsingular
modulo `31`, hence its integer determinant is nonzero.

The certificate machinery (Toeplitz invertibility lemma, packed convolution check, prime bit
table) is adapted from the public proof `proofs/OeisA228623.conjecture.R1.H1.lean`, with the size
bound raised from `700` to `800` and the prime table extended to `1600`.
-/
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 12000 in
section
/-! A modular first-column certificate for each symmetric Toeplitz matrix. Packed polynomial multiplication checks the row equations. -/
namespace ToeRacer
open Matrix
open scoped Matrix

def shift {K : Type*} [Zero K] {n : ℕ} (v : Fin (n+1) → K) : Fin (n+1) → K :=
  Fin.cases 0 (fun i => v i.castSucc)

theorem invertible {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (sym : A.transpose = A)
    (diag : ∀ i j : Fin n, A i.succ j.succ = A i.castSucc j.castSucc)
    (x y : Fin (n+1) → K)
    (hx : A *ᵥ x = Pi.single 0 1) (hy : A *ᵥ y = Pi.single (Fin.last n) 1)
    (nz : x 0 ≠ 0) : A.det ≠ 0 := by
  have adj (v w : Fin (n+1) → K) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
    simpa only [sym] using A.dotProduct_transpose_mulVec v w
  have last0 (v : Fin (n+1) → K) (h : A *ᵥ v = 0) : v (Fin.last n) = 0 := by
    have b := adj v y
    simpa [hy,h] using b
  have shift0 (v : Fin (n+1) → K) (h : A *ᵥ v = 0) : A *ᵥ shift v = 0 := by
    have hl := last0 v h
    have tail (i : Fin n) : (A *ᵥ shift v) i.succ = 0 := by
      have hi := congrFun h i.castSucc
      simp only [mulVec,dotProduct,Pi.zero_apply] at hi ⊢
      rw [Fin.sum_univ_castSucc] at hi
      rw [Fin.sum_univ_succ]
      simpa [shift,diag,hl] using hi
    let c := (A *ᵥ shift v) 0
    have single : A *ᵥ shift v = Pi.single 0 c := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [c]
      · simp [tail]
    have hc := adj x (shift v)
    rw [single,hx,dotProduct_single,dotProduct_single] at hc
    have hz : c = 0 := (mul_eq_zero.mp (by simpa [shift] using hc)).resolve_left nz
    rw [single,hz]
    simp
  have vanish (i : Fin (n+1)) : ∀ v : Fin (n+1) → K, A *ᵥ v = 0 → v i = 0 := by
    induction i using Fin.reverseInduction with
    | last => exact last0
    | cast j ih => intro v hv; exact ih (shift v) (shift0 v hv)
  intro h
  obtain ⟨v,hv,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact hv (funext fun i => vanish i v ker)

end ToeRacer
namespace ToeRacer
open Finset Polynomial
open scoped Polynomial

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + (f n <<< (16*n))

def digit (z k : ℕ) : ℕ := (z >>> (16*k)) % 65536

theorem shl (x k : ℕ) : x <<< (16*k) = x * 65536^k := by
  rw [Nat.shiftLeft_eq, pow_mul]
  rfl

theorem dig (z k : ℕ) : digit z k = z / 65536^k % 65536 := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem pack_sum (f : ℕ → ℕ) (n : ℕ) :
    pack f n = ∑ j ∈ range n, f j * 65536^j := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack,sum_range_succ,ih,shl]

theorem pack_lt (f : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, f j < 65536) :
    pack f n < 65536^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pack,shl,pow_succ]
    have := Nat.mul_le_mul_right (65536^n) (show f n+1 ≤ 65536 by omega)
    nlinarith

theorem dig_pack (f : ℕ → ℕ) (n k : ℕ) (h : ∀ j < n, f j < 65536) (hk : k<n) :
    digit (pack f n) k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack,shl,dig]
    have h0 (j) (hj : j<n) := h j (by omega)
    by_cases he : k=n
    · subst k
      rw [Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (pack_lt f n h0),zero_add,
        Nat.mod_eq_of_lt (h n (by omega))]
    · have hl : k<n := by omega
      obtain ⟨t,ht⟩ : ∃ t, n = k+(t+1) := ⟨n-k-1,by omega⟩
      have hn : f n * 65536^n = (f n*65536^t*65536) * 65536^k := by
        nth_rewrite 2 [ht]
        rw [pow_add,pow_succ]
        ring
      rw [hn,Nat.add_mul_div_right _ _ (by positivity),Nat.add_mul_mod_self_right]
      exact (dig _ _).symm.trans (ih h0 hl)

noncomputable def poly (f : ℕ → ℕ) (n : ℕ) : ℕ[X] := ∑ j ∈ range n, monomial j (f j)

theorem eval_poly (f : ℕ → ℕ) (n : ℕ) : (poly f n).eval 65536 = pack f n := by
  simp [poly,eval_finsetSum,pack_sum]

theorem coeff_poly (f : ℕ → ℕ) (n k : ℕ) : (poly f n).coeff k = if k<n then f k else 0 := by
  simp [poly,finsetSum_coeff,coeff_monomial,eq_comm]

theorem convcoeff (x a : ℕ → ℕ) (n m k : ℕ) :
    ((poly x n)*(poly a m)).coeff k = ∑ j ∈ range n,
      if j ≤ k ∧ k-j < m then x j * a (k-j) else 0 := by
  conv_lhs => rw [poly,Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',coeff_poly]
  split_ifs <;> simp_all

theorem convdigit (x a : ℕ → ℕ) (n m k : ℕ) (hn : n ≤ 800)
    (hx : ∀ j, x j ≤ 31) (ha : ∀ j, a j ≤ 1) :
    digit (pack x n * pack a m) k = ∑ j ∈ range n,
      if j ≤ k ∧ k-j < m then x j * a (k-j) else 0 := by
  let p := poly x n * poly a m
  have small (j : ℕ) : p.coeff j < 65536 := by
    rw [show p = _ from rfl,convcoeff]
    have bound : (∑ i ∈ range n, if i ≤ j ∧ j-i < m then x i * a (j-i) else 0) ≤
        ∑ _i ∈ range n, 31 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · simpa using Nat.mul_le_mul (hx i) (ha (j-i))
      · omega
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
    change _ ≤ n * 31 at bound
    omega
  let N := p.natDegree+k+1
  have hn' : p.natDegree < N := by dsimp [N]; omega
  have hk : k<N := by dsimp [N]; omega
  have hep : pack (p.coeff) N = pack x n * pack a m := by
    rw [pack_sum,← Polynomial.eval_eq_sum_range' hn',show p = _ from rfl,eval_mul,eval_poly,eval_poly]
  rw [← hep,dig_pack _ _ _ (fun j _ => small j) hk]
  exact convcoeff x a n m k

end ToeRacer
namespace ToeRacer
def allAt (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => if f i then allAt f n (i+1) else false

def Seg (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem cert {f : ℕ → Bool} {n lo : ℕ} (h : allAt f n lo = true := by decide +kernel) : Seg f lo (lo+n) := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allAt] at h
    split at h
    next yes =>
      intro i h1 h2
      by_cases e : i=lo
      · simpa [e] using yes
      · exact ih h i (by omega) (by omega)
    next no => contradiction

theorem join {f : ℕ → Bool} {lo mid hi : ℕ} (L : Seg f lo mid) (R : Seg f mid hi) :
    Seg f lo hi := by
  intro i l h
  by_cases m : i < mid
  · exact L i l m
  · exact R i (by omega) h
end ToeRacer
namespace ToeRacer
def primeBits : ℕ := 0x20008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
def matchPrime (j : ℕ) := primeBits.testBit j == @decide j.Prime (Nat.decidablePrime' j)
theorem primes0 : Seg matchPrime 0 100 := cert (lo:=0) (n:=100)
theorem primes100 : Seg matchPrime 100 200 := cert (lo:=100) (n:=100)
theorem primes200 : Seg matchPrime 200 300 := cert (lo:=200) (n:=100)
theorem primes300 : Seg matchPrime 300 400 := cert (lo:=300) (n:=100)
theorem primes400 : Seg matchPrime 400 500 := cert (lo:=400) (n:=100)
theorem primes500 : Seg matchPrime 500 600 := cert (lo:=500) (n:=100)
theorem primes600 : Seg matchPrime 600 700 := cert (lo:=600) (n:=100)
theorem primes700 : Seg matchPrime 700 800 := cert (lo:=700) (n:=100)
theorem primes800 : Seg matchPrime 800 900 := cert (lo:=800) (n:=100)
theorem primes900 : Seg matchPrime 900 1000 := cert (lo:=900) (n:=100)
theorem primes1000 : Seg matchPrime 1000 1100 := cert (lo:=1000) (n:=100)
theorem primes1100 : Seg matchPrime 1100 1200 := cert (lo:=1100) (n:=100)
theorem primes1200 : Seg matchPrime 1200 1300 := cert (lo:=1200) (n:=100)
theorem primes1300 : Seg matchPrime 1300 1400 := cert (lo:=1300) (n:=100)
theorem primes1400 : Seg matchPrime 1400 1500 := cert (lo:=1400) (n:=100)
theorem primes1500 : Seg matchPrime 1500 1600 := cert (lo:=1500) (n:=100)
theorem primes_all : Seg matchPrime 0 1600 := join (join (join (join primes0 (join primes100 primes200)) (join (join primes300 primes400) (join primes500 primes600))) (join (join primes700 (join primes800 primes900)) (join (join primes1000 primes1100) (join primes1200 primes1300)))) (join primes1400 primes1500)
theorem primeBits_spec (j : ℕ) (hj : j < 1600) : primeBits.testBit j = true ↔ j.Prime := by
  have h := primes_all j (Nat.zero_le _) hj
  simp only [matchPrime,beq_iff_eq] at h
  rw [h]
  letI : Decidable j.Prime := Nat.decidablePrime' j
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
end ToeRacer
namespace ToeRacer
open Finset Matrix
open scoped Matrix

def valX (s j : ℕ) := (s >>> (5*j)) % 32

def entry (n i j : ℕ) : ℕ :=
  if (n+i-j).Prime ∧ (n+j-i).Prime then 1 else 0

def matrix (K : Type*) [NatCast K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => (entry n i.val j.val : K)

def pat (n k : ℕ) : ℕ :=
  if primeBits.testBit k && primeBits.testBit (2*n-k) then 1 else 0

def wanted (i : ℕ) : ℕ := if i=0 then 1 else 0

def ok (n q s : ℕ) : Bool :=
  let a := pack (pat n) (2*n)
  let x := pack (valX s) n
  decide q.Prime && decide (valX s 0 % q ≠ 0) &&
    allAt (fun i => digit (x*a) (n+i) % q == wanted i) n 0

theorem digit_row {n : ℕ} (hs : n ≤ 800) (s : ℕ) (i : Fin n) :
    digit (pack (valX s) n * pack (pat n) (2*n)) (n+i.val) =
      ∑ j : Fin n, entry n i.val j.val * valX s j.val := by
  rw [convdigit _ _ _ _ _ hs (fun j => by
    dsimp only [valX]; have := Nat.mod_lt (s >>> (5*j)) (by decide : 0<32); omega)
    (fun j => by unfold pat; split <;> omega),Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h : j.val ≤ n+i.val ∧ n+i.val-j.val < 2*n := by omega
  rw [if_pos h]
  have he : 2*n-(n+i.val-j.val) = n+j.val-i.val := by omega
  have h1 := primeBits_spec (n+i.val-j.val) (by omega)
  have h2 := primeBits_spec (n+j.val-i.val) (by omega)
  simp only [pat,entry,he,Bool.and_eq_true,h1,h2]
  split <;> simp

theorem revrow {n : ℕ} (i j : Fin n) :
    entry n i.rev.val j.rev.val = entry n i.val j.val := by
  simp only [entry,Fin.val_rev]
  have h1 : n+(n-(i.val+1))-(n-(j.val+1)) = n+j.val-i.val := by omega
  have h2 : n+(n-(j.val+1))-(n-(i.val+1)) = n+i.val-j.val := by omega
  simp only [h1,h2,and_comm]

theorem intdet (n q s : ℕ) (hn : n+1 ≤ 800 := by decide) (h : ok (n+1) q s = true := by decide +kernel) :
    (matrix ℤ (n+1)).det ≠ 0 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  letI : Fact q.Prime := ⟨h.1.1⟩
  let A := matrix (ZMod q) (n+1)
  let x : Fin (n+1) → ZMod q := fun j => (valX s j.val : ZMod q)
  have hs : A *ᵥ x = Pi.single 0 1 := by
    funext i
    have rr := cert h.2 i.val (Nat.zero_le _) (by simpa using i.isLt)
    simp only [beq_iff_eq,digit_row hn s i] at rr
    have z := congrArg (fun t : ℕ => (t : ZMod q)) rr
    rw [ZMod.natCast_mod] at z
    change (∑ j : Fin (n+1), (entry (n+1) i.val j.val : ZMod q) * valX s j.val) = _
    rw [Nat.cast_sum] at z
    simp only [Nat.cast_mul] at z
    rw [z]
    by_cases hi : i = 0
    · subst i; simp [wanted]
    · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [wanted,hval,Pi.single_eq_of_ne hi]
  have nz : x 0 ≠ 0 := by
    intro hx
    have hh := (ZMod.natCast_eq_zero_iff (valX s 0) q).mp hx
    exact h.1.2 (Nat.mod_eq_zero_of_dvd hh)
  have revs : A *ᵥ (fun j => x j.rev) = Pi.single (Fin.last n) 1 := by
    funext i
    have hid : (A *ᵥ (fun j => x j.rev)) i = (A *ᵥ x) i.rev := by
      change (∑ j, A i j * x j.rev) = ∑ j, A i.rev j * x j
      rw [← Equiv.sum_comp Fin.revPerm (fun j => A i.rev j * x j)]
      apply Finset.sum_congr rfl
      intro j _
      change _ = (entry _ i.rev.val j.rev.val : ZMod q) * x j.rev
      rw [revrow]
      rfl
    rw [hid,hs]
    by_cases hi : i = Fin.last n
    · subst i; simp
    · have hne : i.rev ≠ 0 := by
        intro hm
        have hiv := congrArg Fin.rev hm
        exact hi (by simpa using hiv)
      simp [Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hne]
  have nonzero := invertible A (by
    ext i j
    change (entry _ j.val i.val : ZMod q) = _
    simp [A,matrix,entry,and_comm]) (by
      intro i j
      change (entry _ (i.val+1) (j.val+1) : ZMod q) = (entry _ i.val j.val : ZMod q)
      simp only [entry]
      rw [show n+1+(i.val+1)-(j.val+1)=n+1+i.val-j.val by omega,
        show n+1+(j.val+1)-(i.val+1)=n+1+j.val-i.val by omega])
    x (fun j => x j.rev) hs revs nz
  intro zero
  apply nonzero
  have z := congrArg (Int.castRingHom (ZMod q)) zero
  rw [RingHom.map_det,map_zero] at z
  have hA : (Int.castRingHom (ZMod q)).mapMatrix (matrix ℤ (n+1)) = A := by
    ext i j
    simp [A,matrix,RingHom.mapMatrix_apply]
  rw [hA] at z
  exact z

end ToeRacer

open ToeRacer
theorem OMA.solution : OMA.R_OeisA228623_conjecture_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  have convertA (j : ℕ) : OeisA228623.a j = (matrix ℤ j).det := by
    unfold OeisA228623.a
    apply congrArg Matrix.det
    funext i k
    change (if _ then (1 : ℤ) else 0) = (entry j i.val k.val : ℤ)
    unfold entry
    split <;> rfl
  rw [convertA]
  exact intdet 700 31 0x1801c1d0641d0380d02c1702c0402003000100080f0440e0240201c0a0381e020070241405807060020601402400050050040c0741b0580a0300a0500800016070020000002c1a0301802001060010540004c190740e02c0b0080d040010141d054090341c02806074070380f00c020040f07019010160040802401058020780205c1307006004030241a0580a0041e04c020601c02c150341e0501501814074080140a060060440d034000700b018180280c03c140480d0240a0101b04c110640d028170300c0741d0640a04c090641c0180c04006034060380802c1105c1c040010740a00400068110581d0781904c0200c0e03003068080080702c0205c1c0441b0480b0740400c0403c170401c058050100e078160541b0040406c0503c0201c0305015060190681902019038120680e0341d0200c014080201a078110681b0601e0781c06803048120040b028060740f0501704c040781a0681005402010170181a0741e0081a044060580f0281901000000150340e01c11060180280c05007028070180606c0004411050150780b0380005c1b0501905c0802c1503016020160300d05812058160100906c1005c060680a00414
