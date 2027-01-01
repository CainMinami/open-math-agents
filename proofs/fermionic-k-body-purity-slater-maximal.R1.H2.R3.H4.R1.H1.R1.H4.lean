import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1

-- Step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H1.R1.H4
-- Credit: @0thomas
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400483
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423532
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423946

/- An integral dual certificate for the finite three-index array.
Each correction is a nonnegative multiple of a cross-cut norm square.
Every row is checked against the Johnson eigenvalues using a packed
integer dot product and a proved recurrence for the signed binomial sum.
The symmetrized residual vanishes on every orbit,
so the resulting mass inequality bounds the central entry. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace ScalarDual
open Finset

noncomputable def box4 (n₁ n₂ n₃ n₄ c : ℕ) (u : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (c+1), (n₁.choose a : ℝ) *
    ∑ b ∈ range (c-a+1), (n₂.choose b : ℝ) *
      ∑ t ∈ range (c-(a+b)+1), (n₃.choose t : ℝ) *
        (n₄.choose (c-(a+b+t)) * u (t+(c-(a+b+t))) (b+(c-(a+b+t))))

noncomputable def Lval (n c p : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (c+1), (p.choose a:ℝ) * ((n-p).choose (c-a) * u (c-a))

lemma posC {n p : ℕ} (h : p ≤ n) : (0:ℝ) < n.choose p := by
  exact_mod_cast Nat.choose_pos h

noncomputable def Kval (n c p q : ℕ) (u v : ℕ → ℝ) (b : ℕ) : ℝ :=
  box4 (p-b) b (q-p+b) (n-q-b) c (fun x y => u x*v y)

noncomputable def pieceR (n c p : ℕ) (u : ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (∑ b ∈ range (p+1), Kval n c p p u u b * (-1:ℝ)^b * F (n-p) p b)/(n.choose p:ℝ)^2

noncomputable def squareR (k c : ℕ) (h : ℝ) (u v : ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  let n := k+k
  let L := Kval n c c k u v
  (n.choose c:ℝ) * h^2 + 2*h * (Lval n c c u * F 0 0 c / (n.choose c:ℝ)) +
  2*h * (Lval n c k v * F 0 0 k / (n.choose k:ℝ)) +
  pieceR n c c u F + pieceR n c k v F +
  2*((L 0 + L c) * F 0 c k / ((n.choose c:ℝ)*(n.choose k:ℝ)))

abbrev Vec3Z := ℕ → ℕ → ℕ → ℤ
abbrev Vec3R := ℕ → ℕ → ℕ → ℝ

noncomputable def Mass3 (n : ℕ) (F : Vec3R) (G : Vec3Z) : ℝ :=
  ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), (G x y z:ℝ) * F x y z

def spot (a b t : ℕ) (w : ℤ) : Vec3Z := fun x y z =>
  if x=a ∧ y=b ∧ z=t then w else 0

def stripe (a b t : ℕ) (w : ℕ → ℤ) : Vec3Z := fun x y z =>
  if x=a ∧ y=b ∧ z≤t then w z else 0

theorem Mass3_add (n : ℕ) (F : Vec3R) (G H : Vec3Z) :
    Mass3 n F (G+H)=Mass3 n F G+Mass3 n F H := by
  simp only [Mass3,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

lemma spot_eq (n : ℕ) (F : Vec3R) (a b t : ℕ) (w : ℤ)
    (ha : a ≤ n) (hb : b ≤ n) (ht : t ≤ n) :
    Mass3 n F (spot a b t w) = w * F a b t := by
  have ha' := mem_range.mpr (Nat.lt_succ_of_le ha)
  have hb' := mem_range.mpr (Nat.lt_succ_of_le hb)
  have ht' := mem_range.mpr (Nat.lt_succ_of_le ht)
  unfold Mass3
  rw [sum_eq_single_of_mem a ha']
  · rw [sum_eq_single_of_mem b hb']
    · rw [sum_eq_single_of_mem t ht']
      · simp [spot]
      · intro z _ h
        simp [spot,h]
    · intro y _ h
      simp [spot,h]
  · intro x _ h
    simp [spot,h]

lemma stripe_eq (n : ℕ) (F : Vec3R) (a b t : ℕ) (w : ℕ → ℤ)
    (ha : a ≤ n) (hb : b ≤ n) (ht : t ≤ n) :
    Mass3 n F (stripe a b t w) = ∑ z ∈ range (t+1), (w z:ℝ) * F a b z := by
  have ha' := mem_range.mpr (Nat.lt_succ_of_le ha)
  have hb' := mem_range.mpr (Nat.lt_succ_of_le hb)
  unfold Mass3
  rw [sum_eq_single_of_mem a ha']
  · rw [sum_eq_single_of_mem b hb']
    · calc
        _ = ∑ z ∈ range (t+1), (stripe a b t w a b z:ℝ)*F a b z := by
          symm
          apply sum_subset (range_mono (Nat.succ_le_succ ht))
          intro z _ hz
          have h : ¬z ≤ t := by simpa using hz
          simp [stripe,h]
        _ = _ := by
          apply sum_congr rfl
          intro z hz
          simp [stripe,Nat.le_of_lt_succ (mem_range.mp hz)]
    · intro y _ h
      simp [stripe,h]
  · intro x _ h
    simp [stripe,h]

structure NormCode where
  c : ℕ
  h : ℤ
  u : ℕ → ℤ
  v : ℕ → ℤ
  a : ℕ
  b : ℕ
  origin : ℤ
  left : ℤ
  right : ℤ
  cross : ℤ
  small : ℕ → ℤ
  middle : ℕ → ℤ

def correction (k : ℕ) (g : NormCode) : Vec3Z :=
  spot 0 0 0 g.origin + spot 0 0 g.c g.left + spot 0 0 k g.right +
  stripe (k+k-g.c) g.c g.c g.small + stripe k k k g.middle + spot 0 g.c k g.cross

theorem correction_eq (k : ℕ) (g : NormCode) (F : Vec3R) (h0 : F 0 0 0=1)
    (hc : g.c ≤ k) :
    Mass3 (k+k) F (correction k g) = (g.origin:ℝ) +
    g.left*F 0 0 g.c + g.right*F 0 0 k +
    (∑ z ∈ range (g.c+1), (g.small z:ℝ)*F (k+k-g.c) g.c z) +
    (∑ z ∈ range (k+1), (g.middle z:ℝ)*F (k+k-k) k z) +
    g.cross*F 0 g.c k := by
  simp only [correction,Mass3_add]
  rw [spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    spot_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    stripe_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    stripe_eq _ _ _ _ _ _ (by omega) (by omega) (by omega),
    h0,mul_one,Nat.add_sub_cancel]

/- The integer checker uses only natural recursion, arithmetic and
Boolean tests. The equalities below connect it to the real inequality. -/
def fN (s : ℕ) : ℕ := Nat.rec 1 (fun i z => z*(i+1)) s

def binN (s j : ℕ) : ℕ := if s<j then 0 else fN s/(fN j*fN (s-j))

def addZ (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z+f i) n

def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i z => z && f i) n

lemma fN_eq (n : ℕ) : fN n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fN n * (n+1) = _
    rw [ih,Nat.factorial_succ,Nat.mul_comm]

lemma binN_eq (n j : ℕ) : binN n j=n.choose j := by
  unfold binN
  split
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  rw [fN_eq,fN_eq,fN_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

lemma addZ_eq (n : ℕ) (f : ℕ → ℤ) : addZ n f=∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addZ]
  | succ n ih =>
    change addZ n f + f n = _
    rw [ih,sum_range_succ]

lemma allN_ok {m : ℕ} {f : ℕ → Bool} (h : allN m f=true)
    (i : ℕ) (hi : i < m) : f i=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (allN m f && f m)=true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
    · exact ih h.1 g
    · exact g.symm ▸ h.2

def LZ (n c p : ℕ) (u : ℕ → ℤ) : ℤ :=
  addZ (c+1) fun a => (binN p a:ℤ)*((binN (n-p) (c-a):ℤ)*u (c-a))

def KZ (n c p q : ℕ) (u v : ℕ → ℤ) (x : ℕ) : ℤ :=
  addZ (c+1) fun a => (binN (p-x) a:ℤ)*
    addZ (c-a+1) fun b => (binN x b:ℤ)*
      addZ (c-(a+b)+1) fun t => (binN (q-p+x) t:ℤ)*
        let l := c-(a+b+t)
        (binN (n-q-x) l:ℤ)*(u (t+l)*v (b+l))

noncomputable def liftZ (u : ℕ → ℤ) : ℕ → ℝ := fun i => u i

lemma LZ_eq (n c p : ℕ) (u : ℕ → ℤ) :
    (LZ n c p u:ℝ) = Lval n c p (liftZ u) := by
  simp only [LZ,Lval,liftZ,addZ_eq,binN_eq,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

lemma KZ_eq (n c p q : ℕ) (u v : ℕ → ℤ) (b : ℕ) :
    (KZ n c p q u v b:ℝ) = Kval n c p q (liftZ u) (liftZ v) b := by
  simp only [KZ,Kval,box4,liftZ,addZ_eq,binN_eq,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

def testSide (n c p a b : ℕ) (u w : ℕ → ℤ) : Bool :=
  allN (p+1) fun i => decide (
    w i * b * (binN n p:ℤ)^2 = (a:ℤ)*KZ n c p p u u i*(-1:ℤ)^i)

def testNorm (k : ℕ) (g : NormCode) : Bool :=
  let n := k+k
  let c := g.c
  let A := (binN n c : ℤ)
  let B := (binN n k : ℤ)
  let X := KZ n c c k g.u g.v
  (decide (0<c ∧ c≤k ∧ 0<g.b) &&
    decide (g.origin * g.b = (g.a:ℤ)*A*g.h^2) &&
    decide (g.left * g.b * A = (g.a:ℤ)*2*g.h*LZ n c c g.u) &&
    decide (g.right * g.b * B = (g.a:ℤ)*2*g.h*LZ n c k g.v) &&
    decide (g.cross * g.b * (A*B) = (g.a:ℤ)*2*(X 0+X c))) &&
  (allN (c-1) (fun j => decide (X (j+1)=0)) &&
    testSide n c c g.a g.b g.u g.small && testSide n c k g.a g.b g.v g.middle)

set_option maxHeartbeats 1300000 in
lemma side_ok {n c p a b : ℕ} (u w : ℕ → ℤ) (F : Vec3R)
    (hp : p ≤ n) (hb : 0 < b) (h : testSide n c p a b u w=true) :
    (∑ i ∈ range (p+1), (w i:ℝ)*F (n-p) p i) =
      ((a:ℝ)/b)*pieceR n c p (liftZ u) F := by
  have B : (0:ℝ)<b := by exact_mod_cast hb
  have C := posC hp
  unfold pieceR
  rw [← mul_div_assoc, mul_sum, sum_div]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold testSide at h
  have he := of_decide_eq_true (allN_ok h i hi')
  have e := congrArg (fun z : ℤ => (z:ℝ)) he
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one,
    binN_eq,KZ_eq] at e
  field_simp
  linear_combination F (n-p) p i * e

lemma to_real_eq {a b : ℤ} (h : a=b) : (a:ℝ) = (b:ℝ) := congrArg _ h

set_option maxHeartbeats 3200000 in
theorem testNorm_scalar {k : ℕ} (g : NormCode) (h : testNorm k g=true)
    (F : Vec3R) (hnorm : F 0 0 0 = 1)
    (hSq : ∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      (∀ b, 0<b → b<c → Kval (k+k) c c k u v b=0) →
      0 ≤ squareR k c h u v F) :
    0 ≤ Mass3 (k+k) F (correction k g) := by
  simp only [testNorm,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc,hck,hb⟩,h0⟩,hl⟩,hr⟩,hm⟩,⟨⟨hz,hs⟩,ht⟩⟩ := h
  have B : (0:ℝ)<g.b := by exact_mod_cast hb
  have C := posC (show g.c ≤ k+k by omega)
  have M := posC (show k ≤ k+k by omega)
  let u := liftZ g.u
  let v := liftZ g.v
  have hK (b : ℕ) (h1 : 0<b) (h2 : b<g.c) : Kval (k+k) g.c g.c k u v b=0 := by
    have e := of_decide_eq_true (allN_ok hz (b-1) (by omega))
    rw [Nat.sub_add_cancel h1] at e
    unfold u v
    rw [← KZ_eq,e,Int.cast_zero]
  have e0 := to_real_eq h0
  have el := to_real_eq hl
  have er := to_real_eq hr
  have em := to_real_eq hm
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_add,Int.cast_ofNat,
    binN_eq,LZ_eq,KZ_eq] at e0 el er em
  have hsq := hSq g.c hc hck (g.h:ℝ) u v hK
  have he : Mass3 (k+k) F (correction k g) =
      ((g.a:ℝ)/g.b)*squareR k g.c (g.h:ℝ) u v F := by
    rw [correction_eq k g F hnorm hck,
      side_ok g.u g.small _ (by omega) hb hs,side_ok g.v g.middle _ (by omega) hb ht]
    unfold squareR u v
    simp only [mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl) rfl) ?_
    · field_simp
      linear_combination e0
    · field_simp
      linear_combination F 0 0 g.c * el
    · field_simp
      linear_combination F 0 0 k * er
    · field_simp
      linear_combination F 0 g.c k * em
  rw [he]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) B.le) hsq

/- Multiplication of signed numbers in a sufficiently large base computes
the dot product. The lower digits may borrow, so round before reducing. -/
set_option maxHeartbeats 2400000 in
theorem centre (m : ℕ) (g v : ℕ → ℤ) (B : ℤ)
    (hm : m ≤ 78) (hB : B = 2^608)
    (hg : ∀ i ≤ m, |g i| ≤ 2^328) (hv : ∀ i ≤ m, |v i| ≤ 2^241) :
    ((((∑ i ∈ range (m+1), g i * B^(m-i)) * (∑ i ∈ range (m+1), v i * B^i) +
      B^m / 2) / B^m + B / 2) % B - B / 2) =
      ∑ i ∈ range (m+1), g i * v i := by
  let R := range (m+1)
  let A : ℤ := 2^569
  have ha : 0 < A := pow_pos (by decide : (0:ℤ)<2) 569
  have hbig : 2 * 79 * 79 * A < B := by rw [hB]; unfold A; decide +kernel
  have hb : 1 < B := by omega
  have hb0 : 0 < B := by omega
  have hp : 0 < B^m := by positivity
  have hm' : (R.card:ℤ) ≤ 79 := by simp [R]; omega
  have hc (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) : |g i * v j| ≤ A := by
    rw [abs_mul]
    have h := mul_le_mul (hg i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (hv j (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _) (by positivity)
    rw [← pow_add] at h
    exact h
  let lo (i j : ℕ) := if j < i then g i * v j * B^(m-i+j) else 0
  let up (i j : ℕ) := if i < j then g i * v j * B^(j-i-1) else 0
  let l := ∑ i ∈ R, ∑ j ∈ R, lo i j
  let u := ∑ i ∈ R, ∑ j ∈ R, up i j
  let w := ∑ i ∈ R, g i * v i
  have hw : |w| ≤ 79*A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_card_nsmul R (fun i => |g i * v i|) A (fun i hi => hc i i hi hi)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm' ha.le)
  have hlo (i j : ℕ) (hi : i ∈ R) (hj : j ∈ R) : |lo i j| * B ≤ A * B^m := by
    dsimp [lo]
    split
    · have hmi := mem_range.mp hi
      rw [abs_mul,abs_of_pos (by positivity : 0 < B^(m-i+j)),mul_assoc,← pow_succ]
      exact mul_le_mul (hc i j hi hj) (pow_le_pow_right₀ hb.le (by omega)) (by positivity) ha.le
    · rw [abs_zero, zero_mul]
      positivity
  have hsize : |l| * B ≤ 79 * (79 * (A * B^m)) := by
    have row (i : ℕ) (hi : i ∈ R) : |∑ j ∈ R, lo i j| * B ≤ 79 * (A * B^m) := by
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hb0.le).trans ?_
      rw [sum_mul]
      have h := sum_le_card_nsmul R (fun j => |lo i j| * B) (A * B^m) (hlo i · hi ·)
      rw [nsmul_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right hm' (by positivity))
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hb0.le).trans ?_
    rw [sum_mul]
    have h := sum_le_card_nsmul R (fun i => |∑ j ∈ R, lo i j| * B) (79 * (A * B^m)) row
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm' (by positivity))
  have hl : 2*|l| < B^m := by
    apply lt_of_mul_lt_mul_right _ hb0.le
    calc
      2 * |l| * B = 2 * (|l| * B) := mul_assoc _ _ _
      _ ≤ 2 * (79 * (79 * (A * B^m))) := mul_le_mul_of_nonneg_left hsize (by decide)
      _ = (2 * 79 * 79 * A) * B^m := by simp only [mul_assoc]
      _ < B * B^m := mul_lt_mul_of_pos_right hbig hp
      _ = B^m * B := mul_comm _ _
  have hpart (i j : ℕ) (hi : i ∈ R) :
      (g i * B^(m-i)) * (v j * B^j) = lo i j +
        (if i=j then g i * v j else 0)*B^m + up i j * (B * B^m) := by
    have hmi := mem_range.mp hi
    rw [mul_mul_mul_comm,← pow_add]
    rcases lt_trichotomy i j with hij|hij|hij
    · simp only [lo,up,hij,not_lt.mpr hij.le,hij.ne,if_false,if_true]
      rw [show m-i+j=j-i-1+(1+m) by omega,pow_add,pow_add B 1 m,pow_one]
      ring
    · subst j
      simp [lo,up,show m-i+i=m by omega]
    · simp [lo,up,hij,not_lt.mpr hij.le,Ne.symm hij.ne]
  have hprod :
      (∑ i ∈ R,g i * B^(m-i)) * (∑ j ∈ R,v j * B^j) =
        l + w * B^m + u * (B * B^m) := by
    rw [sum_mul]
    dsimp [l,w,u]
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    simp_rw [hpart i _ hi,sum_add_distrib,← sum_mul]
    rw [sum_ite_eq,if_pos hi]
  have hz : (l + B^m/2) / B^m = 0 := by
    have := abs_lt.mp (show |l| < B^m by omega)
    have h := abs_le.mp (le_refl |l|)
    apply Int.ediv_eq_zero_of_lt <;> omega
  have hcent : (w+B/2)%B=w+B/2 := by
    have := abs_le.mp hw
    apply Int.emod_eq_of_lt <;> omega
  rw [hprod,show l+w*B^m+u*(B*B^m)+B^m/2=(l+B^m/2)+(w+u*B)*B^m by ring,
      Int.add_mul_ediv_right _ _ hp.ne',hz,zero_add,
      show w+u*B+B/2=(w+B/2)+u*B by ring,Int.add_mul_emod_self_right,hcent]
  ring



/-- Group the even and odd terms before subtracting. -/
theorem regroup (q : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ range ((q+1)/2), f (j*2+0)) - (∑ j ∈ range (q/2), f (j*2+1)) =
      ∑ j ∈ range q, (-1:ℤ)^j*f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ (fun j => (-1:ℤ)^j*f j), ← ih]
    by_cases h : q%2=0
    · rw [show (q+1+1)/2=(q+1)/2+1 by omega,
          sum_range_succ, show (q+1)/2=q/2 by omega,
          show q/2*2+0=q by omega]
      have hq : (-1:ℤ)^q=1 := by
        conv_lhs => rw [show q=2*(q/2) by omega,pow_mul]
        norm_num
      rw [hq]
      ring
    · rw [show (q+1+1)/2=(q+1)/2 by omega]
      rw [show (∑ j ∈ range ((q+1)/2),f (j*2+1)) =
            (∑ j ∈ range (q/2),f (j*2+1))+f q by
            rw [show (q+1)/2=q/2+1 by omega,sum_range_succ,show q/2*2+1=q by omega]]
      have hq : (-1:ℤ)^q= -1 := by
        conv_lhs => rw [show q=2*(q/2)+1 by omega,pow_succ,pow_mul]
        norm_num
      rw [hq]
      ring

/- This reindexing follows FermionJoint.dual by @bigdog69-lab. -/
theorem gather (m i : ℕ) (hi : i ≤ m) (c g : ℕ → ℤ) :
    (∑ j ∈ range (i+1), c j *
      ∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
    ∑ b ∈ range (m+1), g b *
      ∑ j ∈ range (i+1), if j ≤ b then c j * ((m-i).choose (b-j):ℤ) else 0 := by
  have move (j : ℕ) (hj : j ≤ i) :
      (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
    let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
    have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
      rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
      simp [f]
    rw [e]
    apply sum_subset
    · intro b hb
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      have := mem_range.mp ht
      exact mem_range.mpr (by omega)
    · intro b hb hn
      by_cases h : j ≤ b
      · have hlt : m-i < b-j := by
          by_contra e'
          exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
        simp [f,h,Nat.choose_eq_zero_of_lt hlt]
      simp [f,h]
  simp_rw [mul_sum]
  rw [sum_comm (s:=range (m+1))]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,move j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
  apply sum_congr rfl
  intro b _
  split <;> ring

theorem poly_bound {m h i : ℕ} (hm : m+h ≤ 78) (hi : i ≤ m) (b : ℕ) :
    |∑ j ∈ range (i+1), if j ≤ b then
      (-1:ℤ)^j * (i.choose j : ℤ) * ((h+i).choose j:ℤ) * ((m-i).choose (b-j):ℤ)
      else 0| ≤ 2^241 := by
  have ch {u : ℕ} (hu : u ≤ 78) (w : ℕ) : |(u.choose w : ℤ)| ≤ 2^78 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.choose_le_two_pow u w).trans (Nat.pow_le_pow_right (by decide) hu)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=(range (i+1)).card • (2^234:ℤ))
  · apply sum_le_card_nsmul
    intro j _
    split
    · simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      have h1 := mul_le_mul (ch (u:=i) (by omega) j) (ch (u:=h+i) (by omega) j)
        (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 (ch (u:=m-i) (by omega) (b-j))
        (abs_nonneg _) (by positivity)
      rw [← pow_add,← pow_add] at h2
      exact h2
    · simp
  · rw [card_range,nsmul_eq_mul]
    have hcard : ((i+1:ℕ):ℤ) ≤ 79 := by omega
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (2:ℤ)^234)).trans
      (by decide +kernel)



/- The packed integer is evaluated in base 2^608. The exponent 608
allows both the coefficient bound and carry from all lower positions. -/
set_option maxHeartbeats 3200000 in
theorem value_correct (m h i : ℕ) (g : ℕ → ℤ)
    (hm : m+h ≤ 78) (hi : i ≤ m) (hg : ∀ j ≤ m, |g j| ≤ 2^328) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))
  let bin (q s : ℕ) : ℕ := if q < s then 0 else fac q / (fac s * fac (q-s))
  let total (q : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i z => z + f i) q
  let radix (i : ℕ) : ℤ := ((1 <<< (608*i) : ℕ) : ℤ)
  let totalN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q
  let halfPoly (h i r : ℕ) : ℕ :=
    totalN ((i+2-r)/2) fun k =>
      let j := k*2+r
      (bin i j * bin (h+i) j) <<< (608*j)
  let poly (h i : ℕ) : ℤ := Int.ofNat (halfPoly h i 0) - Int.ofNat (halfPoly h i 1)
  let rev (m : ℕ) (g : ℕ → ℤ) : ℤ := total (m+1) fun j => g j * radix (m-j)
  let block (m h i : ℕ) : ℤ := poly h i * ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)
  let value (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    (((rev m g * block m h i + radix m / 2) / radix m + radix 1 / 2) % radix 1) - radix 1 / 2
  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    total (i+1) fun j =>
      ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
        total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)
  value m h i g = weight m h i g := by
  intro fac bin total radix totalN halfPoly poly rev block value weight
  have fac_eq (n : ℕ) : fac n=n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change fac n * (n+1) = _
      rw [ih,Nat.factorial_succ,Nat.mul_comm]

  have bin_eq (n j : ℕ) : bin n j=n.choose j := by
    unfold bin
    split
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

  have total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total n f + f n = _
      rw [ih,sum_range_succ]

  have totalN_eq (n : ℕ) (f : ℕ → ℕ) : totalN n f = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp [totalN]
    | succ n ih =>
      change totalN n f + f n = _
      rw [ih,sum_range_succ]
  let B : ℤ := 2^608
  let c (j : ℕ) := (-1:ℤ)^j * (i.choose j:ℤ) * ((h+i).choose j:ℤ)
  let v (b : ℕ) := ∑ j ∈ range (i+1),
     if j ≤ b then c j * ((m-i).choose (b-j):ℤ) else 0
  have rad (t : ℕ) : radix t = B^t := by
    simp only [radix, Nat.shiftLeft_eq,one_mul,pow_mul,Int.natCast_pow,Nat.cast_ofNat,B]
  have rev_eq : rev m g = ∑ b ∈ range (m+1), g b * B^(m-b) := by
    simp only [rev,total_eq,rad]
  let p (j : ℕ) := (i.choose j:ℤ) * ((h+i).choose j:ℤ) * B^j
  have half_eq (r : ℕ) :
      Int.ofNat (halfPoly h i r) = ∑ k ∈ range ((i+2-r)/2), p (k*2+r) := by
    change (↑(halfPoly h i r) : ℤ) = _
    simp only [halfPoly,totalN_eq,bin_eq,Nat.shiftLeft_eq,pow_mul, Nat.cast_sum,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,p,B]
  have poly_eq : poly h i = ∑ j ∈ range (i+1), c j * B^j := by
    unfold poly
    rw [half_eq,half_eq,show i+2-0=(i+1)+1 by omega,show i+2-1=i+1 by omega,
      regroup (i+1) p]
    apply sum_congr rfl
    intro j _
    simp only [c,p,mul_assoc]
  have factor : ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)=(B+1)^(m-i) := by
    simp only [Nat.shiftLeft_eq,one_mul,Int.natCast_pow,Int.natCast_add,Int.natCast_one,
      Nat.cast_ofNat,B]
  have block_eq : block m h i = ∑ b ∈ range (m+1), v b * B^b := by
    unfold block
    rw [poly_eq,factor]
    conv_rhs => enter [2,b]; rw [mul_comm]
    unfold v
    rw [← gather m i hi c (fun t => B^t)]
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [add_pow,mul_assoc,mul_sum]
    simp only [one_pow,mul_one,pow_add,← mul_assoc]
  have slow_eq : weight m h i g = ∑ b ∈ range (m+1), g b * v b := by
    simp only [weight,total_eq,bin_eq]
    exact gather m i hi c g
  unfold value
  rw [rev_eq,block_eq,rad,rad,pow_one,slow_eq]
  exact centre m g v B (by omega) rfl hg (fun b _ => poly_bound hm hi b)


def radixN (i : ℕ) : ℤ := ((1 <<< (608*i) : ℕ) : ℤ)

def sumN (q : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) q

def halfN (h i r : ℕ) : ℕ :=
  sumN ((i+2-r)/2) fun k =>
    let j := k*2+r
    (binN i j * binN (h+i) j) <<< (608*j)

def polyN (h i : ℕ) : ℤ := Int.ofNat (halfN h i 0) - Int.ofNat (halfN h i 1)

def revN (m : ℕ) (g : ℕ → ℤ) := addZ (m+1) fun j => g j * radixN (m-j)

def blockN (m h i : ℕ) : ℤ :=
  polyN h i * ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)

def valueN (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  (((revN m g * blockN m h i + radixN m / 2) / radixN m + radixN 1 / 2)
    % radixN 1) - radixN 1 / 2

def slowN (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  addZ (i+1) fun j =>
    ((-1:ℤ)^j * (binN i j:ℤ) * (binN (h+i) j:ℤ)) *
      addZ (m-i+1) fun t => g (j+t) * (binN (m-i) t:ℤ)

def fastRow (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  (allN (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 328))) &&
  (allN (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ valueN m (y-x) i g))

lemma fastRow_sound {m y x T : ℕ} (g : ℕ → ℤ)
    (hm : m+y ≤ 78) (ok : fastRow m y x g T=true)
    (i : ℕ) (hi : i < m+1) (he : ¬ (x=y ∧ i%2 ≠ x%2)) :
    (if x=m ∧ i=m then (T:ℤ) else 0) ≤ slowN m (y-x) i g := by
  unfold fastRow at ok
  rw [Bool.and_eq_true] at ok
  have hg (b : ℕ) (hb : b ≤ m) : |g b| ≤ 2^328 := by
    have e := of_decide_eq_true (allN_ok ok.1 b (Nat.lt_succ_of_le hb))
    rw [Nat.shiftLeft_eq,one_mul] at e
    rw [← Int.natCast_natAbs]
    exact_mod_cast e
  have hh : valueN m (y-x) i g = slowN m (y-x) i g :=
    value_correct m (y-x) i g (by omega) (by omega) hg
  have h := allN_ok ok.2 i hi
  rw [if_neg he,decide_eq_true_eq,hh] at h
  exact h

/- The following dual argument is adapted from FermionJoint.dual
by @bigdog69-lab in PR 400483, Apache 2.0. In this version the admissible
vectors can be corrected by any additional inequality with nonnegative
mass. The row test uses the fast integer dot product. -/
def entry (n : ℕ) (P : Vec3Z) (x y b : ℕ) : ℤ :=
  if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then P y x b else 0

def charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
  if n ≤ y+y then T y else 0

def origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
  (S:ℤ)*(binN n k:ℤ)-addZ (n+1) (fun y => (charge n T y:ℤ)*(binN n y:ℤ))

def baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
  (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

def excess (G : Vec3Z) (n k S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (x y b : ℕ) : ℤ :=
  entry n P x y b + G x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

def sum6 (G : Vec3Z) (x y z : ℕ) : ℤ :=
  G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

def lane (G : Vec3Z) (n k S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (y : ℕ) : Bool :=
  (allN (min y (n-y)+1) fun x => fastRow (n-y) y x (P y x) (charge n T y)) &&
  (allN (min y (n-y)+1) fun b => allN (b+1) fun x =>
    decide (sum6 (excess G n k S T P) x b y = 0))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
theorem norm_dual {n k : ℕ} (hn : n ≤ 78) (hk : k ≤ n) (D : Vec3R) (G : Vec3Z)
    (hG : 0 ≤ Mass3 n D G)
    (hzero : ∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → D x y z=0)
    (normD : D 0 0 0 = 1)
    (d12 : ∀ x y z, D x y z = D y x z) (d23 : ∀ x y z, D x y z = D x z y)
    (rows : ∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), D y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*D y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) 
    (S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (hS : 0<S)
    (h : ∀ y : Fin (n+1), lane G n k S T P y.val=true) :
    D k 0 0 ≤ (n.choose k:ℝ) := by
  have dP (x : ℕ) : D 0 0 x = D x 0 0 := by
    rw [d23 0 0 x,d12 0 x 0]
  have move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
      (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
    let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
    have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
        ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
      rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
      simp [f]
    rw [e]
    apply sum_subset
    · intro b hb
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      have := mem_range.mp ht
      exact mem_range.mpr (by omega)
    · intro b hb hn
      by_cases h : j ≤ b
      · have hlt : m-i < b-j := by
          by_contra e'
          exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
        simp [f,h,Nat.choose_eq_zero_of_lt hlt]
      simp [f,h]

  /- Compute all coefficients with two short one-dimensional sums. -/
  have weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
      slowN m (y-x.val) i.val g =
        ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
    unfold slowN AquilaGeneral.V
    simp_rw [addZ_eq,binN_eq,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ)]
    let C (j : ℕ) := (-1:ℤ)^j * (i.val.choose j:ℤ) * ((y-x.val+i.val).choose j:ℤ)
    let f (j b : ℕ) := g b * (if j ≤ b then C j * ((m-i.val).choose (b-j):ℤ) else 0)
    change _ = ∑ j : Fin (m+1),∑ b : Fin (m+1),f j.val b.val
    have hf (j : ℕ) : (∑ b : Fin (m+1),f j b.val) = ∑ b ∈ range (m+1),f j b :=
      Fin.sum_univ_eq_sum_range (f j) (m+1)
    simp_rw [hf]
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b ∈ range (m+1),f j b)]
    trans ∑ j ∈ range (i.val+1),∑ b ∈ range (m+1),f j b
    · apply sum_congr rfl
      intro j hj
      have hji : j ≤ i.val := by have := mem_range.mp hj; omega
      rw [← Finset.mul_sum,move_sum hji (by omega : i.val ≤ m) g,Finset.mul_sum]
      apply sum_congr rfl
      intro b hb
      dsimp [f,C]
      split <;> ring
    · apply sum_subset (range_mono (by omega))
      intro j _ hj
      have hlt : i.val < j := by simp at hj; omega
      simp [f,C,Nat.choose_eq_zero_of_lt hlt]

  have local_bound {m y : ℕ} (he : m+y=n) (x : Fin (m+1)) (hx : x.val ≤ y)
      (g : ℕ → ℤ) (T : ℕ) (ok : fastRow m y x.val g T=true) :
      (if x.val=m then (T:ℝ) * (2*D y 0 0 - ((m+y).choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (m+1),(g b:ℝ)*D y x.val b := by
    obtain ⟨u,hu,hw,hlast,hpar⟩ := rows m y he x hx
    let W (i : Fin (m+1)) : ℤ := slowN m (y-x.val) i.val g
    let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
    have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (W i:ℝ) := by
      by_cases e : x.val=y ∧ i.val%2 ≠ x.val%2
      · rw [hpar i e]
        simp
      apply mul_le_mul_of_nonneg_left _ (hu i)
      have h := fastRow_sound g (he ▸ hn : m+y ≤ 78) ok i.val i.isLt e
      dsimp [W,Q]
      by_cases he : x.val=m ∧ i=Fin.last m
      · have h' : x.val=m ∧ i.val=m := ⟨he.1,congrArg Fin.val he.2⟩
        rw [if_pos he]
        rw [if_pos h'] at h
        exact_mod_cast h
      · have h' : ¬ (x.val=m ∧ i.val=m) := fun hh => he ⟨hh.1,Fin.ext hh.2⟩
        rw [if_neg he]
        rw [if_neg h'] at h
        exact_mod_cast h
    have h2 : (∑ i,u i*Q i) ≤ ∑ i,u i*(W i:ℝ) := sum_le_sum fun i _=>h1 i
    refine le_trans ?_ (h2.trans_eq ?_)
    · by_cases e : x.val=m
      · simp only [Q, e, true_and, if_true, mul_ite, mul_zero, sum_ite_eq',mem_univ]
        rw [mul_comm (u _)]
        exact mul_le_mul_of_nonneg_left (hlast e) (by positivity)
      · simp [Q,e]
    · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*D y x.val b)]
      simp_rw [hw,W,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      ring

  let Mass (F : ℕ → ℕ → ℕ → ℤ) : ℝ :=
    ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ b ∈ range (n+1),
      (F x y b:ℝ)*D x y b

  let Reward (T : ℕ → ℕ) : ℝ :=
    ∑ y ∈ range (n+1), (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ))

  have one_line {x y S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (hy : y ≤ n) (h : lane G n k S T P y=true) :
      (if x=n-y then (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hy
    rw [Nat.add_sub_cancel]
    by_cases v : x ≤ y ∧ x ≤ m
    · have ok : fastRow m y x (P y x) (charge (m+y) T y)=true := by
        unfold lane at h
        rw [Nat.add_sub_cancel,Bool.and_eq_true] at h
        exact allN_ok (m:=min y m+1) (f:=fun c=>fastRow m y c (P y c) (charge (m+y) T y)) h.1 x (by omega)
      have hl := local_bound (m:=m) (y:=y) rfl (⟨x,by omega⟩ : Fin (m+1)) v.1 (P y x)
        (charge (m+y) T y) ok
      refine hl.trans_eq ?_
      calc
        _ = ∑ b ∈ range (m+1),(entry (m+y) P x y b:ℝ)*D x y b := by
          apply sum_congr rfl
          intro b hb
          have := mem_range.mp hb
          unfold entry
          rw [if_pos (by omega : x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y),d12 y x b]
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro b _ hb
          simp only [mem_range] at hb
          unfold entry
          rw [if_neg (by omega : ¬ (x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y))]
          simp
    · have he (b : ℕ) : entry (m+y) P x y b=0 := by
        exact if_neg (by omega)
      simp only [he,Int.cast_zero,zero_mul,sum_const_zero]
      split
      · unfold charge
        rw [if_neg (by omega)]
        simp
      exact le_rfl

  have mass_lower {S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ y : Fin (n+1), lane G n k S T P y.val=true) :
      Reward T ≤ Mass (entry n P) := by
    unfold Mass Reward
    rw [sum_comm (f:=fun x y => ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b)]
    apply sum_le_sum
    intro y hy
    have hy' := mem_range.mp hy
    have hl := sum_le_sum (s:=range (n+1)) (fun x _ =>
      one_line (x:=x) T P (Nat.le_of_lt_succ hy') (h ⟨y,hy'⟩))
    have mem : n-y ∈ range (n+1) := mem_range.mpr (by omega)
    simpa only [sum_ite_eq',mem,if_true] using hl

  let s12 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G y x b
  let s23 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G x b y

  have mass_add (F G : ℕ → ℕ → ℕ → ℤ) :
      Mass (F+G) = Mass F+Mass G := by
    simp only [Mass,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

  have mass12 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s12 G)=Mass G := by
    unfold Mass
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d12 y x b]

  have mass23 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s23 G)=Mass G := by
    unfold Mass
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d23 x b y]

  have mass_orbit (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (sum6 G)=6*Mass G := by
    change Mass (G+s12 G+s12 (s23 G)+s12 (s23 (s12 G))+s23 (s12 G)+s23 G) = _
    simp only [mass_add,mass12,mass23]
    ring

  have orbit_sorted {x y z S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ t : Fin (n+1), lane G n k S T P t.val=true)
      (hxy : x ≤ y) (hyz : y ≤ z) (hzn : y+z ≤ n) :
      sum6 (excess G n k S T P) x y z = 0 := by
    have ok := h ⟨z,by omega⟩
    unfold lane at ok
    rw [Bool.and_eq_true] at ok
    have h1 := allN_ok (m:=min z (n-z)+1) (f:=fun b=>allN (b+1) fun a=>
      decide (sum6 (excess G n k S T P) a b z=0)) ok.2 y (by omega)
    exact of_decide_eq_true (allN_ok (m:=y+1) (f:=fun a=>decide (sum6 (excess G n k S T P) a y z=0)) h1 x (by omega))

  have orbit_valid {x y z S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ t : Fin (n+1), lane G n k S T P t.val=true)
      (h1 : x+y ≤ n) (h2 : y+z ≤ n) (h3 : z+x ≤ n) :
      sum6 (excess G n k S T P) x y z = 0 := by
    have h12 (a b c : ℕ) : sum6 (excess G n k S T P) a b c = sum6 (excess G n k S T P) b a c := by
      unfold sum6; ring
    have h23 (a b c : ℕ) : sum6 (excess G n k S T P) a b c = sum6 (excess G n k S T P) a c b := by
      unfold sum6; ring
    rcases le_total x y with ha|ha
    · rcases le_total y z with hb|hb
      · exact orbit_sorted T P h ha hb h2
      rw [h23 x y z]
      rcases le_total x z with hc|hc
      · exact orbit_sorted T P h hc hb (by omega)
      rw [h12 x z y]
      exact orbit_sorted T P h hc ha (by omega)
    rw [h12 x y z]
    rcases le_total x z with hb|hb
    · exact orbit_sorted T P h ha hb (by omega)
    rw [h23 y x z]
    rcases le_total y z with hc|hc
    · exact orbit_sorted T P h hc hb h3
    rw [h12 y z x]
    exact orbit_sorted T P h hc ha (by omega)

  have mass_excess {S : ℕ} (T : ℕ → ℕ) (P : Vec3Z)
      (h : ∀ t : Fin (n+1), lane G n k S T P t.val=true) :
      Mass (excess G n k S T P)=0 := by
    have hz : Mass (sum6 (excess G n k S T P)) = 0 := by
      unfold Mass
      apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro y _
      apply sum_eq_zero
      intro z _
      by_cases hv : x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n
      · rw [orbit_valid T P h hv.1 hv.2.2 (by omega),Int.cast_zero,zero_mul]
      rw [hzero x y z hv,mul_zero]
    rw [mass_orbit] at hz
    linarith only [hz]

  let Principal (n k S : ℕ) (T : ℕ → ℕ) (x y b : ℕ) : ℤ :=
    if x=0 ∧ y=0 then baseline n k S T b else 0

  have mass_principal (k S : ℕ) (T : ℕ → ℕ) (hk : k ≤ n)
      :
      Mass (Principal n k S T) =
        Reward T + (S:ℝ) * ((n.choose k:ℝ) - D k 0 0) := by
    have z : 0 ∈ range (n+1) := by simp
    have mk : k ∈ range (n+1) := mem_range.mpr (by omega)
    have hs : Mass (Principal n k S T) =
        ∑ b ∈ range (n+1), (baseline n k S T b:ℝ)*D 0 0 b := by
      unfold Mass
      rw [sum_eq_single_of_mem 0 z]
      · rw [sum_eq_single_of_mem 0 z]
        · simp [Principal]
        · intro y _ hy
          simp [Principal,hy]
      · intro x _ hx
        simp [Principal,hx]
    rw [hs]
    simp only [baseline,Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_natCast,
      Int.cast_mul,Int.cast_ofNat,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_sub_distrib,sum_ite_eq',z,mk,if_true,normD,mul_one,dP]
    simp only [origin,addZ_eq,binN_eq,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_natCast,
      Reward,mul_sub,sum_sub_distrib,← mul_assoc]
    have aux (y : ℕ) : (2:ℝ) * (charge n T y:ℝ) = (charge n T y:ℝ) * 2 := mul_comm _ _
    simp_rw [aux]
    ring

  have hp := mass_excess T P h
  have hl := mass_lower T P h
  have hu : entry n P + G = excess G n k S T P + Principal n k S T := by
    funext x y b
    simp [excess,Principal]
  have hw := congrArg Mass hu
  rw [mass_add,mass_add,hp,zero_add,mass_principal k S T hk] at hw
  change 0 ≤ Mass G at hG
  have hpos : 0 < (S:ℝ) := by exact_mod_cast hS
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hl,hw,hG]

/- Each packet contains a header and integer payload. The first
coefficient is stored exactly. The other fields are signed integer
mantissas with shifts. Only the reconstructed integer values enter
the proof. The checker verifies each row and each orbit independently. -/

def digitsZ (w u j : ℕ) : ℤ :=
  (((u >>> (w*j)) % (1 <<< w):ℕ):ℤ)-((1 <<< (w-1):ℕ):ℤ)

def packet43 (k S : ℕ) (T : ℕ → ℕ) (G : Vec3Z)
    (packet : ℕ → ℕ × ℕ) : Vec3Z :=
  let codeAt (y x : ℕ) : ℕ := (packet y).1 >>> (43*x)
  let pos (y x : ℕ) : ℕ := codeAt y x % 131072
  let zw (y x : ℕ) : ℕ := (codeAt y x >>> 17) % 512
  let cw (y x : ℕ) : ℕ := (codeAt y x >>> 26) % 32
  let bi (y x : ℕ) : ℕ := (codeAt y x >>> 31) % 64
  let ew (y x : ℕ) : ℕ := (codeAt y x >>> 37) % 64
  let decode (a u : ℕ) : ℤ := ((a % (1 <<< u) : ℕ) : ℤ) - ((1 <<< (u-1) : ℕ) : ℤ)
  let read (q u : ℕ) : ℤ := decode (q >>> 9) u * ((1 <<< (q%512) : ℕ) : ℤ)
  let data (y x : ℕ) : ℕ := (packet y).2 >>> pos y x
  let first (y x : ℕ) : ℤ := decode (data y x) (zw y x)
  let more (y x : ℕ) : ℕ := data y x >>> zw y x
  let tail (y x : ℕ) : ℕ := more y x >>> (if bi y x=0 then 0 else ew y x+9)
  let field (y x b : ℕ) : ℤ :=
    read (tail y x >>> ((cw y x+9)*(b-(if x=0 then y else x)-1))) (cw y x) +
      (if 0<x ∧ b≤y ∧ bi y b=x then read (more y b) (ew y b) else 0)
  let fix (y x b : ℕ) : ℤ :=
    if y+x=k+k then G y x b
    else if b=0 ∧ (y=k ∨ x=0) then G 0 x y else 0
  fun y x b =>
    if b=0 then first y x
    else if y=0 then 2*(T b:ℤ)-(if b=k then (S:ℤ) else 0)-first b 0-fix b 0 0
    else if x=0 then
      if y<b then field y 0 b else -first y b-(if b<y then field b 0 y else 0)-fix y b 0
    else if x<b then field y x b
    else -(if b<x then field y b x else 0)-(if x<y then field x b y else 0)-fix y x b

/- The correction table vanishes away from the boundary. Testing that
condition first avoids unfolding most of the integer packet. -/
def screen (k : ℕ) (G : Vec3Z) (x y b : ℕ) : ℤ :=
  if x=0 then (if y=0 ∨ b=k then G x y b else 0)
  else if x+y=k+k then G x y b else 0

lemma screen_add {k : ℕ} (G H : Vec3Z)
    (hg : screen k G=G) (hh : screen k H=H) :
    screen k (G+H)=G+H := by
  calc
    _ = screen k G + screen k H := by
      funext x y b
      simp only [screen,Pi.add_apply]
      split_ifs <;> simp
    _ = _ := by rw [hg,hh]

lemma screen_single (k : ℕ) (g : NormCode) (hc : 0<g.c) (hk : g.c≤k) :
    screen k (correction k g)=correction k g := by
  funext x y b
  unfold screen
  split_ifs with hx hy hz
  · rfl
  · have h1 : x≠k+k-g.c := by omega
    have h2 : x≠k := by omega
    simp [correction,spot,stripe,h1,h2,not_or.mp hy |>.1,not_or.mp hy |>.2]
  · rfl
  · have h1 : ¬ (x=k+k-g.c ∧ y=g.c ∧ b≤g.c) := by omega
    have h2 : ¬ (x=k ∧ y=k ∧ b≤k) := by omega
    simp [correction,spot,stripe,h1,h2,hx]

def stepD (r s : ℕ) (a b : ℤ) : ℤ :=
  ((↑(r+s+1):ℤ)*a - ((↑((1 <<< 608 : ℕ)+1):ℤ)*s)*b) / (↑(r+1):ℤ)

def stackD (h i : ℕ) : ℤ × ℤ :=
  Nat.rec (1,1) (fun r z =>
    let w := stepD r (h+r) z.1 z.2
    (stepD (h+r) (r+1) w z.1, w)) i

def blockD (m h i : ℕ) : ℤ :=
  (stackD h i).1 * ((((1 <<< 608 : ℕ)+1)^(m-i):ℕ):ℤ)

def valueD (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  (((revN m g * blockD m h i + radixN m / 2) / radixN m + radixN 1 / 2)
    % radixN 1) - radixN 1 / 2

def rowD (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  (allN (m+1) fun b => decide ((g b).natAbs ≤ (1 <<< 328))) &&
  (allN (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ valueD m (y-x) i g))
def delannoyP (z : ℤ) (r s : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), (r.choose j:ℤ)*(s.choose j:ℤ)*z^j

theorem delannoy_comm (z : ℤ) (r s : ℕ) : delannoyP z r s = delannoyP z s r := by
  have aux (r s n : ℕ) (h : r ≤ n) : delannoyP z r s =
      ∑ j ∈ range (n+1), (r.choose j:ℤ)*(s.choose j:ℤ)*z^j := by
    refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
    intro i _ ht
    have e : r < i := by simp at ht; omega
    rw [Nat.choose_eq_zero_of_lt e]
    simp
  rw [aux r s (r+s) (by omega),aux s r (r+s) (by omega)]
  exact sum_congr rfl fun j _ => by rw [mul_comm (r.choose j:ℤ)]

set_option maxHeartbeats 1300000 in
theorem delannoy_step (z : ℤ) (r s : ℕ) :
    (↑(r+1):ℤ) * delannoyP z (r+1) s =
    (↑(r+s+1):ℤ) * delannoyP z r s - (1-z)*s*delannoyP z r (s-1) := by
  cases s with
  | zero =>
    have h (r : ℕ) : delannoyP z r 0=1 := by
      unfold delannoyP
      rw [sum_range_succ']
      simp
    rw [h,h]
    simp
  | succ s =>
    have hh (t : ℕ) :
        delannoyP z r t =
        (∑ j ∈ range (r+1), (r.choose (j+1):ℤ)*(t.choose (j+1):ℤ)*z^(j+1))+1 := by
      let f (i : ℕ) := (r.choose i:ℤ)*(t.choose i:ℤ)*z^i
      have e := sum_range_succ' f (r+1)
      rw [sum_range_succ f (r+1)] at e
      simpa [f,Nat.choose_succ_self,delannoyP] using e
    have e1 : delannoyP z (r+1) (s+1) - delannoyP z r (s+1) =
        ∑ j ∈ range (r+1), (r.choose j:ℤ)*((s+1).choose (j+1):ℤ)*z^(j+1) := by
      rw [hh]
      unfold delannoyP
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,add_sub_add_right_eq_sub,
        ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ',Nat.cast_add]
      ring
    have e2 : delannoyP z r (s+1) - delannoyP z r s =
        ∑ j ∈ range (r+1), (r.choose (j+1):ℤ)*(s.choose j:ℤ)*z^(j+1) := by
      rw [hh,hh s,add_sub_add_right_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ',Nat.cast_add]
      ring
    have eq : (↑(r+1):ℤ) * (delannoyP z (r+1) (s+1) - delannoyP z r (s+1)) =
        (↑(s+1):ℤ) * ((delannoyP z r (s+1) - delannoyP z r s) + z*delannoyP z r s) := by
      rw [e1,e2]
      unfold delannoyP
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have u := congrArg (fun q : ℕ => (q:ℤ)) (Nat.add_one_mul_choose_eq r j)
      have v := congrArg (fun q : ℕ => (q:ℤ)) (Nat.add_one_mul_choose_eq s j)
      simp only [Nat.cast_mul] at u v
      rw [Nat.choose_succ_succ' r j] at u
      rw [Nat.cast_add (r.choose j) (r.choose (j+1))] at u
      rw [pow_succ]
      linear_combination
        ((↑((s+1).choose (j+1)):ℤ)*z^j*z)*u -
        (((↑(r.choose j):ℤ)+r.choose (j+1))*z^j*z)*v
    rw [Nat.succ_sub_one]
    push_cast at eq ⊢
    linear_combination eq

def Zbase : ℤ := -((1 <<< 608 : ℕ):ℤ)

lemma stepD_val (r s : ℕ) :
    stepD r s (delannoyP Zbase r s) (delannoyP Zbase r (s-1)) =
    delannoyP Zbase (r+1) s := by
  unfold stepD
  rw [show (↑((1 <<< 608 : ℕ)+1):ℤ) = 1-Zbase by
        unfold Zbase; rw [Nat.cast_add,Nat.cast_one]; ring,
      ← delannoy_step, Int.mul_ediv_cancel_left _ (by positivity)]

lemma stackD_val (h i : ℕ) :
    stackD h i = (delannoyP Zbase i (h+i),delannoyP Zbase i (h+i-1)) := by
  induction i with
  | zero =>
    change ((1,1) : ℤ × ℤ)=_
    simp [delannoyP]
  | succ i ih =>
    change (stepD (h+i) (i+1) (stepD i (h+i) (stackD h i).1 (stackD h i).2) (stackD h i).1,
      stepD i (h+i) (stackD h i).1 (stackD h i).2)=_
    rw [ih]
    dsimp only
    rw [stepD_val,delannoy_comm Zbase (i+1) (h+i),delannoy_comm Zbase i (h+i)]
    have he := stepD_val (h+i) (i+1)
    rw [Nat.add_sub_cancel] at he
    rw [he,delannoy_comm Zbase (h+i+1) (i+1),delannoy_comm Zbase (h+i) (i+1)]
    rw [← Nat.add_assoc,Nat.add_sub_cancel]

lemma polyD_eq (h i : ℕ) : polyN h i = delannoyP Zbase i (h+i) := by
  have sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ a ∈ range n, f a := by
    induction n with
    | zero => simp [sumN]
    | succ n ih =>
      change sumN n f + f n = _
      rw [ih,sum_range_succ]
  let p (j : ℕ) := (i.choose j:ℤ)*((h+i).choose j:ℤ)*(2^608:ℤ)^j
  have half_eq (r : ℕ) :
      Int.ofNat (halfN h i r) = ∑ k ∈ range ((i+2-r)/2), p (k*2+r) := by
    change (↑(halfN h i r) : ℤ) = _
    simp only [halfN,sumN_eq,binN_eq,Nat.shiftLeft_eq,pow_mul,Nat.cast_sum,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,p]
  unfold polyN delannoyP
  rw [half_eq,half_eq,show i+2-0=(i+1)+1 by omega,show i+2-1=i+1 by omega,
      regroup (i+1) p]
  apply sum_congr rfl
  intro j _
  rw [show Zbase=(-1:ℤ)*(2^608) by
        simp only [Zbase,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,neg_one_mul],
      mul_pow]
  unfold p
  ac_rfl

lemma blockD_eq (m h i : ℕ) : blockD m h i = blockN m h i := by
  simp only [blockD,stackD_val,←polyD_eq,blockN]

lemma valueD_eq (m h i : ℕ) (g : ℕ → ℤ) : valueD m h i g = valueN m h i g := by
  simp only [valueD,blockD_eq,valueN]

lemma rowD_eq (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) :
    rowD m y x g T = fastRow m y x g T := by
  simp only [rowD,valueD_eq,fastRow]

/- The two parts of the lane are checked on short consecutive intervals.
This bounds the size of the kernel's reduction work for a single theorem. -/
def squareCheck (G : Vec3Z) (n k S : ℕ) (T : ℕ → ℕ) (P : Vec3Z) (y b : ℕ) : Bool :=
  rowD (n-y) y b (P y b) (charge n T y) &&
    allN (b+1) fun x => decide (sum6 (excess G n k S T P) x b y=0)

def segmentCheck (f : ℕ → Bool) (a w : ℕ) : Bool :=
  allN w fun i => f (i+a)

lemma allN_intro {m : ℕ} {f : ℕ → Bool}
    (h : ∀ i, i < m → f i=true) : allN m f=true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (allN m f && f m)=true
    rw [Bool.and_eq_true]
    exact ⟨ih (fun i hi => h i (by omega)), h m (by omega)⟩

lemma segment_join {f : ℕ → Bool} {a p q : ℕ}
    (h : segmentCheck f a p=true) (e : segmentCheck f (p+a) q=true) :
    segmentCheck f a (p+q)=true := by
  unfold segmentCheck at h e ⊢
  apply allN_intro
  intro i hi
  by_cases lt : i < p
  · exact allN_ok h i lt
  have ha := allN_ok e (i-p) (by omega)
  change f (i-p+(p+a))=true at ha
  rwa [show i-p+(p+a)=i+a by omega] at ha

lemma lane_segment {G : Vec3Z} {n k S : ℕ} {T : ℕ → ℕ} {P : Vec3Z} {y : ℕ}
    (h : segmentCheck (squareCheck G n k S T P y) 0 (min y (n-y)+1)=true) :
    lane G n k S T P y=true := by
  unfold segmentCheck at h
  have e (i : ℕ) (hi : i < min y (n-y)+1) :
      fastRow (n-y) y i (P y i) (charge n T y)=true ∧
        (allN (i+1) fun x => decide (sum6 (excess G n k S T P) x i y=0))=true := by
    have r := allN_ok h i hi
    change squareCheck G n k S T P y i=true at r
    rwa [squareCheck,rowD_eq,Bool.and_eq_true] at r
  rw [lane,Bool.and_eq_true]
  exact ⟨allN_intro (fun i hi => (e i hi).1),allN_intro (fun i hi => (e i hi).2)⟩

namespace Cut38

def norm38by1 : NormCode :=
  ⟨1,
   7,
   (digitsZ 2 15),
   (digitsZ 5 264),
   1715900313868560848107130071646450309777357381086736221869111858682918421973048481399956135000,
   1,
   6390012768846520598350952386811380953610878887167005690240572561735188203427632544733436646740000,
   24022604394159851873499821003050304336883003335214307106167566021560857907622678739599385890000,
   (-2119040669156545308009809700782974257423812977193132336982766487420252587200),
   (-7966318305099794391014322183394640065503056305237339612717167245940799200),
   (digitsZ 305 652825372886481041768042116487859707823689029332233794004165343925163175372953587632271153459286623332674259263512396085365184782703282102055616462994673960586148760283252120175741778),
   (digitsZ 178 53931231458086346980678472134546886928312987639365814580804198728384721222224955862817186078309987737041582780954923637560978247454479014791987552798898673667314879679058066723438587453221829538789377424169289524609280749411515014090478727115332915632932424845511066955286940109705803144469547736144240516032327412193528425634714712556770965457345844813183920492706708437458862051150930602923540600440885886034944306907870336287593130304153736399072260944978155004198585145911973673999966988748055251741580092270534428818986285073900079496520939623119829694851496348943843363252927831080572629723600009591650140572311080078036641664515684234084181872426480736182029654614179996083265144863270896989556299567299869628642777562561240101980644375677727707659243301353730495227847730510758708717655486895423477151680737221399654898298177613425149410972584622027048738893456715267659100560762975549923254425227831557098358380753486086716782800340055820576035220046629948203901127344745662229590584789573210947183438176141392817360307558324914432633788787954421303748060393691083653598791819512125526570057300548852153355342835562720566042673845985056675739139645314147126609611788790625812827756284940540360425154295145028903629237916756399295320903444729020647702683964864927161955755548555458523923244485844200169302694581944046093867026473202912062733616877027150554226055113756034065315525114292036037511072546116911689609626724513152082109690930345217077326681875700902609054155556822240073447206541586489175197046650226082836747251463641713708463678155707048421565827058390100843120118702649358516517984194008894383092462924280160001160775755370893818951223076169478799257454906318394774977658230365036704157803155153556991009786725746621785741977641013461342873628676285262428946781634322922981552588082526631834585172647545037863592576005345305700965478225557687951356606359378145830705382605831500755990938640601566466142524372982039808695243909789818034753646376195538825269398129421610813160548540556285778563559145283485534703337855802414300745598259322418015327384372720492289613088)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm38by1_valid : testNorm 38 norm38by1 = true := by decide +kernel

def norm38by5 : NormCode :=
  ⟨5,
   3482339840,
   (digitsZ 48 248670231167526942159108172245359035920956814828934063148891222392307463038533760307063),
   (digitsZ 39 1219861276447304078036945036181413538710877916310737392204906435760128),
   174997425384651185813639446639924117919617647337624457460330026382795000,
   17,
   2306246512160386450291939585535418670510363069127476995427754518021556440830919548150743040000000,
   35666212800921012426969243198323753826599744287404259683946298518441550637529890816000000,
   (-764791922825917253846916423056789650363071525341212766009769536992051200000),
   (-217666561027232302265690464822284433079937956787611991029632204800000),
   (digitsZ 282 110057096392723177462493533370254979057746551694253478254146873750926310516407049127751229370404253973439664561099897029802414222138431535201358330431143072135895859353945189925326331276912319620302011159698993895545644563452041125760337655834019961116587381081832552820824912539687598091219932087718692157373605879704363319100861995827330599857097203297059472105768080929884522089487624247876867996218800752494588815383920496803443368931092084413539798006903605831361676827678157352310016653252495164838720805),
   (digitsZ 185 831669174640632522087856469170661766873562073654311855710056223654717505371126825641573772884058747260639398293711455049821353181880428826863687708878283676340432716249358601408993573212384773466561003004086516285846809603894418854788338888496259977923692402187046486983566641005683623785970219135085098349533769418310315665865280524482728265575675087245493694348956374464064436968237182688005391743760405472066597565214120791371545744052389161901233764203140902377411488312837628030688991525594683716338608535552808050269461242289337325788549374599071429045367959236606456580256040799314106094688207546040706462957550443961144802456770032500135217083509067603769195461917972155060296254328208806952300615784975385345914242306963097906435890520432082671100607467218494330661293829376762068889567481507649350083645499164387817874710340544245736017798905915785144453093363883309488366567940207969431513338051681376055277337130199677353735443330734800791127212041257584554806906902019327022415740060427295971578321674889878741399094182872159357468952139307539916756892330620279865196443598716194529823071569983931225716450672388594334903038960496256582685133473376484341392934049608830569635458912877134440020303902451268709550374108743135203985227773568810986538166193399239633613132135365099377674434784354044562221862362197378918494511797418740520734940643852829500092534278122873975291087387446845649550156507421608929779390347919123868618086102809869667604096472603126522793977730140118475910340480578932442119650430032849520836852137825317499079795600577550450598936102507693193791241976809969858454720744324860528847685608649868714154626987636645753355205053104733157452670909892561293268276591046588086768908240770493975996858754403961289970228795091470298260280037155284317416672974978306533757673991345829682623605662542173566953568045746803218238836790916682136942216915462953100472011807819298022688828348172430682065653723606643240988037802386794309293425661292565745278070033196823100592629571397526853369633663915477200092943806951912352075344983766493877276913545664973925769865143657955565920565607244068993660085208224383149207826291001382582833786579320832)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm38by5_valid : testNorm 38 norm38by5 = true := by decide +kernel

def norm38by7 : NormCode :=
  ⟨7,
   51500017055477760,
   (digitsZ 77 135971779356720092816505804039279799578511829723230772402856012939460551716872829204080509465803950544469650430577095142798226144211430613678538980064795919547353840465469136906998718960),
   (digitsZ 66 84387303929548413876109960360358895276596041925035164378907565616103554996019303173694421316889258618858811416402324000805627268357700782684982172741776015360),
   88834779561174729268625299186987090020868741452701700,
   1,
   515092894475265836074627525703210558137429123978035338109907265721898098195554564831182848000000,
   67317771470991728618184097695052739207503394324655276973833657220040116795468677120000,
   (-170813867087730307344821322469880499342524355392078348048303861991997440000),
   (-1933556737084644007955162630953654407899314012014589290290872320000),
   (digitsZ 271 21477779280729290984746581970151084327155011582447682457145999577536635031558064762137468031995030302383319535547241967517999979643189816762506008443711742856535969693634757430064890118986315088549235140503331650789947424204190237537991844821317419860434753134502109752697333044084878982095746867099711350978652452910505932664484890733091351167439022941976200426424035195183887063632017059276509970390283620104420847849911591259553245218940891291047914235245453798403816053732427649210059673570263697952199140922226182528562690865180390169360430471025001273287692757587564461645884528198289013476413771101214716176692360623647443919635857136121510836160),
   (digitsZ 187 255396774025513108501184933006406288501523314191732945838275742926698278062114855531333062566190569354213962169767141540258649039713311803889079303718823328315131791032082968047253142119131876439394111442287384058574868733858617919524639833114841573186416049706466138790185986820858475469392947404016169759230764663387061470290958660826066593309998771614773730196140556490647028360427400246977682320897550391507324913463205557429695749782865323973976565440649025541149935955356705937186273606480743942113422870924425025943128245628832730678390487119557508182728126035693282287591915598033653131977409415017294983029860295113666297051648950479145639968499203544153720018316349813007610251658906950777193957047129154047524741148375877524614555543804788375888585049033320390194314400741725482746149335377051098901766154116880889716973571816883051247026274462833387944470805746100695459652691885852019264516701066674244734620964461263290340129170508493255307209671989065564334325240571651421519210016476126089707367213007102347843979415089857858621618425291172960364323428182073517024521613485267218262729501282780032899800604115757901250446604924873726714380081978300317365853379185650075235546338516943724878911994669604487837031483144412774787370367058012504191928272683654419255572769918252391665118071219567809473486599785218077824679248269387996598781299610390800622607861719494727493803089220096407731848890531826125517722738577635961871871307619250874730630454621842995927717194302487733800473544630447908337692966689186452960342691831068765969798914634579054180365233497356367822189827497654531847799921536212177263915379194661932574401418914390149954051706515543217032340728567936534282854572638633945717772186338718993304556723355823219683297417021655778851947715063629311497682602880563270631959220134454210142710411631439211452022160353811604588638677396912228685609543817822566928833168675993171517344307028096139827251511516767028878837074849308519285070415013017653116808167041421561743176260296940611199334067068752769598393813350834186630272095295312595369732688038731222411547152637593814883065265686017950704926170581135166403134715043990895340517748434512191353903419167023824896)⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 18000 in
theorem norm38by7_valid : testNorm 38 norm38by7 = true := by decide +kernel

def extra38 : Vec3Z :=
  correction 38 norm38by1 + correction 38 norm38by5 + correction 38 norm38by7

theorem screen_extra : screen 38 extra38 = extra38 := by
  unfold extra38
  exact (screen_add _ _ (screen_add _ _ (screen_single 38 norm38by1 (by decide +kernel) (by decide +kernel))
    (screen_single 38 norm38by5 (by decide +kernel) (by decide +kernel)))
    (screen_single 38 norm38by7 (by decide +kernel) (by decide +kernel)))

def price : ℕ := 7237005577332262213973186563042994240829374041602535252466099000494570602496

def tax (y : ℕ) : ℕ :=
  if 38 ≤ y then (236886021707412558666174128420015526530671425721887294751595873940786249655129434518042817663214953613686361428349035031866080924304055186910187471877116651073353860760165570748128224696421843036203108251045471058497864891236301830642447311237664288766049237619893729601519199433807854512910007950787489729047467206991721961859925013035657322357516855899598931576814494579573010398219217446370887672862733223367408691965728337808309428408236484916292585760983265307565384484893439859424809198554095535577255530939351642734976771475762990942276157873381268350931779906603468265557204104433829941373816117298466676603058222557145930486195257537477547243098808404340241720899771872423384929540687107354759552768426665207844509923857982413001559428864726578563086855297318465003418422601355822515608946251058972408378119632554159820103057963454442752551156432685365138690911186403552537515534088020005993047789465327095633132313004722470196464879841313166842204373164636066254251122709563082721585368196886671207165397089902445896587684801393342851326448128879221632018331937871069177808889177072331655442356479115273233710756548328726130344912392245657324526550689879583559985946331021688047301243413774569989159614698425253227627182219593089915597282235967131472464754341068383257084332172740006867927484000793648228851353920173915733502582942508896080843392170522164548070451490807630710298737423276219170187850285103881172650515618826126384156020464856506490097454822799557062446456625413597780794091785483248390971767013631536774785512630504128455656784732896529713548670333340217030290713105055320999353698026408372099058411473018860850280614314331488108055769169064079305966235141709029180124402636297657416201880026629038936459123657360757272669083260673214155242385694166209577520508316265376390318558083736485951928352832784252954471108676886723569822051287893969710560538901226783842931574368799817208360311484628471443328931306367645668385563802491379442645262052844521059128721555503555763029315644385541861482817010615662416578932576249966473752966594585516660385058455537809148955006959053580185987767540474515947900135167162040731224045216438433346167816946700237412258655974765516876539737720971106765902208414527307719603097978473793494736677809983218480250759013823491114298502601942769974584788423169933003463087479822690540402587746249657659353283148389630299671211784253139045639752166488205632127672960472973084126820262332181700051231224488274345957891812980842787529765774996753745977141987048050969036281954995522737654466952982234612312225487882635707221719847673781744298956528727879668663654218271019112858023755799540340787265406105093989352745733323601635107422056180885725499682376924985528922233045138921603885356188907750842383666716270603115199471443390699228743855788714156718748044010455431108039603028172954558050726105936393419828064604496615286706372771351693446682680239319287124761736354816897577638443431696459643932633519150060359415387991619420185355778580426984848019411899423752065793041782052063503752405831507978499217310784304288436985548372107445978111335298712648448833716653954639705218084782691289025423057525757480116690722158108212821098168667573635017689721349052797311583401423479717429066055742617059230410789689250705519761944140307741172033864783412546959441987657686286840562397444282389646670242290767473690161109831909462005882429864367600662381813881003097556428417049901512595933137713010394185284331251687712120471916815473068693722909051318925040592875144276785588362283773733949967185805395157250553788704144666519376899547520278687751946004439326439209169329879736193240961671968095011847884269469647416441679433801590278568636403494386902470593318298339048281351976331262296064 >>> (328*(y-38))) % (1 <<< 328) else 0

def data (y : ℕ) : ℕ × ℕ :=
  if y<38 then
    if y<19 then
      if y<9 then
        if y<4 then
          if y<2 then
            if y<1 then
              (42074112, 3487187033498551367769076273181476173985140441717624857069273034567624013750260866993969513460715)
            else
              (13340476359399951171584, 135512307853444501904006010682348581058850891312677726765306695012026275961116080946029334070149758588341226149505377012234030524090993756121423572763261889377033316443447932504143570845467983418644678156802765629004712114864934963926232711495227346253376196989028138829974924919283650049833905625531559609757930310126916596310778169425911302410950278207617761575726207131163866499522289002345568557495030058345302697093378553261068124762439995096686036262568852928917256344053327619205356375227177402793886817841526366215861662267777041319430098695873938407286893127254375195191704172579249695420195285534039527744229020354912099049100496327106479512943114577099683400453356218639414920340497184657120598715800962948731077137722404426739479507319990870645391694145420775890132152784419276191751377372551065199333093176006420223594006840141918478294046115114523692592980843664921290574280994422761943201935748720584978045049349782286935501407150459612753084350166860416640075702461259068736014057777284222665180888998347838048596737860921073877888264381261937334885636186979419436713082472984819263649265091487213999065778493536463391564990994638484262169120935068674764925369901048146470019767001759446282984139903003379019352557530512475237545530930322831540014666028528601419351435111263851675417788535322450758301483725183019300198816484095437703759704334036424910084916997594821239061529179373558581036668260832763680253806712945966217228111333433446974710687186419163039071069003079216980544715470392287900412237840384)
          else
            if y<3 then
              (101645639798669802381095329711390720, 1899717772786256557522016445192798613852861506847762797550172780307632493037128370980111431507928053963219070632551847422143446635772309873073990863813488322955353452488756000686666102795692019347331787554120000183743165352068198297908859009728065139709074180376451883120877316481930507788379162696155634019202340645828339433650090717689417485401183306223517306849099516779180943269492992543352181516907775490178975986909325494947690697896958299658698773614716023056350849616185502352302244813949694878100315413316262988872314654521178339606677906656124970768989956966615742626240069565672222326847155831934241900359036087212380152066961145047042866807560541503919935026928616977193426447000497905688771489565764071100179465332393988378697689895079179148039060364754481146409589488726039628121566837809994398661983417319328516176058825076845074625202980888423179878024346742184246441017756654829791765681009062254773089968315820964431702990199956130534340801321204684235954515398240675355690440673214288455936889554108977767880634972600023324895785506171862764128388216894892765614130535276797037008837558233272179041791615195856389116970058605995709194295922031985017686602959844320951430696515849632915852701513097933458753540461973559476404399749271682349034651235838638953311145463237804267916203989627857348440037581457035574841348542163005899829581535774079739741512814056920082159076058411241562136519248702605847935271372152444396621917845903010816292771559369851594552221845927355253293546023160177201885796009366545098879148476131208874363414756704516310310157875846831592652267084835568867402672647596195126664465736222297688743866386043657759882200966856632859310372659129461745440354709683184287795724734953725515516590260331547707228409676065135433754784847691855515110432596742090634805235999829598437622388103627822169871450087002738546022201123884654472862230043761341643036763200782649594887755139900215425204233411655334216729177773318117719348454621351525773561833624244297680545925897783214310246240796169497214976)
            else
              (938866039490615590661364168454207732251818459136, 2561939846448248746851882516534082700466404011818841434065651350040808634005392038293552933749936561403639483675335070675745965168587464922052217414650684485206121258064511217024811672891653361639489652047992107566128451375061301320079266792114450404225353690701768352335775874374455866584487012327486055791261834317503438672509391261432637903100162813416021755995456073323194238291076643148194637845567562165005716361766293803981843231176191815540786998915042916089276321398097211860620306934628171373265891381096703914777461556977092060212150006064179562130847362503809455298616506947735398447240601245247427718992745302455858758187906596107217182665874223629121472047925153508860217996560641254111874280034775890659705854852718580602438639999359554823547220755014703637149461880934629376486116522203312943761192951666553473753010541232986273433156836238596851312143826095968505625966631968017538742958894113233460253261867189478378663406695640563082004369550610302399966563666132163226015272325041486225704890132477363200170578437594140055538941035150596135578968024923721320524392084211127574812479944652471065417416653839334380545854026122888399705487055211693279450433126173159931889541601657450277585220403681268430809065508024467372070907455582666943696133875656613634775945773742144566130681773976846031055478282670728456361475014000634015089868332574909518381156812883984426410161394749674123026515248095715392829087068146199401602419345241728726561449449600018040507593474852395548952147983612767920378533568943695024265040197321720598817406061154417703943756391222526787720265239678817124113826571179576733021811939389391586703009359087405790110093942751982974154853973508788767271942056408486423648151830767103306265097167784209518520929325751677564379532143675085986258899179404262481904417415284782070202404091788005684313008977537714381044688533847482880524709789676175033451439048616996373129609204042601772139907272361525757802898488411375276695807476885195560600816275799017241151583027602305831859594279177970300670983954070965591410194283671770523945383203749121491316806963095706519465529270823105319454776834659366862719724452249122592975414494198020726196276490933116161117443690758865764349455683942826207740077454284438605375716172112324908388262129344169998828169295367341217077446878541725345036236656626237139193848589390738169154936032816686036182568735737545321359812007576557048160658527004095176903096967303271482852220782771356008556078396705711684234391551400350744784259830863957240375783540729114758710675993792370149701299769909398313078667905754446415673076917030276013717554942049801635781390800024546570370482518129542721104870703601189037390062256430287135088742825643722635527659088919550495525703355892185779318816768)
        else
          if y<6 then
            if y<5 then
              (7851923180801931085097282750802676205575892295999727034957824, 61531478173010089992711988513652001515057063039182204448261114976919104494607770159941019209484959246274012564603926492886640950245018147283509833984711852356839821415432481141343650674198348437823292406706525330544441870647466608493819665833260160689172022693285093448681104241262792528239236282821559072504533621660121934201848819053629391303793784961558080449760592901702477126175650525420935025178716628391893469286469161511591577478457595917500556482466551474902454785381477042454925351727713065954064356139977497774814228918697548666261733091458046537937937854098135243159261981338106204372544274615711111585354269421024837488673619374870537135885242033452968033769524518491929163936184109443538829069180703160540460622117258430982607095788964827147084174629851115350795289719215993546447131125630238008635227607449072771253218539247324963600017393856775189212482614084485911042241610716872250339090687733905153903316389759070179685334347124786149825279718508194390503383457078535164457088544241260429878023166895516064074152077057059351018184409615945928750986000665090275034958945807746091312399683083617662961896145783254243232153386196554261280422953459503354199897760577716083326548542668459067306294153145861585597382807061307036891993239224569834019997914011537829004719068199527379636834288379978103970898536810421770062802839458943698445827050913387670026457842358693743414177771702048954003013699816369358517507124128556154148856543637352201909174252686638158858718937619923847536880937027106451262761305584410109658374368609176553343268208174727777461202915219538828578842019034827350761982518669599571329879105199579733146027108625735415465045612620025892554613248607745393858105539020297522130033008819987734514190711312093380463566204122190614274925389092156932909441518718544202559475939160653764758074847437720493598285779544629821281504102210014580128471310156238496112281142211072983849029349803737397408248211877100730726785647904136142145576235504582366170748997366417688189299749656037120535490787696848172362692115361041966447074712991218223238436442681443524410658813040537112422846891587251480426320174564755533635310658794358073156948534995004893927774024018002094674921712110164833993046636848598661612890990206780684598576871797075954422769855360385740448607484041152444261844386788567100931557821452848002415206411240838976430621269759478892867632500719277237251551359585107800367187467869347086480253593466625467258392047249470416079602657913737301678997224322649272513907415476531391645692097010751262667638515333168037719936573893855946116993945235577794642138986088175857095071417251210666440416381884857941165798909707569425228470690255869330345326535098889489652593992917574877847318001946406611860741155357932460279735519746357897312895039009213280278292351952784760871731540614815328023191165454100717753162617037545220240329311715463877005225884949968916459678486728780935365962838759574165958803150912629814560974103449520389170268951397597527861365829680177181034910117794670897724728286386723620385927559069151302362848836725704942665327946252264381879308843560390479772338570326759333727217750321268553390231271729689446745448968223785418818614002824048515317327935895461451851287863234938598172610514077637846845484311700882511641863061411925702329317443170205872346664873466001920309972448622531313664)
            else
              (72524119298457696828130204066353131096737482546827136840937007658994106368, 17721291201501526201004899511492093409926671022512147695106454716614056230790913118850112307520273570622709482046023479218184001205989611720247583710042066787004650205389330436533906699018205349289151540929830407556259780608339304106268394263763105509256012855369476209710476742430975637688187119659798858317259200533167940455081660029100531600757423462745614345211941010871638409359546917982560735682476592773755004146845874607118306270961726318791812737531775357202046834128040535458057174397228055087806349051447306120497450235840714523191605132583657921267313323659659070347096341145951471062958184099189707097148865729952157952308495473188288876451036322662947706403232453228116250858079219842484902435238779719678041028272683433013417262293793274863894841115404489650701431133095245669344525921937460642585717339706186447374648020303428254878758554089397300646621809630957931550306999919382698180284594773080136453972797809726706832326955107127213742914981084676027730723649617569892447854339117234236144215559353536967551512759794579930730382930377999965675662035103286615529613050941184000527430709077614625010511298731783945407664715487347896343822061257633836586068875806189634943862077891462201033570691742496890839674193293293583322612511113814593893032386462184697245354397853422797384133075075134551292356886599852366716765585723850530358775151720369841155396569475656021043743637175023155794195685387124760986729407894334630843237686048603886834272896657795513537122660420219363338502368676440723191440286764107423109486761449320373267904917286411230518872134346666227690044287698085668609695669920126160845555264631679728636430204704533295061878733492639195066650128158503817924354246750695327445894581662508868291270994703737594184211844713094914474160373277812035851205308201270537957612262271174490269074371454574594756651459980879973096116905783461071807638837774427195193588746832539052120094603984739999655103444846449002523320899127609570149953656973120193402669667246581858991046182345945040774240311250999995835842412259964338151133622675656156155710254911280519825800518851363637302200531317665065776681492076202341030408709931180117428266410325949365958385868419105320589807705277773167504573787229701013174630635489518944875336507692409743244444936876660439299662233244985480530295743164112954030434453491472789416568178267309535303810170756455982617914843126537375321877054004297077227665001584392117821230048887094012524170945666351008053204403483000929212104795860355542014634109425372989314751489237818904707594646649289441463268498367879306029042220799166156637200395798764674549346679993291525699473257276607412021861682003857016200124278350072336550619902774692453412887513277822420098338253901629764859516996159596909375067564190161390302018285924904473928510138994672390858304557557480946787507367043058126632568439752396117435353342778828358335154691432167406907924949868228300472888394050520504751691535752711233266473009010100404881375387102197194442748985669468964752587347203861474779656404277190045919713326276192356751282442471238666226118806203672318763537825323832302652411648562963429437893294263341154195252149026188451144242913001606260754305517234307818293282124991841170017904910816342783250769069000249950692967036623378226452328059651042212454317815638721414973559059822429387735175199277854170950527448429745559749287688455275206005586002389472163995142371566163948899749589951262317393463346605070449831690196992913668564010382093578107002488074374786759706389240354306605970232154843134963126811176487943708185460753412288472718269664810353947094367992112948367573591351525286380343729679293212080671570310155087607774764325084281677625000055928294189590082929211089194136156256740583707489769846633575595484650288554611836182656656800307667916552915178315622207140645810509277403998528073141069661917472620151549080533560515267376682662071654420578304)
          else
            if y<7 then
              (606543319596339127378311291795165436517321284784100348514997145024845517133835078729728, 233788553079803445533520862576785565027038612546099765011125662968859451026856053194480102821372273130323544419497515128925999982418253676842766018270663737836996750861710332714436761872209506375018893481763748701731364129996630948017196875570253378491262703788599151223622564106447621817683539137469300886785101795585764413250761383011055009212944534000846606999617821594692430598225408453306327888437848489429587400586211781594293758253123495209166461039885383162727420967275957720296862890563430499911642816712460353013879521065340843895310199168039168959490675231335234254586860973828633863985117956994304745677927630366964503664866146050112440941411456228003489865662312882064604638843007271825326809499530910311100964166759471382970668940036342134965128277459747601486792658425210970775189102889921687727516589627145831385134118755659656171163797939836267211865444618809525405831345902425259882939524905635344783003232526731403043266919005332151029429760594434379723070825223810538385035823145829830688019894272265111998223772624728055537210696748661169462069087108820148734868586757811297982566193910578413581424823730431847582791908130452457424065559077271871991202285004890460894678892720099255250751389046814365835670867908320188811926388067657704233477049305015932392604636859422814853917206402995275421660324672126869104219639547663747615099323490041450053745950504901224402635806924068700355006922064101987619356183459191008649707346379278502470852367477254194715158727479628388260650758949590959111619921800512532985918547111884792024989852144466634351762124380711605248781375095647650158888171087369633475137902306108029961164764516055918562479972866461271798117424323305626198607717121252160045999305278047258461357308242040834430265452742670170078100302215484235205470925234339474536198640008493106267124474996681835756986682928219255115188929640194167610746380846456404398609408360095671960544480727397520629527456978981391255857421180913820590245101594410982605655993997292388771572674740533767574540768810273533406743175570121017254662193295314972899627825987931063041236326559634953231164910052747397325532889173803121893984024909180927259600722946240904296488451597869891327761532459767659689482753809463336623129691386526996946634806029498419301217113009034459683728018415610414766413873496776816047088326300494534383030626048228611094463591397446832313825559974871204173988919790120289653021829924311615387945874513789985060721614960697033791062805720442999088070203545278160051638665880304142523733741679470528534959507109621494210690800665052398522300884685922767978720154906248937831386569695060711721973908321275658444934394022291516635399095158326693517736367620990060477776900302957970133214539713174883873221842987989386299389098866024844722800389953066295591247899247153388062652210281521108839468755032763121105328853494355364036665243747885708384002955270951175730206314868258057338774959466914483577267931810817819355656007757664943297353165660870532858020224429222750282081819448487828957149862925038330960049338533472816582195406961758799231364439765506876903973975733618872226127803032735590413477392057336350210346346783567968545940855721323979898831676556320390673925008579073681051502434307318790283428558462919951962649390997487017076233957820234993190131230433493669862296017167487775969766999405583495412469060125175690253696801743287226741194436539618811187317896082586467702517721823314786614814025437056816046680734377743597866870594084442321107113880190891632183297059527985484346209131990323915650782162855310306455440181190869132645791659019492276221585291282101535145130183053188163951258344589612905091935955280964871621292121572347316360841847532926968405754273965016498770568735135748813127747018471912267277110352228729613761320582850604142215430090590310229790269979495068272681534527133858927055158823194995546117702285997201809397903295276672914360483641196448146011083182812160444808805051649027254589015153558579909835953425064101950805212096379296581382546145356966563949410777313479539930851082516947616263675322899232289008773287583631005814420337659077521791783133865715133892913728663250971193459598589615715239193410559213926737830191979197263903117218704288813370026658628765875246350140453227825792065798682095614515446445512348139520)
            else
              if y<8 then
                (5329343836075379687447380756863273301649635081280763675211721428709828342805354464870066163369639936, 221655928027018342601665364135010426470071785184156905681843739732175386738295890823688306000717495496361799130723158726362187925324421289069528772869098318295053511980929977553625937054976092375665941333467406590196353974158945195916284269447991856194207526800482689040997358080455706248303778387724611400062254895488968653168034408769512340280371404109515570373005761896416403504502617611035114821527625827746495451654495537227885883487942082414546089376322765976713355134184452404978129426622983542082631272529968510488374794114712094756866649120749243534922042787325724334127642230727482714211564105129288607408580772543382439728353721338153197908513929509395772046598952441018683604389660994627147974627688425587832046515007508958037439374618258371203349077015046749777742422995232099428662079208713196554578273086517325266836536293285854224053487747926027447913904655824308235403144158133330979909126615515207445839474191443512251915577918382036573898016329596604990233771770326790235446436337277660380446150243625341352816644671333832274122365288109583431810959641383966033340727406986696059698446648464922711356169049924650317076413470198546826116376358580120406076854084679182418507874205933033513114035417153323620039041064787765094988132036132053709146014473957618476958175775622845433889913311994791788047170347047174354208849987230064463295416106781312770482661132983200393827056299969127444705522805788058200249901495452719904230909194537363174125564011921146230373222363286916084371158724980465920282400416895340874874293005988889093596410572899169156277296371004549094722817788027109911990791817524424314981521534585971601329812644988252144346745154804498808746385324403447412453043580170711528094513669531959469233227685969005428310490887684826833733850353847420031698673672204579301000705104200991884432483012006516753293811774448076675422444580107041176844960459996744574975259456950135327188212106891354140676813939942524478855900254965192232471383496432599684314128789195195315060531952401272792058383767520190989062870203439154142931878574701195525543580864554141235891925742306699650327031807874897027345718642072668315972703730632131569243155959979091123808298941731555562598641730606574834046562768987669952256451754571405149634594354981962820249010025250895647558293676777939194067342222499809214872015465570990354338717535371838114417413355085850020032927632590307521172990350982998541513126694182540708498263728180437420958188505823755854273994808578234627206297738973701263678083788940200393506475122681709675603131817329180928146890768881478837012441742273288690096293869495769174176597911917905881980988160337133037619938406111990694002255049133317224346102153098527228193942250904898023766882358041465129086692951083987758321033444464173646826527623203213356953776523966203894472358907313654273614322711127484527500417708647861834688467947041345464669139416480475939820025186517341377006140627634380739659075873473650501096284871754641924242442447400729297636828785343359827335291911008806033185426022672750422461063054070170146474915701532626245579847267727536843205231396703961427706085330795650443922176358194435606801063843282083750736643705282750073882810099230366420780096822832471602835881722082302746694218488639316156610465335504192861161250166193304911089180796779257357509482771286592460128187943785907768893867472496222706778867501041517990529961578524649006775203873928521977742244407628142142644336791821763493912553227127356120908004393195066672182789547651322372540025437280044119921898583488922229270384232296611658420716799377727680316143931272403416815061965458306999885336085865068361490294602984563648193128035706388926044994682940546970672433496804849525026558024586012958448602869763536450041662914422367385072870250090408411616761462269696067899828796517292807133419260537316103414448259211152286345998440620945030706856199051147197829556756055417747835192893614435960636307454955845213516498521012839143660001958365348123402732045541676519964128757499091550806828605187520111496358419263941525194752566887919208056907310540288189683391478564409762072267884059250493598310910532042526851990340819972107931167790115183415015133718702431498367116383716859680689463082187652576727418405507080429427726447989437666891929045495436985802520906361625660352861993212368677980766825575204967360259134696703410270910069957284124179951495192576789635472752831153978466599319885606663552156929436706819133955633103160708332368438998513809072230884630996103692523337489487197104890685975329889628266234167137472326894224895378926948959153189836895140822109062647300197381967934166878494555223402013955881109955777523605579846532102333287217525054876054316220695227408002230537756863585798846492455911555072)
              else
                (44467852584186872882009617506802556402624135048615829948565270808136860519159140968390241868346693174054224658432, 6326704696369521210421470775795910606335381725081787774140180948698949981690513021985607534129739410347716609839074088031623637810770866957640358667959521494999418483135454757397373483977780622609677188129839684288152795330546248336334867200035991351879836854749092079884608155983581815644938798880425469995880289576074254824097716784167432072855578523115675585715377789877031998657876087598588631482808126185764992759704245059892544318674120449805800345797312489134898950881570496227876691379019598547752116035701901641423401131455641013970728695016541141609794867467622805805835404033800347264862860026256216151755075361869866018932149375052700368086513458039559554311804573776505088744835645243524791735639976022047908832417679341928108530742887604737879674150555531436132303632019267271099544760287872997939482729746905225279237680216125552838767414850425226410349255521682648822667862631953984697775776591970542708063374903523482102345475430472714701434864911680283737364884203850370933666536621132476715642721973540261868254383978836206430461758736575116601355876494612689895858357218321812650234815757110702080145700621398591788716882272160973342954465045634136256172098230530644306710797129347901907702232120684463599239071040890286781545810003021527712602322351272138778871108353724829655055152259645442300843805652486219141307261809091327148273267804450363426861119226964041781933129422984487275259681675950853811231432230292888969357355518652907172852017197306679609065003756641080574600004987065497985018886562396821648671530227788018794557868749879164100653780841450692463570797172102161713797851245756180015425320790966086495611987127369714254852769535567964297977748887326041671487882345923262815657933462261388528151820138384503429460293728344150552893584950008847292836075832323445680501832104716612104750403669961748417852321577137165948603723523488809057556249203312976821028508333623421627029488779806749005196874210743969774485251727196718672134050371569092779693398791204272827781933924229486366634925917892037569679989484241925161332271441050538204804926558970266279033757419726450606145672952511493104065559156174839556612344064332837563896831437693655543271408354881378413857750881702726762649469382853316715172506203361639707297324983959752984135163290897827012341300412089969761182036217588949250073184159452661584892948334863979266802781252242520117488393863305670267239707492756611622630467959395696615388701748645514565056827219223238619119167112166073006893406440569721357085939778849145108377737304849895367065658954394235887024413104592709301027509991935483821727163964700221946675469331778625192718573363152195180428875811886929356545327283474937111389759070866149963903108113508052348573877412326409468209489374297076054089438070698068908527985798937523955997660538605895833531398183737780213683641120825780523399737311285318192911155628776181306653430112647570991730046125821110475842377660010871658746506538451143951748280270189616346257473466312102237115500090962440045402734188252567387569048042675113818763306575309540066637333567545078062137260059596098526258393626181903881501728507932768202244503914273956521172685077263553725320135562042676165288649109618377245363160732585823029970806910142781490551824466322749099165264965426230014131719811873601001434334141970779831558607661998619508923101795118138132813234532610002246769846757216026717057046253056609102446003270992395337556991099115626686318453059289157750806094662291721844253393742784513964849881738225936254720297151061126242317030387267483457455396559503761556118835543942488884057069447580801901358246711294264059685655613177149905734997993716780036868049416731058443243538073739592640880261257893707603338513818216081207196613931892596538156028530137167520150531006346258951923771002119507286842196535957845234664636845535808500162838025291423419433823730680189539125458907239449717798895422072326494607808639470227873486104028003425508504604355338059835601830240660871115631848805163408372220634858897938551434717254594359503145920241308455585437456256229417713815828323208020822722036000090778290832652747131283746706218570374400877358126427346120102957919930539291604928061610409193923323896764971157547125120614780452580697681541770993253107455012911694294383993484969693590436605579593466459311898209111223795737678373026438842616140642463558945298265624661569954196222444960858467331549716345591841305971863207419996103841227296505577499274659287850092610256082609995844221427165352581203535396777696551866802775456071200246074091555964895484723738314681101891387418338691526890870268068207199251653450542438800540798874363166833547554309268692411073223403696020144712088645012576865185840243346926806553844695211911694575135032785797001612105534578421481938649414062177737259100732782563704276358424305324176705448229344401401036810045384059618365191513675104347816923222885209817977110392129874253162416645495526832632638367100596288226893153029982903663728230281526599362370961048782992066820354281096270896547593623346792466977290806753086166591450494056252139163312318923140011954401079071383462128763314913237868588586244706752097331418497024)
      else
        if y<14 then
          if y<11 then
            if y<10 then
              (411719157246443022994574146282675715428937712233842489135806666167700536118052419896459167839448082886246297319756516883038208, 27116519647722980834499332177048679389632719856022988010105468215536613189367261758982232168215178002570862283998909400844790809264047618112127886221754770909879215206478753874978305777050609877508324149120939857246346909601897609514091094532172666675302718139051533477555154295822930254023951834556170265731308198837010673269205507388520082150596019765880348509091126942778357275834423051900727085155661410431685133114738888428702898747437006671260005704977390231335619172795477421227612071503663075428098286581862609286576770828100337552990462466032735361219691611179819751323443056360594801119654741243931514476661093699262217032424762098064601711147928246376353643616280335573965775722137605693199528014278534068938285208841189402731950617400866682894894693112171896133924181084450646197964240691076623703898095866768148438545878642263079040202923714597508691466283520190519422326327979068534309846772101613248931549987470029213124882892206382899734678694144914071228885553500044718341660286447665393755101584832699466816008368949825806012189722498315779847049897824229816801920924096347239313067325758296918904649372585896314449804618563732060527242800474646613877224384269275411095485758281943836069935276868325614111424229675404315482331399131376739502166935596327625291006628680858792093379705962565723310709349415824269905139456859922562723130024610618048399299215320214198631312496825358328199111020180059603484776564188360445226870309154915303500529481768446067838417135024630260681018963030348764933317479927943395685556173070073462681494091146340020633554263122056875313517662021245521133938705343671609852396918515280451743952396407263744937263804978500645338269251112544327262547461506268639915307989900201032834671535467131053183871712904959632018009119763814135569492046394235245977043405155719435923232881297891687921655663428086941956341784778389211699173256377090872858450090342452602158072418574924233879030171818342775338368516152352787769044370481201725465968646786461392775736282993143181480963767117787096064427272220009135593190574347063225864307751402634986928998916444776504877293215814083923950874134693757136751542128003278668506246552029453839770766606283552306077668477655929131598382308432453176510413671790070677978772729299663078292174284706141689235512198686640417084952544112719078721662302408963295108145603295093861132693718989841247854590826862396923345349692651978374673294855685196423028131863827627973000739705290706252922849994980406288562735845580873131737928144275346253718943001986124680380452124626097323176048733852391838793154455049793116193709653693139711229049598260692172472548788004891124202770687615897743551967546746594285308347748949765256964072563676187286725273237440937810435502613903056692368140398376281872285231751238985844723653739642987510734456541948146670200546268880361261637034748218051546223294759330039049035156787357586553776867930061287204922228157919427121734320311070910565106980345597320474498895031284717845676378525826448330204616424647375042988376226058619054237793586615634667141059041029369661988547374881882791598069819452544407306809487345497269696937805638176815813455537609267000196062381208744002552540134215819222773724732827897010136658414763988297555730781453346846553560852892452868196766182606400585971028667097395305063065682456337847744582480598874392361458580722801898786862310907353213839483195857594584350349258213177823584268890075077308669775197089080275675847706381091722175688934424206996380988519083402832384107676323617787403840527594340421884813115284538777262045795705295748362443025611101737927160515460911143163941359543411189052718862520789921324031353358041785862465962295221383009045872916037452290387544112322671664892225929413879402561756047397261353508557415652387883408950771361370349948703350588471234190070765468325937824020301043727034077124968164329707266494206894556551162433317409846797812252457044309421799159577417647274833769044340993610322436062377365736981122452668682053494369848051274874772419277450803119752891040234301333042667996594280192790621374410507725151384124321376193173806620329268693614656564500699531055667590083610363695973210193440253458813539978035339399359133160600077255983777263743463088688013216512441414762842706752529061674433397836711316618898935086135537538082705517801638213730812004449818854657738884204663143992617128939680192128565275239249852483643249233656474372405645623222206842128847607910825343831594476797849498692429915619466379270486178919090895521310707128970646793558170790006377130221427128482665986198902650754367466308403662529084971816936178407170921170397757367943185154081148855252016104872113133964830538783813097956699150611446725611827488384719428805647074900417674528114009057561324779483660966452666162573365961065473863757128787354474611804162554245126232883774492490345206644817399665081813746721173283744134524664614681991072595241460694654367099724214526701076898945836952296395114659063553277841522010398744698476894638053168500213123887811852169264766206739369581863746796765736766692289266098101585766988280632219339114052196915151474140787277487607131586920187955404363877797003806359511659352982593388275023379026512960933911959840628354671609868199755334440531119023692063889339829664803982335001576965473359160021506419330812742124040223943595524099162616941498600031279881517798103748374260397775711077803801597644163635457624569222087990595921006672663606935128384642220875640627541704859511964555580760611096725139246148748913579158491176146527955392758799230671928688640)
            else
              (3250108562257194918353071712692605357925200201005052793265907007635679419085934355417252446040115861120011204302738403973402451710426611712, 366286696323168847275736689959994862050579556215365249896009451430603710323021300304810920252050029429870424306530320827738484786693309689262856841090617609772990116474234379210466869283651577498938696144816117837102619629267001176078542933434886712634376354530852332050991376544293506383115995265043613943489455997345890772810441538248532947587043804018327122028830989953293380755974333052191235871372082968168962758517746676670045506190373520960339170420573800705213675752791907680382708479567518362445674640889895236136217083199895649215507963385825739704733709027374662526384396498436392785471922306838274551644870532188898749920996110492490588273788657268925203520464656371185551082449391680122638486450682584392248239209246771221734531640166862371970924073987394212485598836631703000146743997638969503308309342229678716670182063537207506219073002117401833998563735994163765719830016363291251585537861456385790958826638839356031683833658397495278874806121196347329626202222759674925664967244906012567498294632220864325882157348737074178106327905446975414126337996076852921688638215444504223694927551274889627626708359419320506006349018034821647620823370327637825381470054656752729669312128162443533128832143506450862036060840927216065422332640105179177043127573744016644350928258818382305997692778330996771342868910376345910438788668645892522812166933151394337382384734823186157311019664691702736816816599035070326353492095203543044688613433442807932051551654639139041752852782084068710845526237797033303261726349045646807981608603553855318910224056316127334161576427643438962059840439750338357470857726044657344665157121497096794479378329717569535949121056878403074099446781264041648641284540743516331860167818933845004552313468111077144861138822939916227122003032726779131210399765303564119969707617101575055543561525331024538925943593443295514807987376358420789885812792317038004364580972044039145710790402146254524591738030331520130296321329132772611265857722150735524844097654698125509745555592622998293468801215869558235130287977326505922267604215988749412675424116698467268337578991996356279352934564955656848200173839715182654102226440329277033005167379020398338174016751792970809093934400171483679831684894496652753123821834659031747595179221100422233757742522711453856035274211357397196624164449982482166737755262540071822544299828973344155782552701504766031320932875019263706110238964291170339453719822830918623714913408030329719833066915231508397375933567300145160500406437026982952569470093544764839555390522636949771998335998853779099095805484137889360335534584160282279434693066916920911433373392505460782753017461339772329866787653124657674836781674202411176421162261999922555910337347980143894405619222287142580089428294620405797109342861762822443217997471548613096324797989202193571364328073769514014823591320446377483904367776672015315000257338332888734960979700221475042648540315586748403646880727180771261599954944194471925329645365564398521157587873148705844747206131245093595474085367561732297162794775407311413996607942708594631255226099901772859534679641323948829818925020408938831001763026546362877061101191510757388687483387528536981251410076978678492770675330113556089561342612877545457451114518252884920439829516511691236852688649344321220415961249143774233518840947889778957162984302809592523774736139054977510598240366186891828501531362503667373964820554463233362891330067036740046789973787902461649182918732322106618896290849517829064747452906713154205471693463415508476115915150335668101271732540213692739293983130554195952016139895516357406683490820075168521031623113949943269606169401405550707838424569402150505971066083631537585408900993222782432994055733997238746972722850970776146075419534777437032367458429277241675860707411679792445263368511126740818030899679614238054097427045249622083133783998452650708319696532889961299540801352535461129283448053330985096331412953307868996804072180130695608288427982104327162660608764491319216960373822911374151843381386463442353729771584993778752153044599906986766194470034440409109754773363585271482216859248963556606658577434912046090058633335599805843574231895906679652931965716598555278880290803866674976319420722951765223559570722758967678823039945908616499256251425897374243964466370405049802851705411239894079721561690242971037868966555894810463806930859207179667685454835183882722769388038068181051211077788365574834841073818918947384035646139944504739636635458347628312692956364748639881170943768205813855564998355681738133259407908723975409364539485857298326698712021447109111364603596439997091418680843559876318568212195260920601872647874871689192370182531870540374518496521705466926795185013191687894339837610669902927669113601368230032137149348664875570621250047076365108483604206567955478518860192882703991619015929741941777017039284501807214451722880235194266327421594348924739840443361564966430347285406257382590276978577465098421167956531961898215751219532268532877504249499773303934057449432811510522875772848089388054089620439341859178286819692377460312293705587021331423617701453257054263160617208121368332030021828818593665203351915037625896712981607950495455154266773101043682639857704257160865137217254575455545461720887418367337402077539746287881187862297617777125490460025038064623295206307164692967654382248692995878795451812819579744505780057770882558556726206480964644967008906359936437316045920701309551708496386215710410578836460115205175402166268201413161560391496808100290687064390240241922414060133110295533042333460300817900564393842505418582717196355783676178080550117856261721096718393889010559555591956734936781720909593693188787333321264203305894465052274929137819557893510261167093259394744002264078102172150629991859726153501736347459049023723241492304864887800261095288687845059603149146754705075589027393588219535201203013025792)
          else
            if y<12 then
              (26896552832417599500954390873161283115357003395555415360907683404689450920387566845459793335159119071619409467527408284331231011557361580403036153734234112, 3465790861946332291679444099059434944680076274249878976950320690368079094811145189321960943301214850531973798089608741529526557656104694956670089458781005956394189611943178353272181655039232651325521889919772507270303694208620123519551961919125209206097372131372227116509878792323253138763958246524927412508447501644799923124107144194216314943673941690758686990824846726722089259627183191430842387735774459082439934114044365655950194502428689834877496559848771639925213124111402226651614194070946447904568664355581120431461532577902666205073393029369672066936879972692747749520373889701003032607368573961028698634927252228789252175195717765531059737624372258943987099445991173829893207482374345011607205920223268407765875477739771719452276631817431852625774234008236084294402124599885286166516127248552929868673183337583437089880879082811881588370825015766339607524930873591509701856877686149429973715603747746062362873030841177494606872621184517095424509057099787888380085682145694989675537702620869520648696696840762220549167195706417783846057465066733712379637664950121111535807547596275171620575033240981288406707284610670612508113550397993357564058765995938774260365767970102488179192484205815512364299981040849242371449629274364132174931191764511877477431848767899938161623824763275704962746631729323660488086300357963091182998901830684634775024241651601505245824296309972699789945201336966574658879575180903257002462102958043103267444845089747813974370819054662871738430630600362931013444495416431793226219800671266827756352386223251653580852212428984327475211932820631809343020962307395169829600359068170761257363446995380867300070753212737719801168692750314731169067781914596793949837401691449067868332293696179804877130219929540898023092004978213574276177183836099503552047088542806753973964768790873459438668088222598479133395141493532202575496710858611246619998178460839248791654655942863192416405296185921372081097255248418533858298849069118368881250734166915048767936076720638973673874014186295573335102424600818774036160370139993561841633853204380540380225554752526479503645182614141915631524245673615534657635276384058239379586322619002583959417105373524709071116215257658995632108336868323920155593364112407164318695322448871957040183939255935573773682655058423176023745881972768849157700677510216540718420002526407891161916328726186155068962848336208591332805512256214015406105975935801069068444670424993725304356362712175096677575606928365978807149782952051288646376198903995043641407458032562919256664804032154015189035543844184896981714709563711627204948592870208439719803898632981493610917192552551572200192611204806458632124024656013228972646741595167386504877256962459328082533270742017506401036757814852634383109046296839519468550878386948560391304134973285704867961781528841158769823466051505083934868551204825373478293630307253972293523967672856894061993005214248173624151371813191096844028171918574291730653277076759362104001169233372842907292794763340943795639119905163005638151764258234566586026106252185312810346886130200444273796625682952716742328973490984424757237707109225162433176819790772730990740643873080995522600087676068494191493151597809423228226905406366836760579129114956168505996265632919707373794728442494024847455573041796971936375670197091181619039090153366775156180432229383546184221134495448471308811403775827493832043406165268376015757858124068365538861347712667724450969071632944053860222117118261724651711131519094697461815367949140068318388335895911847874483394794825976769404749098501306735983432038425303102006976009617192977240771725863072965290912894380722622470668945902861160387194793122350590947629552839830927254323633438591038487569493208367197814696060782324106691580843723369216323489098386961528417821696607498979896395056549510691034351116981213903795062385513231951235782938124088598065457873876835757794305123734066944883161191184801313404377861187832910634099915198213118263538833066637182315420424921239261472191424430715372919000366018008297233168545917402945080494517361974583969641186225948386481794809476545492081775255250062529943917779474835590323785941627491067621885902051917445909236373513609895880842688421046965530943208321859744682311698973674025307464336470511223918739427141753859985709723027500588220747931360603019944784069990470083528665649143039394076280202339176026640204399570651770531814953876690579843236295545150440103215856633631854085743223568417970700336903119428758735466765000784087273241925400071846738045931159744076501925827031993104673050598953479513452245041284637110826299415526416749523932519221732692248594231324522577241979408847581930547413076598589029632315562134728006107616901102546539187888318196047649584499516181919582540154282049692502731617721120541378398048843720629110075462362551207845852877996778955550146122587281687202923550069211702745338178920579083056493319550082637479390235433838801483872824084124391434379857679452554015214133480469251559087805324557763543029297305848956140224874513971414774244299030449708858227721946679566120901951721973766978607904647306281808844214600199020663724197443986778195483474611494901508187544287957563652766657178130525353432174865393918699552784199529534575175511467852988697433035107987011650412734491698228377561725940764110486093323495427875779213408791434778253083853311750030515453141102934849743309519767140644257971818624041289935881840241440140884326683329958547573245759198668434811728781027138119840073932511171069301054069022294897261675119062446163971256826027291724584335875795997556488298673539771254615217975463919577074477590358321496389156452663580966941333080295625731072767922494158021735849918659669201679826597539449738565559178396754311149488909211130163262766646750546261327659802518385131197200666170268406247399024022879930766181333073929558145042372974161572811933652444538638003867493853901917421508954191715368527221276993048534980629581351040578657905483115849581660504171200178609850827155643026335194507330483608450189983772109517212907909756100697055663145578872529540336895549714914394456185928322416499247956707429912011138287744196733537889188032676208036633517294502329987705391130259135517753054599207529033363448899775405863795275779255560697736514143395219040752395851918724890546812230148254537585424106591309145309184)
            else
              if y<13 then
                (118648114530773564166628954436868039618806640497474849792521079792098900063694881187802219080031935365775781183764091257788447565022162466081159849452148119731863683072, 8889099360924027893575505254420891244012337018589894505282520522621779129404602899262198409782960410624853847640155305429415376424238743078712165052188041681217836947897332400742564448601720476936231830773635128838718318691064268423725021691869611956353437912268993524291056148943352919558410304538533922244770062540443257879559096485360021273406662416458754582406326202196393884738187610831552933047288093874608609891933687777987860402076563593582441954072631069998008486186180454079403450678717116652319943685709940033923201521161805768020143615391833408286199837223554611380338241553396276252094120339417369275771420716754912531579990309038370443618403736744219490208435638200486704744173790796824419258222712719996157176684487184932148428762156849976136906048560722484335683460168879316217043067439703361194401885609473613737983001760846355799259223928173949816907480497949405351259529975539554555819952266916003137796940770681761966054181654839092083673799786618987066090035439747856470622912828744367141453119799464204375425969449030862051398249758049723410199400531411962853230783423093035946179873294204865221118676297214725869747620924443776197613059181125472448872561476232992393516374497742817193255167329095015795704839092570530220502062441910121411933280250096581509049336856039047877306190731296983764341770657242317713131302613828841555340237551748048317309852526386463473093536354020669438883451897775132004223032149301031334932364047656736457124188256183560922006478705339762697206274830496759441803092916466954502287027396602079977076188931138117046327594358934171746099459590604406661733971644963471139711822274744656475973354608038312467883973508551971007719854913996212047203040951627050137187982994533240533615151901912790727607606833314050700661356966255111021002234533881888825548333080677017894236449102357719936322841034379154409405537824578125092366671032573215280077176343399981234823396297738369917373814940599120910886505857988808201115128195718277484533807053317203652771197066413530525604117449495767860321606946688105635862079513302924816783121916223039835778346234649272611196824618778641569309066153099728980847426594193931555842494627876455200592981129333158168756609983899346000768445046973905746712699503784609299048467605078664921344583016224358484940600071876389669142100442178550585877281578325466871393398195018309399597374427794396889557754977744083900105742315752330926849263155863887423779058284042282338244514269355777491306000574464672446917808508560167555737757766675642478255715224913741087508374996684080792972563470465750660680231984643688624248919851479848531243139603273968743997910569719337868587138665220406473531491619434716355432039236328250906704013713975180326080551998775620505009595191618314542352782271466703709008863928116111534741432407740226876621198711433860258305315533715567739711014703639141035414820537039784238421804897317257297826459244361373490434989375450895433459680993977423958858830699602487558754426311181877347514734849485362414376484067795667566440694642127656818981259677836627659867909437152609999112065108917299815828451229620596047204365320461928421722956879505631187210272353126745186015350204005765958305651093263666696027926582242422629638937484297125947093472434859735960444988499746042171143966160828258716550324218189547616568529661030067354602501328102056444032510517604984328179618959852782659516403641044758383620914114818344461703659104301060195780306952561519312194762036067577815988168368067712148800537754127576089385462072085888281484195164806285507819523834580815907356667055055033998793870922249656680913951200528512206861418867995739573398062624960376346372087856838720484743962887742919418518096103019454847652418697712576024171165175302552407695968418364622277181731435917885439590595645731261087646769412147748811217648545497141707014975993528491203471290177969656098333468990817638713892570573406728910413072591627686108124081498007374709020656320184461635099913664146376217438016131939720396050348529992342093572314172521950695273600233001057680635769893466113705750046751303419619518472395435947994838877940802724221502601768898142476812968384948063872705304892632674942908900889064470703563182264447882283943712279319235420537658330781980175248237972110150453743379005782881195392776212419885390718412473584042059624096068328193371766494331106873412592725321615153700976521861699512151795470350100537315093129138335002904071773854345876852290060063790293270916671735117647968113978828360536249350837211805251986652692308546310760026366062653159804855648096697621624274033917835293559565512007524965915659588476436755702998274667339022737333969620752967583674330180729926886128178698315091391919078595193769817783760683053123270227459191298235990258054825068153126889092779276409285647899254032376580884233739834538845796949510817228949410202270901569347161767199932708034178851438384176801204563746995081669398134931102360386392881521706688327390547022550200291743785358549226646596156652383118315791308272504168465518911794989473114464022828390932424502805214100511791602398395346376933241380256967300274444315053684236983756886264135347340482385207153930085601901667364566126702266057157969928690437474284954054275724924422251547882745502820072590198741044112986905658724941234316954704242579949859230370973563311786603753009508536194734624931432021365191797679341812186949383136525270465716496514048022557977566316995792353405309196686524797732369996109227885764705010263077537510528096738452969015279571104582053103874005316826757238265146947117921817119381102858990522393501984105480724624951983337922464376968127183169250537337766238064720640492353050458382111112948656495319118157399611441427221610285742430468747863406055291762394295670349150961407809606967342387981872560710454216916283546924552964712392116827764539477240122730203992728738696279052553535976283258562384518075044199398473990521580757018437168398399988956655995643316977819628082012048518312522452386362796598744124001032139075299194180561419595583994000800082320037599289566841023134157146349164347646038664780083469720906573428534207493738171756596600487272848730662561567445469601190758676155075271029277030067960179803479308544732379158507418568303793580321549833725123892379313563702425427402194166716796878736038384260421899898304893835096203796499869744446431291806088673114815548948520527543195987267247647756057680228774120393679694291360288824652668365001079462986808486023366884797251912783949381106735789416223172273680028330810233256738614659429890591923777537968617799695530066803967693298860032)
              else
                (1302983836377025306056253963874144055025986917155323423564266301989922340065549702126019842107064286030497294816102795397113723901741469436047171341428642884682551010321928063811584, 152528069899707858478697183725756708909299871121283480853563515094746976344669570966422018677549851012777962322896817272149594957936305723083411225834474200086444522557472021656135712016244489683946527054514116237064447599188878660377376059604251879058380097534752749863838567601247369120949358188673002322969675653129635108719517391986478092614413402026043802669773572607390208065840385882766985048017583620170355126526907728010846964178194703695794526954775451222561203825443823945453158229470413083700239939221979504333513106073323298232029885244255783747902538347111133471034573238675481916824619941418219336472604966185949480462659673829085488000961412155432089002222241838305958339758723055630784368796160735886510503780775763601982079809941384327148453607875079263101317147199014894898075832876105537496786078504917513579073503455183575700169164061051448687978705638058651829415590050385139389651288924951885858497538967263281176502011506064966930121274664007415483960579529444661179565231063637498060572076639453656662836389813347725483182228078574391232798190368797704276401971438222030908075106114717235802588079491472643489280030954655177320847687116073649284159980203353175823434161913290638586390468077316221384889787249020858634066635697670082341057935475558919951943650479064163771066546177528875882961501084671239869362586391929196137378974968856254590140033705576043660057353646920261276023349854274736395166228993522244453719770074534421682215768891198829446686687636227075755982756806784263469184318442944242279453416415231121483750761434869565858629818398284933911658116054552317354533075268134582826765629024466199679730158424786812072078563399062925074480088553520925843845690540422663380069607136217914090351604150004200942833564728924650775387312074703402724902361407782477331206925580837299680959816071962421026478789322437124204056412364576399585567436819612263138108499902234584079173233769852312289502828874347490089879619231142435855551380754222406074049825496534930912454319443384658832294678730952189684378860265972561545134728070613641321061987857765836137747412164800692803168466252765801422505152893118272050451612503027400419265693295739282709019901410997601064021579814406763680762932596463452547285394796264984383399811983613529382605177188082162327906905118169743124855075975505558331443352039516556811499423129924761981186624169914828325076368626531117448344048027745481662200297309346206258895517983105482053714640657915060017020574610254272533600324349605167644713867561889673219315012906044743343895114083367583563477745584544144154810851300592362449454959054724656722096208707810229095145306302936429777459978204257958027222113342558700420221068052723516966711646348859021977424317004437904459642412838555041072168021475420055379365783957183175190387629918693098675900725300199188813625604129802336834032003393950533255781432718621573216498046732657749904999217302535572792571739933608917238109489279110690993946245813553162692299954453003919387666612244025279226822764937432796574852775421454685512728694249490001128838534421262276258586424316085610572838981690339048472090806031627793395141683235906495164847411750785480196536866367157637355095224376288070462731095264029288017674512775818190009085608686128523933815018102758651428568506646300611079959426715851576682542040347210620747141547869986585915544740581435022679801810631842832071979972184747825439084356814288338501908509164746866557270818772875286105725080080457722970556269371587067029700156535279138849453306105310844882606262233677697456363908075923528175366603810211152587693053746142033796557077861731560624614789887031861150786541770255704899514864935874770440167405026970899128706781382326008043179348675606934789361922471925659200710986702799887136878381438432732083553128940887358201413193339419903876722331273924393541000841873465707033727150082577994053817398345404008106307196579766664352768340004258240957144798211710986488885034735239008671059494040155000008151790408163124764735710373245265137583088435190306590017611974498216017927799459038411668272949452461926283635354903912608559143011622832911128745789052712291490218887955083332402762996825424543146828084130110446768678899683074132750251734773380909780860001830607260103971899892179059761591397263565151178782033439317020097362316099113562776780112870695755263278963426144052943679921612903886344726199917567102922546649071718234812311636247810582645209835141393585421794794640551139677216501777573925048335678340385602269887308060411878394834268301393391401878904364237177649881692457856408772263769056134328805569965056522933276218572355956029778582129993442256218698644302594741228118754252697238165745751730197533394669546821455819235938424250126532890564205372892062455330699420745165982053484416158383854565262486569573084008974257309072610485136528691688656137097578923134143874866766289731856174952560280877233534150035583832562783742637362485236416733008793103559099443813986567885825817754844268647774426563643726250380918908983556101071062193325621876432019540026033686496948574949493644308237045381291944023209024549515650916519228332625695086769146832051345116548693158761656406303456207488072037201432183846947134593873656887760517617978546579988887441793858916849667772608864404240692096846487538144576985159737346481200057237486780986331002047162030334251612659395960893882914290558793254032327890543009308301056027254801178418153010172150443076157744063140586020216257193499781542510870884010272549286889084768889958285800522630473969503518324261871572306554334907712600776378895272592500825423356289147033349605812452531512789254552187464283817197631131130420021587713674063754550436809842679523601481267162851283899880320358243078395733145174444800086601558386354820152816710273512798529671416311408372752624846831207300349778766432732285778496799809124267598523025088729591232925195554020055525762866766150448983456162843002384682199510729564932922954201054568690288560648899342340332272619920188959438912358495038330210686837322539083350710315490243572153964508833172253431803679513464303426612497567405807504854767800714249764197748193274196780845157211449543272110727090895667996839703457779787778813983643068852166105668730688360704674234083753339317217770234837955120893947435460369953181049307268715678842140061865599666932082943437183837130018012965899376541299254564323039857356763987820944050175043475112611655127531886403480410795746211029314578590891982728666962738478005377933110804704943240530492489696022230756272113578149078185952530694328689256632314959215110931504838465461142025170370949106132121434540264709543030812512828429394017509628370967946201311576437252528467481094575427050759201196975800550919174251547428061493960186291250260328606757459919678559761887432551800332730558850555199165525247169310592914170914279366965519287406238736148547439858665574754942947747184457113676017566286511528343571618926942812724070883170594988330482492539971552560199537334415057825292672637952501104285493673238450124725985403108050932124876800)
        else
          if y<16 then
            if y<15 then
              (11461158342402069170106474337885270162238868548394708086055666751535500978712107436661363409008632328743393562377430836085610653707979757034179780068824743870266266646430192368258355375262924800, 208443935284952825134686844989227054930826070272252783550468158526578231521998810362676758311671956752909872435730025773299330458877431265816316815016749437328877320508295784230176306208039515822827388053279299479834006692490012804158488364714792463555951061115369162823414777345271606121281611066809594364329081609138827133387238635498321172176851664360126819830084137580829199939146448929130115086772405987565387871027346169110085694270321210072163446554556864252977025871460251722713947027574879888884892931361797219535127948375017365199441537314676799419180899783005156267976866114833576228512468851271192787957213037604690818258826155745554644322928501186192039436392341097846937015898460710425915665500765014747036090257487880393508631422829956318260162377085665689111566165894421246291038565591013522694144441098965834549551609310203853742280730754253342824729305657809868335599483055328066528374737191673386568853895594707503693825502006684479566253853879243560356649480661389870739824760805826133027364670942792404466651532904928587688802978360812740314543417343167841570637932582434501963766564099832044997389591877959700732045215825545292111071008529044103031391539347685797431702511539585287685178970721458487469144339783103242344283957512767003553863835038207566453304294867251780679981897507222281771679366701348881254716602883718072664887066432192876524126368273468825109521720658408986924936613450897201350954455120595821351617362581443596496492585570733117181397283540887224749452072739335051364406504881598819585401453515918570923570371179389498633438701250147066555729867549695026026959459500920892976815500214083341218424027000369034520785901400103288933050171309598509051602110507236876415283800296405544679508255240377523695440714836410467917701761872400541288985852995487851377262942341451943079125999492583562250205173183103955837984524350629419498919073385921504014783384426720250718595800121671578985724731377657627182987801755579542084495034103767831907969001359679861556159713483790322889837999746569409472769630869594261506145652534138221161598422027499480969540679990072871357231104274011891014611925366445668288360136958999895221948606280260902525497180223897840138351652660136353404325883565853208887208501322461389594601198772441300102138769548005893499700491864420075707571918928087771911289747523470246384651944097303564919710661155602054911924584677395909201886444377569066695392495538237494788514599355021915316380464526735704358831818989333788635972319745277678785445186730650949036224184035732244840492135171497295494160707055969115306727816883734427944491578846124848521438282081933493984876956996263799374932668761315996429471421860509546265396904000381112050240666558781531655996471814147381487054158200353910835019292352011823384423685277103018678468555238530988028555187378008909878088030331025568270952001015029823432916906107223045531357925375849781779105956600155728320592356296106450352847304976469834606813639473255475467567504333527514004899218777642859191066698298464552072004373969374563501924632963028554032396503910316456493939051852501241339965922226817450715612665801334254960355435706710923828594234778100049221879198219726917441558808140471101881742238533692546281484241277979651343704542036669156390508058873741038666023954716053824127367796437999854770938327049557903461770624025673432528825669597187718934693533412150145740095941050105158215926439515971537222819294745240478690443186250490104490851290084780703633611839651808400056029397604018420001360802222114773738112377471768750287694898763077490911923677920512380894963498337584246579144724149535640129079888541362789060828475657335033623426514968678255578259519112019355695942803368130710816518024947346374939819131909309711820553614059164514020440388948151058511625397179257559293440201507790931372147515046860830971135663742795302599822364861246762924720050575234724519504648977693744650529931346701328398575732190359202971185746292898064725065314807161557898240342018635268540857768022567556693798325413279688459977904623128742357574298993144399126330629499169645940974251244228853281994229577744670481392171543349576583496129264713507373833120984171579704848120564003801845120606123458139620740904246700455578640830099046674271306686449917835344160538767738897995098562672140964592128047210200845106382006096668054035550960780026176681609773047519652883249508085036661430020702557027599089080156066994145411821324858260274029447463754940318675129372394573914990593848591614802913715078617822024160239145404031576605303530012637312479267793335279440278993805571073276448580307084154383381326910748599646569757821638416338153196204125384450550999603042521768130685866326439623295471791401297246734128190081255284816943301853035897624468476034679979271023891164515190257232247877648458506636008224543415622712418520451009192465782205552794950441836911150657268931851700308677350400838305284318467976235475437441003473970520905360670536635293224113788642313992453351230555018544051578656951025740771581668554807492947909622350510378098464907385224958481824807519670292184193485936332511362886079792235321279500028751768049958456838498067985869431842305946937331376375263893572463912684181596074939512821382783267791825155534193233978858137971918696009548693977434111481561272796077786746278874104181504725208472737075556123997090030765450093810626534356255043145352200775833336445380549012213146804411612404749558386317909413372671653304459784374406569668678177485720223945776097506478862874826187883124084537037852721717319772223853959339416136453404410186200177055220924446128929210908558399805631188175575993808593083920783564621396939069164497246064013136445453523443460587593282771851552139831404850770014569898109759443376693482677179470167193591330227088576169019005227017754273140437945077678397795702698197895534077410094319576723986611589134470556386322150533554443980419011065829868228126030211409256958121487130129713890470858721141754703490624131251118753303450085089988239934924822228543285080313107553412424282042357919578298494181918848498301636488017052276445565058172133059464704856727126970333994616545572814941657974453207070493667433824048217826107584627868964833758699108981534862136658239618880042917155617552323752108910484921762802523181822813219816405805839706017885362638640925293039901728358687084664456014296454623582618126754352929513081788049008619239889135522616023695648426484560277560838830639531409209486823808599063286737691451043068755751779301675840213932998304084788136945616768712264957488377134729901878762810787250278054023265061459091455576517514002460166165658683894247950338891035121839084373870507364097819504983520229532803760324856473377632488085695002526269052036560519149758810789386880672496713072912785134561973393465814463520957250798941381883195156294524081327920788818033768897348034529715663781641486571042158158900014208762623197651515276198094411320853063022301836078979675222353170602640673664738395474654255481939591771475210178629940646143987773467259108261241145299948616728189352629877906950400080832210406916811016985975938760663300112397548229781544785190854723353718125055465533081844909996096077884729794922219810068068432271053956249126832411652327551534589075320833473129919269956018444959744)
            else
              (140935078050037021136465464877632854426963259408562197561254712953392719000583622574539796791659759644930610573534385971779182320958678987598756240497146463610477260290093916605401791773180459650149797724160, 23931873353140705780380595609689469935021057305337686511626163267722288070920255064926043259250564849511179821748474468715216457396403306673293365772052811271991101991712107886495942971081684231456290468485607959905582728400326714681132725652641740880259785054547259032363662860880336303243284298871681693280236370847808192315053395348554739057527012262349750130854639228259909427091114467485858231186278053379510429534004514742274232642528789464977403158101947930433277370322377053989599697669410602563383814236175039876951178783500578626472983397038942803277331566149809992924164659151141176233962844377953350108228801687507244470709093506215385723312351615293515593010551077802479395000516052315654144396875793474174691625343353703348766098541047491953532007994717135805955359023321233131723011373151865373960450710128305384491634068041615531990387188730704548637220350211051702814235133588415603246687843379799949681502530436578226710568429342688501848704724109488764330849778987462204866300271806878793396647234767877271151621609362175333558137350869540675812419030120777718163371765932310313507334680593834841537137521741734591590430544522605354345308774117942128008547673096039022348350752038347790539242240822018694026773513767823626513453665085960608506611795214758689291118466044819451704283371798259747126645159378505429639195361638073159992723411875948004288841519457324661435885091750392109334596247875161731071367654242070418445381431755298225753913347400324187004377253856813474252326914283360032643989810769554730711917425928186622870789669763492526035397718712216551413188523423216096422763980423742799331357378967580011958203469726085195564093004257539685980242729946116464658069882178398364190794490132000925582831923822575776292472547437356641022432330482039351499976881112019441391418935207013183138128061975018425484878221713102974075051080859344075512888069279758490340144799792141565262530357573005435074218142105312524263551183557710680309078393427604187221394676877505853993500185098857933077850857977462284036163228856937815930658498005758358728082774535532756946313750135689397335453782001776944975760806622186939802834185531120005694183550316768742928308340658763961622824045855015807421848664556551497499770817246947003141310037100515845362554881176170733153977882108476458544947377273167573844088371056511546572176962460771480233155752327470124365321130742451880621395519754240543395249643221892305291384380873891130788162788859947338844757188724902376429063761524151436692032811818570334318790511533138326607962925905648424357706096642224319122064960503609489170822670818565126665283506315829723780667916520149084031365269965706796497558887742815053730425454509248461212793737256785277120713599311272547335954404063886628161494274860862671783858113205659671883711663636240008029947993021559549936508985177151856370510785882325711740990708621436033126242133306425910698905583478793189476886655365449708552571211497259094892972255729024644598112714101446426849041784486048985853002790942084316957274146468764968574829143376879755290383755232697752765187434616258900678435114189689416762810612065738094909819487163863218681708337295639262290628110768463296771826445849878672337955850398424558592224834587195739483813152979627273364101903364328824704461735375902396911300808355036771736064955966583253914119413797166249149265439141790619161933837562190647624574563229673533296957690271895520478543122414861876343763588094924751156794222878085733737515993158057889589623089151049138218675943582759372828114392308337387471873760236055330248546102133620611818218063876393230414595438748698492333706862713026733081822934985866492804828300245383460951851526259950468933273581595795397918320052533809593006083586118090909701975229833378495863691079606837151431880524958667933049366074534243715642436895777834793088893174334796803015912178829490296817567529791373434016055171415350337931540120029327784855931992937696012473735536435386852365760542801468401155195831424865001741274972530866660031530604501647019024757909638445349888934497553045010433763467590223874680986287451744304407727969083190930526479042560752211871786939933942199883506800293297623885980700978274496781454848070043999578610221159242515635112656950316796699024110527365934713916114829811942660017016989095277132621179515754376838232750011764430017738963192117545542918127516589114455817534714353295811758248890796354444473421667300372056392058328933687303761650442602747210030344528554067234298151704013389331082043246632964761193699565407381150039373083121314166365308278868893195812110674968047710427881516503862879284458280060364250728278105235511971132144093381409275317164605278297377703623428001935061134918190336943043111275643305314828598755668998224236310753013442536066067687972282863188339467503977559631375763848398228461383754725013629955804425468464390781711973332597053668538949418880530804868060365123893351875087551007461767347132586691343854288185694101716646612353567897431001561032563158007513450065646466930756218699613185003945633937102647848774176518535445293828977169589574729059241731680718728098546628834884717649305077107738267537800406146463905858057020426692716229382113555645218002307516732668445573093416207162683777450171350316795498954334567373700746945336874487578412149750808737065000576042244468074901844195474567871222236135996113625146786075111310323928447055598510499454479501040485995104183762539535611656685608446695960909071278102744491377703030910709013095772075033977511184392919907426045355457335030117273666072116732670904122446882201164553861073927033395115476684930331149026767404843220983687086410520473709556276077988842691113211370359088144205650558855876035667197944220448024283731228017753936471864731696439199431488866545787074923182986439730362226351913692367052929218257489387463573958341426364914090105877785700805902475025225855391817137629163459959209824173420302317170013307794472086786520709531282749581384787932516879950413785686577253965436156416627265790366994011484191688645751761378879630589386832573990146435024881042190137537801238364345493145616435346572263812281740629909505217609920776895244334661935688644022501720737897975440666808912201721874939468259479032869050477294151237547864488211227812137406062516944363428262875643620418944487241029774571046409750468538866660555722867502505012175658615594630918250737153509719254821690734208736676682210062237108231297686343417515017361425339714326679983227563457956407604748087118327776717143113494739066731337993532953169867897938351106253287727248048673338148299890538035793997072005118321371356919026258402169278832983651271599963875239601564583086554062464704323893430867200480990795143376705249541279970775766671503635583288689489670616923446256876965217375463341098889268295529324868387012626682449830030334206370735173720284413288576887268522327036129436046093857555896122605412159962036978926961924309290212632410499027798799261537544447093297198422852478735151511618825064938262919023870276908823273834448735307124206285026046759600693924618602184401389590079750486701907812953601001162777851877758289352343646688934721749604920561021361266215956850416463991517072467876955951021574950538253192906958009179192870357541017369605434852838610776274126833882767965058151031583614433065587824781112197983711519568616911481184933115686002720726990729399493045665304747224563512357410466198924755089568406011678953753597582748176768465341773582324428575643921337063377547260034589505642963924191646162712891139630769131502608058192562856876730791298917459036235572339791592458060923122425805144064)
          else
            if y<17 then
              (710261959400587841652388244629447980167839175551432723402064004029721598014871293197873182606801609712539102607446725098339598621874158559958584247736454516479605512693328365574384320529737480889482925826040940820037632, 8747656008848807348553785203068828796035101355423828959158743509629452821112769715752935411698124217703372857463313087243348118805299391847809920879752410845444406568447544916536767263796804573193852376117034292134354951037221374617043979557906285186891964637225357052842034453645698223921055605499412094237437653584482201114682795126184437961753237725284224609554588279009214154795833792292323717031971771728798081881862028472597717367505134272923422798107907368482909752398243190279052815836847539321212748872010405816055902905236153545959045372070440075420634042773887398106184681967397100811223902548966484002308594653922007368353594222826841482517402622560475712182003078692902362712258857098646477391952579538398022776324328523336915140805305869474757569367109052168298616659889248023189419466684511024264314261743745799812973833711249069508436494290395843934212878789512577383746408860376459900530695444154788891474348722312406141385953064762233398174725073395708849156320999138141215863533591251480070133587055156167762633221551533857875656241661250021764154296616732481748261932352835663265004219553089066724370127562305452611373623057615851576070827248628386018119319062930188502603726446917310700174550545044880028271598029771578625051842480521557348129896164448771739743352036864666274710687685824514535561170672686734739955061476753919501961647927123587622272869940089445212073230349205847847017990801639502301863199618734983676838917084323907896296229669877510742880444087134133236969154079334347820248070610765868851246928521599867096163802495567520677916222707693454741406690185667338242856989364156688398751145940991694047636214393779544418915827395270955839864914962548616869345411274883541808082382919166498632973575591478341496353972807285998126619617782677610548639446415127136386125114006894215667481998033856736688702010476797907543702636397129404790930328127292153595426450430314660211661260463755751882233267956718034972482570654493544236047926914601186351631722101206936019761151895788479173768433144656968510566020833648456767156927797438382773075337148601558256597358883609783988668067063916893690530170910416327433436666563550394123467101087430230294981451007553675321714427212813319611218782204555149671039056114326178979938153612556732142007087434675892806246621961109145365997745298649911845856121952688899901373359389893285111066079263046419210189808445086970491678450064349559489956346718894168153059716894336923036776980902907120589248452680137324961980338192007538380448377572893740785097083260798142316614823384071508085885112899673440182309793327566683811697041674309797282655186829083133224460141810457605225194798787031657774990684669640410264452331076749996769502785815063885551662633019496483135602824177500456640445807840163959864915836746894894308811084609580833736776003639206464003818004488639531073286394093655109071890642470925753701411682826892126908478827733048132373786226411378694418319146808280124143654827548831636935172127760536492499126650687241544970374562221169633497658865785874662354161578085861051822519420617108713906070324803889728214986944334221024327964067517536261658564171409804109237968830668331735332291971094982824940353397314058505843639285508006298397045587134137330169537451629932937017873463361123742615576555893824758874612591678876066388950986913646385936362822309335238660797200049681979626045220024552236978169036519946585626421659771533984325665155562555188723259801865135369940951081272774308140174203563648629916002188892624898883948143723217254251678413570177546165000560361761524664697883407690650339946304552514641994780697081659575307106768234400703300621937229134401261592691849716168330377731091992408575842803429862581182785818813128203794480754446446703973100677371888984358885424474552395139946272841135323233141136963472846230821690111199551667286363080193268051772544593390832559101967165983873041376809835594157338630475368724483284109930037152531391418107428106540790175523716532140462217767763125431688503056990778675188193446193862866801850302642921712808850588928620339148294360146302802896602623624577311597909496595450598824798220923430125269085832358136510283520803951443100572474443616811382839092085487190318067735562381308948245614486706195569083236793229644575858222071062824264604642326346227451394025493550590919654277620489610570603925678498150547394539806054095994881424447173963558237921759481568234229387832867780737244966893033329627079875828871869106804349313481674274251298755082415143955994766908292184144042505185084602917863212366528835955855050674894290235275655198199239437373627694390151900353509521997800038699692274018720801574710724887201543784938673723663295496771728620608956060547144970322257540039152041928124964123428067146887391531436362902025006325178846099337115882852536360273553029975130070601914760379850271472925235606487908078831342220567285380267832460568341513404176861815781819492716063755602879266260377213969827761764076276293510083501098694687871027734088847933448571715797095283233776952021774737595595864112438001705207310633160089977179171990539638334633358357887970438017367636592247385402611444119386555600183410583692039047504170718525372915785801181298954104283317737943298364343983449511160173900975402362326856991513362489861933507621404902650001229587205415714998334671153188116292853030900502703760408860786053443642402267934610519509951325910022592842904496207572139208136568526378381344236373696377338180101943620312079332640030949656750233964656847243424140347584282731758936657134026898956547426180251008691823770838752055204933012278146154209409160168414151774004593673796750462728510156838848495553237386607143100890335259303172708743050295210889860377179062526770389786179306033508782159035865895805576740248521589238787584336607704439330895969949588138673614360110647608518973186156768206958232442789846855452039543708097004862907644230327020864660020252613651095044270056805909073067724991314557835450347267389206208108617459905128191166838018086813244286377952717914213597550375155020442123018138729809382649740791644633609696121225579968610800449626849461801040681902171012415986809151230216224094875167737283515079218380144991933700590734857661760749169735591793193449957763384728416575839265833730065872540597855108703297064113012238574253033539721377207047972443375385670706006116293571028757182881792157904724536287720724853674970404250281550552187079521467039252011438094112456979522031417311540472807338901882093855014956616756036106544132571895934761078560908598210627025797219398256449544551551408693908923817530783291370021506118376567614686299223427282388074422428931022233948826354277161511909432352898262460919842672514245943682834048347911762320298576383835606443366601178295975051932777879210445058329559421574800702082858907544360243893170689466030282308898151048673705148232525186496157355624399494922012720877220670201028544959423182396790185313566233408802058510617946363212145212134824900296417159177161282601983918947492359058831600941920911599246111687336225952133527479311105966473835922378911938710191586085615733974113246957220464454317188831179527129249394848309863854275018252773024165839868908220745296894740259691348904202162313254344431476209603943148015510953383916427992235963191467876117192283133424177717411762852551279035744270902792164427063434368966893189875100936189225945797383117724567656545839213671106082114885933684079002679642953136250216289537222387915493900096259545401618697250084498695014591790879550111448759860416265421637792143844231239878885650175706038486755999821918690812889567288055358725567675119895551236442177470654935960742990563365518154044745899752704255581775137088306206301301728665242733325755292425927773191404988654875857708191062912264879988033712365726280514527966013607536156699713712134618788085455350031967260189186718316061756485199299057900518902174291358165381212346686964513112064)
            else
              if y<18 then
                (10929341170765313996959613933751175493176146854115308276751395837533527312888692008467629707581068019675291290782135181180692610270720359114623031099564171529222652448220836799296599262795161524361056562687498834113946956991495536640, 47966662813509403184232539912197627900520805655179032288634486050315895659754847681692676967324932735194188313896860461236447138350635153454188862262501414117909447517770207094938136226122495289527262739679371522623645286769664795570729029029293396600738939305356537826592171452948529425248792329442324257646800669431396963569458321367953179187473449060156831408961448918683312038519651406080596830202557991298494134204792344106529792236796093761932127245571213870206043367739430207243684569703231838093959963135763512145197023519730434349374404257165786741633279525385053736704375903055920336868056818217430194643030502971063079712673549000929833051220275818104775326465089856686083079561822671482967854100467608037398886461472143110110396132626154738924929444917306292177499806612756033178334595878914229006474641430229571139428465171205872734742864291761091768668693496024928518748202586511406954637194967589917405630212258823628716188417757927076507637985700030023932916262939737308366051913266612481271527465987335021191095826858227311294814069762855902112874303550754259611096140359073329863431861019951733869323938627878530927774013698458139813075887665778730969015262533980304951478831410205405590500075193933427372457763604317886299276664335283653524628676287933506477117259872183069219551571030921421145948555111624991928661158005509751842495791032430670247113012921150480202519072202330373119125144213010094394178260709001386434500933581215977375806931711327910273143070923999582870974565565127858335445552788902652142965478916843722607919816340351892764070571119086616185485748356372577201339796697352208288705103885744880661675031235481553920209909474361310793093867302314429048929509799202357399420444680113794581964674854819677505821224319537933310651770856153558699756239983038243350309931746418086795743283955187560449056083825079732368286026836575596588626282868912440889449085065299783451562727826353824778971111507586885419980794556146128210579537318086710890793411579267503321915575148342842975231812808011717088968571056091912753943565400312092935818918030109336224844290687452857120998274691882271759201599595730975418247234027768291139337461770532108044488383747455378661752670186045085718113077856851656672903438199931445775800221279652147644464969353127165560168444603195041709400536367262286211737273100458196378759223131966391759762264977437362066243773784934295796511970486114611221793944246676572062263167270944903488098433343874335510919167804081429744688497740826824767000963422904312426855961926656313205414223103024830816318361970645361379406249881137892240517558620484793963828166318122238969681874756005813212643721759580322121798003315963909901829666082824607548662962191800402823853343910030527134742683231919813111277713432373663221057036357858778521087940687106414409739692444568091118218151827541332812067260334144497124441360368422435759424646571389627260495066059217108359505989712685472360492339862348759107943350362936718898133540625609582356621690428969673700868360987898644616445741916044087338488285285245414974817984433992008932215090201846825129159872544755711737241661635220459187504790379649524295597333548224036899530463498039178512068684411502906451579419582583189023652053767645360165787629194154287461555535765082533234878725870246990845131507515384262283756241991075106735572962822787364952941735833005292344509377450373133640984818914148865659307339208976170798873503760709090748156341043002981285671441666364607236970771799545841875278907728369560220551973237350991192394409884315093859157297921545377598543454817899194245054726634917112319621579190984354484541267167219926413464132257039766338723823814615225421221568003311940316764679903051564095251338104171202212209641180782431995811444824611868812778484792496231003257144894682606225209056226962089611561209123898200185098712787201148672538352499918887619173123440901761850073733903778549664014958397436848152601299279832135868841004434979588778147591640309969140711967207994144947145075501609951279223529509330520467346399995264192758044906079291840482467957828048422267538101533616330137852810749757762854184914560475943772032481408928906312912667350476866559664406615939204165601542201855544808556569303697833766125658707645006486863425977432631592447733597204118998798168636881565124423977100496957531249170964622874698468695457165739097014011441170821644827663564193116231528749438953698032723857150282397850518111219229370920466333819992328509459627746003952031469617709270432194582188699682763368811464658380768698910617823120283249236662398193451007392429018101046341858428945685103585397272473342016394181929243368757783696284533889086415631989145394362263344347928026043014755181081433299053605805738335646625389749679155400954314126361118382701894507550585051218811198487645943445175767506767435096505263143653121891100527172393977243674002853108021160644607342740970432585821850835316816514808915291404606006144460901978233340693621604141741149886572256831612938103253817849848601533357429787989274840082685330054541348992203453385172460556103573964913933959344598069323466958796998699943552543144326064120629041736599391467894591206714101024980966892243394437190964543533107464615945555257086769194792448003784761776434827518908107480984191811341306646932488142379566603032935794689223719027054203863991001920784306300885618905740045851602447619148628460624072351314991144728259417106299639369201632392928891573166328295451503469175262842172282894369423992305260669588902548303203695972213860168496298928634748521839580721981758085847778624582576785313323964143784506062234015687890576707348498111403064894314705721012802538363495326663959553884762268521372111169892091578775028584453546182664752488433333334545963774181338401877843592343722084884638114494323429092516658815807909898756334566742969461972973908926461740136744106782642586505271047946910447082224881316842296226955667773655920485539038962460066893387417490186038457055977525438190820711808031245209351931545852647295822330026923685738233015247441214834440408388337661276700787881717897585478469719797990719935218173990352881368718463492793076093838310983578815050810656757424810829510894710686554089566602997732230036489348247808188077104523759012072530928307737184597517976965051446304601533042883659594966750250265148629301477161070296482636872542501184399654888075674324126322901277623238289152389115721466136172670662412848003715144652323724538875173544518474913752269239701452473540443146383877751248602189364601441308825748532165415646918164546233224005506680989270566581733397373563050348098119002096941572241654245144586620734850670150858060330633874752930914821080470151978240648523125950270521787621581431195339595703066496167849172543658860500665709185210778256451797846122775495016254613393544465080753681566399500434472544036807839386974617209404944809457964014338473235186443498747381421714277821698845337726323522741992771246806339018526662996150989472885154243708995744217226494286192655836054459306236906826185832087318819376710698851556143490707373982390627000732362364433568827098313381315894840014120705020951066991858166887210477635211995591736550465944356856406545275713717886140060012775014373114221153979527162997809055897898472293299796458789442285991730834309191923132979113909381782449991652710154575538100925092379201732306274286658000132353144923823199735236251410318343193048079282625914646991857872305554509578419408548144802940906090805965818649934593678328726410135637486759098779766506484231495316039542751898537963854581066381465117681801724169885568923975333981068923572910708281959605005793204907380370418073265306984999301041038771390103825327609964415321711442523306161183968429203279285643552140019642043509604041751112790629126759072847471639595141484475299072245418265706487168629994366081208508224488301608102130943572792766827188941185200678413805111391572058891944218632980455976410305717377983076052889192113387994585195598838050232549478423746321855749006496919640820407027266605510803676373053228537304066047480091154393776214112752656597986412386226833176962656305441021352415112289813223911008854899720588200449781007855708037630157763148919120553097573821510874224589908896590097033044330114244673893288111444900602277742872855164275916800)
              else
                (123447662800265261401355076962209917200693824392415851716083206472914992108295090978032548462122983374347048100575533772523087510497412611879988299709463757439725404036396376970266942391214114737220753394443736274717777150319975744225145338724352, 18867396404282134273877617363911491570077585838138042228881143844354050101487864088193523102977520119522705636268705100548008313647394324785634532388315350050801299185998158105661961415311905804689945972970560017802908510506091064447893411023615075750768619157250561150633919757221807938039758125138564201442657477385658507251475491356812290982172338705214333266575042009641565968472102740093331893532552284641850969145924416156384513391591317497261198549318423237393077271267175770512767077932466925892941605464556910016694706734609438143046036929446056412014852883948524080049839903038877193733118636290021240549405527285970039640231443503078707809327418012430740857075472257094290763614440774208848270636296123082090288806716910744521934195315139299312504358563310538278516322200459643678638858998498146191459196621434557649640265191461261858826360786992617674686687447083658577210536777970402398099815727619311158680587386467044074197041179291683841439389617957592605682729144512702547630758223541362109980066967180121067683204794946294534567139813304734069547263026534152818898457723000039064647393084589442382875584752799859512293701258793720365395112585611552391548047354541515797471068986971046651894079568881304555569173328352714922480627114800017723860464975663593245008657043783410233630355763500220322966446931348024124856574903599676300066454733498042931274220989701049403538298307464808586614479592105299730738065395200009356568113747714428234238960130955830849627465916444435583690112577571274884160336580772245335802781691591189259271595810331297760140984540396544080215182986872588464913615746714407001714065272418355439030428578505132949340372036150242607788430510930181361476496252721469241059659128910444868422964811585084610264167129251080194127297987295816045121169082150509600569832975328706261977354186238449035860207645381429893955867905519034974762632972552699881521397742958579591223899470758340812300402274945742519193945370791490018255969640284485283730413074670103232368057736792019748099031740830371632193142215062662334051376086851176596536693496700426285627667282117811579668044716386930376057954655683717566987173610952510553435575526039879210996044552537234871393379072142107275751401342782977306563211124116013494868772657881794234367967008591283634074800166585599408503174719800349921686183675562530192349861268698247368978051865828278588707218663541379362979258875622548535780022643145565228257332930493765787971286860647995405447418247203134895285693892928301269085656449136914512101722024070068365011628296811372253756411705081176887600978036851165357085608519122444269563705706709774357561146924066506010352720370162011229654155357767651580498148561119908021073445749611843085361264054643450237824261566257603915144570416302978744816790161261644458828646240739571130066640889059299319476262389079701351748657474637063916574904524025747734080746912661825935536675919720972033490287262652299879415755253734155742930272086076366795330713654890613871083740519345390180072106986356755242003196354047146304039885220764996800998579909376650807103468359890286590338938793700512378780949988248904269607463150156655585018255825158934122446533611452063457935162387374892862183587081587696390922681785628788337302432679862288991139203695833389389032200166020913524866058379037113042597465120108472408203389374595507391077657752645044607179572420375840114669178308444779441827019164588252170414373029747412935839022438079048283818771488999622657960330010893514446856560634661204488536864121856462464427805614100597435432338278235191502689947459179421043685576453495509714633908938526135897873227644863803805946285134070904399362690972108925144441867071547518225221999284814292859732196911180792368331868842584497983979583754582604798970644024762986454838595022798642047376558345460771668673253772068459498967255594664995658120154092255840836633050295043275732502643602925410418751066163166846977801788652163523562737140870539516578200140856272677886578702799946773094288208113525922025829084711656024142591185310288492496874298058515104223822074391040764034487902352006079299081216356839491969893771211971417928224490735411969876517664717389730070575172045350499578240615714594209476796605565063730605605310336917212012877305895075686229854076932398920789749630791211856924473107967320101013090739837361588318156172479926473165456964030622626087995530741784632376569178945558284402777684675539980048458459239248242281657829972565858975858669884544783755937110429380510153685128771623997041160931934185879639748311737239465385944863821022784003422038478006265074000985047685048827027157639168420668466076352095514088819076638342936058377724501518753892430505921740220195995390086719291041122653640064215149713359962652857769777489927604598321445577777031270496599187645240121120156379409529803889089566256387727082955665838162090537496523115191231189774579488802781413563813479459231042714545801414493354799757948267564627695761275410142553120165268081077964387066473521537667265087331040675018809296614697611702946255394823458369076941628458976132344598549244493869772365797678717587173731562525593479065368367027497662937718721665673862922079104419250870160740261201305307266226727171384643777721710574760586156149963701702907078477994999639633341748919815660025552754988167390613569265962016503163710129787534549061962037420981813931321202917782693916575724762578047129770342377536139149402351097692139281826053155927058861646606126352507458575604941435694634781733928728218217108875282675118093780047964542072165396319159769951199456640636058866733344613933743898057846610855075598270966568573390537512775435182919456661083248504785143825557876351874696764338107834854948265543956473647324779024912808628881900616799499839079442266471793251911606165081561155986845932711092164714798526287823468999857690434853738765581760717936716381923632149819298848760960024047370230048914392636880212196078377937061906725148602814040900365927938406078069326451519798098179028527125055141918553509009528552626628067171927268523679748162668980420763850602026380437521361230082705180217837766696006542474628529684625619193462567663600315761938024705261917367082244608214734595116556410387666695731973674226801187458366540682863711208367367084168340174212598946904586321359182099059345796398355867605264182557464852882910141713608540414931157887793089100022145536858245671740619002979676976174419187072963049438019033106459320703376073701311546046213084977144232877310970025844547685495740588698221260864623822997016685712172064581478397006951805551308778662330987798297750795311507779591017511980988354961829505719953923913428113241064721421358797072689260996342354354672971275686182220719807316708806842169336866401896162802234182245413396294316178746901918470579915061904170893796063816042935543633129091024283825116175585874252722956856047193420558476999928571698015465196080846592901014600772808571145002508689439119996105480198549870999790272725989453065038832297790020734491820394922367452284263368875251348452974727111180242777317026539009871212557024627501560171196973619198112507383707348413014561850427462936966407096201275846200323469813091274300993908824659429533013106523591166293606336479783728376930086176823483430532331343879814723960629524420407808873299745997921764033084903396222587375571797628885544787523245051262333552604507836052182168559565843926934974864557319508165463892706489724280545807713030657678940597999986916211927993524866759077229264660204245359372648859125819673472533242324327871662708309497691639610303272663196957761517739098920799980122495926711290087052230338303005025228663384609778710380594632590395090716490830707897264718433138961011887971711161378082362739386997958036752486411313679649542767712171571099083248408328177348076964742262836830056129117314379286567663684790396074689130185197196006238552786911612559372065901632994848032163602697066984295710314840025111990002259980913467028858853808005278888254778086528874943092226970456137171343958370387129677185586386766633876206847525821786660193689652639953943801175476354889115159540913598018496768519468022535420255532859372772680804310342742717191949521821416301815598257466550603025951352923273298226564726225741899640396554120159939146352704700530341637173664863434723980839123829187659368019948618028049800982306727365260958054786892368474869129471660480219010276448516926566550184742316915638550702191843750215154512444960514247136857490554749910449193053720087055980230089615390299526853130911546102400729880676050365626954477105212401444317688730392207326207860181902382963158534055796379549512796647423213568)
    else
      if y<28 then
        if y<23 then
          if y<21 then
            if y<20 then
              (365076628752898199601229255915768678983689008978872112892118742047756916492365376240411973425639583340707788267943366641143942049299839772036559696892777433029688278379700589306098300030973726963870529734614686131821660302457610946231994291841570711815192576, 2903687871086559635066594762689569304670734605790319292861929817515091207356129766498438454804132444187603036392102631734834606634625168400448944076635047007995821909187772433711112112272838440560871011334870159962269706939571149002688563263907909111313043837244056392709853344646618159314651580833499771011677000225550157119284241070168708592312235924013876542623210383373353822439423230043061103699415041231929177918175689011105409126882051159908465576507147257084455464373285312266084483230705903835842877244272078316999024466105965047112328617615097897463022942830774867047064636608174285907160329466058611170136830099622774918369274608279523009884493846492516410200594062735262948007512230610539500679723185289150407661144116144515021822574910576135573383154685452929664545264418502070237875189524520219319361282741545857610560800230848058746390301859924342365755975708328858754458830117322902835068774322058899957003404646378823237635768012055465051826255384521453419726056792518006792795518529910333836098159535902991929414457113728052712014137839425242807105718011484052605196266973630046249118036980883089361487144534504234425353795723800236500458187653769906009223324881376433483516333169938208336331883116751695539190395802509288046412265100394585959787262983499200934992036382155473647665576033878614609179041297346461039298943231257027724404876492289940760555456014791773388875340803305932229354660004909250911162231043337412004695388968379715043701422159216501739886066257619489877545818422494913025238953401138097970863149406959211866442629147968735336324764436558485537034669271477906053143646005119169148998473095204854949724708784644969673386378441197516258608941510593235153761655927317198774505521784880408696375852307403185006951520512653244283503551957318948055100858831548383837118593370247443180565204948249622140298119627893862825409025134882644366900698513785465206415684641470657320221366410623296065936720445276951500114387676054247055934384703496307366709013479990913403159222408848405746287581407155685829814576800690171810499027394816490769360502294494032821069580859976021429136551353025404390507930739040664356440029958373465983251526705258993689973948046097835097968937425686487874694135403367978133322311592980499515788299297323694781721630450513804294537995680525070120259133045361344394178068389702677992075144387183915142983778893834581426360490653752001112463949723657757865662884523998322710507531779115042067880024429064181799147568291003683240176453621666370287674913357552697706794097866810491148456785529583383643198276682071386580645147925118959263111664749512686637498977560462886005955784985454066840953942392611191995651170041643864795665450328718863480094385613518109504806866851731639344844260050330157268506189082996159081997383091986374455815892149036346419676902043779884896639538555874922911576209203676130970023233530602690714778654403902874511656519813546414633381219598769223772336207841382582190071340377097591813373757070057715749938741885707073714547698374134067794946380815985590950422346397675665665812638889121953537051701590418348219994180757857263630401332660239757519475601198939057772679555752748949555598961999055981427492630404833872589249037757512193278076612966771785908009495763546069334392422736109255828701621542266086257984662619830774975169229924598945684554288293601764310659808731876816363796877686130132123154829074125003130675796382599615749325902592276110894473918968980543378274497549661170324414539348494917352891236566197048421053704604632672429853547908845790181734648481591641306336663312100759551299798025549001474439888009403166518238615996604488661889687062571302095402302647150099263146450664528266589230679004874404598909383024173952332674729688897822787648832975692067833166395063778854764903813686706724760272096146658874630511892831248879482118743310850843087374424754908279880500149803561491756420019058067781380048688735031732587771607496130067077972139089634605700325802185535062695411459873402556015204775519783721071016633953509588667160118235732970757148319442387659370670923173138522028281219160473341648291256328101044407792157696995744381239459499800459868492575450658299302299060548126940702984326097166772866073449794280303648022353879974810299270473134248381904086152676417172666443591031066808175588194699591094784160820673062957245526817935036069706245840435886656301787008962354132692513997555055793915534820338550029874210805102217191852431344740096750980646919556071149540336333240876829988244756930847469120168906016684706745572769582919741259253529636550468849139209221633729337983300502255660295082902926798936783558803288001789881638844026684202491454087972689077840067986022934057396796212135301224146814795628099378659353021881665178218228698703522578184813271353506159683854127759667385689234424956824493745980745984185848214162557930689346371346653700524390747986676104811858106958630802337567089149363783803518619126632942486258846423392081409064836126525594846013211154686437604870789521898056818318399793812771053640116390903443685237197114300104467081553928880180467626580768209440231888308853913456929053433886947888490288070174099304315701522989432045579692894883859291642807400983926809557441639286333935497640759978257410538576203350962848966730905994111605804237545954984362951458412710583337037784107716693450636850579904434228601170790929009487348135467644772965110201177018882823429163463277317916845277753226665847673089237696126096415654083217666393874109303558738232717805062481867622891052549584130199237393801564744849193659171705715859521089287610428122631705486350369173355001680460350104806342277788314975124687348523945772407251061460877620614231608777313716985303708859329852719560362585924377650959458183672948709802073046826524523314253836661237066067736632081334645532565630418214837383188497686782853855197526028957397138489680085711098502230499490942704179508732081318549956683550927086466322285810022951875398454008402304034795675483109289631671058559408363771107927188921466897661314177164627832298362212665834672328777037993508621081057398823855767599526278041896292050755411796017527794770517069234221688035759269258327486302774798046484963954601780130368512118854797662828125706310108123472419868256114572949580670088539304450422563152473049402564126425042027348067701807408148622856799495898159946177333685967035923217367093814233828988397419340053193062923608521851361731131372336308856871372326348394269067855299790489506632048117282722413669952841974289755954877333573156917040391530323088715443406897933525294162293428452441600545464748221204688939552047045637544288980116270275695731517289798230666792915248863183583197452962980291297313848939337514150592312616611476086586822966956217777679308209200294954532412268266729245841596908564264569254882313885366832425796940500539740827342455060153682987726948654033734774444931176964029028925832703520493424709046810360063879152764291597761449224060907412698919052643623993258339830677762778348582148091136911804908383866675875604611849897028993222555415239569655091940195836795735652234721352468921591319114082920127066081765348515928064495990577504435110567611785821992606796983970007063969678811115537145713306957875680771555937314964961684514089146760068421654767961785913109734262643844521738944796112732343377345101658166807756878726067418337126176717039024812801323432393851084651402642136622635065444240231988885030012218975915773268358983716753913851347384844401942942521522050182403334707236665303606058553674249464525129042548528406674530535190430746888704603456955852846517424727648440243650002843342133746423017462686146218105003258998438438117321153473301117183760446550947801041630665634314157087175742282262689911379278732245571062157424108490861946704207592823730665137940446182876209920135206505665762135225442796074635150086662529807159233332716281141378025564273881387966700095032240439919371431934505621136763890048580210947673018421471339221215448548880044496452339913414302233911990094061440652836508778500513433471650725017455614546628081596776276903307045136178420481810090993895555316107058792078905381678488630914149469183310774100960427125628347729834942743543070234989854002626208152398101217743779301755282167057022513772320661950300345028295563827747011387041558943173959260011952533557844540913722145158404981204449103299150528268322914890807176757961622552297010071446521681348944541182254742138666404448071817553060588549810424040151592522268137620932999797053148266276904563378546668755788331880351878761838990908688960917126471709139357304160449494447480598211228960562610804491323063305514422802064703655079606405362641170095560443746418059945076304004443385560701077022442519284349995171814781651640949527380043369573043635431208628192575150358528)
            else
              (6381529076030512571507820276035612698933750377208529690694790425496701607998836572144796105682753427538149784439695549544342731180495292991690188063159544030956729496938007010337452712853465937801276281078768677753662802223911395394132759273697500731362479247760428761088, 2648698776623117993558029366083871340689039025628931457802065080656403143771854285557206746798032700379673353506283360558905605958911206206248980547264377254349402545013506636065799741625210302290550169576868112159861212224981025249664181153807179283725729797661854835427209540663711926682696281444116207148209674903464432627754959206714704821215869540437258051933321455370686173424984015627495523021394925980364670354447760411610825198346665263678888119595009183225218798958447312846646772653448753842063803868600668136003557634350327409848130353142455611100440155618111874325687837482462276739913811620599782878774016981214977750820654774872278910226405227399327030520707841305476503555075361893472057006236511118726522159875730260801140523433008702424348669522690339101451140495544339894474456710181612031599084655878537826284442255601128066480486409531694484627321807504916450931429395844572932794783982640548546157076327914262582409385118488329656435044613249667854354448861924139564021598585725158728763807882640591724169366589682691018919649560746445353666303466080121947592070706171278988873043078918415159994398670019137779710586465349468846031621358964189309094602101269738310586856049246558056162420068602407774312575329530799502512766995465583368723421667690083668922528962201047316742157712091926142539440537734662657199691599518901751247367984407262969517067149023711960360373858407259461640127602867986283232957406247779471459321914326190296167609731362815933275285428821406301293083844826866597694871728486898103491788923411215943684324064274892973581440380146611720600012396393839654177897062293481017952026680536348246356206126515854033975775222971141563848392995748117411742384445109302715496857512314876414472806159943480795668776318924083425888340922073388966725780226880385966205971707321780967726019151629605933355957386734334792157155095527652069995620742483207707310569344185597006142468928403147936374736467550160493551706917364947300358768368238068659906569986421734804671394646674244318148487410425344328120852357122785643142223812089054144328854831536211699549573456068185151919879204715310016207950678822571641337704959669270281745830034326369463846545700042951278083027747523879269636751702062283422441661877385763944799363317858527418966552667109438864776612244524941849237315241246016581049242880777162424454229273989398029946843928906821228836540180457931315964097672424543619395900141482850957516343960180312309963964622222676152898118807109354047722959987590500209072032630178107532624758904546213276197446006399822592011077575365604066570350004657338481181398268627266223388423338083757260208447960435490327308274861800448720325927332810481851344761838286488530815135374240897495956181156804950591246457539820278574728552952432199285666323189858588308140234735278029233824919850685257990799571225363518237225726920669748997411854437502544335425633420108896112730570110967809161747340400331690375180554874395907739639385699547454393554320218910452804050169719396094237710238375222334376009671050946625954030134972786244308704851013349591834285325481876874105437511016194164737797854544859034942847865726228701042111733261856752604867543451550674295196984953112845283764511031732520553433011052873138005759100989014792942071760345223040325739370039271458529244696908196359058358308523239862955272495396200737838040547355437386045990321956584008002937847523408192394888145231543628714520927782033294984318701380014822294490864326434965150162870223071537602654497597395225698875621559830363045812883413643721330055960845427043081395293194282252381053580743324300720996059886605075366633611402851335363807703851961258078178796956047109459667723576778963337376067523745946079713198524849991113794214962328503615520069977611102137589454414065498019933961596365954188885191705748743556675511960453484643330220044824195352295188125086809208675473190275868487687616617557987729574251932216305610570587608656997652828454743278822230692495488809600658965550532546619480267214654955700297487826799339022545649942985805696940352348824555480640397984627865149907625971648466361411556702310810680639457143182913525172714640923000721841050289290045848894702518634259173706541484897440208212350695771958595189889842214222337141742195423562874596040144133241757998687729478408788663331521731869675687817389148852118490036882711643047452822717082219056828132027753950330627166715140203755797180201633691944811850616269014139937305808389841260875214858130961674598334408487766448861152223074643723088519919175372135564996531150318553106480589231063736405316153008634524967094227929648965302816660465725441352286251964072311652183409057364271029438361270581857930758828716248948481836791819277862600663421984826128197503529874556451491164681758553217208621107385404544974168512520257241830785355322136763484790910326347375924124021966004972981180720509231798199919494379281894104062202089125984766344406362743650923089170791437025341278795942026065167462075256072058751405497023766733063404559089920823671205140196356065321425180049256858849057355253345504529624726280416615464521582618851397464857547758278804087513136669608345242905242655273487806134830901821798179560194872394012259189149024857108840428842614296391509217760500300747337454364023755341784416964665955398398213544249028080190130916995516247526303295240798148734831645834725823148256223179860171353108355238688606322583840058955359109122772280273992550418418246754254400578091780097992708595757003581005843302601005714709211562449450034600651957808563890554987418274976105805438166375667806172248854377253496544728406257340393955152904463230089978353566547760036953970731409618245504560250278743415583867486892551110127477361009123380720790686179965300985273801549126316646603550684614597861879304489788015489577960440474189458282615957154692390486549459326363356226680442749830206287404216869071359122359786713064747540193943236104329034968452804699464983119467415227428985790542467658964490971767140023909145410986508381435866908396184670076368530245854194964379216103331540019261338056311351912471353654543977761948818612611828704413365209405896262481484103753584736506065009176660340912785224287869376451514938622480376656192216948176202415495574255899715153522760851860076074431187015191101557290082993260365091873364606751585946392721773882668676960562517161826960586904792339621049225745841936875652234660711656050519253227258960491707561536226908391702779748961154405405582524023607725201114392486983973995558177321593286888027752195607571303098392946438899590072224000642026433716387163856158975596461599679580781581711598187326346659255379128248348777224472928798007431278658466107944097131509421724240955909200292648494853307089450656562815552584600155589303869516084765936781867988391036073618006301637705307048760131249301434503036533223088886228495438750473896698565351552684463041567452954239649350497141471113742529115117754420117158012285105264304556540827893362909990338142989663054695168210149137369516085961626632401640514560360287923752819152760568797352201946864938558548197686124730856208601619452021437767289444042189007029192956157717261994875702696224576012577411615428464863994861168027711528067373201277835403313367954137606359434438814257043998302496784531215699113126350440979529392832825117164219106486644606493767487269266217199753480724030749963093200996440621601354568993590527725577589017875657967786723818299432775308074788446097609697076691108654881140167975504418212454244901877193027918776599918712480097713220739490804560736282104645509039530607375030811852621754432848376507426274693507423732266473885983974248149760645508262610212589003803817875336004758988463467301386479018436871433897459410069189538069267718126270524753349434395631285645179305812042227774973085345271325990623241205329350615169405583455566751898599319462868584611106044113742930705539569692463938953556023815430126833092226628406041353930470900529430285513531620633014941612131951929312244279403465731317469282348359660585330509409523193302532947447799362035045464496452970239763410100182930047533145078019527685584377428644385545463831498141360040378496343676099387273763353778338662706052017337643843108471471397347880305864438164367657042972619252667437793738447718942521186502914448678036427172576688577407898817038159433438532472676785312999785281762462563570322719515641910357146295234034338460267322166822888437515620459871105003627750772904656180313170741451498302960119062373478916088617282444163835157911552155189185034575531681906376120040016496629767640499778616628894230431550980621056617663565574230108206909194705451574701226599027798115064888105287911114454710407349404113584951590567999930255153906227349287206046179933258895103425699600001008333299108612784354244033802180791308321333626802129643557302173217170537841001646675005079621900182034919416154906851185600293221055055961717968489424404428609317466609613077756608963283941985503547668594885238356204839949792444416)
          else
            if y<22 then
              (102597228299395302718298193037361506685154808379856938667891747992166437844344114221501188814165373963154665660579813980860677143631333612562501284901871576260070612284169123895364070339270907754671911725995729832655466189873270444133945766607374116647485801020176684742853696245858304, 40381868436380901621976662758906341380110877391377962374956504333362044937858699380885622611652836079272277697709234377860057627809882069716154463344965817036514551733817760714785695288329735502143824192995068231836568936757803498928562557120031529396779023294228371716315670302096105905368948872468238934001490501353367668830477742772746826854136399423249316512734738971968258856158751955875941237226335859085463608287041793239976667044235993821541164806557992881214552704731537059138790604096476610979951846102128065898074154917193784450135197786160122969462348885149309411577013355543343157731989336597194383854558061485551713151253119016501331092476863753908678097542532769966534064351188625296484612368641759739796763645198629322960488880412646926136129616797891042514478191413336188830549832271002961177844065721339862381997521753119647400389654710250717225319890925490804328957240969786684044624545198301106871290449598478546360329480231100020111874526044731233666137083454841325329454110696867975641633194147128268234675284397979042331757707260301563182477251356947609521836781711597233532226875924479088479628923885342138808007951177235697335220665602424164678753887946087745330354914008059901271740828080975023980436200724083785019107356269747869115695444032397537692258135070122401393428009063611525693965075118090876820684759804612646055369508503182459707160275973949380948891328145064227267253031233009817100514186680029684737026850929730459742286555284277390887467470241207550253768659205399851188332782687909518900875469004578552559328285030859481366885103471386467459943389004968631436374926339924139257851689416610171402783576007303527253927513388388028135101325964021775086913273517657820645462483730570654447435501859844453835419040513877767033286359929635407576541984248952548124751064630956674873911620829293675633999550956988467074138479913721107673173692110147150113291013006846900748190178949030555852327011318579206268265382266243706928388234398051577461180944124819591958100500740292564185001524372946162018147376267355287234457713703721849497344307300628608808313695789232841577747298414535279080058437806667235112727527114364993328712772725584405248714308769967501406638218301315424327161278133796051124621581436438572523402380697996865041957536693607772574180257600821620492186759681889761607337187476533046064263038030089188032277341685702720133455811546005621282190119645718793844820902730655880049659480964044036500186912617865029154900053499673653497182534566830133971180698549613566845518654143383828689201380823879695134557361647314042601033424221211017394486926911372515084451891134364000796154603866650202867289852824237784552191438071880485535950486440011811583065011866346400653258346946937658633231630470604558641340315955200345082285559680872537928313485568199370480891921388850193995991890364362972564031750180137489350744041195846331032369313994023204467013529697259975610845941430755408135113745051021389682930677827638760146183077191699160615079131777141646725339196328646758922785140150587441110838679409691679046361463569197298789003127067576904147109732476704162187573888569059355556303905536029660310498267129066766521574468847859880642411120475490706574854162096012685853736740420567261689943233078150938599507076300251013588708353948687160445581062948441480298721603621652210237751257203598304094758115551072068346944213158070429399503880929887822262568450978362236217013608368184293020109749939683982380317991680296685393349187112337156086586074168549373348087337208186005824149601863818101831209296125536119839468987074541192311685199326561766211039666391983833112971746128520314705112665346294886932455236890050072291467004266417337393006110517594408398252812772646118874502220305761450527399785132389016009011696489931502197786734888854168837578115432283929635588212045708278188967683024672735953050071147751691969290530965818464980918309588023217651645228730332638948369620604577494412062423843469729457128025213927535925279471405191877758098092377385063632000840769121655436108812449476299072503250838766420711411200819004913000357563320905204251821877823383018165245203428628751495485319913506074596166667718551328080155100893896829854145718136929281442149248455148733927209516471184300485226286398365023878806672479485826863148019717686103814980496907371459363339207502166905150527606199803983608213275155934423926312620726053859898249113206648446536494333073186737963826685438902992224460063362311909520332116377014746635395032898354575129516632514703754235970235246538867816341019440132346019700801845832438606070473926344946357948070025961188541933719669729331037607601837856958858749544646581275175682885351842519568614462824291304237866231486021140419225973715939612385523576298228098164723040722588333548579950689963018501810691273966517477690734334348727360942743442019349779130834529811223022842550607624142630804070256732109867856884052262375933880947213135580340314151926695501751255031028481967353734748755493276937170911364201969513780739579180155842908776468748501131894185207959092151006878040504502297729438720309971188568256923500316265869562302251977113534136179384211709695711375649463980841049837297370324246112334095254978281617871547162465518276154092087772064891105935101210193493294045812873701738089448856954254848675936460812062771750032062683020069588309421822981374319981797785881695493050113972072260565620184526701360104106974819369583802137966854110530308197865113238944040963653818872852816964965561698276535787143179159042310990072017390731730983559261006421855095725340928042298050270467861084212107992574044172457484677554161217598938930820236856355239299609083859851640342070225186218923470137424887002481605416595320675480467786352275118507805790187702478342252777398286083205306429959215204685594790358213586465089948586103070524390782747563880518328022606733510226514259368164122008060445878262843876967795451145606937496678178520783525779150815438907664026357466628246108889093802862199417878700293053802752126163896610158997751022332159600592984791814490998278483746336223497132334822532045645307760609852411492035586093908405991428957372404000460429379089975982797983900455054265393916412671985730369327523329625702885811247136234557968814885422392141766820088911432566119060358092201802365612967933904889490164580094142585048248545859942918704464966768614179956743883611078161013165898600949597314134392724121976269829078822990861251137288496186528795732741799471567292833208129221456526201526522236743136377207515707185290714293725568487271742065496994116126046733763265555014552424060263079697616011848258832668746907138567990381784875188857693566373398413087238386228758457223199046061395293734127384474161942275903977226987524085188108611138846123406608363689434919292863237253038991573351365421518357898522177340716078833136012263129120454742921053354592453575803407751691761841987265721121870699775209837391383661924876547541299280339244491257807571618692023832647613776042000328145334727276618455237983502640511967557774504345134053396784156858093187506380241961214228180387293010551164249289653539377428504523936374886078608480944360166927149961506124185972034877609214740168794823638300023856278618528900198817789019077993732155177763443751392989400126061618168025545641365685032075370006909902382331038968783020254963019680602856546019688347065000717921564590158687795400312791252470640791032929654462736599328976649575018780543927658722330010785486697203446258915457381401377930309217117127459927024207478712071936239792473529397134876969412895287320267610383855712212350103669287297866920119870998867990745587098832370969731707578124024425537619225554478142512432649372540009178121423418118618064115710286349338112463763311097052986799555908653475349905623897067464820586280567480119114056588852061783298791739488030091340419582057863088050187417662293097657533172721658887618222662937816314677716826562039214897211261446899990611503277654655991533079520806573724778009696163650144014542821032654406923921847160738703958008834749035254726459182383961121476829780759696176254311237083812627292136766308716076170617668525682142103474299089743618970529522544324793448480120727345011660979612826083281691071124731650436501841124432123298809720691423498860721574179741603313715229532171032878825692565420063039138730636255644683149755667222728515696503412863556218973150612665779000404964582441480676765847932118878729804489240849698651658291391103151665968222204183923320697090260069674083538120662885200263056638894570746429899562558961604222693232952557459101733672242473119375549042159230332488617543030657200308692350421213248730560755848524188886712160050044135827315065823706545593022222037961040160327223116404747948768733214940403353475716458376420172749728248433347850245114482303798093326050204508109200788129130517025783137861963215637200799390639622934537837000647733631141253806524835790795497838377988219947597484935435964599762930683453898752)
            else
              (985481643075817560274708919978832703478899430747506932065977205987206868114683510453687628626114080247525993742419017649959611724624712490948604009252629262252112334068794005878739334047410582687122751695343043644055656649749564046860005220993902780319721055970821475704466064676980174203941814272, 266758454255052857694596192442650000110291518937587683286440933016070475736302908689461732616282027648666374471118273456675341287687023310658967145434157517152658624639915862197696402019321821096886052061914177910029820249133737937676294223982408810569561729338598667767169619189546310020481713896945563784447160822868961550840216777110285617756188323942906503449982517297611047950298280140554422396057887851952168424752011088684972545782991252789793122597785329591702214641156425342375418728147047224103016507114737049528985241027216161699631775639032673076562577926960110730044767305304640660268148477305645281618571190819735022279855697325648046628732229737969123615520271866762915906411209241015424165786485490084414741513237468143232909611349844460349096335782781194211056540965216483522523259574189260328633813591796643034850382248980518731157603583935191229561335707842795085598556886668427215913640844074860796951220464479190271175753638469668366958622399040367752521054476636596506338013646100186517076494632540334218030226747808434222198290696567998954915033117404590474024784073274880966217199500804381070437632173530051273638408170821847178680379520291881984507152059605955706935486838231834678524360725055169446908243726879825236160302727483135673433537778166322983439790377937207173874624656512429819484268723300748669376194469942345065678759480432406752333269531055711227506084574134128582631899828485707898467511832919924805366388067012173443710733880449487491156193707111557143427915687895015143342247374192033900189914054504866218070211955253067552367779027680089303255500033547270922856815115933763251238013367592033064025275443679864479652208937334100761311334135257822476837937102746505791180458737017485443510116566087950357094727552777998553113651113364601591180617071465746333797395552189747318353533567615051347438178876136906628463053046018851921603024803970554656027434739151212140569727177889025719703576506490406643314463437504789558931748892503250628078414497153730883101023263455536246424248087035105742675744773892001617485133819662248360064507766911820611422506034664547793539757851110146653579800840052410588635833856707948035984126450491216360679166833326884841088860062221718139554296862276183110108889876238610376562712834102684659387430938289682773628385655173368590210480919750724824431115671196658942223855103855482351429725171729930913286985366426743276193184698328405578744508315586908509291809095173511545343762944707603500523607060776273904953666438509660033361334070328900781033549398330391697859365275206005981162717741982033914947498694892781595630855610600941257379428294667239317321186909016936486838539339653151795951522743004318767801295808080703088047605332702375873311928965430187136659476899246443426075288505733485193297877957692305259861897701823518351714833272729892951760554913763150963547365808111740881702036725583318798388768348198280855071181007639651611093561364830126462203318096144594198884087613068417530652019105412791328879284756787732580997406012179750386167634552136228596796080161276062834235646370997691709066484605179862565956894701611982972377026584722518504442753090366917758711600987538111132863819353126343349085499901200842281987261603348783799436651774541992447746059948701153466629199134480693627310787468202733564043458564535628571707578411486725607654669995748843243025928560173530858076408285839067599749770332470470966917101228311108621090919673933662797254120348003920844842428127065177739219707431098493616166280331946680504104686737725633897888591927182524398056777326732850122158776984341729836873588277055363028944794041385006771904741777509991290339132561386439142267470446640000751087786252253892568672485160364664692604849761281958831009666427624731596310123525624947923573375208705930748848141281336127659099153138053044491085125297470349496675430520599460448486162420564034271406318804729980689106368668632083207097991499498056008600811298886269046357173981265421148609921019425510286336350843416518369901365170363450420091060486731527566302856078783366279434332925980891400552010734168643611186065076911188961360269176628748916984870794861217052044567130844848457836174384681914186226307314839913062336849515032756871477617035356669387611871088751564600751033539705177325104977252407955831111467304379521380470697296587760204426526521498013462710292830384942206860942198328065789334241652451220013418598883184415839882668216310162538936427556621896614985661771920017482082865844863513164206058989403990154956145979001550174789458257254542365162830785137845911096227479972556818894877178512693658518181646988394357144624438304356864292127685893909053503358767431498913989226769655643643676192972788547085041747137443169989701915963866784302824563437441976077246054192051259472929516375228423411452683651623420034965877589517602649963044704701480651336594901372674184576303473333490375447891975797320107622378438445900439865549624798565520776956807547153599486694852010174463359549076436538900845191410262152291028487621724291833636674486550359123752278829535602243351873452583597632585335652314979006458573955591374210158755133812839423668732603350237293220553215560989837534929258230919590793004922513493996086260098739652146927176017828483338916170512948467154023235833101444648372453206313053784806943671406089137855177047837370914642977118009041658452711613793783470566332785514794760929881279333803413769792181400977538258673611498169621821188514771524304572942192140485346376592575802962468932911299348733801939054573708844438382948739500811185813442059313690233141973976516259225578711270536689478967767293739850521527767022119459331780253402576007469485757555192447165697138312149377063677931557756589652555381226917627855287632203954893021055288265494737862346527311641904848119405538031349013651446239283928285563262871302451475332430549647501845310115860805242125156250390130230163194614488211334398263730916281163546404585751958665636019874323370944014798997280586854142081947156543929791276135466414059563914489804791530226581362150800284965561041320813963100293107051976286432139015886615488519618933741453024887625984807554089537714715494705088611235290105891969224377407686280060275814163711405691448024114122540651602301047164628287862715486055133558344426108009680874631256925245920585968374828611863705288737849066760100749581730100399704050437930400859597158185138457241470675520260489548869199208694515672470577877126313298928262921552049917592774810288201422771186147475014017158529914536457669006399101656556727700099008057348881504834045808878570999513729953618859566427151865230118482407516964523360123403353297592623602205033278482734514035802950684038681979528300136737308944272326607798634442625210850904702361939283002227121442986573434145142049299815311322120952257273169783686981514487419420764235179545439130633943620294826285051657098981476430158816504200552778293271096045428542358107838991504875006781748184923954991149080773212338000685316494209615664963985847829032577780279460475083415041205135737490437040535004315415950442647890337216161833707212238319875277754612915217220674005118938488000815125904038883742445145221713800621299162562895376076536581461660146586679477943938686539859215458303881938483230628423436485828567120278552876766717576963560091335547090504336624185156486932801052666612109881724414955311173982770615011877144427256770532892704816527309673927501943945886770936078648830311767333157385258456062378172351664033983362122456854983654672275903541526936052687203030326828269100844866357123639885629390428183868819969709747648433104338958825624858188302466257403208754648390417472137523979431184612482688493382623565726347577162255569812327487600143397575657162651427164908867148744697184577614484568617998256247078555061806414409981214670100161927042033632560508722819129308846113210371430741293636086843820441709271660333506432721217233986858042358145096838129118328744794745383824016221260580240936289602267953588860937071546484053332606050717565492486502746094494188508289471628595163323241283527394195707863951301087453111614389738361067567246354864008514919573416097161762152204548975610774625229466976965575624513790037301050155250560600215859849344694265043946737308754358887463332292867433027431835201878436448047165694660365803502258171377581714320439011741942258055366306336573505513291156326313032921363879288677592917747214113077939865121903511677275238748864835594313935505241239806273379385507342550197201374494167928455316732984522222369084862114415359833597049257763606787293546582801207265833586694781384837843303850790589085687311827843941561334215807237298461156005624520508040052181786493568455769248637217840131293688180141007854683447971648887283178350102774093291917239156915708913770609755136723062973717445977914415545910711627307807075381899262744643387859755847370917896731575623410557536203759498379250365499053950355200199187664503823895582313263551832711126121997509433302219468023105245538617130895398620769677540894818771123474866831185585427368556964961607530537851601555554304)
        else
          if y<25 then
            if y<24 then
              (7948959152721169206004767612791407217633096387121664275478181969006157729895288031474161663493134060198926874573376692007105426905179860138665473990815389652713970970091352749434232919487718576623142209973058048655282713968812871443065874157334762746827670633765210620834241920529472212007393117701241799704576, 1168070249877993700171685392871009964414408258488501138725934937630947978632323527420469464158069684405261928559869762544480502830200858331692631946540710626419920870206495542095235210992465743799056875993546785780649826016916970032656891933950569040782602370975226842953160755083281678248077076361118249675604083485712108897869005261484408557893635119676373765958221115211346960336668427034482160484681151656027667597875619172380911206381015671928913694902572158250635069972518555427312796596742147995273261195552324251916758245431568490151186629854153665325817745827241633028297752625685078557753002748073624981690754732551679672050499946822556272135804989306490234863258141832526120326901919947218434210172592508371382198300738385440228626934345070615650155830496636899439743900602380638487151954430727187423701355979764522527390330165871233620100550817577259310443560531154113312758225449399169058223491871022330583550510513006726681246196271582797012598647776195423406136879635497703765724299389179574661362621139540407716051378147833864318168130875632229491165684076995755324781832608337257368123397213942674456155366114005033017576634754607542989651612122060057919366672522472388331991215825210457861736377655497433619108777159974807002898471576533630830529574826476325276314730925910836755853833622754735142645100789634745762490234982413397193209450849551805860337927971326854395770333747318630409277883579965310992169806378292504609616898156588060246772230470247696217356261026387091515046493379865514388082772610117037087130984647791509337633466615228994104087550053333830273908792920105192984305982741651986671787192697824151309168122376960026322238438673452526399656498822159788086279953689941052629200670850914936959961182851952476671335191332411812124474620324836054835220807367416472874598019276172206121771431283307181907636493863604403366652049415215426315599268536745968429690175106877797949853314217467339177764830486564576207807452993393470099736182653378771166925290990112889692565791202509655620725717150658308884050281043781988169993850843226375104532144563964310795966546681684656932110778511196247784585243643172331520196026845517573035491638616590120663790413419380430117636118966437906499651024867245036540637092235025810318545664410837269157043852572318953464302630753947276575533762271712598897191807153434879475298875135922951206711341040768714243383126493886743617706493457125831784708833205957035803190206780315931258099360133329121107624782565022785166674666511696362601361923673129408022317070045096277704797281357169652182448626987311896014989198291315801670156026071944218899883301821000112848259041142826435425063802090308039948258094784341498403627591380096505123074121643306803348927235123411196868230110214005972178653180227209137840057554964641918559664259092944229521724006133924419358110583365065032261927059611864515167240041449013202993760131641552224392981618553513999832675027500161111875200398143610279028970948519993910236341446826457709713668807792386708100800964681563014621779036971161984200063951451831054337933068715295809845307970910256564098515757617062928512217342883732292322967578881343333414362672720073806821525692971566153844643094116296644589224259786409182682312088613178211730382312985945785337619320966782189361672260974798504608662047437994972255159703778533261548513530105282488695221004536155051104140651921509106055200746803054272697000756312121265646251386397849776550254142379811048532803984052492140253436972621932207719883158367806443256683679886527125829447304802309400660095665192633296337453948666352272227760285380370120278937860607661522495996856278800275684503367087236771394168616219126822661446614245344772621205081934519350533431562927906959326882517711017595828784459217894243614213218553445403533186907805499420249798307150095099495238046947274409387423582891246346105186196295464527490256544247421189403703796649496727520075997873037255973762935951287055692195271992697699275384382068217524080717600560831859399135275401522445085131008134287100567568309766417574476819786640125287622343212267318558087533373978483046529582273412756490151370430832476918519976456532404005804772469260780937809491765611560020010305961295197139214167657320369764048691952597837110070332355481471697133024959924933126616610153344532683990464743420835188173449522933803921604479112948526878104869210277055994723169398777114892703404656797713159889130757830802798504082609742447333989052611238230271665298328460015423475602804778728056503133109614932962892186484904686582953722317519471056284366883774745143968212414606273690651150236953780811221281964920965700655419384262298568102827588779438351458786360668018791638562557123777697600699522556306373785911277490086329602740694844703204965461110547140317200370081234204623997968973521291771454762260315510994316917325578759845454230171470228758005915195586281077785026211694811280589750165278311819703772236603139162379590368893782500011965244150879590094990055761734990816082845357515845755277987846261351517433624290195316753127551701046220054643113179537115360507995692644076077844337900074739975383920075447917147278975200592989806639965022072688874718492868180092368359560944778468971203824039958108253810380901113933626275677160223468643060819502106147261070086711823897730397588752394775975953537678135989805273736347130891558148002783788319255512921212016151634369174325999763143558153969403171409788729139582956688640803093310026003645357895463799389274224442113432330113511174600139869593160899828605279464738014882790335831080796852952319794064259550666091568295625356033356910460265819304602319344499156682732659853016726259015124781302807145230388612645540762024685136574309698854293119316715526463390445594381878251633465670998712871812538904805821535686885626128173718243466724331802407861429192316349750067768111408035337382129565511022480580319466601240729453625715045832937246606101658261704975600044706965338002511106958250154756435348881055718987648714959630958742535287513329002984530122372083542104465729268103664598556416347401759143327676153003620886500671881155389322119447590162693549857650939437373455342678289607347072731248354996916551572164987570518341122678274227643924187392293715232679651763782692610215512199546396711668199393812322854400253274749126920318145633180152368904008484367844365921765806708950120225801301754162006607831018888671024290062882943285924482854867708025271950295464435879207288894919181285965503263242878360630013377118646226759522608579323778711327745461568418467520994458995203255073933073372196659426004254000824893268560545153099902988270551586271238235484568668070202452542990918599691318934715899078047040621325479862159270282886094943650689040170447542041477305615801745807027401806129118918374088321361231154496604384314719501277023306959235730047483424107668179741401881718703035153452186175453712213409974332370731217820269163875603980535780603303931104956203045290704927964157878110419401006717617278552842811003292462641881673279899869643363178660041432553381020448874374086006865227372173522647746708054944865688996267479445135702999899942190235714507674249643758487714695106316807963001604671348991350708248399291852755872894208943947111065684213578149913666128751491378030363295713914912180737705942216584196559371661234330370316103351614932721778047298734081429664183257455961190972500918549225780557838609845309956917969484069230676418744942209147577631130326614663773947527781939770009563270500042922214098879285442351225400050839140566718709390869564875792921368868493766181615421360203285462380780829138910806442833218567437707900837529266708836068002691899014869086281105362074880296658671962362195999308184548250806830010148124261198801811879278561667124887277756972389573273754829984532015828800066152602460934724324385584716583102445478467200980199035264560145226578491072112718478688117368883000015260656287582581679502143103045192500845251048375602406685060240677150649877176908202887025335746708216586452958160619856014097880801352969599189233179167887934125212366501008127745411006778648976297541062038192029486957579999186842745088989785749577485448177874927394976706981133890236000516848715187868138218789572056065643218969921663807551852894175382251993699417017795269179010435577363050406416914402573131780599745159945816066615022025530641228814419486607330216118126032735768665139786570760015333554154178615964426091783011337645169957109053500123450106167643233776414280320507557367555939577980061695754571899938010974822628700500119386748811967571009552518668559603363361730899386566618376021746418667346114803660903598429539546244262184033322314867683371713551029993242188832287852404688831680228759087926823871158366698964025086176868557636186460224309669882285782317758191027896420039686622516212237493421450504188592887294084320528612875505333398357818768294378889706097916144182450371605854089011609048232876041204801090430028918666989558180846832961769189532865878105747444235201531820567683868034598421146689300599988365531538372106911744)
            else
              (82573001330881191152450905555862288406305943690245706209159700484516450207785090189953815074661165069344519022544558383828552693957089766786246284287246478919272097161361259307089224791044531408601649021112047561868439647639703808354345990338263261019521844071504044987089389855697192356045289691687825469758323989774467072, 51968241161455567048740809174430555548583533833701436313818563422244297632297375226449914007766225243203113312250860491926645834570517972902943312778786805476354116681138259043951598136584834082268186365680210945242472028325019397839939551867385095229019799153647018553436488992637321159318348902328579706914010832903445020072909986846291738624785548376668820656369561085219826557813854851292282206391439318751777127082352008235743988713888948472761040142340068329851093686625329531990865020547584681909670004557841612816074632488570102997341727379949569497415326810357834005082963092036933635850214463519405342594264088134182486521193592093768329918504429711160230188854300461749608585894227761416350683723011717445359603942618946874843798024714326843957941015661847446625163265237370230076366465191019917865557130378863678968595593626609582461364713332578528553594043801818691683333707873462010726237597620810879028813614732985595480057906031205106917359535374741313130979514029726637078613564484620315681928990866643461469947183558621802664295287578744480129471959975706590046919852624083228111837901984236070549055087141375789785905694644439808362157749291972806343479714541642612993005726960371027462805503015148007756381776242896808027478868813747282318355325322548601192823662968852003223655607435272603733644746647152563709313461098051239426044663885874065410200490500387198494406116701495876419637671479672286247942769387322139962497608848342368347652076227395219534808698664002286927162292282947940488439952767997046656040513960838382722719328054764795880905830348229950919446313585656829858587959757802871956763425923479063092218188483276240138232676511506291414416670189555448652137879339491543146644364948093186599311567358502191229802674638206208556401993398312900106352122567442493918619406995906283437460915440596397764632552287670245770257555561146641338746168612889479500807629696351121119772299607099609367348307140323932742605926280903585871842908463362774473805517233367442761209033748794469577885655775540356549196287838646122616792660899374158485169606354809403426315854952986195952553767039645752093623882949844083092958430696757523651275313106595139051522302769409862831626737986303659298492664138566229136132251997787680772445788532737027494392653033428567538730837682060095756541901236155474146334327654995274980278903747491059015300410026056429210587101417221419509595363148646879952956500527044659881934587438234705369204015605701371710981811757673707248581942703697824403343314135025296725408785029551075482061939916647795230677133021468280518725451447507828115417482666410524654941108236096719248897387875057384214379062246349392400779800530927149061382374586863878432066469843935911877388130418246076620126047973168959048649005686269230475014157125148163647258643534437496745084779020885271037777507220187307460779380719358793051347101990440179866372287922057475300764258343674997048305310568602942294125160306879039694571436269044970873031377157042897856316041518884250873638622239188644252641774518130593288950847936098574939974205882598572839269828477828086224640752294308836015394943506111858986813899721462270688177325543234936923898311726358723397724313948593355587000549592033750037395858893432676763026055197431939219200061222876725166630184348128806299099541080968755568741076846810241474705869102254665935983251875978794966796602130135401244480428273747280458777154275161549617297853117002594675298015966836144697699435991643656510983750849205997775935334922029396484403467685469223898028224398397229746321035233926521011964309048338585430465269960695589272980222493464923258793332584033410757127203284238886298289955182841961095300098019465099259626220567086639900613943349738672194046931494311504476426077551747046135798065976119342862527820672345488650607738942184952776311752607736023760246211889710307154279339064677463619855433631779722547414036674714668106094323267253604303652924097456159682190054471580959775986615792839290639109456705409310652989205244330116512835422173139681407313867990402606114377567030799175438784560165326558732217122979831211898624388858592710205167536712859597379111539544817922220542429463239897541587362240863354628110189043367422533387293354994350981768930751895614754959744229918564622436280323158088536000983386804019633070738501801382590304596916683907532859481564784583845261653232865517857012037497061431679036177335917018343460309736010581494280249468617753636272943317541038469325310063180415905048759338270052953187499147325012758928621486079034013887172044585388038003617121917032349812332174775855807572096940312113431810840063195287384500456745879670739273086357823343851299960429245242116324260063698226842560208993848484752240455099365556377988575463741418276722035409296440993191703288350153724767280015017721932422689092291665668750866768465468193697897238591709607225181628589686399917570937887689861247710060552005966154462479221596364731585134655776343630393956822210224488706084636015116495358372115815760475521256099227400360978037280122474363774754800148608971652641708752231591601673515368609534610755897194439673357978593231131621328673024370435110144513189447462810321689062134418136664578501487295343981939240194791936763656684009550868294870697541050617923246071742146247143696079628254850777149844126881683889083152504441770654575814849765307659277190604674627725124703656731939884959848016951228294610955145903691501742009951082545943852329793028165185936083036337434764743459312900424155177486514842324037812147240677600938833162583317105787239972156301694146759990751721347745488570913732728376593964627171168670693132078819125968784520523386723411125706301241438067984595991705905107438053913084798267154740262550183117993400868102235844239422730622124792360606878318327925034015078730635460786995536534804385742844274441027432962384431155292823981247223226123072735660641250552907973664334231538645522060587318579776455507958288284021977623788777529717675658048252178330234355767784219262359597077003987155916161773422711178136610801907658511261047529679685005222653602535193612302224732086213738399648045931047865745077503022368067965291738651987989669071719872905298853397318580295669760135545935739062581543449789552370950428973321761549360561958716616041898489266605402050701566288288424746822507268812401606419087085828165447900016489115726296347940262940454687817971095163702911837894966870579231404855885900567570985206439875524808599181891416107307127390270025556205518402802798042544447728392454384655342717859905132208281638421846260067100107676074249189210536907285501898719012945912666784769667997917180211051773256958165162335158655344196671519691126514662516000409415487971297814830502071389757689739766179350417368862311040041812324556816819211006916630780934314795466747170458652486871986093131808483740275396902194820864607496811295678460903950465538714492134354818921598981002688872020963807404899633232855162265449575105508103711060109909470001796252223862114842156710314617716745739305981234094090240435694812693503304767989073951970159640888592816021386936560245420298449177141687047656752822660177316340460076108793111508058218896587265681352306196208641624023553338913684120227213248313193319801004082785458315192616779863359581080309547576757087353984131549041957127803875380624778586051977571108927014793634326533469030489049423127386318117668933823388896625831398438229772621578979130860280988679931536960857057803662414401132939273482738888796665633403087585280743377971792770874874747515092350723860614179512157341844304499897323834227332202662817446083789918023521385913307518780687259264187382466437724511133325177527153998506596733751192135997895774437994823108140537864864197073131555118466672884602042737890797183770234867562892624138646201948091928951341485058898587102112397859238883145615702338938808777636234898831828342620011349001571757341552099658446104413542925386752308794612898943173049281222553429709957308225912452660853507185792123621414674601865608834917747659801842273728857029935862775554051257082886728074941735144656976798981063724020170239098479067990918528808677287716531966305835003288100695181581189194863613313235502512441628682666622487180495910597315818990937455868740083106737259371760997163405451218983824193744033226586822367714203481711674245038471071021386377604149175181603574162152183202666670250543274764242673266238145760149379639056153559832627480519112830357557024490990461410061378043038220861551012373558499994791001841146025670609389111507611802170641309045018049254861880182734558180152717844784551808047771912955979586882333679264679492333170051473904824880397161663167298798648447760716932164911649245839368749528035892803104948212457835070658223252130044416030177900316149221161165878375105819553734301399458830713854861788896995435263297578019421713874033784517566012841223894709841594363168176367305274523913590390245910810258766251524172520978765756624332418604569861543965741024914969180679444810924572706017154440695346054500390013708343539340604217975374078543542581635893155118342671839280924264431109445708440330503149709157631787008)
          else
            if y<26 then
              (782797747720167466249782934223763091786979774584775693131349103230769455862627810720865368333625433201191401933011035843826989676230877987801051725717894249284818373301099183319358426117652890257604480588462436441942069362778401435558370053861161077382995313383002563902714651775356770939850524067433942698648695999961390344320142802944, 985261919513786287228065394208493513780311370958011190100981400508640404103279820020742490228059019677038657688832181811928886527154612875018221557982695271131528597001867535136024846911275073861494052773210912540321950656570460114255664280308336040019878918001603393454675177916262686514049160330550704085994620867373004724476682324579852820313047875806886142745626613548250141354883939927496745783736005962513513157796905527130480225428054960823615260045294857594273396722762096194525300792130276375501433026660881175086197348700436628764749501106218431902823998063782445412182599703506464299473961368281751181759120078111487990147326160283360220852244979152627119178980772989666086531375821128994084220946149270921438857743392771859771337136709975232309604857878149163920064038437560910262700237729598854653860219619672003354770537526512264815430140415637916815405227107064946365217248828204260486837213030871225201742440698124812221543114800942001053160784426413456396879965097421508581256657288934729016306131744994229210843082926419281010987494655673221454131817583525880981051174902730021737443189821719825914051698380197267212196619676832791615519038122866036345916009991649391264182256626623349377419875409629368436943374574228162290096190551178752695155706593573667743540200573336841521902921105726759887828749619008773877261008490095609042391768301333220113472415331275896686513283539799752063737370065651750101480866382243252908451103158055058742634978939071394878810549153753064553762402435728761989145700356675060134144170353380094504717671544562616791380057087238013008969740539998752802673580876556580136087979751141004391093330795338416330311558149654984958090638987483511784796617079773024301574711006032897448937686039582556208952037381396871972960436494403339831744477048649159357304959906449495802391011489104280144103102064905653859005485631499131944785784382520702906535506155293899496144400166339940542706847245956857711691871913126279039550690068755386747448035368057604202950879676441478700567468609327914939674197692572470017754409382146060295335534173146335556106676596921163595604634801080169609956654025612496886704815780556262637930580428081197022586492580618491950085008277515957421026928670801501535441440886867033624816721624438977977345217206012812486021636844291043902230710346647124851970485060430322147272209884663561705202312863307697902774869853584706537309093922933405417686188418134450881560173121822579521304984192368413924882167726880304362390587555551825653915084687623997507925939065125021616982638452639249129008448069084801840462413424230485400259150761185706003742912732830717540968135621457629580869868158579135783556414506723399338527215519627341426023840779743911202665525137025533267630268276345389885779158440779395960383629044786218224982451095592991459451094269920287150686939543928619538805988262253442615566071189657995806402607966382487527657738917566935121494995063000385569483696530081051629687661967394807131687760445989021355095674998437866473381813122208928217800492731354505404478896406067100750423977421753788430507634432088296148646090991998125611598979125098134414016227976419792994666820873640886232840706291037804633523887705019545020683196859729770379296884057216727331417024726124343388810582915102132747676327970873584410211410384294394145322424078822798200277705007857318791169074496207680400736565901694975987924362918175203224433184231803828463022912111616113535944381839669965629757119208127956787063163272838509908003590029393371839202028420871736057357074542360155138364555132728985917652618713890049273685168102144819650488861051887256367397583483152025236152492173467160151540873309438004461461896137536114845371112940098821016221829519653818237896249326858742053345197951116091462372465794998817069262219188084912679931842139161729960067038067199604783632784702444125246610053506658429221661315938740532691755496204430867705793385046132618568945310424128184003699234468656582147352478816427407969499084674408692360564153449474002498052669794081861816655326255556684641427020063296042472580673440410749513695615197059727371851793064133515355378302368723161008887718135657657455710672001282494229677428935037905586884283662011993372245229459279745739340654823667963369049689151957141525077574609349603989758202020958745331515277012392092237154670707089319712659692405065743097822242320835093997752828694015756462241816687578761226454713434195863383326969733225623661590542056542341551917482553360846828931527119946887512309431101140239658768958318322121346501324398369791558674703902090726706796895687105540761080554009368608759707489646789851562827335440802968475648901995259331594364281886532490543804667134620069055221169167021114911472822786600918956699579127080931802437162026551125180429122135569662452163017668287269109379414578256839570633427915558215329849693230448670607670081273297941990873915573121103346042770450415319695922318334490256545851724356265915929040160790399744076525090834621339842661350604877178108036592019681923940123516791210928148163784915917769454205892683094730886383790387442004838423387128764696437025999431424111222313955877369568460480225971781540242830150893617371767856315122127921387169044533463340389520939338368287737663591051487646499657625093263419828253681070061640974115992766443384074632692128910118215010748544903225676844567131007433133440201198770866632251239325138259582369174727238662571047482695452377760344191069232479674103698453198776561981228695576719841267802820192154525518159349439469181505806494030444239861378644520839509651585183352890926519079736747444254490877216099277601428314026795471156817876730712803034138565999357497976625714430965214791037533314450963586822388658686113624368830798890586910781221413968787081407281665595142904125196083649446967861098668967145347898741099263983629753967038828972546535510158505208864376814125549082897824650720532269732782170029955583729307373054198717873512225206918071808763441517676573518485169587056436871365160909204045157104838348614955556287859893289454019461919591420327385556142615697857688875951791348630745726060823159276417791911904521450015091520648396108480296450195441609852481594110613493593352112594308734937768987556605685120183769095274173074680798059588434370438386920774547513794778577832270499169176091107920217211615863658063696341146331740342827419656989931498306801419055824480857787155126781033921541665302329799004077994202832479037660245894758791720868162013784714610701507940741834167801474139565874676987891750466153576595477707831270490210217727780799445923888384631383785706741758115135172934991186255905400135762450815739359129185305928284004647945121914300323964768924123715488108764698723115658105834578561894332274115031423539599814757298446323865636106637023641998102144437403652216793856383174716654825345026435724881810744234432314612571106431098897563203904172807255394370144421518888061678531525623422224290066658304947431001101483643112654877986085989583092183296402859859416285729121348811487991214283379709128253807562546124051916582733568384418569931612779795383569521034993541279573667493637234026397479269709209119589645796870697017396271249507441066175654959230464845364712800540640507640720491464238482022276146535837729870432817966613534354089586324889013291350705514186136547325675774674326102803138026291555004515517595339068280570755182111891303794718211857059718513303706648903424006798540448861222637721093601827544284623295986011239470059446451543708824657055274453913645848721585797112405811571579320140796941721194954363943421850144400615921659828450110211497289436917463417824113307791130825098725068403964122121286215228120445310127461373601859902092987392908679551876791668890254462038712110557160926198733521279889723830849043406305311550944324526518678322188650919959399697471563041765187429866873213005073315495871190708346297079902512624126833229351588477998958903441233899531423523377842945181016197673284550719209056750439999258050813890152130882539785226823190406602516346981879452088467330381957765111022830546468330106553919642605168118465456372790567811556741294222042954317986877185320353298048715444032864642554034174507147353669374391559967375316247722024598238747764124230147400367818402994824033946706970580216752383319427498496759600059929007262880779741703283872364731168110084832349324855631320588836662128087270756359899733199516753931381776196179624920238877044437445576341538479621554802323397212241963721518807830203796162248417784437127826960787572539238407352442538052940072458691941003501348307802333476188901373085370312221916748819014104671582424123958920100409740928517126835546066982896637146321057059002453510034563026601490435002122250367709979055751817818560422509895109521791087706069102697730140184818079580067158323628318231853625531097146566245628753012693909075928374910115519009774951320726603115541796090417673200828818459026104537161708265566834992746591842540533608479549063212995449017870709468216525352919341491750698437830981656731431691497098697267162709749689711581312500141203301160059233819485206952751625481293563630972855181563672632563907786362347289298100181260385339968894313310014636380014861952582603311985223445120746760792178688)
            else
              if y<27 then
                (6885800292412788823328364350002513337158497624685027788057206159130168263089242758181931819593763600437277838651036294792315975626662023540158397429965345493349892992076077069248096338897762151090749603683361163099396293403830219481851031196237859333574687527376189469228718485043266981580336917317932798804912622193870277055499386634952541013147648, 66298114445508237071014958516871601905886636107410574420728024726803985972015919509442312664543609256959792235493734587968064154849892584739956559561841025324818980668893781467080161832367754903898737054105329940775274491401241895891359006312161692916991138329729194270847589925394901013415692029323620349208104834241181174434137576969281044454632644105338970629717155143381820020789791907270327121232044259971463845155763063547263995080500009570461920819317399101930144433291563147293028562789124137119075507121326949370065959641265556300591140012072317973356624764454238827509371435099505722641246613475077546297016777741234263670305017202247219908060339120663837860689952879947108092575474016252583926399251616169848427941438358115960774747877040587688039256082225013818154179451304558569945128250771810476873621538975122444303664255204402334385549717846286874372565310572917952639527159545353217697731396162599794439841857343774401606451743533583274591019246075737533431368704620680090701058224261652304921592499352431943651033455822272053621325288491876344650402004768849802919880688688258971240062271599749534303426745457109839588199431175611232815233034749536379460658081250732105527527511138275178235173234775938049009800596395606123687855390843198020575564639491235636719126262355019062246227444045288710718768889747132712756309816416642744047755649761451505804982547796392867809188240905779726246615802005372381168460505200354515903277651096672841357116584492134733732708649090354574975586206437829843930080382779738982107736537770946698004350523553060605115652081339417715983360935841734472133436615429415943390435829805545311789370739854346459914476553833229401078454187820892910752564670329006662079864771191986365213238459201970828310148210632915582442818675956702347518749294878648142120257601213644145063951165064898675918174935891164883724473971351028551913742722928243327322166593504957461321074437647096434033476576264404108858847894013035630301716672199356954753793995113933746211986428293554772417653747843437216437009044544132290470648293683306023051969108374467981673425092750180459788074620600047332968333229308568178304289765971157376144132299418285683424115781453683263167649150939249711302010265292963081203978374999663525892112058245929361285349358242182463558739403598984308749836423346657959055339408088393215917273917561116393216504595141072745195500016046708627084652634177091375733755275749317077662651677525724188783628477811607558552722279578630384311097896562125206316470608682659962544032094562907248866588692958208137852594654461498172987720707393798368618134312384259224599395124165552704763043391176955653684247012726891931094014354050200409598916576409303974664781910403399775536913671114595140321087475214834952471782009561169892626742971726836705879152495535742343537397154209989229999830201827230414721174614812508681633024776659330909307402748991624294757817690091382497945925872196651868075244397650416360969497933595345590833751525292804171511475627449914994825696173416114762270845976620126310965107006791260331815864440661460601997299262308632439948292422040533178428020141523197519518394095747592409570577181552563833180128159121603684325753901363082260911683926518568649080520546859655041177617445266703063540971348251000314857092066595885312247847837223256094453399688491833829973337680512792765205545000171062282777956590950340062973891187719645660554045206178693942573350228973687079233373928030664356420552631914765149042228338838267900370460610194998145270056347697689714406530337544957660906579550237223021529067075412993691327003319359374185908757318184336021036642974916729442000222315862444004203169663747345516205396322986084969844342979902160316649065037564618543421307011309984232570699456022323621481961736996426060263139590133296118235233753417827991892128960714565618120488181054651395071055276716990646610921350508385593380544753986537701923771241132747148061525113314576985032247328094695688580876988764979966303745902894051390154796026197643740394495194887273705803243330333506342958694977331726177075916960075675428951684482587752316744875631815558010001627619961758583229490693606802180981985145254382031967239293063691696619741873511188030455048474157868387349873714775693166692069455636084912873770882513420385645512714904767393198711034002251343218841488617811108629925727393296197916154032402859647815081791084149814331016895333787600884052120268057544461510623526983867986162893485212844978311973955867061973727764501283991212822239567403495075002752191199254175687961690942719703594818528953914563457383352860665309328534396696518158389114413545344661767858833385962393471813995356366029917358725766487883963641181204978246204243993495382246772664204798864214302990617868588836180896389849141343418064579753407656414333946258138220462089972409231304831368144567221526690213782428158063971200871961407043128013030666870550138591945909198307064044075576061449883998988200539782528676339630605451112704026602362412677175698904123720782086447715661394443339137177603427048102007080563049830702810008808547099778597242300451438045043450714962125575475762089395339851318714606962263402569617227737079476239068872062588623324647410234632621115490138906815252051648224972309800256981550338924034323895281224568067159259964714070144812839727157721058243527686127957687271259956066123611979150281534005093794048052594522413587448511714453812201822653181232497874325740218430741241640073572700876884232549221190081594509564990254940741862516499730872906305056285905449252096084527771744881837179153033484472241585207826598106264421645789809558046982894809168479483034516502776060515723992755042547668254761096081870611265617252459277683964163021037640895213758441019229900901899312076174728137682725958073558135775298705559539120708907430176947114719014129538345446399413497787497821687122312610873186858023860789612074070814712903216976823088462394687559398060860917794805307427827954611128998432622915742290705625792703208446658283495654081015921623324649151665644853939047041463802932061822307709388198164257794276522273160715792598355741878354292751768885777124659769915554790803917978283284216437285722525269341012234876237185272736629095934282185859868267449434270951831975632715978606489983969480687431934331412119575118268790527349064106387645512395157381604379980108236891447674346696609429759048027476335733042517752421506358007234232331364916928965463609546197079468674104974456956466099201107849677682214673116260650047827690574277450746451291618768351316727709066220709274920618174913927600071050569385762031907993206946390707446405681133250728202332077753861893021816117907449267905561647471239781087998983154984382152062036089416970100379409598447723567050404289445516371982298637013290763421689541043439687156448715182190420417522723789194406068939615855558330124174199388258729559457106641496072854053290772566565153459631693185059745768966828893239320999862616480941826596157806786315242407226312531491069600432914270003297006984737888420385059735250568941444077957298876549017322376726289827963932029912487569264780655139982618427008096062768537938288261020268950372401570890252918871626708352876695751182623073490110788329261479004395660865705343381971187655087646105928598541239547579442011910392181548828247821860534326819192936436698914020034437474856326016916620900981413502748027558697457077555569663352076844471349262216034226878340359169335444140859203355371720936918439075478661163339955916044113660310146175850646328707995386335566223908632397824920412153309346648309181100009002030360961912264281267635772046779070293542551398213675261462312914593629323955973944926653693535630904817665127013818445019244807986042850871239594494634748625953290386480331643483432728858228627143602667583442830648359836207295723750194026976495021213820983658722865441023770246368540724985164538703225270575383704333948709584033759422975059682444441383442451729230092067272543922074004244221762837005889293491101817555582706469586746764695156985215244366312498318225848454127570523360493666999870441966029963936921389943251853801892911797903758254130767057875200574268212581589409760016137246319624912083880829855192660499410033670595190199206889793010062755499918965527315137586006090313545154352236039862278860743910005664255699101867337254489893261348546836381961719151858573674838679940837982306760970077156527135248256488592132557806300195595753502433300507656544852407718215145323519846956169285689177793926404071591713578073905126829263919836463867309301498374865694952998690455866207181964146038379250651581243993101729925283403195155417404588040316347689912483287579587916855704446949380698548299596398920903526755226873022771620377446286200888588316838923208854846846678075031786418336237929269328355603514921320701682220737740114063010208533961432177062125227571606431012362310759213655797702875307590387077936663987509277146431319629248021382452724338364492006851992007252151637496851218518212715743563956236131153571000381367596929524566355450470921760286661998545294244442147913728)
              else
                (60633293638610366994629352027078262123768329378568830253072087148849954796241959484340592278977811356808283375407752998077262802994439621190064172826637056026598166197343216755976598547849015629908206374162342857557013744664269060043941226670156473424253809587084032523340861672452661997874751966234996266045439706481916216524736542559299860104409036258041659392, 264868111112443899757586735295665022014278542829184510714426255431490241154530515302280791529663119031314548173061191208465694863077599556513194157131209912081967040803197548006432302319910819263079240729224567644618936540417018766307911350412469894810697633795311196932625114408942380745790352381426359458734256370308882527994186190715132501832853312919706315014235042658216888141837095839935284042742263976376219133343819779436184868700263321197883122647989736968974005568418548431008157433830546060595190443990107196426648647844795972160065230006453051234788252615924816232084345528821344419868268984487909571486256301756961457221969653490800068376172569085574728354696229506673356653373278868120449214215632513828074420145381160285907971652819837439956808361152956096138362439118155845751330379562437109971271430759510116055900076541144171355402826704039317215048635971502894292270847763329842853178947046821721561902085606188614651309156574473977537788507123378607356699523958563988954585517038928131733754877893004208525271569561258907292900190676287186303228337310709257500141646798160717241500330096184360147615039016285319664007820160169132285597709938660238267877535029430120489536117664231668800550792742955388083019403418677667105556461798307027960144382164106554462978553753062073455757668082337268326531707861099651901456946534433143261389709600200114502552038529207040173429856145792054980656187790453888518724550061063343470263458943615938649045640594186247319449627898428400340161898868815530251520516349764883721296200561052669350561183980672617794366087109587030004272291446758469983594509704464182194851674127625200388699738211205175074467148304462173356277796611271716358362782333947245244623668548396946832919849697955997685491873681031992421927749246264996136549555827844818197234202275090278855614440004793898151843927539969583992297819332810176620672513861663998485575450444101984311230523118786511337693605914646641390592262024715463424272665307660564410224942653682055563902074242630540564810600339616730580705820245611781047327548836761732810569783449258680466366351013013401100815302048729454835637674265022058754093027694251936125396972679852524459818153299149211717376185102803628358287847935863026104234739498667536631326147626653132757136250107499981761221973380715831287443227222117455894978052549386427526986464740292125552795431173557769979434314625126061003713590945672857437117392245019810960007460777051835293435056787122818776194564057152122732473971003902598687678449410736454167871540165807196913915592896282291539322989658466250757026326206237806936569789135340504674291311356005252096175436926480394212617539435411045980004545010575073062090904584225835655442038535024026784280495467753029478976164756183700500382342609364230485779444055130669037590288359302532185176468212945991223019331882204180370634298392339371197977350236922579267783177935353661243170679075697044128866456256899067225256633830961912173506862875114003708437884368392738201559484340646009775963811973774057353666801410361829465470903647592790545255382130431231527459453392947635287887049137949609896255995969999684437941348306581117838174574875763343457759556206485443176522977624489170291835481201242595950014449917157901303241740675021658276607134817579418350026472429896106187387421700867982751831689158290042223370503130113485671028503291493703665741379180697524903476717745445400627947421234272226843609922797489104987197753059063849566316096008533274959333553916074702096988025102452839575026497020586561812358955868141102483128586378916920405937819742399879244094259160785193055227018947393700041682633237160395089015764078888810974064514630064911869311334837414103381504782315132569614426780974197403568041132922940322608110541594078003999198035232443435179134860924016383627800304650656999602559708044184085603978172721547327282989055696542800757787054778720732935763299964321835728671337420147138494570855980389274427392885765408457305583109755527127329765021047029157218028910772551560904428573220695607754165138739876001826135971748556765171515559799363700294571531800850225224270796525575226572890708453028199528531141314847267498366889890855736436943065979797778246069193892893794393862546559519049443835303930230529646362054422166919961168372117751585052742516522641180806188391376397740254018919398672649139980454576937216075848316337411238628878787250886446371630961923097922895495014699366635403267015541422487033506362862850359986863480219499016563206045468457715475232446254530953262029906797459369778374509705635877497033588579906413486878411964008393822636861988003610409896550763581679520037038221682077443143035401682373512009238498258810244999508996909693187887568685913813710476203929327811375994277861205721527753418401656192557645759263964615205386062187674065636062775897263569366781834822475299443706472065432045104719776113248012906443151928440613160350735076549501307696318489962846737841071145209483830205280023707356961522281498281279076242458247910613233034538688397344773290784674705489530767865577938314070161806091154345257796549325230969424320204891360879724854234943942719896487546180541995274092333047611181557219816426388834118198972398885215823507655908504424819082886557432379494291044146968760966942243698716784339806217990269276458169802397943418140525592857934350026088270741143033487218952384687689887516634103200711193695348326593874175293515937636722832313657285728096506790481125285406615624828746734247186780690621088788116268088688095704627122961255533923727686462122756431828562730066290184521034794786540752073631120466007357941414907705434645427309445990192127681739405674521597739889756875764178590512144827253386174969569199204199952724946963829877050503263493273077944137653328799989913058429352565859336427542258600329924526643800694867033262736125126986710162618850752595413261160028178060688052685864045466042704276502454590157384786551247519778327744854266446582957184201780062121919734821948997704536204665254416542651754993105815398382626024114685152198091261285012244301454059814656703565807083367115470655660034695856430738528018213494238496351811417021234500265274880383931542281948363025831297995275916234448632629141941190172936096046518969209617503553404757822591112080143013708922029189942969546477398429129417364930662736880594653709184647334311174867670433913779046356449413040226471008308970356995372982618826052746001233207003773923574098360587919740290413179389520137805824306303636529007993375200842812723489008008749944736311303914507146875442709453098980597080712298874816219861993123035209460319254285439980566820759856157525670630853712202922181440642189723083904574085366850374644175724989413339434185363850997608400292613863346124387267435540076423263453942474722424816641250810083772431425915014172864566611817113225055082940984851491411529647364639904120875812930478652983885705650034577592724681544470977221618976829660755409344679192861343129052011518866896665968835512446112934145557668056076253741817734252313530597966221131769694177943518847429329363653094368581869683430262570773577424672212718355616347049746795333319996950858626334017725854872268832705662781264995239372208368276404585659538752689881640800373257778770044728231005050936591027009044044196777452179113727658650594151247704462831719744006486322308595926012969606467729938907136360010202678839970997606540762529909526150223251916910039310306029580979481640234458470461053149982186928964275128358152551823343990866470518926559046025089493431732461678207478373521078820723331247188364701916732254126917013180297033730452150435526567230960465035135814144015082988278399793748012085989037551887234146497112014245384494223966749175947408782102296368244369296691123612180903264357877629971966586642572868484878216753365976048795042809919885984318825968883066421113757585737700813899521679624442970294316573849757236933755046654314035034306373665686291100823500672060826543570157921959062791673885150947963427205387870565511619181616074424541283433287741062897793873715609226491767513241130548363521364504991724814199963009130004599438911582281966120739041790858400849892100188216475639508942216942277478085042378036368164112467119705545020272824440679748289455566185384042138134831466597743270438170007230858651001770195428511520281223992881688076014896494664521109357145160495126602719892630417212604870160310534690149444440782782368005826281262767684467712049252626592070338591864150857716023749339680219620980241825625375065232110856890517739986061429764965064697533409159007641511305240291278207804127787417935118389559752270632245734218003717670126418140248508655612514700489404292557243668731673500452321652649992390242914820176218244823080583417181280936319532970430457558338591469674353077787378323055233024296917386316572448152253433951081034348572234764013529325676099736038354637515367366979746222879358826688167817315138887196707958639532543159830617566131266828736556694357612287145164950287141988277962862590802896614382509328519183831979864079727548650314304414929526697461594022238917923876452850626221894323141876240512095092904481837129296179759499461475817392447219309654217234249016324276981244714580191356904189730366073594156397211849332849901568)
      else
        if y<33 then
          if y<30 then
            if y<29 then
              (571199855470724641191071544711109127086796479256880877998948805075028260104356347479151585225437823539531483740905677626009786888045842857109547799534249011692263903579815717192951422290561162785863756826292600858447068682405152687477755247703637249053526136679030489817612791753657295688926655039021734780372464434216195231383717380774743125157312922053562818892723196788736, 2142392467779361786948429649229232339598315110156601386481160162362685655832423534865318101583853264858188286702425118616265578485334064655867939241240243315907676622227866083741043047547181778831267692555879401162820587618725581477614702141951197877238113425925153211320896894635686547477141312511516432265359036363690978274378700682983059487568806214144349642279569719598246394724160704931237617996115842906743502523708832685346752871624808339579190983619097924821116970042152270287597367988245911704099897737837232756253202808623998150957541287873508211136637078467324571981485537579723860903369037428448962194230253587371257313530339266197805630147500965948924037180395046264635633467990205299702614175614998720763048090248583707057247208981290831777852429253605656768108426303878424330612552131566382061161161034692303070571100818580542310366644931414859042067352791006472107712292235498390156827362234461823602404238265818273485249418952594693689377266873246770922529096758108680946767223820191531016905546585872684138243314034821109462847215130538393017443143186208972900123426517748425955822762889204953430844050904029528352563505635073215042354946386525959769632243319946476483334809075795689127630991648066331992714480330990846323105805611464627422299176938104560787376257233479170941192529734290937006719866169487033742576603956037441775501628318632196762483119740407362284005160852882445698622133524624517408877195931443119012375038795946911851031404479508938626317385351749397628377114930923649799554266333609543831387301298453524248276682758351525390101349365033086647332882218733687429018065277713973810921046126375528827091620194936838430845350407162764485962377713447735436801797206374901856687490274188091051723060809765397738791658674031290212385967491306550585340006458280921041515816623194542654577357382804148629051741462203472044817399742008126275291386140187401636031525956247517346104163258061487961974013841630351190350685500790869947209137780670523269894763950670205519479971083200569911675063049823222893512237995906636890533737879526414734257595479902754339522647154653809592198475691688540118719887453797633945737691320928681096592538215838831540762157103903103469619843836007091712440291564081558058976911787196237089930405202109626795355608255993375691862484255153675621856977250332264477114364605597585899290204319616006273876707624280880010091459669057005411912816951051182265375195310472999477528497942162709849856294477496223667025506269654182962387136118198464181793253244011538327494627497129326247955130800140694750187196436839857979842128080021515116439905010719566993164410245864349366843443406491950430995603804715137733532516258716763105771968757300135520616963079854652255100992114427881582930836640641365146868363657555825544837592980237747535950555686474529979594351658635261550514670692020254852842539382697270229733146769885682916269001074190380590909788024093401974129659172469397898601462952499084691008452819870198964822053486146268368254292330489957580140039820758769089966796720812111847125225920625598575253481018941243672529087118822231949920586487197735587017903974429076033282887905827630724307744842389421503311430885270348832552049197938054894310392834099528848713303723036351370378150664240555510053902824042423744082202968770359414966708907187789028740496354000817516453328146141137610377989659608811031376887893282495513461930807716031656982840443013361913434176765772216608631060556662716479060442524303296563287618980205949420196893371259353829630535475428429521293795847483993636510476019324289525208257651489999677502986146434251238345542724443217390170232427821855001352502244385420231901015605091136509983596739227789380313966238509363601738679695873843406935625541468646047477880008126399005629170070146046346425050112535052652009088790102881361931464717503411678076752872170250848497018203358064349371718933305999056292234843140273862001457386182775764886818505324621089544407131072517084199826295438742221643157053019697589131745630929623596616540238796155664883836821729992356997757956238125867853488724948953575930335707090343654230239484588933322913567568475755788303199451739937613102924540347613466522045996871675732693570730668133887202763008980522902493580989187705289999738150879297140067199479066501173388064440908054144429382335226043089704634151603075969263644841870013111524207201273363858619692766422657629705756063484871207479777251930043351049354387098150978745761361670091142499698377021316040312526839358031527938883812257625704452521086064808930209382166091045507361397103395634201859020241844598496071204581636211589908477460865372098126090533357573855751689757516142100350912427731844303820605468982981829097613502943011311524357409166321670949230068205208162126742533598620063355496505123411542293431270661748309740572471392811321128051007598095096130289144989337193077685447626376923724726600257286001231377932086685757570707793104301606068291153203087539268255055723770956592951925736481609350803373252334197443746898157066784491790570702006619872740236463771844498396083342196374925867006909134168948543685600474532327933683515206239818620812441731261507642976928856549687448586166185257648465272770340054036704733975736257462150325164414130036594678460565650193598607066377399288134573281604763124012722332523430320606740663549034364603799317467567935643446229898713122096199445305326033816384336537540315149401567863215510593347521950805020952515734392682753563553043904656441796578666587635661597953233540136161890004469686724285662981939490544148106714721741529838008719129291618666565468952954269195378183013491556156358984751850262214758836959939771218624072771084936456406156774897280814948846664079558430120036405519090046032613117507629147108259521001517544263508999374153134085100693997810658449150325180481809674585155769615756360636678720859144398604609340343756778951080454112703181375329406719097809560141454223513644803052960198957109918030507889173554966535968484760411659888876349189322804883636340591223683409682866008887530482448553117707516357509201532903851724878052102978156114560011398172334394492707014086840370817842163261397553276418603744605145141640478328940401131109223561096395937391867166277694014595702979434916532845679665617441287235666684037252442073200071048726379059118872665302157642923944093035395180604926748208917171461957694507401555520960464841494308963470496681347699406123264038154454259384262320594322928869576904612079548349331043704629574625370181581227155572394640599449984873871513409151365460304720722284374864158461329054084115332684071225335080847324688059681927209763896749424608083317122647525085578637087739858760340868063479509719432743090072078571218259658385513742534947389187075028216274235039928547186979901027060295138012447957139644833391139998562482636749838746034939902388411286589455101134801380597282778469966467328193893290984673886383073395726337909584967345321432476464660006925101316739718473762068749660331752149994332191384873538579308090722051002388451798644306834081968623612672826868098988552890826509294366752335527360619620916030706660861596105601363782124530611982927814314400412496966511216642339769092153053218654050302099186069456108107098651943335208373479363841901371024402116122127945769671949772688454898866857779556160210319553953728702902353893276110279263611759129726668941302113474168744206501142846731596028524483292463638203620266667465843132557157970095634474071682841251026385116126912587892120180330137690117421913515046158023761652532330269785097663373126163123615738358817744580112713868995520673827738307815502546765283662256888559102410724906043957319024413441547841538650002613594536921845915988733825801420697944827213823289144962540987951949528167463461226584158917920662438634379541411074258626273009744949080734760058522397631238735344728150233799874117716451637335391529596499825110151022206962116265818083568295207873845177555046411370330635106888683241231037561719045476771340699651529485376894152720986673953539703232303430977820539219186722765676807338746390067924409703965234587240419423456750373248081088295249640294061989120662537635410236070955542555960337223139784780808217610102759679001639711678235483174145117398261597140697304602713901778099144790367952812950384492040980416818026930143504983842805494231237094007057067165347583766039369283008294069607384069899340817237990947315281010014560135267012786568770540950355060866471303836467660839450362986834835033525348525353448622631348357396616089861117293342449032695560944988874382697413571832241555532459819656284021050180059857580518204082334280629587408294855127805855723096636542332412986574229737284719725144674439591562889034489526747497043446570397533589643635901984199039493079900460124862326404176884861618530942964739656653189006561895557512157858536853092276470609323302439326124313794745425702622797293913863653647820353210795997690207813700490366305232450174192376350947966343056890485280526162518553652515965295096311041495673459383402881129671337742136401597175357167128681644032)
            else
              (6028529260201875421244840068997723506342358811880313207979689981278407675958415501073793188274539960276400527621096022264641283654720464405715197372618263378569403986316681273041417426176326853505980184127272718865827663395859634507361656752899841093697554386914603762789153467408685294724323920973711963580652852910432924062524516278878333918602625691340824792278157901570196740084858880, 4886905332462331756248976470681835938782743282908913452370684782471920886148594986956942373926427308796184654905072347637822724462331684027152733057697331185715528685211703041045616606483574899906648993968882597587053410365309559393773645288953301054333036824294443483725400296141686218204724234937074939748572752871423444310563523382892153664675739676398625278330653775349299822233577078333418185104939250858477672951836802844745049575155740448509863308910990906827165261398533745150677606174048808416164791976934273305426971896775737432887385418001503449035289972596455616143746854559074280297909813402365619879942585698059131424211114238543256486966604600810708248362552716162135257431855342666100868994093446024347918051199887002309787779422274738099393274241945189679168177634467326456039216824787955199027508887057303214245177237565130052553517805817351300911034038218763529092942447284566532132501086517117088676504510287170625105349230426161806541836222996608771668873313711655075191800974105755241653884848001037242686428187197375878774933236803462105616443086039482168511551418372506100541580953374262933839623195571263384151474802290782233618277246799434562186957033659797993829108780261150859358136418255181549598777430420969810381323765470639285506235297732943191334487381145019233896643913585157069690330056762180117376018984064426046852750758892965106464058872255064035081629071446579121274167997357637607641242738044298343750979785327352527318365910911790768243164567911309476060201644837153747839014428996002200818386579230364571991056154498379114768843481392867068684680825018003040225893851969655652755666012316775039269771119107972891952392450783732936793804850363305995099530266502535041778144671805729498748818753506012494241109056261839924610435431878963537153507348141665556509894724418073457758335340490935232117157937749397022224878864040695338192235076600750240599107835269149540015597558729044234509648772717189931116320453443062913322708369182003106839885860952786802471235956245715642471897865695971075894569969294379415907163593846694638295865625504664082083870380604153352392354004175983451094899375060269353569849965747636030052415543409589261949685508657668599052842399851079286151977134768073645486346014630048580491664440606369627683089111822733868658320397511628931686631714583429309879228232754646240982818642990400882436134652809256922215113811154084782321765917144677512785541080872688613601174986125009752352065043377235715429322968622970639542240218064856758520492355489416273759055949215478077656244496230497823606421244776199280325469531563396076565259524578193447046249563559482369424947349545019734518841485489115818117041449610649034194827670285910647988386552319137332583449568674873267546961984933112855202617229825630738316183620001495075379656984150750498115065227388549068064300708292613758534968858244792229848529641258330834777071725702107292496448220312056399818695023698905056181698689341546731141062459746663225304126468884592707652717577342521673059880493301153277551231158101627855951985479328614130735320255475528517821827967202569797836347105961095416264075027112189283490573071400969944291221841309010510837662814508150452671046046145040327858355356619580742482224407708590730079559612597079853661502891824118364923584828554262636861962058876636611959738223769368107340169333039049652150351511150316514899057377636180104796773173046648498758856858408148897922227062934892523235380131326423557127659136613336849775977162575441743079481654588674421165543107188304498397484856541795828849627699241302570214190791750089780166846337914466549161489215721071035425175724613789153289604364220713691198527767587749974179961819954715087297244173009492549883007453991445971551447738584023113898484003087447576486133017872148506742281369782513244004015098097882916272968215231287162215866015069384734809304011646406827060717795515595175407348839338417172641587250196469709201528235177518229032067434301829317887405287494999211118099814535622834657922415249703898840815836901518122638674226436977547295244968186668075507977825204952655156823445028196527719799022923118687549879413765396726094919508049326297564857773692183911963626960250763598266333917404596156322342011099600825734806395415626762152163196619832712004905069089706428038775933223949195815251932334002477990138994673502608690892282999037101379715557310330122230798654903680416388720091454153740756549085993355138044896598603917862657847191493511048438102381171540014739533147615115171314111672782414626668457069160653616824846620265989671301360735647585874726993807130567202502611582543920147640890892079137667346836734576113753747142968743167739497375387845052316912113847104235105019680388397015426725756615168197636624196632782294656415179514298405223263070914538645430944456934595493417356028988700464763849396973169609442546726127944523813928797001100194774924394303198931766086386069725981379226000810346575588497460029974615423180380220270042076186195277813908485808935836098354103431853029935346833676414070067147328894955127803075325341570610896661769007115959659366243326044336255163321979802886040367738554549618709690634935928325259432831916314734837704354331148064594646490065831542123770976705661879947074130078257590589129508973775043183414129720666028001923779083421941668418793280757936114886236815105293644532147512874848477396286194044379453961572851675172971116040187764148733433242684735860542311690404939349465629019148681269807785091455977786803427625262555421440073904388437731988771953930890785481904508788468621949638063943095530263219256385618666665482990203726779413331177963945912080507602771085179061523337432866267619489544698198419097166074931642916330042489118228196823709993022721042575493325591361208036217092482553782719721357851988940111150091211736970980783373667101485857993743957548693464602412880428644335445887495253298331095743721599366949013637641759698347161159246874563176622503849579944842732215737086054909919947862593823568938534433034629876779264985760408905225863914517240168047446642222383392461063425429218331429034978338788626405956839039539832366567911374474393853257970408876379833472981026694058666619756569531867285661808515797456244364228988059960519252373472237076231384546422218909839379096898219854015687858537747183221710681834701723776151740839011258297433633685959640122259645832393720747523833751016923385657136072106495296673688049220595697906978719570735270625361914623985232844155922799798383095680598864504797071761999332553135399073483232929074394901941953596199690638584857486417994010445395700210263848060372536983045049265764992928689431184745002543851317564518677690554729696857938405235658140310488385310461163690062194301056129596311540827029637125495415230609690653961893842008379386026538568394590391659199658506778629204070436112778481966949590549135489789695284530110176019839766848740417229221628052559067474202003890088094136365414721113500409416576581908210838075804470755585796213871823245115582397744613645021538628648074074000478304432330885378043086224871934827575570935372916683994158367884565980896010755920419102856233537043196140632350674367058634772844498233575715546358322608247708153908835028296403966387111668835923950458803551433501832664371174072190628272001753697487351895892872399674720541070124149592081032289211401334705446045105957345882968722357310401378393059668502053462867739671643227421604512189553615397495595680909678707320692664099322569936006441589895293927959223073612550816433367699614141784750700651501579845812240592743788184712119645737330852954348297217120995779011465661794613066564475756958665323637009815161230380767462980699577711395624889509643298102249469492539984956150270287846406317018552964939972801621834718980987021437028048470378819329107548022467017033921081550774482056898173505747297386527600791993627836705993504869593829668761430023790443879140238110342037067300392140087428483379050123116130757311804668914835220698204842776738216321320955713883032210110299143953205166341291545164980615347798078389081087245071681871295714062928493431405276822066536973421187122608356471575151589755761518019025538814874880162055477710574406577571055159549608365166718604883420831705860423709573384529473516386322760609878192470416375937046556221685079587891075357292362087433815172053678584155782410486557792741157153820289249939072383186574294718584889122324598221759436340483933892437453025330770902267914203180347632959240391385596399055295110782002700544512904983374270022949918789782035841809071579823072046363064534147276081826761122001389175441356212805019247991978857723179513159936448684347333820483256451704091735357147180145306776951256639824881304877476692862548240562459150788524071828295065170642323448596797291550483668283027999357649418155215827116361913728548305246282710686308665493581446355981707594465208757197811087107057960170040011470877413928645957093537138170213043598757796825069778359865804645338794820545559609293461321154560)
          else
            if y<31 then
              (58888085150620680024238485795300662874090530659916601290639141895465088310047834577143356476871809874377789483899615001352654487339485618381718935140406902983126215070668796649945840590893143024034485907298773287493683260234109363877908942467014890800454559123311713146891625171970070731156361918965804873662641876084865117682140829902992399530934319171946970852227672262399150762145305125395924779008, 203697686216818940936027633571955407768015805208728356781703305862437355439162563957665241067726295982725640540840491915017926586345561276925874769632673156319787930919629851843193118373819295774119366193392602677678710942389322130324149056865776424067429219873099959426694142791699445163705967514377015711934651151973977941170131500076842485486730027953735324235438483248175189789552098844862915008857923523068528251482469814164950923027011987171731406755122260030614093061793119400371123032223068687511600148533527981315953560476562254026772569910733581528347498239069047898245357426032605172342601733625479357442809944922317746184140429358373695506854543901905113808100137956572060517489601894047307859085000030928724677882439628764220019617366354665331478937396436879504434436722644349941164229311583519791690039752005879182364139098138811853277636152301443446536110814442408697762476661830287547247674155132946457674434872125591168194420730018536719961093075531378365509311427645284961169483008280230944086406611004623705099237740814734284223410889712131162422244212903032267692191839633946610886538725168060396800180233481163830217809008728219144084529602862321202350337022042690849540018923489460178613172146443974392444458514196319648838099460639505616531348215205257609572251339064546606189372279054312615601090145324995026883706346170968389191744823844957879899162151537802854033393215237348595692569648116022940842052455774754694400210481835896759549646930631070454213900007801601993736921432724444290091846001971912559341877761237670425631433214534642752655192516318272579218732175805246184513475721846691566101567343197248349590118618505072201476343807449208796170554845317109539197798819888222848600940916244765250020446250389133920041025152755269494639371786060134134588199987931641785338908394679810201602274279132896078162940597016840122534685487090740391329939145324496577859389185669624558158673183155061107579557372537245963336906941156439167472013988504147616830994479818718905018914609493417076585648331976220550037020730548491109426962816768480786871499939367260121528525982210780074600489711726333774481975932089264498419957668260495864436941561988905427637638619569721514687931636664040066031036593852745648078549761178465168962285949510142327839292890843830195852110582043970636890080310462870540616169987148041568327601982520058768865801172280914338524615583267436116879005135290896212767656238933554710367218902184737967155258963082326095088696976976296272002162921574344624806253343800215410822989250836546510329284352922894661808189378982221734130341461160484487195618499932427509557493762913070913257850869645488365829192044759210258754414402461401911853120621137765638594357047289621930616167440670929357326864989502718764737574514749774979432867830043552484052391709866314634564245636281887712671303237725424199300624636145867675838368343178256470098934918289536743082239978128872035847548241254040844697842917447733199621695362028630366329354582863730509039634702982499444090529262005323547026863698727690511236301310293577601843788436073346330431746242332346492161826975858550858100652191493609153853177134945843135605558411030710437978069311588317023106671449328626666609474029044450617735402751364989387845987098498789724919788185779631873350102505851714934922590145653429638390595329101116804593470541800327671804385660505405789146566711411113179696715165146678664584796292919413295266755435682070185608234490595005740200024929062913216837699129225489160202890916170042684267520012016650878597078842661602114193123868613743477603919659336938560012760228520360299602683008957666998455335684361160250726046407285661118494092565210549588807620585478332516609240756191517253611333648930323611702016512630762732661695546858758422110756124044620653976463278274441427010868838546076754858104392842914865619584143688866578535739610789880327389167513239550979586392722218004092451326628891451435223741961665935854473005863846732164808886851350948918771216867007461987694883580801951511316880503634590596722712534254130317281841499618283528905320956370817603184101596051451467575492256217224528847120594858634868251674134143706958391709547886172466245746501010664071201397013559454255889892071608868181541021521318343495329887023618085844838563253107075628143591804695565631416276498758373904331973064801669368431902415973441780834171639382645380739243208766299457001902649459075897883048063007022854585100078278137268923877638283445691101470968555344753589318225135303540271606978008926397742268939300588627027063135901815313420372521308958454952630768267536720441779631627188916467031873836943214928311904697606419392232740731835449030203222135061157784001937376849962156253327699895650785574248226705110682007779069729472213301536570251713528493198701294565709743287331242453772376284957447676133631035437910242928604169394489985617077715763037641366374565874875550545716299608655425207290114838330612611780094599937098619672434992555231523042004308702990778753963885694923849864925923223488576227605763737861839594861673529804813115918585088799235030066608495900911953361007886441387425172522911209573752759350934195845781488579524159397306759684418180896310356822435003369672029392086875898577606500712540258360253265424724541004922442465805650724076773601204370712904204430414071051318987050720983365742159351472923359083990038205153277262921469895610864649957898512630537356430328363253269565289879255876562097259456657991468902281051163184984957228964854275857738828576160010629615488282420891005357357087441509904592779981808695279742009096301523371364309710393735378773658855256525161081773932659513929264239392523915541588507673584585754643042975268271437761360178926419788769485497336086985840916301242087485903004846317825894143665047939335836073510721010452848665893675349641660313694438132514154231045957104095073258707955892687194022004153106707574838735067316351830865230083982398888012153008750020884382558909004315110053106498555128784684471985631655936787882871503519102238110497280127659244223064181315325316865603269130025147665784860277203983731246476748126170469396655367654970265805017378594875228174372519276716402382207525026732692878759170060853934843805711280069996018051287141729983721415200087070360022856852540355299832843792927697588533013129677234249675440688069004349197804916487242653820219411776727921422794642892896000781740424469021467270242500501232180855904254377617270571488134323615943309279882066651134211370664080939943831615709892132174675071244259626657623252296709353202467611517899319863343011569137400208603223360594903439535325019962873392717188636087805692646022014248678302697509109325796920273734593991449881229147507471103866863846033669402590922824807444546044250977703035268895580783825366460763356425667213381908431700463205201176512599807970222381774978686209995702508959721213304899125131137404630938453857002360804469104969813439033482513947086906879116501814177526754203591124046068261900449156830889319916590274123465094222946529641968660950487126127217303317983094344175770343655785154642427026646219143921626992941294712432014753807370704576703784321002081452732030869735237235438671609328127585645121441478451394363414501928301889377572929506380314087051346936160238147001935740318752660161359058040356898154580886178313294718388554807723566542789408257659342216632290114214766983388062917376981931582124503980097887343945858503689160900681597332999846284315363769465289056212206217983781891892641725385594379971090766793735246715956564839355896975475130360964534558953686871020534224647456086535354125276285392773577584742665445219400275365956427875801181294292243655355182500326793070505001885689555083747908513449866848011946902959425461306361976129832349181910591952981720178335882595295221815391209924771504096326895145130358465055990258510383601877777876774953261203768531788308998462377552322341790535429849376019527708831780760993225237977222046408857569129852590007659645793513370330256989833676333673821041257319759151796553559842437183385077362326210946480404790182179172018629341314371418457892614227678058464518393765027801090968224503633192415001696601416194584880716040141105127788176776640076961522449300442003329735977226059851616807725732350354798591346165175111872673577838607875167372403849231402217062958334910683565415770654022239176264963317349988150687190539722650290647123307664167227639252483057225474964185327137721177783560245085564431525626813620157562951090683933743517035687413889224456046018623586492207017700127515258609123856642723839528734307960642080017629940426837006038104693282830189135475980196681142231369402759073059332311052227510036214191662524939745941864740511637048264757001605860340522724896172079617751805615718174186249750979937629498714245510569000839369774040992241190984540341073566009698019432574979087376093877905054933685036719926901612400914962295929549666952301051068628271097116653817779335669915326555930426140543636926828848456123756434086616693298768256543756911134675560300544)
            else
              if y<32 then
                (544169061981390646029574504451095111997765801578221222403746776401195094874483887136626187747135358877788301263655691973336505842696724395110540750097696048427643375147693124998598925649559418260489464104968437863769939688464443800750032860627322050793012393450224643563991679198075545038624025094359993898341838026907882403930232146555130761412813977916989054824723452873960512990677371310274687602643342623244288, 7231149954334236312495641827738098362135394706805421206741731026818622503250252343924146755122069607875752374388028325883074737811333689476396793503710472028557318239487565451378411611684483988413965145690536398512496220590160786349906777809998623070305374370513152166392646152217705495924770434810477026737974216297793939942302804184554112124181897940543414569322589839479213179817873516018608430336805115832476300186353619081393409919908119049295755774364845581552847034405731284800499899571980902842917351190660748824190028533210664191349377702620836872843488826931973669043534299184031148027882627075740668534977966698089300473217467327510907126071831748068818009242593347353941688981344792330655532677895194706669039772304884621760383797433910918682863291234337036217237827207081458698773579735135277805959827062813618339952576416787158520086666830796228583980478994465002609552941288257145701556330406554981014126977639884307430693500278745118120279468139497852010491372161922056774115878121016144097707361225949370955273501670949634272362148502098973213613839182143790308444030009927266649720422536505472636671057254732222794393308323586260614642220694140922539297722911640215732147106644412496403279901618999972042666589697662660339641198752496102587677274378097372044971180780655461657939669917703937586565892907345329498644751329305390900004116847149939122445019795813973561017048577179393798198024725054311059858102501531930481214103232982240280404389634674839555729270401391624536917911195518913805948990645075314331111345589824682561453684280581121934694317147215714448938287214920041357507558912858674879882269929327095884262504367254306702692558515832475105945684763969244283381618625035632739283763379604849997621766174210701863020017378465814159133319532543339748077216013741008372074692678404473322920169418820637480509363189489148805492986790980630214877671370491854882472685375330850327466549701362333199550384042519632115438189151062349675867904578412019047943084993572447515725460303508808587133639893918585380489802099370092243328237820015533256113965078392101252066397693258015740567574149395431669273366790892999910140676638274722158421975802605264862864723461006865209048133007289545846439858793666673582051842127788414319327603435908392824773754864870615542450726787045605014533827758033616234594520543020152992448399359050398940411061774705769861071682355185429124796042541113768194668246254232659506971936367831115789018937894072414464604417877249734053529632357062065359554423383182899850460828344720922885305679009122553634314138630974248872473377480715754123582501880174838143467663247269085701403610877020627173671323514355518791506349556974449682995759642156324176001848082442649659210070353437097235601681199159761668763482539996158186717575719495577697290634211702406075306886066860405176972861047873117239621203804535403217768867953902439735769640965140396725062316592679492798894653715969249394381973526948840187795216490424547437449030248072029348498098390050777123975872870941169511943201330375575065460427062370060618630712055023941569129143156748629531223328191062175247628154041932886785426529089594087764375850305375305097135443112289105812149802405834608386570812061098111726807337908258681846096172024548833286977477628100750468451769049788425027565416334133210625686042356402338245077540273575082829183799245574685985452012202257588200561111521751302819159867512765360005877651470305258025658275388354077694884414725298493584582923573454817237868179295835085331124225874414903060143757629298320611461855016567320017828122495772514728314502310283664017229323694171051673047120115977635632775045497325043544365143619014729827812871862190905351125096806299000990891582444056904162537440795903522741598930707825217591917784531507666247227667848816620547780865688132850615390752354554290078061538768353646342208750852959430585881758555113828875458557022548426176733715830063179206459521498793347216248965080414326033894332254510622196641171155410267883330955757905024379924211770000262060852122878730201003561223071336009606433663106206846238783779704122392549944073220956096849586168132896742051800838644913402549250579768886515743277617524138091581319563243638057938289252432984831976654700580826407068779523570697026086094620387168866853322316540561523607835037579863615404020732308354834569064731913359739184588438976202014068988130479634454247089484726574200795316654507797071777917616147016099100726768278255054794732401217815886911490122112172431281876581225140610427101515605833926126735461353259781137566428483277315488640667911855424176591501771031868849217206209501186066394906648123779127043151182738904476329310935680838336683198465519129167581645698611082079420286871416651165658984681618286656451750235222605364425215037296966358967853011152669687908075441954953759001930781466749264392999601703521562843551792582275141020043020524763101229922825291067538894101888229177616198866500334371213062189558239428150838938480561799117011404011320921056597294144100582187586196472084008211112358627768395348185514243257756651711112116555819364088598408860816801503209658393198722459856091503111207027733383224480260133572658331984848676886857210118996905296555267978468731305731821245150553304587872933573855164750633975554133067473714407460636497161796493569284687143826694396444672814771875423673339204584552204495909666889331186939304654319349904521772087123161785296170326499987870508508883130402082488552205613987538685948790146485197572639368910049909197499576483273036843405475180618570215702663417100364025597198306344211769186398391327348934413757675373117058024306539320058222866717269921059727961187957797468215810041087217893971731761229392487511570032597012913246111681933723313438675436506619095997123734002501057106584948077294712052719864782300934221145213844830032664734862369638408131606070250046971823085456523992637319645286194239767671391645014357537040542053544899518925718589087074272890095029956629720932972672599706173735646274383854670994686395657620463495617575045008855245610914656057568132515335014192079171034259492489464794757542538162961339705135347748117345560137025400822855305322908856650121521098408225571747228177485266842458503770807095945041345622102309534171516104907014486173737466433614251155377289311181690836410567307448228106206575094823955231901632758103498148129892091471390261489918582921981908297128572822911758525505361664867111159954034702520757752620512460475396634980455705631719573107920012462992345340226185750459178665867470363981911033552028052783996699804083787549985948217276266127667134754911815376528588250224005977565134593873695119625135888938379695116767135659798422239987634776341999538282846792673264002852477098652018460166311520403860088567005345680026284673684638748563153572550495332758471080246048006464279018867234877806262589122661891415270064748606886884829872284478481453308760349091136822306505563529180120039426486430405021655753603932017952984216374124871626965474843254750860003664503697568559110701356169129612555011535471417674810771997751545261700714697317708626284200162100095246030666859906801655591022423534886900982417995648776205138810601210359355205015177531452649303607962451947110409794995277189216954816030245386025267722748752881299088921227155272727860412226878248677222823456806462144483683169875203887474320110751629647642683429363709131049874603695856663610389001557612523373685751121131174562359485791705900559173567526867925812043509568128845802554022667316885771063020268025695597853437216905503398679637425759954332959262037847915571530089284216711423894690629080578686090253197904502320379353326864027573933048269596785664985196833680182946829621042081552277680416135472428815311866844736701024514634656408477350361573503937394448310610051963129489615680826409436148508516010244072753855485799709938986476190565213066766661816119615803361980705509919568875008397681252933192438839651142272042275625064176569582301529705460951621255374425588622687923582553717937191406880529074572275908113163448826269842236784472787490457806752392320599712204787033775574930553210287240323377523350203077618484730880465895716755909372444623624277386458899380402397821135007405601796253986870970155999193617245338139505045909137318420352547941470464875263566646747667868238985347663382158737846386798459044068766263543445258952898965255181340312162792486348992640132828157880937638355113461925290935895951272571251858493048710441168143975377629335545385906900671386100675389953529293524129760486756557921391022820236946624548282253586032302041887540849674674612073173141447278945097471845565592960477347691681679401515556998884740461256796911480110870529324968481279083065381662677684261176045889857929185051386613132442879358112257668270019695272402993974313531092912138507198028439180217458411967306768222965017200196816207872)
              else
                (3883444775579818040747625690804430533258686158004491037414990279590386023169910464369009363579451382547707313558782214405694759250535255081282747989903905682784461025554327973160122959823984912387710253903072505660568226238874391508062594652587200654339855722906376411177051509680316866485259753732416642899234338605762975676871209492658681076169438607844922377085757792321947256041428625814565185832990387726154627357334044672, 2542267724223041315083185301361024188213553127783968374254501328372312920061273604218603529022010482899484188991063785133501255439689881571094325335559163524692058390652113231722799263192839575838754988246313083277344866589709777899029217964619518865285138987906306368868705859218446752422415852655812266836215325622071373837442521184914848523555437197504343708774508189825156577300986700908228490707344464821525892618320953090512536214006103594908378934679806778943153088476561550200010451989923929748690203873089696360869131897629289200611588964245359543007313032496585404793789334123572237677011846583870306204764821026210600070254997773775567449790296294281067363257556076013692400417681027726882033629329736727644715217941033074853090691923481550798381243564992392668870602978439161481652164606378951974430228544914278877316083683533377875136159521011405412232844428774805225149366531048132031411333572747436959660994967581409125424791068462121226824869222934713402962712807982583186804373633911329703885564681198733755086665474603290275358564536006036837457059754846126862126229736156156539587730047711398378473841278133645920880153303909294698758849114300004190841785484060666328911759113601695309041919192717194763439280888198305966951110035059303057273754346021963824586460598273221297831284891544950653708873278938997514932260429035560676667421206169902026067576657488799521961600455560696813843632557730678111354815902056057114317457509762666005198532739139913553108183146173948054368268521406674153372615152193479822771786975488615463150085756064382026368099127100220454111505545292453799626655650703867057476555843712929726515381172152135163274430518776965068006565330997502548532320804028353306428073975967094007471819134508493221131474036088664062491301468504043713802327536377390769058892628700334340701120477642704255806629181322792210863621941370364067368380749754581544680760872245534906187855066158065259559715836033539144218022343171292240274138969894635758454685406154490614757344860429484945850467304542006410984268459982832427976651965070627715083180723525952229384919971547831164728761886834779387187308059827919370308659826527531954829126253346828723499448471758019217393780286886924648236299161391047507334295751815490583804770188668325091091703222645258768123083488021083621778767927988102322046287594478356537039350943651650396793517847944417684587892325857525901281498451308742525007964064304778787640409678773370549935747217851975299246716082864027808095047299242331677875609805093681382264555805074936261899295086822316112516124659836117322994740402799035867321329154311488167518385091070776231048891402880574670369806611989108531562924708740078946366364796390247139103756017985116747669241423045034387633863105705432911139653471759279466903427999105887405010733297849600479577991577039045772775447391873728586950373168095876265235583996043606799355954184012576476528103446376393880967943795737284647616612901149281050282089365656961664928918119792771600819446100226768032060512060188902493776417791833855365536232032447366175222646298270140470648895563838702475640241872838694041180536570307696151542227843230162111929812672736246362117480555329345899811638693833199642351231562654583448105559319635745557980601110447366497749762849179268571189175739474493438118235389750733064694407020524777062458279997252853095193815578652330729267692708085869370271525734321048480378734752589041441443703891800008312099299695590755511717024561369616933520320971530579839819316531994843048498851636516201002565952580690241578799635921406394383923935147568455320171341403364027222342521131568635538777330442389469634340402133592381063867688824628355576533413919142785513750656147126652319022678493551373863253816378361837893868823159202332821392375680518477579281749374011516241615410336881890211925424802773373152303268406317661308098730545054158222539859448754296065007042469780149012187540624735155613850090931683497363977730758731658182681891689355215338749737755557198060593253292889093366128925004685004734395523193393854763592332641316837020391851389747030780555442954007906735733342246574161502003544061408430191596256969183666024467548379641342837614429362688981860007409625206720575686001837226331792677282478455733990305437979844839520502595016326717508813742849604455377527137462455935743196969524673113227637841336415572653020528059247242464078293317709056600238185461218920472837628115818202505500758868125347509821630015255844110336068976850856364474999694244779009203448800169452953605890766713446671593590070986624607568834103622533910656489808957633641589114118383466601591717106728521803777172990347678348941413975959139398367292237840267116410954240001738237436514885169953744926881126076495149812473460664752995748439444598324664794619214813891093432331121506531842325588343787379860886862846212130324871915708530833614839405696200038090149739758070710436347398537175145501781694014521888715175061188390878515433568820951785101557040374175219974448918748325079287529436460627161639656297118605780600479823025869839846140650077604658104399493633459634940579869295726296035787205433260063633977901934057448077269184303040551428642276762959829638148406074206137938115109268838445397542238949595940224487853746346257712467614912590544954635702542309360729331715239208599960845781792621800299783046829833647538562669805203644265039590904651413650033447886431484962731851665091835829524707689213877490836919554980388152117659943184435083519287627631967619362668060525193638934683392391625995882251608711761739985197820889112754097196464240856770591718786851093771446595421220554396612367964377378427280163981851234007323266102701484713941000446925121093869628531971326531286579906388577831510891478361410841462175366547297674475462227357872471658294772074270155830964572322989433840796650247749338434984549261493790443036798782247281258841673179867020386424022526638861960919578759669640832496608643339248990207963199385219363816709636393288062235558595362635803826408697785695233702876775817555612506135066711834887587526956783991056536729746608901982815912329484905300426405732583733909102839050387622319570739018455929729109900851375035154705470860719398401523963519958140415727109384495283354140291516790344608509961220694601243296119933954887455499233979819106421130034949071090385064199929189052651446090968957404920925662381421188375251621519919049509336967421085137157462588255828755067613281651362347153090869251464978513656882172791024021869422500193155213327221232352513865039563377789197102398694915555101174108344851285358727717030474050392694325072696195767128479328569042803440235031533303615184461264354412090551274926850768941493589174940377823034982994885994590138247482287026678662679960155200834185713163388782802525903318164805058901962897962930909014134192528289716499699192905585676045761798693081339093855342922956355165990422273319458395035255128036936901662120004599334190875555058347819329356549388741958736896653197824881955741637630122608019718621301192962061207586361166739577384387870072781431889816230299862721333334092366852089811468479288132600361867081616099199397711025007503957394756920625863262228073894850206739441171924282150642037456260189409069020338059027469129918005498492137491749537961530442332167062945812688362101354270018186298442655568021709455004446080968203854589836853645573178982684709954220605335330400728899631148785617508110080360559469355231000300561614860534038105512754256349797227322351360397835467619347105270746337772087794907422928029783790829140763743229653714602051801010196482449534168936936593463939823757943955842368682340938447386747871178187506615984020549675464920294169387805780812964596726547368207782967806272902593069174566004214047966799004509431035495137420431205407112581461967261579499421363235831185118291505652386935861235101302315450329357075933517403265780310570649917414334281273596063137487090970721495478688543783984090314697336864716969797482129755811040466315831114053175369703136580999546282023039993397248179448068433281627248500117027995061862821970159877279138815569948328267687185648533969736116881453206534209233353708538674012584511159269313294764541424515907131518284570584744283435843113124112690307560776536116690141003430753122288551545770294415901919722862664419841232943746953080236155035973390843345782123404331226215800392167835986389505063812268068809812097945774914270288940469546523233764726244066353278825070877660795454018482610904787772837190143584973556437154360800054915657850365442200327779435747981237076383728754051600364026741216354227737570935296004530885199072702714304104886591233501794918979007779264118030738614604126148830660065683233887403302383630046762698683559507246609981470167458702267188202443923097155293241139516360854611580454656217739151651119945399871430729924608)
        else
          if y<35 then
            if y<34 then
              (46152882012025981257376837747366564010210570638195297932936468533513447765257701711183954453287194711828589760818728078770122463578658644917795044565950784936542055858669543560486880516716148376354168719498390017498471246073526473921280178912529304655051984645984997389632119983830972486748330111577622951835083374240333808065021966399828449693493682511576853370788040602566550747341377499783883930034094814014115958193619318633339298775040, 14530715840068940048369332331738194678750958522818615739230296046958168921537462399916336076953090941913596637434928865821666605738707130794374284574292835055766772046860407712190190375642349260299588734848681581919662628990479538228183253871108469966650173844109378851893443061752320857563122228302987788160222986147770106337938090637141755189181698176009204444715228192947283768967048803114765272361967712613135840875203209919887931854804812707586168740598866186834187867751588860947491144587049773381700000735197197657595496583346459971612079923437366269469581097874240449072992809187013883531645062256951297317701895049194994465288888931088669898054535499970517299002085527138148431859818139969231310239743729708056380515697159509593157939346184269821243151466756095306913052534222609909515397385082018376114926642951105205072558582800270976214304405360958007306644179287014532260112282311228754430497143370722107656865360041698205879210781430672803494122986812873730915026323946528257381466147909504288073238539741527416277765586836277220620671345463436942455382800891985255064278840655099077314773172141051282646140457273176077461766790188460365970010695182700902513830655298876239780903951056614153701968741017395615955102515346216522188976529945524132662836122573451783894140597678702781911610148654506443646551920208218051835334519509955482674587985792304967491531039462681857225752083990042511315391091287882312336097259829904458204394799937457981534659426693213138519990100583459615012006158055248710699880618716361181652180994054512550158394673326412853796925071729615393167622001375567898251682919217651557985316929049637307767726395689744671035494806354926289547684857593614321317973021075768066428071864272808483631907645483054728435438295410301174544841031932809760574240755080622620570009346511493948436076818177584314663243451560670921243772066510336381043523131208890976577323906501263516170437066634784794730473574205560199009001810948146011264303356473417679198496244047046344447135283929684971666595729066982652261486003986019069138874946642782115280937151641663095697919467979781601272243641572306700424418950480783971668414098400603507126701963666227930333088535039708091760229317188714007259164356796962703136296842241617987025132022152803106747281357487429834553532772762843790112461308574757219633045780061305557598974414600046379651907091565505100102075171823789181310575378195152303304116665209194701202177836795627637617029914712233771754869622211743078206235033802403585799626766563410086724226209772689344960343298202321065641326256116719694293660535494263205421213451514587279913795736841486677127798105983125368621750085593524007649209739222315167938057828573884500042086188026048338304697566327515559118087925595007821380346301942556942424850708920462430172813179076631222818557225278157493624228690953741761969582380433973967901934658250517024800465984890319638411138707788883391756017668994253537504191596894697469686529018335029648176789109605047845113673100095662428347909972835203312883273713911804150946876789594197077274941034268826464421669689977573927202915228298247401532169697799699605127256112132888035985225729507743615309440633495142522223057287469174898178571022355768723398021743605729894046602336139240189863070182404779584783584142432844977287427310229538993050540765711585194795718289849467730219744516929696357110056075788994844357457441128870659303197725488141469543580714826688599699439666004380873001206245573448092676191851203230590780066534153652396016382160622745872050905689698305653566705135764742553454731184558414311247709671617765115110176406337509948175117088407946571941259142130212336281729440863661475216432310423316622248417590528357601315313934908865894461802808547045182134602038839912089330262548293086552937647129804530022312471851474979259378093200167210695919841513689810686352317640344449107762210683826285142539888415520953716649892971838947759500132692530953130650170328778975406656665391916087012000603545449934246953255380201416366446870820895010000958696831687838483002539683145742358540892796607721289455429639434003530665149578491078833774930030217659019231916113696099632695044895472783495712145308402057840189331673686574505276095822219577363953694144569947447475835593819629957142218833050403500382425032659708316573659989715553033299395401593638692455447274359438441512457098328978247871206108550723383095326269263246431042865464660270362902387135439505682339179823521464890119629511795570776462073170100067366041697110899872710720077323832856234140878392604323346593235330247542334012784119029401620577203863965517815527694293274594315766187368535686459581587302618187693858132996192643753593535188678657246766605585933308096314732137928560777377995806393550780487795844314250101821752598996218053336894580932812248630844554847581852839103392127340278398527115979216408757558232457317138824889647740880949700342817385549662715240817989914274225586217793921064517318734800673248730314482281202814978991357419355955894723393752144684026002513599423854792044900352486872623217248998633013646946953448879763440984912709200030819796062987104905638717445899672819722678184105443998709589337445223768237115559546410353343078304033015107509110128556066937243441561256829214219410422937428238112306029415737069082369009385185442113885033127659957995669129945994440314922170221115986052302226015411511744362157771874406900574383791529581997733940489397386122223851983860923622284270714659011934607552930436684466521847657247835848395074039891782000432541502645414035281293663876163752989394743509117154327783173533123863585041817959041352388325806041497892162970502245721147884049643474016072526986300968947034471131852576994992974504095034413478473316878982569575286691631572173066224505177426178223774888936554303911080056149127927026940914932179429265039861554994742697283709258080202738160940989894073198543596198427836838391951096549059758382719509144194871422741700069988683580370899134466622630646233297388128255966564841615015617947145719521148650359201197485170173258774139750343009942615602531329302818001202459326872887960659081257243426688179697262127624236769826741926151868776517618389155036943619681565875920569105086978874211743444412668014317155188850247180157711830743225415752502321674705953901045997848910840552297375006378706783164635031858325694562406186538345469584905593313152098107217045319161605596206029691383665289589841622352378325902019989715147168665664272130551792812775216645014420367035678412953996153312956859933311601933776964961092303307764986396128528574324392653383599157726727752412221716160362109506583105154564109603213362919797433026013135736473741909134595987365461070516901669404514027886476912579389404947153369921746862452557599661486922194918122211816070714443850547925063400253545565098015105118864893483797692222549911600911345793031309577393333518462974010227100591582338850374349129199333109324142707844844814300968931330424272817521536575904690652119176293148227565216913956213661908656081209671179097630959692102506748057799038755682863283837528182607307975294683727592389404475057924431766484051824332214471499520573348412936279326776894923028913689003083279850337341035285338512314438235569706052711160712843069057150255466281527706553936539624394460094689571749438280586671130470457954804288152595117865733310165950882916538959436963281663747626318959619434498290490873975330923982997833280818094512431097507576079732440958717391262479950785395130507834560574791467300594469947989537445737698695007236917835503234970981856204348268940385169674111490191360761997039573747538943477856848362117762886572561829203983314419674925219149712182307636369217322068784682385910352776413602321665982534085085253281071989646401019189870352087194617534290177147522639541500946533370140215455429856915277609150015440084166942958150846025058592884328939282204908803609538991076141457316278811093316014173142411492613613172074781622739786847992197864205217509252911210453993130504873680422257206287087669240482459063972140543545199968702261266652230871639050276921921114374574292959254715226519932459250583388482322179223378102259602170641980219565758167933459207816452150878395629664320100426525158350991123921671140536995669067433718071812433076719289436555280057700983419916911824634887721223528712229190540328034996841117567583099187364096113856257250748438042736105625101509677932885612968224589239227795749789131019577818910428919878925682004122890385482228016616811290568386187102409279134777633976337754045606499463277785338411340250156323912140467422999623407681544250767940958879935599805563667098746252818450982818041755030878049488757473171111590037977586620197436023411797642885535305762336238506978524238113891771282807346143990935859967653668210505181822976)
            else
              (458833947751659295597784413309913472069131033067058239493030482264400730500413883451017225725205770009983507434621085636006929841466149651042444786694310285810230017272311052536805804779558967177918427157077164748040600376617968682331199232426960305758090288153227575567494247211506251026603302584563843725710051990710610572209469652614674066832671620558234462027701931873722756053123011217088406517056177896046237787952116007893632906231045988880744448, 2532846053327189769503523133687313976373779651218476277131881372743086015452332679062791478300974158932761360439932228321240490658180303175871456255283685853893277569605287829265369929270749861657791733101889081256785151409991052813179893362038746406458124120789382567633480541946643430505810710529839692074732019516797257395486233020072620363276297720314190236523471695634773768624459595275546577065722056061139261084881689954218541324160123691834725059072815824973344421360501246321847740467660667674355486995642214226496807193011616535001361875333995011326502413995621721849540804411998487256139754847519148067252318046305393262870126445388052542980304996132145286131350566498111887705637055487251149707853845086301486433512847421224995674635247643897332318864664323553785617532981535704762433029981133620512600361542133362734577039182026679179804800437281215014625680014342763609372803982291559571747413977174257276845190170675366148243752924155191579286979848675779974400305504248845069435593140089418389138561369030240880315115243655790129050931383005136976341488940304798360891407110969453186550030471917704030714821756544134243166663320404687261964579057407764439870719525097832942162994987326745736379286070337081144030905078760784600693820601596062441874206482536840704261671433832077319985541849209994058344313241661665486547695599999366042660523824157161675950647376034988599637787411631137976573994462755977000847666737415866005884532323024917960817450655213380041138613242159265799269744440588747490532364622854589194859148659443999138919395971710290975439767649467532768423716666675731079608157074908207366915635876623108773037879920444785992601302207649082730135138048128791901912489082385653202552344769704888315046933214754578863506214298145914083440833198154899732762411798777968911694397292371123918190788304365305263713637162086777482587513576040196699556065790965348881839364863962817518390295403954452899823176553183090310357578262895560285229098243506489879324780397197399429714778734441909453968514738378166516927694091512028293164537840716130771542751748214694879249925436574954914583497897968142028379246711919924087028016341538630209784809618085455845479193723905034292665551385148681091707796823455706085533829207979989358788744771959271459930468721715452474351876419311166955735577917740251223543558296143708614249602197929078147912029443187486746579231932547518340058553181833980927231077677068502633289892551880915714230272431210786289623172932449052618086154492780310438885378535152311471558791146206457694008952296745501811011833753338308495303102543984258833027714093292442722296820129719524103102192404952147211320081974014620505093139998626082245713252354078094234384987681706651518344104919131828379648878042148749667659438949359699566054921712984016797272563931765389927888169535222583905115573887374861555365939436511321304918590049608840298675176693839089829495683049554526431140844642450872121356838537638897430910532116309655491147258674938402037612311578586483622637248226483041305641910287269410721506116557950003861517540270024290742303041127172279971592061896226856417353750296861851629853984021702341618726646006732194170522564398720024547401629209057037033296224320460017603196756518665238112067038751065562091182670885790565566914824115639713795766237698103854491391403484603643654043558826785408339048091894378631687001105895133639100494748443926984808540266758286160709858758229848432699803580879177240984184501787265778086268679056915452263960297827149569748539582726922907614946313769654848615661113132184278972323760316220492084894023824179755188398823483622982000866388390550762861139516917142780607732375449793359393005922390047037314771702333036628820782018521928514891033350397696467607916411019802810194828008996975718472521613828805159691665228685834090699269051649650889740184132305092443248912421745373454618479899365635340374956522989738904823589213703299058945079711937850807169944657151607869859525747338960632536608097334512359170577458316813958416342218073773992175170477755993945325877972147708036693956124847568464287651911282609609120873649511983423994056956643155200844795343146212842457695233445078604589040641948283251767472582382665726904605759393046493563701693025196670666481151937586823419340354373359943552876331923957401342655622595929115749180071159785004177614700880397765744944483678389778254378971529962042313655103986606594230859353428772908542555092864898545366384850251302812157650140798238597459784804823373373231202986656486092327981474731226058814802255006723534802159894706319946783865263996340314113471719176665950097204870506942295079863850049086845502052303193842815160604925209778581388980397012301152970602387605675440509787686593231299295907852195487798221650948323451280838382038263220959360339540748219965089559885729384432519661441273088701852804407822429066773472387754004450301474735247216033584810244368047019771105656766031910200039612232814152784290110720333779753474545547572058762758135563678959881607594092623755035118508853669805236889689111683943303638989751593842617815990281039869559385186824940199401998925216990369245186710666645677397152855643127612238687620115064282190033133073139031205892476312185914964502029648180757154570610913608383861365327826253803415638327543647376324160741531884571980800073558078531588401639870079811237513732104004446066359218174802089683236121784460276484423114928156768933192095806545452574225122464873058707866096766584473942742022362707457341560833540577515960864072809637628399124230987998862760847991584596188453601445759676791301707999755252888151474435130960787300223722605228160199135563301161465253152344104792154183738573849500672330828829950004749501916036606621639846620066852822289411270613892193500856578856910997689233174492657728194036524449851355724830831967486151249102677317392270287937617010702323969426646058266461131575865889734295232189532655225208227259850800682338571213759112384875411899069381618604232988847971248947988691927298068999765132359193045054775046207402254125392215186452519555142691498917980193399550912050627842410826403541789121016243710379758756104303404825083448468141521742099963763500650192645963358046699496950198893912644379678124691056993304800412108914929457087465306665336178694048963499327683773882474837676465547783435800557404443080017606785521888277386166125572990384328080821155807164746251766984820416689398569665854708690100977432822945033551649869580255828081543010532846823583250729067796702117953028410074532346913863180614312666836444788647364379732786346974688805818191367754318182984684498232122460018596280385670008557293672053101508583980357629964102924543490375720323500352354700766213411944631943280658338350976792426103879032137446935254262345685697775725438930031924660467232179605212118328060659062082876630101612991393832186315592327101974322472546100300000224293890123520121538355291215020126378833863635022745372051428263012015261253764160323694949569799115205222782817131244831337778401566676902530612746283941115282068294905691809742772982409538960935572146297598038729275806376804751955507481871852763925092670948281693890954852569506513034117697493146532246685104125071419648960372200324361843643311951182878186593875042567004379953420546917506500437495270177195900991413794179270757544016637161219135529846902157608117722856045422390414274576832080144649051302059706720149143788597538053589882685958132139248777657483074891037396470474149526279270284270086400229141680922223235464109681651661319149046185210007404394518944223166511475086998752554669942019682890432309877809777009318581880156857627824362217046893031069621776266303194108836034822417100517416727987251677414104538789596223533454882763576466225922285673924037737424972364790366585335308718668590510623427454395910573443496597560995851730686499240032692162476977930629709468314478224572330066796588669971269607963244670061625364129252803887127649064732857414663729487730700425555842397121427734602289686323756151890403670686677151397059387616921273959121104996745646982166664224386994120676732305448429676231689401283994807224716038903185533520470360172082968135418199817872796001501637865771167783285942863290865475737222356402050086422727809723939822473913427134698531087464091702993311640863074376175721939854443013783676190718185667288006621276491386744491833840914857627076774493993527710661303930958071656231744612922034862683942335970367641766685417540936989096331181563698551380598949342597558610876620713485740423501561445370853611373916978425496567657451069884169875550424653684258210549010959416184631009447260103147198888101136813499875328)
          else
            if y<36 then
              (4655471848736612732309519453556832355147617023841187178774652062207356520850829118257751441203624940066417158986663433273568256653494590614877065571124702643143339165884868276337457803692234912106445510751312166332225348305764636766225290310083257703528855034996511067420482491739568295619378052498376842812857948358758023840952287103847695795783165001548610151892862126995670125483088555387006654992975250853080472473102300809559745997340613705221584521558751444992, 354695134963348979436192431404653675810091110174119479080843370680005050888844379160289430858263819607521738875613225943330117213863919653036124567363632168272026448183217609356390134310231059731699143051921356997249280335261874660943262489306682644701446170656036754051492044011600931501444616461707133915744130539388367942443039791603535329350893974060072436527440453589012619343828154427751189211140020413706969143159847057945822749760641910347485021769302589905047611905759325123070075112673570846730829025486237498280502176122999994466493875400086650571900566209970371598956207956031437627742630785231135906100452321104563493495041240837621343520923490805319590832559357917215461413257457362705539363895012883695252381689828713561940558530310226166318097610063806591459684094840443822770532334060000589198932437426335642574542273970139537223436679488888105419372228979363835897401357484878911599627152324275029790071943306427408007109148204541145646877372730509844584141198563211148918345647998037530949203844957990665056876741418030314555871826190982627711274281601561465711527597381092023588126709692346608415524588083864855721057115047924901366407423059539997663655261485441089286960268286899547395545286557262945975720557246426700074320122615219021718716961388254943826612103618196877317152088924964361943569117089819874897359266119475683075782795643271366875234469230844075173237912484873408077129380616805380199053030261342549043042579243269739841425852234693089106178635831278828431739418772128235647853881391425394118644264538321419510625764792654475274651459861097934240712695379927005800827282181005385210797201988361696592109512908675420373232545356920006685202679034661232293482350763300470004827970379715983364044303993920275551154888637014247350224433108711438693240124635059601804479098704378281765651474566785706874401970953409912322378085553779220559730972276409913166698305074488913070629750578342316282754317948182428561655113257079857600812410879348176729077509906027056726437542602512117271822047255531171696711890140583793915424981756883833085403149430023803492267593408916759817279979432313703727302927500664990480071533568418033362529170723871008695777912238939413999548337250049621451957217867790553886570598272427115313158551011500228083638756882054204244428609396846209732528122840238457576807149940813656218035551969619658378962527684998142381625140002533681702496969497483968935782112674825364587240371651333928865272323124332789997011911593382819510023923084805005527283536837864190254982906031850572736212160383631490583463665352303008686332430575804994204683971900595504908745496819596364997624810441577278905406804775180442792241995842568701846152175199272856841070226196910471004103399544145826525776949461370520833141247731682387830624261932200629268983505677211480391622355530774189960926528128512782215164428462814963512554105281029033347199032236622137652844862263298949340291753643547037770869234123205472697574783305992714566173924861798780437188799827757471461069579756169139416603583453697909853546445819257376490444086685443861208476929803857358433079073378724165534677552765408926947409279909204952278088098046535894595314889046390140769711197313048545793408026515638564928773797515333084810771164320121436009338820402950728777638331824457955763457574487035942214897547292315916263719104343869761220206866016276239655815805437643081584656287203008976523686351337327411990839293534975909720169619336345118657497328426092252550016039905687264888193345002954822669205861548952764953195710690825760963520961335578800351405448079858036481732208400355255770350289778200963087684540192936346837503151936454802333763296806960267695772593898094570176841884714516529581233768890454474334651098875177747688011995205303265984695906284721590007951250079215130223313407918185703436330040946073292571831064643308740067905135916447190486581066404866663950856652051493284161686953084998017142094712131799332691993049553718364134659474489265622893222918426038003489326547229967862092842933916759478846735569561715908808505296131677070934318726747580908863022644718278351523975612804694330172765609846164479569595856605798733220290334471680688561946881467194610226208296573580421264589317663141452811334873587571880630029615989178793489591618525636991929796168081359935800644984011295435045015434515973053977939113126813816850918454492037629378006985367447768085120051131897755860714243988268131760843231937640962493176525656859070587034929031501191638714774686985491603400368505297883038811595399641684861598655242573120696259718439291800072317829911660766765666006910984827975026793613742619169348425481077905926877498227245825851079704358395913047361717690841482442719589603156412677009758799448598341530055409435597066445568171170369700129073581644569600562183321920067747299496196762224788481613981643259846391985808441625931922012554564429826413211628708905240054844769824827681951138301012526868605700904458096903120622506320527192925946054277487567715993374155056894471135761103462816389031708709486444161793117470234868819675003811493970043360144908617411432154452555337224605172867786315993506282903696142311395188062790599640173231847502635449656810703541790910201801044110777074374642941685992688088353245855906488847218565999575749506678755867896501407058896799890115048872765235939933204709390306008193941426336352123101043102919215751269648665488880593223891593832672321938190903521791973305181001902743881772662189501366925730346752586158605080728562377382775168989345552681185780436226159235385176146768898499329698441150413785025688796305241109876053785997061425854044108102426902195498779078681875684670003575910470175571374274390644279115073579897291968235494981903345429712653118244673060799837332320859920094599426168383717158688077798062578059795100178601334655795009238287911631850059472854934035164492410281199021915861401553220486024926056313207469239631544072811053137135098901894662949721075112744196674126149434174671257204625547657033806138174626258298890956028709298603112225342943541677430753184150357420741635749112203948689741492907795439216322357354051177172658779049110973774611130336601749867158430860013250432783672925303900828380744391382121242128567452490795027729301838119437075082494218288478288236568748852969981798972387847559936833575820315378442933678304531683717543340540708010475317485574420992985486181219927463115101405229389607426154999264718739598295507014390780538686382551445014249612402814158067135992727985965475784016198907911764278632546802185187316589337219902991145704153961896168355180907112957548366216208564032491770246441595039152135648828877731326011374979037966847327065707360736291471574247359504156836253787308988475074354127058602628394638474418254001804119042903395116344207144665024686190916019758263441592621701139902029667187634789355871947596162212257903719239720622567431317641940842782066031262378221607733446809650538663152524362682574891017073451361179655086398408018660599064296525375770211198006357727607451844329991341991144316690606908083035995502680674889833373040478984378541328851759357753864088330244812555066637000875883092303010040897899089675594876154912987355814630470682885931207139970825617274618262605369277047229055417577499764909875882563440739714731496804853395611909926753382672957013685802266444159999500251891017308514339958204310112666871828532371009979321802185164446010130711147279198668233734220969153183672792976917050534930731854942285186543526805945179316773190085131894208434912988651822669840266130642263188264609830153068253696168185149478743066075635164020902728011973507725922776903286958439561792218427832427808106437690716557395365369374903487330129002623791435795154946232524914372381656359022793248440400778989327633611463520139410464923125647209467003006903148437376822360390949989536849419999094484521377305688749545833970601805251817477330707733094060562205963231551489236119890776649233404930935755371351654155786420665670041676185685841960372607059993179894583821395356905012199727005464606784419641131591436714677954712665796706921894882220310403542152793566827269152752260891065678690174786607667448849976393395486471748558837438882162788401627511638189875328150347380502500381069209768909574047395356272729193377718505557132630996466797198130919523541800269587546477340884297100776482281080306889478343473127691170545718896095265264749247769717965938576450921757859973879884881090574068251585246534134618462344060333060521078030336)
            else
              if y<37 then
                (45042488299850183837135294120013450074428366608191054187498540267098846270656131687594725679751162798437089386354802329469280207710275361537558067029823132577640840592592034421269562053332528289253987700350296172390095664880457029337007763358313708728194905100294930363957052015253320195475922857699523674626275694382933088661906262306735615919585413320003338722562068780281009259511224725215884433022383467670285647841070319038671009539608426682552624291440655134484904276525056, 849309512314723465664664356841774681807178444659179080204274995657355635526403462630790671766616699264896162936072796963563868210035329470422203301107457307983862901888467125883387201337186056256112680582714584468874858939948315308416166846821601041334736270072589476322861872702790377738946517244555719641114764892389335113317728107813707759776883498254286346576451181676060045928996118691966808524488732565844634486678605845185084730234773950873405564387843262477547800366735333413382162632287594396832266007469117915998222768048835386346149756137549948270089346164908032913435115200368419220161252934247087472740025248125825086915633817428082716903676385876271902517714127844172160355088943932253728928993308281203855854641592136586134841095110077683051967492895788442935190733469631787744013914267831622800622275373509977721975094480855022226336556010921425749399277707910384179048166430907260053390116803775234429579236669201018917732156615313125493554544678998770404987217058266902621898492075753318129913904867203597304448559152548642459582790932669755110392389820048396601268689544744773613597272938624514660310623951776204764953416321801014832842656687296870429204797272338805362316447936773936181687921730999217482803747763670178580731181307511721567987308431576738228120057518305452756063109439428074319893567245288365300334607518681127520412455047163070756535081337230715642823071589528712583729685630684033441750233356419089409448273642796948867116196602150642770815582323109319095177191793905804811034767445690993600671508846574940363523448892396952527712495916629369871302489055939595511403721848063654504588887802618849284717997479395811769084116662026662937705807724074929436385273110930043129678724754485759662560184858993869156487772519955632719829673709343677872375879306667885599094932602680124297675308338140719812565950857340539993316024943483741529978772829741412053994557291354842158159948462861961569901307899503189443026367943897570476072905701693552180124798933633230249339338501672534193654285215387343836430255422842201731718367864202058975052868331394995330661474938757716810797389883226448810492259250874914550675812588096135900289625829969617249847139764668125178461369687969196907480572043744291602171529048111947980572167677688419071234707072591893342042421161787230778610558624789693294802267106150360731608239464688629368812104507468993719648758628915250686869938246075619009380077553208616274990485698665402338996974391826166141477726091689419886663654178400701751398219335147437095201792007990478731226502979781599680469761066896384199422687735537889724126645160933636439448386536611259352917765659906135957766175589818672641381297787883644480473583787959016628559805343054627092180087788473048639641079357475928940673718831495162730772289014730869589301225119525355059807564707541769343697760029527753065153581976690479614938119773071488518449430877105410478699848109887708139596859786602494066617318787457506025020434280513068175808496552172331296261055805285291495160317790795069269778721497737865401503482848810854511237167883404004371207018932511853883916752313526667347810085886267090427231185593315088863519611001811742546115419707310478084547053478203651425626502752487248433537138560088924558661780145768155458130039509275752868121175448433213939573812441582064500481579727755597061920932335222709217532012343334995539683007874585149130669331361228731752230375176880057682713380591031605392003150479940521631607198439138430735596622862607960679156134347502664003728731525740141595292341474108717674245358668388917066047345588662626791552137008375501527415108761480812237134549839108185426905245273448793581692759231732756069495743551684487276246308140311161068148673518240101243377750021807765988364932639145820271235835491576530065781302894491507018484846898507514066658914211686489591138828496432288053786109246826886413969752508263625650386435265145812166202177794800527529266937972173748827461360270110792470378533921889609778687550775957675645068580610498221180711575715885758897934007688507088865917714798134913140008476950231267443859993785883075321749323567004583253792344319249650613205961815042564488112273024419380016198166878138436192792642423383187762883969327430385795534703298749881092142380461345709642339748551126161318877866972991696314277164948309858499640028066708087270977827210248948008571315682098896939885667785957965539493401025265397928746572654559399312358262551633548543262265279113033430234183217507023261121410385694134072466774244571432368218280263329425348299887874102245860798298091870020853112129685567693695667560850449317237396622407214426725053995350670548164035104422329939488457573530913386493813251818026699176872658205924744065571740600331437738998264233410524228691006337930696761147613697340380842708402783357496833682579947653072953015944384013666284631044256949443084610485071710252598713187084903386961353836333425794030364342004911703682424008188898578184690562967596266509155907903447934560628483098718782988396014422738534924452093073172423163084462150879854442081626413669418035771249126667386597918310603862918417597464660349373651750679590868673208280307558785142393292273056256829552052869675753004274264456393840243402841926041944768527441742890664794666324504199697699754884115096303969453630418598100102785530495368088731323351495672423089889153869784612908741657378497313372110434738880070937249822555316620285947640245460140322629256475678422573127167097121792414604089040308311837878943175735347195990919295170258908436573603313242843274801745628020739449091283062554709392577784027664516187580898780670450918103596412960819836880660919762062163573937646735193596042408203227170092454656875086203770217416402904873333643668726732273271389806680910050241235860641007472267190056540647985073297271689477226766230711800694229279332601552417778594164036067623431905311689973352052628481512431801307006877830900522771069881859566837575716293566936783649608731354133323343776727465387368951893058443257208476048907084996305763880461408738172113131834683796649490358542674703718544891215737068067411880337749542307096173309165804590248039592640661771435837723782119779310101679872232688420591405658786982033766723096612851396928236423747101591498248301329859175409412009151225770324341693714779095779416509284415872697572058627525706719483238463017079077404480106850700527162217189423645173688371592721178836565003907837181720406517792509612751659064292044669401999587835942613727470517832875852576557546629989523726867279011943397547925574336913094750824478388306355250729334378236034690130170944955781793951239614335733369296301297371037616354484328461039102351351779332563284231492809058778608462530666310846698618570297189861437469394920185134824010676739521880044730278405094441223650233435253598396611147255811173820057411140322588121171918605177014946002860250985249148523017095027101867512830898212463573800788015699744627018691584655519779612809620894235568731318149122286330060655223460529238832070340929746533613981584225752664877022380629989510644479999978241235867473590993551587323189496636235638672647847346212485142696342844219381516733509367837008523818432014066262609315947356940789699809388946674226090049506329380354038787202519840258752195889538846490513477088160272450689382436926812175943986116497162785520584529292759389573526588887110165218809892788875962514021787484826162300881080929319169545695333811160462654296322081370039833252946042607094013522496805242264861886315595207200523097860590956259506967460814203417249102964277448499108026264219492208714035791775234515830374226455048577927566142547337852684017073947970057236549039110079502212050663215139380717539910597108059924530404591300717581414097951791350588214363987905414960870042452431349969084274634724104623349209530154009866422894423434174503798914768581266816074652338385102804955103386044347630782737173562569472274530510311251848929346874416692023959470150054688579547692346576940491797495499020677298599546408591096013043932587251029851141292328044837751629718581152495277349151026896421622070830740801306058229289076936447000203103216070728472077879422699188730339091853683631073911318853551433933561374172654594245062192307347696986841504055460537427215830034572137455014785827469328352371800883516798448068347079039486627014451703590046568265158789510549804079789199734476027699657885489634411129791851100024754192256497698283188104928120877722315086966682372395530641412319716623710481675190272)
              else
                (444498574056477661006419806265912139397459160495257260513083909228260675687921154750064245226957932770343587219088956815633985174619415509448808890779653284902861399891600580885093837727260248790534491588238873932722652255768296198935707165178914065823235343902988276646403563558762278414707235416323201655170861146712942375619882381594375623938349641780002152596492963685160419186170814010249214913234203723159848579576097635715802924573365646873526056109354727736084361385847588048939778048, 680742668320559667825658333813476302819655502941711297976328579242391344189647382487177071400648827638826757149722263560006838159443217934389184571070773885127341338825031734025468123780383033595070741740056821575641556052816602308140176609293269295602054580757574991897674532539093014424052032188115706966914446597868198264897222450409145769455004157587682369583749474696099213972266623112849877757294707115597399848836147929585504303783019368463745736245059516602997970262316836607004713345125793303179225946410223462685850208597015634997606681109861596340482526577932098470303144080159872762459988809793049773930234816588788593764129509991036445379957382178618366396922009332174945171048554740754597174531043543735477783135339181247128744708757094138232070112953102474220523032836576008256110165969788393576105561832191530867171008907583724263645823266064732399157930812554378900043694597392669321224684298408295577583230109058398414888800892260076524667883000486979875095226873092983281661745113123574226993380569105725768368921709694767171803890756668890796403765155220358772200609038413172727635702356577661592188158831974160251384395702793588253064724500361250705558132155262412371237850319919675463736516268615070603214864750930436071497952270672567000111214048368842465233135847658352401598188504660845697885302629525432851230400733434814263886793111866751212146439164157066626261350947411906158922473844974637049161633098077905288935151010964232247317125619964333537623563470724743598601416842008042845946546675070421584707120158160932508458348415714467438685705808497518518748231192499197710031787433901109612413450861809058866826599634411170730333437544259739276734888105836189092737905952388944175441517740758052588272362377586703222239643720940042946153298536052124970693006327764144623768559599071908540189242624888481351434705219215839210943032296606367584035081993999758858529286132839208437857781601174976332750757347861904140914161995105296978947041617404873317100323993313721147225387109222629388301238555428238721003157271910972550207209700022227928398434927504498170858475442970016387035131552720552458073309768154785641885555432813948238598572464063261173627884616455743826994086849006669997186504372302099407056812803468987471906934755269844910753676212679441545233923250674754160078841091226288683893590199545030564913460883940364030328347887745583700640103250384110593946871732167641923297153659257023086047999327668326047264473547029969227265953501686198406765915219576880584521923522313630632750291386437690442813423612131450755826207095912567236457772934015550223189227914855960316476755275552515486930534472081195672836626798682205601104310166388273949345001809347681193508808495202787742574123143646651823784339098335918228689897072626257526339552187564632656217577877512136014302792974644950225711343621843520023362388130866108730840825286874758240479042636782478627418281151843806269442927039882281077834322267457800262452829893502810371890655319544090613225232176257168920503668252252090135885560424815357065189402931269138474300800269601193554560831771029898107648919110953708786893258241275817646054625422464068821015576215328128391878919982466102757447518164637497874234032366087314778311888106526463965402478930968911192925169929628579670099257019009314482199800605815883640512051655701411759825106606988234180565803685857491084953361435339915645853659465697663929908808300360089099226671267881534061378709578120918668078379355928612429354759460409304085473907538142934412204446508556961448452687633153019848472940370673685420570733292275419868590172380825644919745726437053978689442350931540377703819804848861120151787099821401577597747885507009868344736887045445847294594469160436837986007396302162634868564726394239727524116790044875319242346432654626198431471130939789318540485664274814991563362884705723877911701637416394788400097640099399891553681003252801913435525446115845455802435033183738169747693501241384325559982465454685508459941040457710052903019152154525388539452949070848860931649744886379084095513028078231498063168802813869933651441993623029210430627784291271128709394868009071662920201019691785492392027226286324495290167055033876921091683078368465121647964058062575706745274809336071454037669015352882397203868398019847984676001758718768100886499543538722255590688097491606321614939740102163455493752670719748640651391700533644758161120249914344491048102199131570738676107066543970197022357626754381066527607835753203851463141245249529432757592728056327988808985166928281718899101384885625753845596255497020059755294829925993689132575197367538077031871312524821965673738253965076599019988950211135337216327797373034535899525585776539751770659386408356322354941658116173882715993467954924034595068900188825573530482414617992572258229736738887260898690500087620987833096011155773475474670281850767181940166892456943825604681136789131279262787228042322162480526473889745806050681730503874069466917670957239500622449969906301128503660629042670864518910765151354500334317482817948985146626743172952966839846625177629123240303127446078499279672569448879263553934625852875256483205630729752104025555518508354166280126170511235680347772735118279098714719625098640522558440496615959650150331349369848820086951873982147197198851564587851506350597724161362773094414843031828340251604771384745500940946427493736631178862772919606099887308235430994621308980653312161909631917624647970187616722924177131143044617858074655637311826851416945018892706678528723129962475791445694612294247749303612546071054038206915541140941182430971908980809674908933721742426788886202560839779670408200251953583997132535255617172619905924950372045715697420864414095654390066757402345243425724744646896910448591562467518657302259410216546074552026073243807938176859572026534197165420252672573847638454727698517107786891946192015099954091013987708447180329656798105804949967692988988427810018743121966397945309227370614996859992767310426551155537566726554155129178827328963736112531686950554917151237742627774588477204295554709979582017324144163684637829779845000022267858236490070459452891906499290960317170681755628057978765585392338222515132108603832501498527331764270219181146093745586285150937942893847773782991111683510575254646361516304747893407976073762768164384319845800959798959506092208605277669527114453411775843685696575197766474699613465667906001162176067351862197464551277636830314623544459841891382515113325356122105294485383809621505944280712660328914107487902427892199773937510176080348368106823750854539986757721692318012212539074966139623745996397181276813757217255688599960009357629739201625453037402936822675919486724170821280685765740333975169467388605552286944400113796035613735183547645419244240668112023614131602704538761019385306408268119345462993531141281351016566595864686952440328601092322330172947187881281642388067463188924876445832003136409580215642699282859064715818284800414974527879255446514165838131009204099972241255013265142690913730779007980127979085542294531223723256533940927661657843396793683314969532797728081399876614957748865294389787371324724040041574837769246080113225043037859668510428230116266086730402691769946175642551733988286382022250712762717591383262604863997321502407371389934093028252084052341004287175783094682559463402066465882577267901914059841202906863112890137521522250783125487444163147702442437632715845258648847160884302655060107249923057084935198233411794083300626993025604970809676432073024021934011726584058946482059730031903491879587290443355012763265122129572411139482002843104268367563443181827639927025754557764544813330060055465833188236193987751114042476512676066107956122100295796273714171861154850474905200779370000532388369593715580393982117284461542582323686859120228669725734277964926030423482226721431580102024506155667471735464331350036083897746683733223339818143140077919990274797278323422355313147342506374881391747238073799726310850736361235071661501332063941711560294246527559217508479741514243255027242143004935895121190847979473359548638149498911568188176089223031976247967047149617730475329380700551029466130207290745876893703870127938693600838459053879271216729713031279601172035428843170780946539749699928813306276493379719854435610484165906019734197369474182227519344955522467303890083908691914086937968872745680148797812069381518827426689098305931490850195906049405186198158764219186109987501886685328092297043085986020357118291759546902043847011893173782805618406369797371190437596754931952311641825638981261536413645880374268913780859607055252890132132634335226363904)
  else
    if y<57 then
      if y<47 then
        if y<42 then
          if y<40 then
            if y<39 then
              (4335528566897875189228112988166670674504786660480518334840086506663054107623498222961185798686244301754718144010675665236300446773258149861065881370665007907192712938515551466236993882698392323653809722318384834156962825638102163510414093188159847982150393719180082525503607779071829695206606335033911059077972330623763106494769436542410871324095196987220295070854163261457180828254784529359874563679671957948367216066069907334994125177607773517469363020300789851086391792068307176421560051481989795676160, 10942214730130079394022361395142065340161862988487363069634697942001987291648283429315625913379173370748286795659541992248783910736292517748643718018026754401359218837879736533187965841305776864596853246432300336592378410203385395121960027448957754586539072314914205540015575469555520687867335373230753830421409690989748154900200908108055649300543194567064612935839712426806480703958743167708399575501913357450509772742085297495396600820526997298184940821535119062071298700232709558453935466150441957637315562894078697172690469333839434577375575110713818149529704741390487251461005053075650396914437459688630977341847569605168958307059124691883399691003982566126082784111908623780525814403396224940236367928801130930601032584232685317891574297082994609205850767593455951061063447742549444181606684113560208517165259721617968609466311090552137274389909844678106315457718709339629231693600171131961824598289090706255243031822174923317157437674998202967551622889519767382180346357845340612679010186667299835792091608806598254261366659367684036267118309370174955287550032261609453461861151275382817736993667474853265475180857099186143559814854750163294516740851417953081935959230490016637929274152113231318064626851887441349648989912259415869793296251877063855142846276280467137498961482537672005267137864678863087711802860779071935399050627681982938957347051418199812495741800876157938344037737421369578296274723099171778302422783184264222748612354076916897959362723498963149930694695809589319616800272942505476882522903794610125953075026234846568642239970651930171728110523578931222346495306156820228926132072717612494380179649335479126336228721298296408080384616652633388953168653884988667752197740243681349247296174708491006118886855552155301332636362241915241774941688041050897302878725000150014537078190047935317669397152913946506920997803647663050734474349771842861771864034434198320577715122126911179175050590254816523316473527545746806443911767420362842445303061854305570038962072650315533646085600881461548343459307113072340591827729190042295904733642239866237490360387164893021649720891979120120471462564098454265208554835130477239573154772998438959315968595328121487404732788252116936831960267349641844229305664669275047354693141170173612675141191966446091616598734057433061769083515103984852899011588354405325296440285386202719244095300486948970240053932925642890903184986484642897861082247550176369727377544816538344503066798635280216286065359739837581604208932733135517828681277409012892416858014073322401132949831096948969539381347175877159869641828876605204147790373314105507607356789721470779172400632776955472867785643247647768133449472376658467715206305980740268075309760892243073003325307344700796896367713091568244734732740842878208260247860466080762692344455010077853458621949136265648566027225969279956828875808359789149197108980719633956786728228566542844153360335769481263395138099405268472968520394942172068468109699343033541293709987452455003605607241643646604875240028661947129785759850190834810573422026058789662662566255888182208575689633227841691152606686660831021821253747229264338391547107994914092669248361193649404659625052048604586241988657113332383808657256518984120016714397647100393504431124807719533588206518966282694773988926536676471129712286009243871441781037941118954508365947403443479642771967058368656534825828853482690198123557943549193629817107786942996349842658326656420780153040797618536632796772994649982594297506020442841104069235850150829749528419754909101319996250343879331660058357160029840631160200146822700962725894749268476350636516420352597776583665256012325676892208476343497878280380642669334798992181817064861305840788096113595373379621858600564159579629795784062330186094915688738305953907405794482616621150756717743768319462385316215890454343947154499274315095935660020300171451959034654616120561648224032911969040639654712172138783854761108657524541360762385652604688646937392750528879511637786809804880210408013601878952818326123963600179483562510276842660926603844976483693754980435820456290125324644257105390511835007286258290032733420569635552876462211729725512393283505662746653520669065461109170650941372243731986400911305352996587697362480538669635098019577245386884509364794994482078481611230785418554691741346864797263806896477849947212325231364260996245440554289970652184129281069313192920643725510425073822323146402664330281450188629385504603065291610305714899580158108904299559186397029767765291611290565148180672524658529209779102683587104357285332779258501507544228459504746374670770009152245940379728389621849625958560876809375381506554929597010003741725039472103961378360542971904433202159811374964918606275531488688260934560716006554520171443093598027479696534900361970723796283410016357873744320497803321049989991471271531679040895079175018577315925917633820378918395548582061174780928347318965546581676772504736372991225226637261526231244244781717102153762847321797315622247064640843067996774285982381754173136184977884840230184602971217570804695866906037036977449196871969465642247075870308133596231793803041724595735924479517901320329856133544386775965086558136624766474742114696628196085739747049663133465140103218517489669518329440271133808885678375133554642484993842436223229498875139767493791448576327856436577484671926291739545904747947309274945367799058637928221917195257044696974612376280639895525163137431692784556164412824474748978032734349989683432985159153060692898845819207304203106088412035681180186262488520090712265509328158130670368970726459968248616250199755555722593812716315454896328706266259465693631018960782983870024595665864059339120444579198017183432406698153686334311248723447956451192278046190981454063691446443635438750211076517536648487878841946511006119122377531146523773902201346578483079596297866018250102053684946818926525192571528538731580938787063866241990685677031051554211381686017266980309615314829651648352804274337190469713652430646923813136909086779560941440384985479593509345858003331029099952945695606333693388553427454264506910669628396456503251701590426747607596361166832218600450482074236641237270558477937990821707204563299256229429682841028541201916028768727126761738739790886502757739386377799317557584961306612145843486098946740026617635704290053254033774907934917719312930857990878560491971052995988073152317327267732497009438372344214639124614393900026111095165793341412546719831453072736294912761778218710661787907540116073784272998829751131205125563808693097618113342655750193188863972853505097148531558337007349503230182023273690718163149615799110915378626829353977752335784940082807446623381624273349436296528831985632295897676603324461748170121080163598197241353246254208220498228355630596879493402238893191091030357023101879651868422982318861641843378173962278995967176497028544271249222535545021928008701088324404406163425611103551322830226872850646508724538715604455567891484083975831749477637326193945898046063839863925613076014604434669289705367145215493952012144083746949457459725966666671494467396836186294027381126806899952288204143578505967759006689997790416014005902228772496382972494298633696800357645421248640259873752774340549733534453309364522231908316747424781146447488613844957064700194026506974125168878885494852857551360793500919182903752512399656312357694406190473475101606620197156651169376194154060218908761273303717714810302752474485367683265957312855295616581292866071297375652944694068147280075424023806642153534845366271599439493955815952582701692662587300805322995137267590113185845276469017025583095107700193695825771323899612957745444643844400812495349455254318295564071857306966354928727441997879543255816809400841718102214932725949371710540384253897831469746532716634591225097119867561519304801911409778532762814361655122287767631156078565836002016913025052294768205108239621741025769038550529679188304750604120409765408892197798293838610511721164367077975985141985330764422333002511586470555216056694165586601915515411255713288928208741860712576816301694798031329914737696481457022817249759954327242947668497288624940697085069576333880703823016320688129745653776240801354640214392556301009602515679245674509554075407221710204464709207484146104492689713243747210364398620212094743445798673423901811260511004503876205686696153753240929644382934057839397716213108122357095338102118187403586441424898764984650830796892782370485720740056076962755003818657915836799477569932079006040319775853711514108882294042704946567627278016335640283645425947318723828134861151198888013845421528529110994406874019853345801065261827564541962533280936855472305505530333282124622537600795853821638419638606453760735266111091446520941258787485625238412624270474819447019787675879832815760576856246659875670609076860218579096734039090854994915171478337812881347777021073114230689836194822751575304892751572925720502464707001450238635740303850109130383559977486866248933563246341183390895084188080821807117384974564607717906038560511222306385057458372521710742898897039144786275009762314951728393110249053276492045496589586966697090934981524864007623425813337848404575808484047114593914536866599209955311079430904834585321197064566372708075948994966996896429761158992677587031393711108586888161282084919162021682773638737402271479531167077677024841317539778700703507382599378342661884628529088)
            else
              (480957220324180523745127090138070325094477169572818953202224147852241449962098684413024605764478831022046393770139776676948567190327697481996736754151247691700621186348279638415117108592978994000559036322601816852748444126790303199738606389569849609291818663249399882165398994322929679597546661787338209713253759802171815769323983268357680467547903534180450953010386880926222273963471672039077557519578045026252654731001253553735885847230357129640189974523886957341775818172667828560114483200, 1677185288928535594402837086325407743404842767954969589738129691374410161037248129236911610815246506232130008825283103541257441486488945615490092654088288121536235436320765865803633739151119920487034854284621808180136814866612788271725209899609961893681775229709019772143470989822273701795624871885694928611801022583229126101228799868727148218502182142617421584056685063817068924296035209196895681939419819902310577803010767472087565110741217535710888676672241835977600666516953234103840101152104447297970013910294475404407818996357522119085502559120007656158433512504001850930678204350958274667896453394444264342177969790148092503677053549194072422910373257142402389477808319335401633384631896395278809921837840111582256147384045121353813833230921078149904253073482006620400191466722424889446679546016634010691325599573439356193248692780873963738645024322554819620489957151278504030703849538073920113181020768485027061596459131812744556942458854689015514284096311224118795306515305475758704989340609971000827407784349021967994286005930327165782097443240881007787629650682377310946236565277867862281338638782310995591149195207327400975132598395556811055424220763017615668910158709550146733041779616783537852821197141170327439356344921634926954028959643513996380530964692202081854860499165223366186471503233461547519566038406488608274497242417698904140307162985238094415244774068578801951929086749741486421828251754641786018605577345530487956917242745238104427665676064132911832728313308150534111245942003034957877711046852150374164976255543129314179711700222829138773493030602563302966942060395830886537620463973616427917648597337305122621741458786751093932280169958980545447489414385648557196727942623996627429971491291853981620027176950574188839403611468924487617819298601173034053003835315093763608976533319602032424506838920752855030775245546091930512961892735323334834317546507139198613773653486667335233892966499190923901511497814051358859474442857218002904920839407141526054809900480491220514154362267211146874066281178470287275927432937419797042798380590197895238296917210315277711114962788456803620720686536935930861151654117930493212169567865421760397281158931029640476931630497480806314713141781167864019352327533730577479692476274497867870494799733632473806860912381137441530735714945272612080000335896637920051663548971478104948143287515131171057659472594175734060642971519345461832598616444267209400862914952735671430695343640192746299915695222277341343070005375731817208292991774800562709816514717939692624602946955244081786192688860447405037802548688819349514503264787575642170616498729885887400066469436513910254656967998525248916888833432969639531767524468873930656197874874501481389915912445658603766342592832584090850051438569636737813291128936585502543062104368377740406114929192200251124270676705592315410909328944291842971080681037574756107618428291080270097357083770546767827274560508607604977145768435711230652136810058559156035122035769423046457724291982574771163217697509265879493814255272879415950859321521521275397852478368142076147812480910391515697409042837736628343927867657867652066151784599867602354941943851554089806812492547849345205301104616983640953370610623985882931394998141314649210324373129406128496506127419475559961427309603906780532170508001303371385100984488151707093844925045631276764653310892486845239131350982562239075351179166833025547190080133081350697583796070255182107564261460908324687514335558069583211524954555998314549180520546038168763728823911772756342852053187927152886036062388701995232904070785763225833059638521768531031364655428170988066215670538603183615445953440705789855221536758319007218579878768830898784460525631642455201931012558647170672734983267582944846419349404228963273266686311433360379255949990697942344221114982916165848801957144601550999927937885768366877289965904418671759576008581796113042515372667114458039912599436794069314871879664350277708000910292208146530517754537530044614590323759467925810798351200823891551787305401585147337812826096138094757371938692224672889160867140193239510636914514268777449894308191971746137530374114987299116227170951465828899819782476975238613935057795233596729959509710249914479910895873222141035392309280985569294559893643304716075129490421369284721127308768221382513497259384527843891660227160971617980751518305124879501956425254579860126878467721229610033391910611262323497650682899384698962272672034450212972376947280938537869476381669721057726213250423744001995735997012750739636697338675106759080359360352270749194430337217165633932211774828501841620053572880284554822759213017524432472899509141668327374139998891133108781631938565787903027436453387897435279613055159470379018236131701083359185569442528599914605967594698443299856388063760060271000697755880030684364699886770265284731522864889309559947907073604004626504292249496938002977967952809046583419310536068270639152397243815535474165675570974773429236775169237130775423031564476494422535048878909332711396668435986706786750494719123671092608539978572055750730260879067792525108703230081265643947385023539672185044156371564450862518074483185021942371352018346335658806441647243217718871210305453905483151806558270042911316516408365823497098633082255080045810258115746765145529571589397689033707354538709946352546017134405674343483265229258976094442726354308712046496472492358049781218963901626040758356695696005422932513494374435051297904705570720232771762343155856287455131201964558728591999909475332245785670991153923049367623382594386708480863182159400002782000652239009588368793926893604817383428037231930353237248903184831707636705630323427754509316222691255375389522649229478669524070623148373748285983267692210851157661921067060794330386495397209942365856578588292661740966184570176202839897816993872487467481875889803230225945750018325002591853664952842155588740755279286252861793257168237643884012264278401074223046392412350117150627016880620380334262034684886954754404437601867233533000702139434779939429614557979737198422165165291029052671790088808505309286192632386935278535431377621323130765326602719521901875711066043794005406434202362299951970571347029664346918928115982937062095640144934584224115663185953974660309074661649076430043618975483900145364064879774605532050645667533723974492846724385260429863158568083729360848937914820898727543944512598795179398592827486632821860286217935864793839767522208377308905350853013092410132728529866633689533276222955082017363707064930606780192745809298211083619175466818147163208215838439756077365864928880138025365867177407167337516164657150086285859361789000435415194782352450815440333800462878181845885443991949181912895069803867241737447800675652234101901181542114683210625966184806445534973673191824194397127791370516722557380723493591341622189375409078301405066054113375800035980614269823736339303026591794830867967679859188426436741407454390035751143587019611183296348926903080726746899023653389169438170279058125397632681765168993584937615263115159002549931273790695352465696914539946031545392542414769318254138600167898184920824454448501633086267983864765882602151031611993895937882200879689618378656653087253117770602340960614008498400570331809641404080580146556890416851197352905091269446488149374879078822505035490612328244151056814439884723973802603924858858661072625325025224564817025105323614165630399121847473068950368234659098674056525434470102066712444563298041258034997825205736807520195657368867393432236829601420743657647271271894286175684855036441866608682311999954032155380360472788611640722345932959918767291702212942306503357210881162469600999221430931162699919027697988)
          else
            if y<41 then
              (53321618881898322843886256999548658123233169831112950362695046066380809299784381589617010938399216926172978779536741439967401955852066905852766699579939124671407001517533466447879720679545390242272174707756438906450988636127927580672192033349655866358820509766713944776395427079069706775396920137879251930735356410505876441648740865193131295707130809647384225254883257801275011979820710013650540526972426106183131458160076114618960584021551366123805045922943921016989068914982912, 286041363062722287393918341895908370050789847456157074670746697685614207175567752068819712742309300503051048254225749177222120499504680448497083736482707285043676441160744495536955142439034086589869511420700964378838108980472621214846220189949155957644163107238557248409071901185988063455194336945493406330275248167156418245792433899351538703303538484198208385756248706096573139023882683641988180400746759770334611018633605255128402551325689868687528632969447182895107806225667806466513924612031815689872677322532160829632740110783756583800589537190139150119204396415553720632712349822323594968956704553632759545937267856749065295979602216200693738530204704732539260891195290039886138283519232851164818480843558370815100003851768379791006203575129223526773514228306745416638492891507588827560294574897737207251972392565651634926835012205517029397432487386185051979144278020734501185049961800643613683267412981962551583414906019046528307792756184130733515983789674160030129592664552238843187973018590256995431248995010314458243994975402839349426806990953499864451962297855069115047242308932761280920509985773018342963142028942622199034818744148942008928554024629286358856062368813920551237070901472004388378389669750991157608310489718340436923613441629311112355455962348511355482222087037801994485019049369948351594526813667675007941908267922169270376928866555410059224205076429031734152032926147255429154019897813914646734974748028908974687063726673386290495427129824099483719405421246764161812988474197865293618085208751362784776771029941297118461033660637553878607481656922717726845984833992165435035897342775808146799156905398970871251620798818077531185649683705645538942207257839998527290237784971739250515556884982427047906101159178816252065233395623651466698294740661888208644773321726204765573653080069935455783662983406522083232542074705108501277806852756366568160351198897387553774003214413573545435478639277074638619076299967919069866093886368225957334142553476109403996656189481604718667369539988573427741378591533739370509789327217089102754476902535732447490766778240699522646919058452834633677653701448036843589437660349638392589254481453434792700586609418078049641179760430112183124073754860921065576746213678062385635150245683850437113282264980936123946617718872461099022339579983247871963796660654500199477681912963650211638088742928192834919169180095232692905412925191117047876871706449516973112691385121072506066690284131628645105939367758117583635614663338926331482819034514534727247354370654472658669247067071645884816764436838160947065348576700960891693953011118093898870693243050792130340630349748478377535760702729867350465476295439704999467124185449714463636885677073690610506620065082753036607028180655880736703058269371458851000939749434297027192183224210787530111311349833719072780735376834683760947080448854805794359941567221269705168797595520260953203515760396138276949783446681712387534502217778745514709238925317324352074128326674031228784843111011970921974126538216961727979531774224674451708968896439799432141363437501293000252338368307996321585542390196335060695824034047027450229182139363625934633676634208161387064980035555793248399472880610765980386604389929091474845227845346042504086080429102508785896127130339255900887848944609886369001155422300989319366428094647744646464561774682275766724832265906140709949962930153975459941800217958067126560465430358141788790001308528126922884746948464212832189578125524227496201664376251317158964070659294932703607535898517774963864013191411308652690698389856683070909167629655044775446701694576101331532174540396079861563354352916948442864016871031831735130005498842264420358608670217728928729750266405464736775181376068741402001706382527052821456201422411462421335188289665175273688779081546695457724894079414218068630771736086221068691692066884800460828079577664757539705595186212953754128305868780536350695704935718655794162716502003768976978893801937278776804054443767789388453322270997114528492318138990643858518704606362611656122501428143587154404380617755049115495408553698843834623435928823491139798241293791377788232481174682474423734479551816850104247043444778606754370157999486649701500432480459416762186069596084494236238594755122993156707031675695536332239731527260285193768641404384153907305264842361800895472796565795175197256655305062210068570079749508471830009656610532428142386749994327485667883335789535480704964351602624565498977252678899204703868958263274345055614387536162887448375707441968775243820168938803791861955884528790145054415956899913972445877451531078049004755256670159578838792921033375407685332021418963383337264038668483558515570576692859324867508148120518526045593570918208777465094084533968481237932447937201006307934370678964571771167131644036491967960054553610466574038016608524152120812309706994505859107800894972806050295547907026393377494495090140290547223339701856931165530902571212165071840595525853916781058939709889567060203696839075243108740647590204682519444266569146384578529393745476911862757436374578490639404701248050150618195158079568587088615901870835045661370582592406361756442639919193027311288715340326974922549682228336196310972837410376367550496817062658979744522889842377139840043576288856794878569532360324233769384375766071189774540243008681265378613518293491222906594888232553999412104453253354583203080546810141856562763145904168368335411904900868999741802038645121938756462727665415149206145377761236061796135006797069334238250098934898096345292889143372917040225688036199628879056516782789619864794616143366494527038194067886624423439028445634006720668913020252878584606112227179991604265361999022850329050435811051376857068886837109193495989284074088855608621383569359613390513510192959458071486587731757241746016345167127937301739785529650865355452021070407424933477315208683865454297022870720511905697349842055179275666228504573136385537985841622103573384975125649552953646070505899549827165388335530285087848800424625069249367767120634091089287161939968456669782869384031720573006169930312347972809426008652058333419534996855078123745374448777534468615111550875808870173488523970976923304013990455608482917971908725230477020988786444259049454343677276830357998179522924686105779029474076395078507678139039121377318437871042093231872586625007868572969061085129569556247520003088515772718931649491277539796225994920292972550640104368438416587587765117690901331255885126961333558960802768902378471287688510310472872480722696901475518214624797124894737959206529662660518984778686935943344533511198585811093200090701651777847387799653619964771485352625162758260159269966776955305116708202201290162845314267138683035349761201839075624394328194759475248161431132328818820213748265318663572284499595401464742382015356022390374076481215418148889729635502071537778042300512173597481858420181932607718483024203470341018681549106629111675824994314826095887541875282678980606521001676331185025473053086656728460398279541454129507907474768101941210256045765887125592231475421505122400627862133423299620674112033137021951949308225936911752795207258664338793911656451861224826862111265103780759896042808107631776915802818087970541277763631854755172642922159194154958816546564392846)
            else
              (6216226374068841619435764839785380618096000646960068296031709931473932898310067243884786968364052981129194890331115967809957817568915968080024446197269510858792285239155936426106785427627943433018619910372356804626723815727611275445859703048223009704733433143895250876461640668058061558297936424995594337472574077198477771203531084850051564880207267287804761669197637343470722750811785295345254294066842982105410918969045986638025581190151576288531751233677882556416, 54450976660275981707676662184835869892108525326633404839710413075562424570624542428099082123798257085664188157118855064833985102813704497405609501632886558901388051058291141701976584621890360389582892510298683523675673504127190898667409526740775154054167520866556635501007456853194303721696967942638890442386468936394253370358442491923115739583615217612426944601088314224855067285460666219341795061725228811990448721354410586539027482595615816475826195129855252086215249844256449090213630748578871768477661949851637103571999497063849516353071133975097875485559605846780577199387591823612007579676469150702284706069725869278944672174504411642829599811061754704399490191200745013940555446750773840294554296391902146456184413005165945708316465938964570626132909131570728010607748574825158599316240548872401410965075209586165267220343881638757581413760909122115891956664893655256381334672357709507702454489813829283723044076229214910616585152610519084071911655032603381480452511448452662948686482249097985909101766829778763776919440612818415882787585631069400066485595208384808385332572121863876291876278710248834440653695663010751915923236934264019669879235193061859275489407917060168407554245821148641975281919610691593850291972376704946968250877678791651579886513141495314790442778108109318375210080092428875776007746594450202749879153041865787859978079719983395892649375108883688012513216978211918689168590312009504038770987455509124810298183985303181320737803958546321942289730094382575396019582361268600252214699913214706125564286719059283157313225134381235828813733855806678995890999703706737421593674638490594976632955268174766169242550170336334996056187711200901472978247825223553516044492571199241180584547195698555700570399083465193111659818340353797099966502809919340246346069679499151552206703387598755012418956066512218745486843018125487309003354691309279670927126679517028382683539160993607063912679188618024263603282015858360562038911367612076261017365483946386107780447931337096123277501484355683382232129801348410038441295895860851619725127633989547612746606172038121071321679187153261788296424928003756751679958396775460385032770147928059880745543985378940987962976677073348371900396291121852438987767237169520572269263092194386602011027850009055484524301913287368027452500646554302368947406156224213399892959588078387187037200664247156030405919553449574223675778502634676333325031140632698536855330671866230100571999004987166068398753169963424342868699838704129246482514967196855282672912328338857800390999422501605727024619449765040471489008495045383778603781198105633401678367271089836434238209616563116382380492041187743995346374806696021033968699181891769412378962189753825279484538014193442950838619192069664013988846459963020015222986980517645315232763026017368029238369887426138834068474875349774694323586544871831654628081491769286066373120292733504180215057833185843823141043624267380366775687699154426620812983828174656165137616078611872231577004020824927438690611085449675490474583688828548875177476489065992810258101075283488971554965079978921622985135382723942489823659538537415250985589069402372881951851391365584891977839341608337535857443018042843904068570095252081268770286051320815956084418165123567454907308878563274782866223845287032628819232457563114623665508538782415386914401947962422175188199360805083370371113934324482263677660782198183500656060222356787440203878886898611104365970452241919722400188138327720211758677373757076782088468587908680759833735266933375278666865481964409227376520510276570879759579916730281621970746360582626249395568266980865737758245086093782224184789492847902471701905942676537494736751223777741754303852293377585500508957652061779619638270120706107503618687773672048099565321815697223069007942795760800587185488690108423604934690829851983656821805333017888356799727741791446306638892480977289446928818265449445800341779270922490627416629118062911506751981022241761806485950386898786335810121583234635949798152359239167320066858976030412356825932754894580933795575878222006540547538563033519688620542740143703168915608334981097844201087822325635063524763910028392461770916873851024767543129849726470649331132550482121706635224483387063832691009865148449617668102729135636224473752797389542425922629602817817980755428870681852143618911567738553948626510097929335167211539479714256642912224802527008753612817151836416831198530279756575397387080777093364875392721336924585208307602445230150406788106809760497233857921355346006597267838637753483561870799906473389377627779798216363128731390196996680429937749498488211381245134912708260469740036213706149349693635924981896919784120038193141484589401681319037945787303634543008407728802654975015969488999309410998552718356149997699762979833094499085740988098788182554100534283063501489127871694543791653067692433982137367461807112675729959761190109096599022524464395969885438848600346172603489473713413831388406074103282425714007268340878801164902568731592063953094005932274004881847092619875585323076197269122118916363580092052993596880580429089479268342296174866254377041769553944861372418460793091926849727445129077723758595964125566048402856908278831917801988512391850265282746406505446919886492821416266471981991973871491913485662033447627823816502221369817025604578515909701813709248768888153232081693854790126408648811090089095344693786880129641582851940249041730714524865187606627322248718625777308998931686280274733667112524436334813620556552843907848553865603811237676597337845789758123790030705492040725363321629365526991313632310747665179611977988310800540096518481851136199259897688234287875424806328426409272384533972270648947023422698890862005264843655930499733647108355837650091978810774435130624425074538561983891859967547765697347874786583414290823071543237933706102577941158148692524256592578063158454858853337754525161431800929686010001094082694316045737246321543568940664200787840217411350998236983951249866876329390063134847908817426938556371747018899810411675107924590697264557574252319698610518216099856886092435361554056066384496548201262221761423011164588911502272796331037372194023733125343915266139786551160342515927475438558179381511383599114421698399756632905443264280883007080431205648936670469060203385687098372563389475793278870873121209893365306958303388333236528399784269847427191043940320884606805311756266830234765097072573939346772947951423046029480140750011147613434514637279358073568137190996858699286548799911925143618197362451830480627738928759218759430056562384858535628083671871270169483797598909947328611087103664019368320623798420577083252783200030825392024863743401621008843893381414289911221781060595291875781029455881047005758240022581579764278849794078422626888516779456320546780732679359601837234290478735350579900808083659862536331709228896402659599066545284436480899582968377058536126704205275506950882483241610326)
        else
          if y<44 then
            if y<43 then
              (671628456834817982916088754947498043338611106341431622773986884758048633862160546521069571730355739044653103836129065726487833859722767202578749326827301792477487070663618044342182420716291956197787313575281711759036878742725061101092819600052316738718892587353069554119190967115722353617794764981388183291054395026988995454114590987498053680065629794730304728552415119360479720395128956095398968631274405054512919720541136509687700202182966778673233920, 7943075757401829668029733780197316063601426489294460945994657152311916078959900528196525722725823175801394475090153394658895654985135240395552433939386163004403736261992700439304723038430411708228854680805790679919742708066622101766494557234354448754953927442033268391210506785038497924003543021320455998057953176174718747043078995808871762158280838949873162223343504235140912902135976327884111489761730683093652659911496454596206420220130616172822395475140400599253496024320874367630176414410046411400844021629781821804315524376593629693321551521711408511358016318295661583220808238861048918232129336166144979445300836179880620869204733293640489283309128046105937004835621611636742810420966919632574612597163905099629153279748264082132555528361405730436671178151862770928676177175431056932641036263493613134457191017968960033282152806574808352162589025404670854650968837977297758020930808209002963683638380102973107858739175854746339215732352456756915019323259570690059897171883676813405318776075255449435954969569390205767533944789372745859685283843746954905244575738540374993036871057646092727473152783687749860414716749141814324319285593646650697876706027028606935315488112679048690945288756349139339275067321268630335495810567891191460318920161892433999850886149001274282862856362512172441842535944272705150886927677769239692639157723454613578339021713049499442256249115085399801470530703951302194318851190631936435131659128115351744822029705282625722564371743287432487744404832763544157438112875249633614029651175873911527808245507585196006206471986367039137963334313307830995835987023637110718691956607834568926495102586119299058525551865691505720339769100983644851071783558586688511963480280496378561164490939136587863767761923141635391426815168827999816514079426597430073865324917680091405600454257597524396696682311757653655418346985596619347380569508451621372541220564705869577514258639385472053770853638137180230129266559309490438071415089084294599569802928235917785131007829164398981472565143722806357301978176383880686733954522607167805267569000245008053044184967266420695818675219298251892856373527998087257282968419448147544245964979940317571583008513232243269088936667380943312653884642011532315384505166421231480034662242424093600516582176669201563172958007169295065903386996615364308508035147432112089067675723168273996324389524343357493181865604747386889016631488388792083948093477770209584114435963510801624205466556768780352922900776304252375809378753902379914719652468198532383897859353076413564099874250780605858730337659951371804489393525413280237292412366851106586389444822295712743012741994269656602157130393464012760393311735274865114807824614233776183585018311479996418148460390288381483042572874429584698642669000995619450506336936245656869615011378224048646000451750922884397124145356085139537683287031728939851640439141911705700532524328941889554190250746375873020683037949021017984508051683288298634839769605588677288258346595011472802761001861773800634281482238224927330012296436409962993579432577742443612949020187506406659587158803055407701399274542058893539975875433086158193186976128903233796586996190338519928046231595222851445554894680665866487260658488056195657982888256538748914092364256691479013589378502606148490661008156637678503915411271243783871624650562065296190036615014061036281527635445509134870686837609160861875964188756243618660240739400728374321726866492165901739646558284097464930361932075414742357108368825835155715169551472194139408349154903333830921358041953715731740883296749677885686313291815902716161786252443037100917550340581009061182464889639366546706367367103093929007784060815544661560889046929681596291890280749402578882868887015526797837108998442629246937446980744885638295041730328346383872307710630009388433762887964920182528874308735121579892459711020018192865391014832869521711433959581476154189181392584865646145982881210830068685289266790202078141694280126819038015354960894269545123234097417506289349065237367128528691931455741965283312458458730723993456470510473471950076150892497091630711887577974829205702135996461071653105350024181499402061906027763317319482648490231707704388763200086789338337904042267719921901937840251535576488753191401835158366158964584270958741147900974349168879842362047782078694401153561080789702384467269941717024294743790135499136136940404004386178351741235646549755227204497870770448536344165248016613043334694461990684285088541802109265402581168342637984772085811564190336779489391613541298968202336024118196485008254857021218665265302358711437013970185240860385957828675666061050252223839395376270494978535388992793149668172152790446749191102555412708672306445733348607114171765480832782214574456112691516785952013623553817161680174658720652112270557759125428603205440336164279673224322770513202469272800938821252894743793424802088949564933233617605517864921476527177866675441926541332819935709401781224937666980540455515274382480599446068002809933474528086216451683145865023644742500284019345535264376384103803103311892698283210927108031201576873099997098166204092622084193501022601209271666444835503146788884800137253364116090820688614401179604694581839534467896201195627038080773245486069157153730814496588580481923184297200239359933044872459355540184512402868075505640356800788135972315594766604358902443036088546600683111231873713420808870864652336851590112504371077040418095545318298370521438537924374701049936892317401792238005452605598818567637118494354834548757335553727512169330446639680242637028422981787746278461632678367307783637121708578673999569626125149959364217714494630069381053678087935062435544207310838556684219186618706569938352605792832901700927663395877951649248975681041750721882586009129642134948973944915169602990761482832559740330854599272801285218261158856917752550033807371607717450923218827920235300469550649293579136653565907285553761858891486193191719473169201442844456345113434229043316464465073949022362907695331994246437605480018553002347357611392236066713311862505470668312318376748938921996672310351407183444520710702152190034006925369100907807715176895922612775573636971632473276726622862471381883438682592369416138096034512126774585784590075089506368468117899058474185761023537796169657777615806991020854822508689909905977037920075606261787086669029442550011636514040018769842308411187438564365664582066134151818750061498671842903071268418956829492969386909785867681747923810559848705496714765242346483034246156966512463426282050312678466538409640428084213074534676766743185658488835880154758491860424447572278849720399185926110393698210611862308197966982011928232603458784154344059505865976527054957258037494437865242475754514272239)
            else
              (80342842782102127797637401290976210736421588205414779640764758365956468807957511003747480996897047512911280962063276542937074886056407879915380777960823719221784408323558426524796997682805714550401467731060602500063430256887113577342570934997763905303278690452757995976982459891559401633840158850737103364410861594721446521482186771486885550207868030952035566934799995518577014790144793318974820154872532233102082629166416400826634244718592, 46637050381492789013659311400217670768275471676860364090290795125533397438117225853417705654900535047201027592382145250037098007883770469522612359586089319533651519217984316430947259104841885615516137505889434686997325229567523139859820611468880606791645688175965615994446564258589481215675013546493509388141716051490010777902423922673206016002892125290393206200643319751983468684480764360359697577744115151897684404313833422008421951130700230247051496799634686929978622649409510597280826301574592583563107885105272150713069597475111979065207214649990945111679780332007832960712422615333753973448133089275107112983124852896597729287189753305342797954764826857198625887589823458721810202720077059167992718375487528893161816824539020948349874213581532503789813495212085827555508060324747271206968879540782233630651460081582525704984854366864796267830011435149602852464993816720400978558719723761347791614369193650658183189522505313129270456247827693244897956019609750148574206358787725797609844303737011989910273186439890444001943243524746605475116279426027083347592145959806098569462089764141130375765412161180776564246211866447651867484937628781051518916118910867030998901590312235542946321384671207315185965151548603360717228948146854094979401019423271849182955802600098488764271970053633853705179695485365441119984020819852608912569759274122235764725081393897464348831883604961050747251717362154087098191032048741351154324976767520386349618322166149588724932801719523324048950203472037864012216036543427966504716350030196691934841404124441444382915982423783923166450670433149696310542101857645716012122695059395489582055154068072029065192514571120654419630535642563644376844024594086162468365598101876957423235966970951608656930438856833416062542289634979052366987000205359218589830916351472858935342618872217361082618337147933232428421869153361951256987362584823574894108171895984662273795266205980464051368969857402079742844914946556725211470654274055687187466962748912881316034640950935571594046779863833557457073100662205300262376798430372764078298055950145616643463504579912345626180740192238131493506041526078054497643673120893921614062367478797305889701849180168536521090956019162826566741075542715997669773474209463110960895112626051508127363212202716509149696607739720099221109353649341319541500493525306874710896470722812949797391719397235875670080483602881314762444992573429442612367085502092479190421139925561399584818516393587414210187096816051476649914595770157989448565459098991777554604928368202638186200770253462187962356519389661647806519789719614748859240720429774276270250166097050183116190387959303159019983996896870807069472739477990091267648575343062481814347136323225538866483628906372196820515849374698354149304392228936451150566954520721945796739526563334146220341098667212335118255931189550464421175859072121654120794301492476144533812245443484241993593030326571661400793045304395350560821282104082829679840499235014696278979789592241779797937529829768984664340230248542597621913046455515659011538441546718030648342891627787276771256958625383112822276105397863676918181256169324595721591368236177384987508458550211180486632429624701519116720960052248243687120211283639049341195521944059974633443185101329656270436684489944256736195079668659632965368906419065938095546024576493002056897378530549664712138973448464291501625487291206013735459136901390745707612585360642888830885764042950614789106553716454221554650693544795190830852851749688844671767418578014867501429046629720341350246566847897967832293675873408779406466889382229974569079601062832006523999270105879390376570355053167456640287063400658890092552135051061907362614952403809162105240667740131665546266333971148702073319344934299800057471549554838731970210853279910491716733721771526418349594863120383516554013373635703262298202571868779408846183047357295356832842069327225572142781529577242845499892844573684691908986316050361782674255260919434629182906632506819499594136139872070053665614834163027795688953593458822146868621496591830961775189266708542113326313653584729019330985399436629201181978842148583823753558840887751464311456641162516068434477670429562009812849909755619063404114770261599626883188373362253170480261963482524074072204208917338526780147667282814559940189209130077540065408622367426588553240900272800487158902660685844028364972784083740011619944886012351868434080116003954100420854077710138860409001281939621582966160592008735940397742695154040487132465513255366985835785146575021024514755000714387318260173070062519173202929612205257226255022216087046280496300079493025771247980306479420932755851239069355509288463092683223348711677273037523679640388154152052719675065974122350291055852840129000392175050627885313267091698795746166967413737511989171581600484088104583530884455898446395360291425274585963921527493394944942370870420370980343592353990110339347837160324187839118067398564073092849418465704953790926445414902563123331196795456877036879676732126977243568722867631794972427300674368021076035746566395240718306233315157092265899978069290522734418923080724449628929460290701109203392846519879852797582066476986193392709592127859371209900316761382146273454556428714925205614309122275710978182038810033200801959797202552077799496587973772848823186397163598003888484047862089446102569776712392051392750860331819530363442112142873948312010045654419797870873944721995516351040293014662749778233264556037362047468142444323072942532715394692029096518165651358410860631709771310346257572401246551454125680551817418192656557621675676590962813434115521187852090476842835249760692195480423526282593942568948544606717318927287862557840133977730532598310771652562274980453783760048462723137190771497710363055418107805675738453615581978721277670491838025976996835852356663602765062817600145810149420489862973060180700632027322458655668517184577030852672243782135904093758388519730723437109573168874116183999584372238016538872760598136316598190009563564279761740411203843763536264559143019349861617801706268272972841756672236304205210911484057335421499818477237002911247024314940974795732916963044243408356389037630383567744975970223187982371586217249048118826064119891160530540583475974847738107355860782030713097608931315347361276039806621932530533196230360994482827194797476336331716)
          else
            if y<45 then
              (8680593913096596703330419703848232419838279759566291494431392141009001772842013806716540981826707265045039232552459974622326809209036232968216966116569880204622890815097489913946330573612979130004993386573572957103272534153754797198034601756447893286873342511321649406118441493903104818643783267766177921042769309240715922291534419511009613604668954063240999998237284558842110074419773897364432561672181993147754249550270562304, 182663085751499384000092478373380256926685901883746822996188170844486942611837741856744822436376925095999764602863218405439264743355897660978874410769237541575332058652532633740358319636524809385438312564334755431493921097100524330251600342707987176559931286972704038424112569430638426688435169957287838896847702094622821744920153705454011984713684024387390724830288635076607850111730771486986974737698573938206410842191318431810127120336672193913903120010740377011145207581238088410365608825000565379955941059469558658101028731884205858778533032622013526462313244328893509591951473271921935152273784933853932401625277215618521959901879289630587514475288542171987561797374714756549736878798517051776359170062461638844790901798034738322253374378744630908000640250415678376661314169481744770314658932373261728020018086049344007588330135652153556004908857893231934582333251353063729887874024187983483409051818539249773398918393226689401386587517237571415704906436247271828185273111812566617324577401676544230563042256018136833074057676408210689029638685283316357719511222924781119370181958492634915457939890834297512499919990270614464078463590416247287238212587705603534918744748255996147310766817598108668802972353367877291275230696025735451339579317533479131755907720059798069893402632831379534968728815471751559258129566457908496486482317780524377148920607734009023903278783593451732237058078599561714233517199216739970037115621561959532407104778383672167317381422852482296879154097939016607545756216605881030288402415776291037321111889900702050766956722367553196829881082920054472797436472265068945258627003032869590176319222183219466012214598610072934234641801246345782463259828154163187922002747252026893746952434273181737439967555744658414451714095720482300377329102860157888846242390954234827792699194605524505265102007092825449900421507614998084542313960415674462536151915372623687448238984944130543391012143068671297726900731380725224587570675888254028773293596308690984674628232141859099267812476275761287763253836798924065858348385835698186821551586593840314953754156639558495437082465851709549251541444002838601917103945178881285977096597686556770628400091210086374930825962615211926034117133040694788362715717018172036913848968575877970378240113018466157284795197702740281705155084987405425911556021180531015573413404539407980500032216881983576135336401583781885978916698245865487881212613061513078267267747096366220644502768695177779103934327635678332244905101024183878602211548059352832006336419000607014993189381351418807523306879469095420327708982818911421691192921762037254508094351498090686726446646444975889006040413149575146485046886602227568110403873995069693842415090492179769003256347178160358563763421274639824878213768459154897415838921886832552306836494924010722526451452572206246142615911860297377355928124636623323451879310655555073869286870949221887489754468789492465025419530982256470317856567070496540438017851063728028723000205554437475664079185884029705415428133877760028745317137564413946521940724966413342366495987617015023290761394429643830617745709269008071444460239523214043132926620612010858833254381197220792672258169496372877439372774389051767612181068698631299617734698993354894687576919323350963974042697097307866826062119509768974756232714324980005974691440575873051987486689213511424287907819578461829078390973309869631527805627273040811601930700087138630671854524059948665532672755311431005099384995468313042570910328281614537592207755633985328341929275555425642434904366004560940198266450206370841541918657257895848907135129857140342002434794694436602384342090671380878062065143045768700420104460398702001142509505621279689437309301747456175170968724540243194514105601080087694316843249829909532038387095601559206368652780667576462776319954974509645729860741807262820754366146560404118383941327828540565758237107135468630378400162766063807783710031620289252226882043402552193432941620245698105753689990143185874333235621875963326474145352420948172660652834519721314984748244866122065895833273044188080277007737815355224804475382989681088281700314084660984949704970580206251479128667764112417322883568602291799303050844071763789782220746367762078956142558858720235685584490212228966916180192697825191916423290924913865267216965099443768543713343144472279134305566644693601930137050438993005597995129136876378607079056402248380429249409078556933951824166650727579401375411983973053482351760177686397526573442689213399145259026108880194376056776322611097375990086437105336894477484128722460743444936693616328646739026619400455835414515152102156591484920407399440072691741838163794581168385578636012128009823201215658605233649937237633934904845008421321019130826104155930760194618514106057149370690496180187825275604245911243609721666840822738280802463468996473148461448597136192082109683120796392496826300933555701841550911265384493818044722705651887227955393489772654628002820164638107991131868094546263146329069974139994895543528090406327476946000746541458303459571610802583970944362119184124815030390195561217443301713343673911604660006436310592958200564960493979762885452453990075664534446776209659180085172632841224553085753700468498365666076197176791883808816631635268263404255336474247855500911094670531406211786435287770793088005788882786902232387981031193387018793851926748021584780225902535807964021042268866985264539408441724667107803364530258958309424725748052877162874537778074354449621394006487652264023085813219650262318435273757483422947002800156864640122933410147100440329729330690941072912225052894890942566577394110493312849636588453598973086937961091107566307034628463448570392242329893510942334302077595903986936282907681517042639386640811401355527731367109960870915384209465210231988357258452812503082621793248064902646234207348421974292915977982577479230460863472868472322111670735241400450912015911908807663951603048260953853892486079216614524497450341810626622747465372621237094164634995210152677814150747855531351566311677030226651387328725809807114285810086296573741592)
            else
              if y<46 then
                (1038004267028314356499735080350477134224012723058920294318422186540982690019632187400548840658343451822883169645065183850208755371995189243142544342451967331399295004775916548548931346417549286736085555646901381738804544234839212806807664201727140705304085913298050599835662291801141554466884361111729720857909194658006024193144402147897583051709415521934105038249976901608263574210869225245005836257380011692785664, 68146002721762367008081058160148718787283250162435139444504806854630677960169014484379773017051189366507791324244692298730955746876952751054998265668434663738472384893587448516228998434545441596981897356556819564349490939283233144522067559392431401275579544489342252795960277990946003395840888978987845418444874290881469685023033485208396460011355094237273439498169587630200916317604520614064760508085230795079042892713164264930284450935027640023935195294605682914161129847487671153537728161742653155895390734914518764770678989622247979803739947312118995720332797349487843282050206690817557287652787968658532355764930046888633265080214308650653826100828851898134503765109608266754106086972977276199097130928710199095028998651358336561596975635435315960472271579790864234661788329645669504717492513911065486026680664437929475113343405190125565326334128886357023765521083094429528953488720370687384478213862912868534156225960000851082865021196934894512221160431470441384290473495085432803488632973460017376833750024438320576191017254367628831927748716054090956935704108707938815443490994953563669196548187074615173743041209408592486712142059686850855227021858782776279785833235939485831123808103127226590252668091149781641246716592252343559134847250501780195963017249614091181979530841854482976858992516723407016674504673654657194705729979963483844750800522450504390199494262642676896160770917250405432158951946365295448739723562609539460356395968421166769543485702364484105418584358993383822187065626368652053761938770154315295654215131912175270389303024861866211515564788005561528386647573381132162205415784050901560819150246000471625613396643717377168238002253936988973146066620868676835152088129390297383730531754509449429422642320050277202026514539281342884623306316351014891228602401613238102378048991326625691409434039890052458415380792440257133351932417331373588165263033683173404264913637025845548025031164938378639097255142902468657380646255915472506059598026659083163031188811210260421602760932033362899551153642829291429590840426933062082468634793334847912414875138566666212603549939622576977606267740872552608653495881868734393903857446809487206158242066228355950854020047680172607045064350846918770921085835081552236804954626985678542528772809420765951685218614894917219640386193469595887836068724499207622896610596318501694939510533959579484994465193942664508871247551858257042215244728156618682810560105816933138077980352717257583205378124559930633737373309575664519912623014486144542864782065944926646679697953198164886056942711278413815857767160077052001280420161226921059189827758952526284086094350603921470726931377930751481102100514996342814550553346507552835883935851478123232075456530315885709986601215474067181402844533552555153290111825869800788584106770099458730037435183094811919950472737804124760447096967584127635108657254172538600447217178595703100878962792719917507861777939678344284370114648343550028607390868354306654351013937991185384074399550788976079071738137831105025954009536072013446351565104995930361181331320779217472579758377794884110095334860407555265548313235539845312811605617443050785461702006328768362229677343926242595100686027658005746534257089624831754737256370373537174003865014132224329387590222246274424986083168708635310967884217969441430656710568436184697169589286179744180303105037113881002356095414279326916601507580343708861857027106868373652527011325903068624773887502994614977691677027756876093557259230828686169024776515728114173387305139971534924483134679490277903414386062611255334897758325732818910510047193027581538194166211270283426242956153284753097662494231720691360906839174176584312184300805959402651938932862375072921260373461821993299031430706061336991312592582344033372119103862233216771143624439706756674815419278945568258727832710619386586616486334128696426358226362499051434615611462111316648805249350903617337920659755191657767879582233478914225143006457761957122060638817015983346303694048851830107737119477831857235134249152015311733132441321239198505026567866493135374057483741057726899461811165423437575194067668379958423101106771579478298560097405155515188899316267185271069904601054053634242321917464147328243167234819798742269575457884627327564082453197845700501777066197725605920199037102169891637050427697180325874944229240391474494935788843260079604241741355318350437196527332942581813195292595661711028645939054184218666498028092638908039093747259171381904073231913944408398725958553749228060086179981832184259901055334953447731215587064479168257658099976162798868578548969124047988723546877640416337267227101378403944964660258692430523209236970090393399219475831530619304582886355733712069886699661880430524795344677249735942881537035769338971171550491716527477233666566055913518200577164934233056437241520169900938892431991543735926152685254251087375869530265560090768501748893882583336622741930338927674752556816679096518870108314848870236346808934927297488304168724664104187719457857229107128846414085153818734284462898915681355472263879280482036521878561790150620302906634601041211352606255364405187848564679729154026369378473469224188035371102820357650488223305963385431813183933233660937992094511997896284674996866225321028026408790123828140529317814597497612616432254669753289848655222773118976223880023538590126193215255303252768992690405019753273176556590287803327582489882500710289712601637260800568276349835482536001933565897021748690490117581118467537806558305531625423092876935786802539835794444546299999907997993877062327595665922634627181577003786248742119755942151949666714160281925974973740106505094307705543004554557198735124442224167615599576827879515166008617)
              else
                (118007425443491347080517896698051561336381923038576287451209451263095807173298490175513884644219013857071010322164897915705238488086475275491967973070663209727280502513086942547827387624138756787702913345412776674562239746476700496411498660517748523226044540486769518773368086112427173410868986914621095173734999109710294887579569512212195616503148965258351760090123876656676685001599930643156088782848, 699690000220635184489817949652937717561629387593376988731672066595668229509888139043741359874789074757439009264081816536252941581046272870409547401370922665360551239295289685772172165047667515189627454805945611914609164215940555617359862566590950209167975895426595273216559240800198608983238904868407230117451341522154639717387038721057187541635687551452126298485633169144053193647202864986030390934678694041028375484701395458892533394551831829264015893578326912349243279196011507204031283911961688522897137238059384318940577916040483917077009010540972205108047790564751126875928780171089690598299145017715367718624770530010846374926950832399645536514476833129264530443977913176817390456252418225467899288622691643266454286255041768008589329578211206424093849897237573435799295736777941309322550390609679276707680747129092901221972456894979029143653244871037930848764540166931968772606231445623727816486372405857469997315889899659243515440585389324058097632701463155458915288877001255358470926099983252047637299803394318223334418899718931508081927945357248395797018927125960487985488602133878511882717756624614317250878955107416313600712842710016406774483064957084100470612193740672017820690191134986408912268300788373613274908632861246423846009657059990043222185808355664832174474805820457678240969024198238774409386266732865825928574694102032663138260621003229421554339686677975690727818685984428508293436325440729522972483568005226043830132825230755684651011700250136907169869827492381103028846506719850079469949554723436314231208832332167059086361535359969819809417755125305843248174048550517081940830454919904992646460646098124706595039703232770946582804456574074592117120590046864217740929645374767647784184540287521079537024046231972408228428858149501320541557082721795523134452553791900979302422104486868872946654708938443253872825509708284538091285513992649145781128415932168884852622200965328681556107139852871012069932313890792835911127226476979700077418001367545322657283476421505738037323021160821631636893626059630788507411853830185216659280127447862656055795395690696521855050468404280125193510143090308671229065085229183003794556070241174721074524294848646761664406082347569550875894070950690320185765000483146006648990366529507572669090242553790563951337483030452388089908407575977884937088228806286750553166691563530367952432296198550816011547754467965879418222017798979247032476293531548532493720005336560060508673847799988367283475176391541112251027243715341474451207048659992218143136555230171726022343875874098823139850610223965574618443263298464681511092404717515126734211929155377365331257577374018837413108505656405172230134884420352600792829252546480640842988103334343091250000823353680580242209350506421188516188654216325625966565819172043514333412901387589738727274612702401624314249182046584886206086851496028937727102837149018655402530400427250415783965643334075694224293486676990762328323394369976625951425827083535144215743850357769603455483000906415031745339592974261849722955028553664723419948457875547959866788257191502442684253745645276620332340606303373596616757597822307922637682237075207039808306050319641301086184184461990653103530487172114790078037274576542506680950514711925204145152234026958788773008358924612193077590403570108099063620295093987563159449403563912029428915249351528428209359809313071076616596179665570643348987397888388482662202451967446548443827260030609740060956983086771654134560918122271711830897723664815231127381774827835649521469557570928613927964733628243771285032896071124138036308580722562024504581760931633905921848405461295509222869260501937152796470195719239215462134029892604032703526326916803843894180897786026925386374357865903731247974351414954053168314761394166308683686662708406941229433526942051709263756181514759661220557098266377497443368323786781496292304871975308390413462208001183360819877631963718280493806508423629440930781228835732657413261320711408470228617882484298848054061582840763420382548667536279118963981505184982489079898956980029552272987413740097129130170070014283700326802756144381399420486032325248575002154528570324791780467744089402544192784812272513551808415907977879969988231648221746791980749112165595981046553246842552556642903831767875526410016791478498091819945073012532000101581263439231100986933268996456739410526409864017495420072359339393885353926774168456547622307945292424488962012136571519350555119260121300542680057762672753438044175017492443688366340991244246614728416488905862842379234861407525037905469326415555400562893261948280461582230337913814760383125991950253474917508996782522764051546056136857057072374273305981907374982727204676857376540849244243993582060372754914295417934005633958335537545285919229703239416287321015882857590648432082510145774273910860194517567290660355270728377290080454355138481170452036303519771911988578631787867849040833164288734398858690766408371317556901880663703903163883567100570226441566987842000342873542633648239054853973737832447387955832199256860856508616769170660484898662890524704780803246594810762868257550188776717870843918367671152167176770754119442573884182349464363214907755672345309810663729976100133959636543335718893211902197354934600997803982501517143294708055797519942065620626510064899596608888460877510448275633358207410340269279810908669139332721612968609513495741809044502928295626533461518089109301441632482551649031207243608778423974723818297855230950565931129326396988200830164934386085676523465179384193438915629895874369574763862352469958)
      else
        if y<52 then
          if y<49 then
            if y<48 then
              (12083675384398106658424691535580097731737990569114126044464885910270200834239350150253295936621617606415447112082312652562792864329977171797060486395970458660915138638990920506061590340681298386718313745619353722413604696485265735856313332556251520548726791217418199232872914147811625220680081289055454770036296496017702346661204371003906356444352803496771649558342930613543194256659578880, 428475469645332698529784826242975869412498194253554704842737142165161247527910490113541473324307803951392076311044208963829376172491217762315189987311613549609737812659981810626741198205875277653774464689876105238833706560393645254992981757367910301247328281419965533170599039751012053320101419590130694866743406061525425566843398561138618468305542076730802890305405681526975842542830831603124141327456524067301820232185803453752692372960289429874757550261729544303703266288351990887863663045008999333341619078319574748976578961199702819947470454794360030026966766805394771160159920128452563863241072254812670828959114723676979092978517506328392443355320131838728319450291853770234597764480176474204175006981318688609374062935980916650928532384018591915008578438283612367577150299402979873054413953934309889698057042257654865326016761321793295375026570768058149851242771443837627348076468721193170429662078851242746454586679842977618090561735300632285089596538532616807471189678482237001218697076991524016732482151211185881158280823411752504445960421901495229684681196688301561279131880632021877807013283326094221155137235677624042018432201534368259266066548536997322925395901194685902228649627956470091150445393980765510419438952005433397188034336840687640620497745108867095391128124224114558872789069413113970431989684586081274456014612178890753936100575282525154689179252288493095732325331722666729623087516265278820076075427286959360382280167248942855280085610344989131990500481131246292550907003465358847770821595386163507389578495273903046061434967475977527137092858075580765190587254168385722805539979741712472348899075879024564392645484781590693207943564740645659849208743946020300958760971464467251691376302343155277537858804736236285528508614980174087823749489630105729159199074843539514447777633480455738704173545151546855280697509905312638695678752613533358927680604401094914497824373398060838236169059858798287894607180362816158130745371979854074145405860540809350650853084680598889126093739573803143993545877347791813445854444118219201653642154751230424189173513610187362874115948478468732001297572015189043017623324541755664955183910417113001799755198642322369562663444539803879099612375479721262016148106812698817120634199099572047381278309398151516842435717927889267309507238799100543992769397726810364289164131673860639937726231512944558118693703619349645972569478271536784448677010047744432025121564552327876637204945083263942892904905568743111414332267372207855062438013970765285805890724674296425295487719146189138279710590919243994467193512041960215502475341987460155275459815424714789367336570851252837020148030102107936741404665372511175325408406126591666309246232388080404047140488388114757821510979036217457047993509542886248951608514486393481623755936683957814753945064970229623097244269069853697023732320497511880967247914461666863572578666748701003412840121993227311477694101638612534478121896111986027431583435191203309791079831978873585109606654507250854234427002594846054489434732983303239993861356138854043476763232127249864643194325990210418934418787780538339737882654067520846878119748226153262513876303630004082189417296902228046274474407786017511970543936327426678180812769713343650246494217441529763611689410899626375915387395664647017476947035348025027279088110255778960905757148915617028122357756634004146503625271346147208972193136291155112528984947060591370097253191529001388265494452207978998125843191201521882046171167604052568401423396848375851024019679398173253879675953523662374219482300968921658029402092730019417738694483393741567281474599667091334555540165196182965187824637241480946601418367557279084897106949805901234903504919783452415980157654167248453493795196050435558468637782127840507269547638448703759350582481352304145890155883755519547975284264413473898153620257301354132579115305955455542116586291179469422053878560179479548769585858508321790697450173505033005307248736111115437103336327678495516326331178839788266548507062972346971515872193415772157807280566545098505867434420748143827841391488207181661192370432882949054930658559352493852129020596319676812249243582213859569493802187814033536056660330740734750777723585244760023028991651634396104367910684626010844865957635274767692564370307013211183126165932407186121152151994835290378466671876962264882685935242300045486141132897011510391125150536414193090720597315648313927488391616062703355548336237073410755796661930557661153302875497174520506835904757185568689367389304121369937258339142534414991971314254723116878654125072038500193106902211838080465444030850843790451009722584374592017317882775509415523182951672650006308890370723862312208548029181515511782737837634003431918616688444036399286126385736898719374108543102202111879193697057741602858911265290828065653685320480560859024173283910514875066363777955440372666519100956401872444257019835215154769599893017445491457662286548140737146695293425663120850741886791220556293316379732724237057074341296139505220250391900547331723044094581957163806658366064758107185327506936807927001932596124340989833529024922969564587003428)
            else
              (1449482551993875150907616431668289964524210247786119068781621789545265002823074887321273303132594490970537652097882734802969039622532219843364755978313671456345713281265635879802621159642217282709819943023605829053918776103404045781151104633320605818895910259884616854388987847493332552566647089401114821544984628510674958427438732833671218111508205092924418312343767860641792, 23103640035514164919045758049790092003262863896040566648844538828446835859033028260118590127639604848159707713252370887380900591557868970382511818976484706856292004177344071749374151399783648409548493179019629837889238858279308824580567131267295319346918772915649102171243808449522156601279408126964069620474850165518131432761516621605744780835082307493244175897578817686787339120829557272890239973844914143176766343523755156673735033422447351984824292619267797368790235064814475079595285651666836932472637200376593908560408463859202685148517100389984360007688794612975190968079054203100672439544343291523360818770404330394737837423741580871258317453125328661206228985404549861243994671425871260277203497022176931757565764705015877847692852207862692541181323231972984670008540020044865363539313036531131571169596121813039617931016307813905272435401383650676424654391468969753089494136968491309024186579858243931504113296098727766652847150027828805902701934353250804368104162765553567035638262674001668262820585170346289311033691883413256602455827794790099661578715097127797405563315822471574050810678542139139729723674428685004491266847572105292907807177493061834213834174208815689921627043732686798787385567436383357771697033213744258313284007504816187756543157878944172335120407871003508236222314497812363326682466915745172765056139841761183381507864125858072191991599416497951757198870909452661821534513885314731052420654379530896677841525772624014578548894327044108171340148811201326371693870542241581026116581289717018313092977925348038549415421153887642413318136510956761967932415428950892771618085560193564854378130216449523899165718459907016732114525804590769278252010159407655391053066409945533252698303127443294148687664343965628381599127475125418070430355642973290566601216793681272243372217983508754616211521845559212287131187455037340844261981119071807677273047874493466362812048651843525553553336079402029097681704214504303340484558176828830447035690020853421306530622961935713615616045677541287379945984235954711367778019495054673250692157623412045699896625962087100414611435849400349528403597632684990764067916462348986832747653522123162872528556325024487934879128543930519341529653787849987267082852664446171374698943719683941129508854933038698272651283535268972911095408442273764089209097720241940822687445258738116131192722820521546924314656549388267821519540087341717786762968371677912242799578741314288443837789358458268352710261169480506869522924614179571798863109774433532031272229684937396009907515094675958564136725898438585027954312360876783319370548333746216059529509870745117387197434782112656358212589969044625744554119568172803775983464424354309747580146124911333472757472981983381618601218276456511977395566809550101080349126973428582036229459480467565188958718743079835743805669857896573155461679763044700321399472083185840760480270828978574003380369167313100387879060785279423792043799220280867487794223142803032621393344933317452726267095015242325003830346841391984974585342689328438118479814870320307975389116877126191952626027522489201789213497651557612117336129246642194723798164626884532092777596086457369302696349620445613358509902573492113909961242201636907170617134886286243074771862190469458634707195241880810105801466716486663888116720798706467932504938317736379006884887890516025639668594631667553445122489034877233130090890639648611004935769488867682598191910724190423848312150588210259901782979060260555516439780497411801653886093629874499567739895971334294460543729077299580961367440973078817981585581931263684008746711932345467444394855567667420086482233452666959402519332892304706148984388942091671152730013982318247115286027809917292804256773124274271026129790111998562004128945867643001236504492535999868608987369654530596535729697759199746318094787237676572026979865982241403171246657200664229840297331794399707507256239536989687977712375778223548386245516625841102579140269763325155294330760282354490371770354020439102340703195324741195587821197853638494758878349364748226128450812340224311308871088401508067990319965359261620261067829839846680134100285123140908267122106573638462256006975160178632641197395334520089584460507829592503760928689476076700391597863523785552849655267137961628624698909692811783518676606661126955372618504578786745451158826969746891086559853904313391239692955208385395874522562050433426354082130408931038867023046032661161616373205353156324236649461700864076012617192936118646166525006236552629549156379523802297005089581080686124685939376638591167530202417084384602243266418262200655084481600035607334653754231756506380580494460894419077112949498967073763213641508981405711206157566800651168217317935264382898057604105102682768660383516448748889318394996115834338263846453718648485677130153713426738265966398920692197129513388747851067070856055996462626874949545696055875801712934275942719144919502907478912108091459274096283486126781179729244267871996146932402700900632807277611030)
          else
            if y<50 then
              (156110604638415106510755173927106640390128452710100457194403107478466830673465079882751885929016370057232848077610840220529936312103392285784572147127065847134593523124999913221450956631031439065561346952631095950720750660385908132879713810562067099299139981700852906623263285664527245711251405509004862617637994654224326836656279346247276310074026368488348712960, 99054487866552890406127493521844801185895209608956780243516364516512903669665183248798221185433790487351568420800146754200265605656542885004141366976368019655964637525575882322315905957076918410816657820654603274337800554561104400338045022934239305857592139943031964004619610991789033979847844303028601016735834808775891516502553508359792702697655050420272882062437390322924016925557154498869512431649839667534566376077320174624872348170805520083531959065026679328924379436566836839572257073944124646922849526986837156689420173913292798456598399261690211331117307112639266424826572746377839400090860075554336487562250550501722549235022748495882791069393507471155319491629918615684395536224285149874927768285855322624771656429386482269431037454737188680398524649016211429510896719894538252798690673562981173721154001172237436333874737181121600002525448477302873022674792851214511311943611018241440914912803892206521961193720513503820199237380591695305480349584054954263350835748140047959216027525185561410414832938833043663446203284806729985535568160051174148511136782752608488989081562528130278310958025105417253336137282242788867065596439918352376822243618938459954377906998780300310373291841355425820495511658648094665588237118201821325622391363062564178134539008065608793897664681908567994987514393956976936988895933584815320897437195997190643338315037536032165330431273400225974429443866397617137062714083489591341918648054030612859659037192013362398501909291839033178644011807867696176174981230418048308081379115778328933452365543475617864416606101678628707961036453412759863605529214200208011009703409786774630010142531151110231737534473020748689594000126910125129241634814316157494042854624699071890718662250359350782624860062174021940306489128669945889267554424803798275770382695500347651472153177277613897869086750002651029704766529250237192155450766064316699310888065099939001536639977641455779158794767778718533470428725897753748938561368742706266807868621244095629922386170830584897194659766922189062177054643277146758165965670849210477398229758533739138827296971888833414581038886920350247955195652208591790808158846308600458362077455014852103017395518505317173496833016238074317548424718034876202925442860989849768630770513126071337311651237725098817392483909724244323859423414724978608470549957936433565837467098567244513171393229591780327705384306489842936388724235315529615746755236914774797897436519203140783606970584989937630433530760018750547144981828157046321997769449877207880366872698155294477829637787682946161549545520370495690534828105818466577160319325298905256136391000188462574437387094552477310258485953352387847521121422702801877320216325974353703695381524278710061527303953292736834330003957316806922012075696266295076294731789609331828619658398165294337330842526854849319957683943177351597554291959019380569187803429679770358930459750830325232768858662689420449686102905232075170072042091110626083964219072142787155411693181968930275278135120507076693765993566912996457169683573166764842168397742484229465093381346903743886774849079456297877805889535071131289443433051987234364818196955272095043961338570446629868045863835616552322819827357753390885950207830867972564373376378927103779953866788626580629215596408269245304605978928438732368821519160609531618531224107796613213043177320536296344078296964483400020549387366710183061663100588024077608269357491629598622436192984472055962677992647289376975927065436715309399987402921955185638493798507596455077420582994241346364608893049916947561018023597361797603215852804757143709219445346624819793598630192656335107277143599916657176655245290914712448548324522150137842886888975179794162662275957552754622700449903955786968749007930123242261671731843186687304871372340029198340400687490737205926575433664912642196860306690095559979011251723156182004679762956361530674947151167015522391088179476980456847736744397618510966655974817186970241885768943012264761807831672294650314526274535755395170012945066207065748102607150314688525616618549578560247715516539058921989618164824543097218453278072727092473788054072448086805449065484336533114700680911998978537179739356156591309636215211962975831600856903446754262524095779282721190962781345488793994473304827643622073825136911057897159045485123341024252452817276144909910074448772426094136780276765035059375330274746478044423311162922254327485004951448521335878389332258015030417376403176945708922119627693874878112349244597294520634378368270188060319722175899660171530188953751998681190757184959092917993202386806278936988072878505609817649012572888599108471051156701970351)
            else
              if y<51 then
                (18726479614009210873689962742593324987629852440999038291473858957137258054379339314611727089346023917158649759270373421919122285689182651340650117379793805673337917178453481276178797093521874414643098811860282366910357714609132656395076516351427972526888005295252504738649124421071042230604362202104996460021310337188020072153634895978488404282048512, 1097508912787183268576914025050344353123894008277238927696791458042653798127569721741796106855471751920223783875073756720427420135993205696709870984952822880264828017952939185246815421823476462878976170624842697785114961226812385740685868528646821861566792222588074662784518795581233158546129274461604291128106200438083422831414761417348376010917922903557727203957469819963824853989623221309246455926592502349161529472678678792638120693827234387811920752593397517561555840263315512357941024030638243106988572353674098901480108562034437401226835693962795265282278134297725368129700779692016935642514732215335596174805330960312411209613866901543573654230930966647810116105397351279034849342219851694451866909706423907551505462004450443572051288296875908405515607849487143882871583515521991777414574220713885916443437770891755386130433771200511514897679502304272268305653430734755863774544341100740198496936669410334517458839218493450737931304670136135463991351934979843407455980370477017128883606996693435025785527481664785516053341093342380779348789162390308289820976965949982968404030834321968827816383878085272401800382207199585680441621078298553068725894564061965762715980459858488001638262894851162494595913007792020333530119206453271612495664187374207255995406934119245277065627077832434179343207499367254577401589336400142650632048920333787004780360295570112468514080060461413930928063535729910572603934728491439761270051117303359993535833792236132788191186135027322901133337006422987450583991698503920023357673889897030171792297688702565989027116470356551853833919510960010982437504734663338721736576988299090471155345896224737515556264536582590622659529161709794349292602065732207781913503866308876643806228730071120648764111338693109016313924230804843209307199365232588017487715906061104998996572700314516747542355758675868577010577846709217697655819922453551483581666974566894879676770245291427735030132904519372358541912018496025520730640124403012469417084826922970085185304316635081829377110305439801181235270722285916743115132685182935541545791352868192255658207464520677884107881502097778732127999561997715808020594787574560085061685156568071570099700927569000705015372235468087005668512182628244988319418187128366372490353399355797469238507885235406469222337286884526162736027397401974323448582127098675193953861690713962863149712230309440873494170899516674214370317281713368044102968421488053691994752037253059571774688216977734255058971667435774791721646139921078196791503822874066829762206896430532848897233654929482874283088960850072103106634892356312149939679404617556517443815223308509072345656134815486523115298520439170795523635599578400409374639548416118407822813956883281292907428116162710939884388726426123124620687916760729383271510796719851856413190772859440011350657773890569077605373921405843333944378359299300152215714315935207981924274570844760383932726818286434699707720485381538865025800749977182391324205821249689256333278018879354079569857956293290783390868016074833302800259404972536341872097450809112475373392068978467595045075835371639024017161920159117740829816836207350540728951398663411616269794252129554103716931707314942708982855372818559174809511159853339315127307487796792115808122456969887907726409174449882157451668302391776038859990804271116119069603214047440991933105588606373259564477203286845741568526651419489237644067506111917108886986435642090358269795718154648839150805740587790269158979264090978072010507139519760545773659060572657945654889910804613781240135834804067355171746787094460632252248046706376534234308562827623249296641120405957964737888199137784344440651443864353058422777885760975242829638327555043828214736808010837629557999842114594755336728353289603380660078620332036083220007147291262362213821506488473670685437391856689301147268280532321414739425730674888588566055065375053750885323590010776516108369880184755064247155679948089958335981209332529008459467218800675576200733119063889159588046761128200914127676741456159189323705949391337253443793579222201059085328524061660207489214970745129977660375138837441647805622401676487922579482395002683619366980109986180132205708888924767944384172168785435272820216279684922581136075131552903566263959060330343338660430006325965247907484886091009103240899389979704448370833250004184636765837040270366262911019253130909236170056028167147563510540058591037167282977769977885979238151390026375722917069212954227)
              else
                (2017682380012353674499663280428263112639174659642311541203082680699524839628590648449477818237134358438552355792014155892017890762163984306113261607578486108267779108597548700901677202936445164984498995495663211913282649832567725775247668177639864608970970186970352120933312984664351058578064133097190103718981777125920946830937255444480, 27430067592669771569358331124313320972032903703198779750916355479472424095135673935480058931000720615287062333608405279719229843298856837246074219445809138053359748440815714145621949510508279597378346865142215529920248774333732090364039958521360365279601099042146637185290162778548339235964413793884175672418963229109451792188492799287902503303448167641170899133724529405840375645321395747753066830874289267232633641801222789375337860741115633715652737040778840468055249054548444137347280143589883954027050335840345148129654061053748826478232667719703185934853721292415052349730853935742497998679777495168520849736708585489680614844729432354215081656034866031762525339559982277821308153893275275036313260579165926651365748287592484243953119694806990644639901292197656441978221417917077571511177107121536110624061501007767275724659168411848598095779451846508020180032331928920337197345821702329447585481480832860690839378114996430157038761783561496932669745167479796418908544118177735274656608764944846512042369847832303298754120500918981883891234731478951017925322514809296652557713435473733716280426257182875445127858825500888752992997504351502249867494010332792607264226831161680067362460042465212948846649481684454443369052519305121901937629673464652756788898659366659242513730179685197171277446789142326769615515824617246682183012646452243643967957178532520141723909281123558130627347631228599287894440295800993673019256172795857570679197502223991006881215928196379307281891931474470923430404127317624498954730457809992730675764312694337894712743283019957841425357587257688953341011048239416018173177920403053057094086798492434304536925259271768446944309792961422424445043804391263481557704925010889457514049453169333948733514235919473697275817922660037517459000730157480436066456530851756673188415646692564323611689123692455893676623816031760657727823406477596811982322819754687945882425622555127049840508525003539969664853404699774397802771437179310141326291372937655983802652694458859745071093278387061272445042677763693591354324494469046901298178882877811180887465217986325353127846102906209565851725974224554450201527016177140179731574006298231704776548763945960279269075335560740381920492197459240542251629951793162353378945145707623516855927404215872311160531089168296359215368891231431188040170655191218883351189197780481958581217574656366083239336573545722009036492943550896883599167591065896251938199521459787280242181716525496210242049387242241959592387839215158068163595535332345118696794670379931148712843956799271612430939650421556727898679762089878236735656889980473275111843937027779240059601559640672530857111689090189982374062119280800016043517549162639392336904999751367636845212531597660140674780802857011814460156528789227983852726698841986036306639552385448400555968490427090833178952019591771825050261976613337916325399800374603181352526794612163711364284253854622661066437486547117230050659068397855432413866636751936157290530638173399314430003369740220532181153064020179430731460785943644263515185652046940270044574872426889281071760754410315759864753142912208298285369869636212844365991860121704333240769507281476833704862471250467516646623053646607209364203393572659698273231181953089824917004400397966021431501061348886471112275257390531598380785488996610063102731529814716828318433293505586509593526343239999390793898762668669810502450213264209474220135855509930265660968132641642520881622664020383655717894141957306922427623098725055797597377684279515339768089210122603910821966393829161089928408014075191062431526846144097596227250319088318804494568650519869297407856612603246503612497848137520643466607201258882572411278119724443797225952964015660205845248661214517320982639742697909001193235821956986356037965090476468360638082437367866873166756605267270969857932382153378121610342341678824116797295023866451520344398969921873627943718020218323980205272389344236778066566048772329673411886101086838349253809831452513362388867610385286474007560607944458951231858675245834543198375829200599432605444428368574182857771665725509118599297606448158894397083963079472080587752807714932755693)
        else
          if y<54 then
            if y<53 then
              (241935246924997396480052208004070956011977587543287474290593688913418097029493792782037476498765830990067955552857515172520681783510832360779198679717465492549528052839318841881433582313099790674699706208757891930526778077761260757730512597109361966358565353963441735010669805912399851899879511205701486058874458726110330880, 1159743560456050718574056183107356031332433756417898706507417966228619603667285573466016840071151993434623707967635991587163260854199987535977402786088179445642293213779024291448915897125719820154050330680976949237896451272251275040579364532822653031425894237347313676705765157961356622526019263983412971730409743578676353869883542057034185543169052202462340108819677416182919268557874154368348732532207782871575869356107041456936347279277398367982674619255759763304220099020437688695439251349029953950513301925698717524422711453393497313488017717699056938210735113008955386411147594678734083631162314185162710141984348164023683531391192505944235863869006722768514244312795104619873142338267549963799224727327013511818793694186417820081549395615751293818999584306399833011652683136492604641518122546583832154480475506538213769818475605100779939621949341371089210254509627814993395789438709708652066221915951140928616106512857389588154747379514394111037787002511305006500172479465313193389317955098731832589710136812401690655819726719454235399209600816864376779957100457596597003461551769199216628957999974204849400613340556742371152087195061839667292297953734525631277462838105050112832448393171463181708185051382971505595552639295626612979690030877816392781931073902240147827576898556393658450817742827568989447144405706997728677636042860200767874722323592236580949406449944333965609448502204876182246933354898886039490153369408765528297354794714409990465313940458481946162988585363524243189197537889992278521880081913918970389776409384979436440523922040606924032613586867659586204939508168552664879848576552475380986187437634577012714479073400782234678641794256664481482252265418515811649197996880064783229069108069452605772271547043698438479115418103615518507861985399716242328105292148591117555583102457583154463615369092522968921031557528607030528209481857465241098459077728967100754538603108440359762643316265078404340611440400449145013877026472389745710338236932908482480631167664513618563048353498710071558762903961887970833050207627503902493115618989332394535401215569166924569135211841704419322099604054440258516353296217607058341228911028113640360306110987967921182011112136363479336185396530579845961159864614079417133991633994153670676498015903121714143263524569660703849668875900209028069372360259087902124180914244948967738389453314323749132119955321055396843532917653927158299847992810506002641296934186524875572566161249833610129972199835593730301133737781719083246728402517356278184960056116243105596475421793141763027192675481740277968052824240378901830688270452072626509430646733204802528236870227501509287231663356425710479428242671532925284795864341412617756031135211926175167229755598282404420713941286184486641562773785760061892368170354598138758740055894068478888769086004972140678517455807759113634521084662515555449104976588506852166816657399999773983472300580692468389588214369217320405948990373515447873477819697190611934993875526797253544639814134796128257211579037415841402691994960244698719901171644281333559060666392919838707709709479980852866360198291142967222972657257084413670159182279364415870441217978748807974990540598078612232733785046390584768726550601359004795671710446694830564506131213375323698631627995579479623619162000401628843707991152414908742007552858006350733127039483399472738983243673700235468132772897436165095104935132043508814256972709977134740468951208400364721601968088227760406976438138505091679939158737437950910535718909003873607961448960801444681087838348487222343465217762144268195496979677156995492840759165470862166545578641455052238333319458272444491846052950892431653497662364402088860946945321485396256983483281490545073164354224023723925824993255790862976415986832610208080357346444626631018532404981724567194216244902839176209329894612144512561472010222389503424105947989459671842618334938090691063420478566933656732208194880640075051881832742564155144523189204409149283468336782896256828324596941)
            else
              (23909467566785392425377697098102919782016685302675313145736628293253159402486810100615695367826313489502367813141229284036338225381530337703776776642333449848199089641414392269249385092363076969713876981872053877513363749447440757975665010058975611068458598336560444094724422432140936862685241607770700374474752, 1190660179382200467494837271797801206494752622765322994394175963487515389531010827172623609304791717271801309998845649427432079646477080224147451773067179382778504913439703942420946530662705337129412805846187912456148687701941164378122955189447332561565305822106795496616002427988340951774043529568374146166239320484771980177857576651482793526254044262905602957198566028145229220512648051340633899617100196687491469761691919088713958944174457370563982245623236455225846536666372668472899921425434822069066999876805899963583771612552235490657400184019410605776921126193749924291208638781071219916655382652821409309204225146724379067494505410350757054004034810319269285874490591470169751984850330049202235175810382366602416722597578153584803221673470843319036074187186959302095782923845977869461896114705103637726015895532533117039186920023479777033639492399969436513239062781368620872251327333586549183176324122552080551700845371584059770924611548436253436519968953904764123403895760832270950648202508089540229847252209772798844599538319167141931864123467720127813506232208063329534329268552690815232112949093901521133106210145174491743938650136486626399987369518768366402438634372843285737610540477064762999770644621934246926781857809222598599044257015219028077258329980033551182196464804183172493636962743122797626100961441124758789175571345794057143273701271980315686407992406386692622454547771363769239006832624173516254063906076928809566359640114635517326810613305670704720055648916199869047772365491077379118659848748947074730374421221740110246388303383546555984875665546644309871534948614890930189968150457602569818626829169171290094738354024455004419167588107853771698554017129626622941858758832605025013924174532071588365209552042427698888210375057181851903622131564240230159989646853258870076239288518121310316597073257406264827008947155651296503125549771618825516613976205821543144455088803452172330621089703318500846396011511916114715865945036736582430270744327860046158703137487815929137290868070490379055976068497705359241705957042957127728094646893541001323726205840534945034082581095141926348293488267069082091238309054625079608521510142271396842118167905534922817395646973739781005602210737692163317684001368125064376454684961007132888261819935834662138384898330451354681774789029464729135895559976065395652690810961269178826518614386189834746077502551150116783036757707688980981597498140757537010932562364328938712310373485494201027496965645207115494911664886326322267156914154420222105502931099366517800824680008050516360417898377225542811539507012223540985775532972278187917425701244783494925352264496551611349998236089214981278806226861203020619995033030059386100016785374809325080916862767949462271993638772962982524128765210114858515836879669379229203609707511236716007647790797908999023879278908310195104019866764755566665126821004408346454934863850716141350655307705566251896378937016104558512515512647394228413926569217006312816582634182454702386059828337142495799158083635513093834572432244195538419570880734504899670074099597520503212834450314500153737510342343634523930120543685104344082887449283622787849199119919533547638504507221060669102108844393392987662894690792709433201987387994255757197068160060160448926927053453977588939937531957432740725564790063790618355182312819537895355738361169070828776234844670777760663262631329567487937826034769714280974005134868757051125307165521472263619426935414632336537749583280766769353148272450946859358642239797506490421490144532732702405768628962956343080783941998657372402950383329471998916419442695302612370309312918491502781001103400227289901950909014849012047021501048)
          else
            if y<55 then
              (3045190547177902196068702883341244528614860699395645314803383439901506975111494024844022331361623408991778170006078450846559190363749891262407555610660230699866599343438231574945622789741038295633452833464862418791351592910588616707996654873933983759946665846314184652825902856274388475181341999104, 105319764010913542182692357426508697802405911123731859126382442338772931867565265498686135010547525756093741094728845216740959322869322719841831769841313837787897589881000319365427458173957778857858499649695928802064279117814678082029292451128981901950051078569930148207069401185192959130977338305786243207433213613160334341488707393327753670418322518133744158227532244732823852697929556225894858553541327856081473747234988761523927214256612523359437151677392133639959296956012684009015789579142295200746911961219923396564871588677834424611989374744005666686560716200136475286019190731165128650776263614041900736637158866596357424482188574640237203941088614492748906003737896140929129013790564345852954141121674390702488934213129924122683127135476736794354132261623044604695310518789783228702227243114819615451198554334904785239852385518966641053593961252244284888525377013512190645394180712155006674567911916881084500826956923630959058638410963437135275973574692824624934720000572286607661453009640901422623267541192790910795427147330376986792372966551092481767691039757730438430943636175515538224164281198183273556394094554016449232133106655150167379976077449801627923758322007593181244535498313303519586102148421644173094386290890907255842579872303775034380550678044891304949003797065907057670854944557957223713636593707308071329058692835286721110382644732845588026073941319257128797544156276515912778406448568480895021239857235125127474520015025993193524808076153970891042316060178461113598937181519329592212065195087641873269846306304595452540199989353522897691040560764055514562342583673141306313842128672106878445274210706770175733625583072236770209902577632776217078331002963186243224382046309261319036132910079694447658826835778108879388589541074915739750080156610834131405129358221739109589149681495457540881924237595752322389130707084465578236008602606711868333093488988436838114375300644496392978074963307694172531018052233675538181255017365860199846934982180785942984909739247541271045440046504769359446718340104244126519100363660681281026607330578225690700616230527020299004374139475790677881818683311119738236126240046697000395441302488578818179806720990259894653087098943572537749085372894764612287886912589710788086098160955983063648421582240969829767505436487619096738133753771108497047948461138895709534421889770761549656657991837512314259676735431853751575995796423853081048867194421707259750511568892964027272240042768535099599541040265476334874858939104687199066587777566285694394738283771535031004445993908261925325630221928959632972616409388935843652380599140564269246090402905650220406808011500350418128760209101343848838455865926993357717793704418744763532782094827689675628070178156809018056195037179056255279796250914072743292324945487400638254293146606448635328123485765367160309440385959396661658912191933860571274530576049673588436666954101405504285745136660523687042681094862402842073565481256791152580784995697263895067043213573117893765620683418998710652806039652636080174090260240391304740138796814199122361775771000792225223730592443779196634248510689175757577712895332421512503840776171914660983770223326571881842331479802451105302047191240623974899260114634422086450685884183518548148599696123075711764707109717780424666928207092331795289208505953004064985915748502513454882556326654620242024188045293182019977812011403126711716685431305245326756729948807165083152718499569041251258763123238685944177508748388203290224297577158567322880938485429333819170728738623694710003646993)
            else
              if y<56 then
                (327465191103774941819005813070612171340843446504766586110541678746515843580467800839447390186378860505658264072560083756249903116573792436671965054256213772037864153486721948470930351620553877545396843924782492452065506981359783727745439125960200525974335778121008953325161008940843008, 41577668182590530086194338997833047006424457725417564925389304608220802092474410832665791087720024628539696934485505803156060080223843232264820063994520423641759665862444141768245920104700854999645649613983938842556130056701754607665361918597637860993256465183673960469013359754420332278695469259538231417827475963124042853708314371371915810430446932450043904571173711651664149383249483466304274469364612520306418135776378375959926072947834304579938785250968072231721841012339458957521454497457722970508593568648812116467527527493376641023544657867916364180792819610636649558043130805544190292143474591104953233132208851524179531789664445481082086365842345101981603854524706545560373142464881733672527405372250644820095283384868923278805142688175158472479414355369391091043712332140489599248906018300530003180531600164912861264765119735222532361030618847748336359963252807393101309470078888648020981227274991362913336585658652218054548487207972406027341726253453795462559849375497987252744857566856695391273393240076348440655959831562533235381798846857307870354586626019625836839940036530487390831627990779763562419129543409935241120839305492893337130559869258994760693430379230863344943816839261886242170237074903525364380763563265669335648052048018518193691853459599607192233816326945849999586671617386206814171463007420916220163311219498303730490884940175948197956085641498380611915704768065575324891542606351041605316908167627586349240503565967131624654040583444930502660409467935854282588807228942334689462853158614704558950650147024264446426935266585913979644207912446644347685790131574442212332823681565639371866068514598931601740643647294164294274214321994712339611683020924566051028424147891588924766178921810681124964637325855524542609865234526011002231121852549466263267079332968875068054562945761961662433511531289994875260570487433196400189643716203793645031460956457112820016389789045707682332523364331381462614647668604839278884132863341310247411265976312315392925563802577156820908293901697636254810729368492445324769147359931113054566956173666338124960135946208869463623636032252763880160006334314974815330325751936624080196018639510979780696918174966391000352904793959444459303880429468082731567724601574579682106935919910352362335654742651492509946493905561513752905015326929431786870612041475686902003560380859936191667823457201685294674081596778809575183630266132203329347724998377983529646861539714329913270546173291496231930518771527248591338417576863774722631046696172749730360692412496214489595475862941793076741388473080659019788266004357938471695820869398179817597485137823167406734266751831596333356071089538988355238923004402116224730167820966458301244828371909749384986306195299426069984236248999795775649655648041271403579833111541363767678580074112442262953073438201619886851361528687697110327130005017838579462412238783137632783867708946683261139826083818641278613938930085455889615057956693043384017948415172499222606592710499011654540074727037753634635212563666550817680590406930580667216325268089122401951127656987185084119328556575341687564601358219488620745937567182105784735297880220157711778482477174142526222431136432843153118840009413105695791357613963812131486090710232006013)
              else
                (36171891966673587773234879517674420434456362318586129303386376035099266469783784271483117783428098341687695872548657836552443224951791335154454283605418906475981642148464400929422304152093512999895652432222894477942471267601224147336908397823201862817750741605079922245632, 3076686063793129703628413830854177968862414562822842869183701739878355877593480734539484209791313033508037579650767007303561711359976835067697836849544402692020244417474550655290791382476997747654922206512437751060817180896709584124020751717942288275642358540322876678420021348026643228097491343098107500879641069168933662059819558710814140775422571520098741948917277509193116210217632488102718498071142855803830197051628424310973461016209572317571228711573832680752762306724356100369228530446409300594702885894265843082253615663254334785491036756140505077320434994137409043726542131289945045471347684225158991030739702529095280348716716611104782003186016491836462060211523872627100086317596482843440819792984873539664584818359834741375854361857990504126562864116168677026454783345575292451053417251797198410523284324393684339111668721054617352424516961788156510189372513880267672015873921515532791588276239588019482033114493750928180768320925504997297265912370392256550222325869868900413757036274224113744417264269324828796199209921145360183833592552737967874606913481733238011108282554441938478271536396300671864609595256799917111763600419967178231710807936077527097277891159203637154218897429519356821936313921787911684712580686001442130335775380483128817525284276735394952258867131274859641473242447641837986476536641701579365883102069577696875173764697828401953314927150262904130333894059417390788937942738882769352420809081962796335172150163928065334936718599513360396412199642540969085875849436512249898834560500064069755791945563313091292737243618519569023500005685922703015102045859026653815757495184649442758342069810501482294118425794785116191431300893319751445256710969717029805847224094571625359959770857396934612994484519597249764273249523545020788823172002091283057597006879946851446134576575709588405773998911023719242341694905167307018553096112307216045584905994733953361685594137729001560406564600830623128697851386353894420386089465467844308610568463414630007221041297209036069346322538352125250666993989069812362613067266301045231938009104538096136475119470818856432289872271154043024015385123811748462212292123243618276173306858770624837366188972996979697224317593122473910633616003313997664574395489454226874562497004658827888985197691570604768414762229729354913040699856650277367876885878416001787849185864684385105722049653785207436630503222885576804216611256117064878577597688482546182785166558016639427203693539246167315733354447303294052182901177985592726945893898614838716702331176880304184820744378520391803953695616673657994387472432418243189526038081499945799761134216375430887718930942422443327188282857283909447409881938538983134272356300448338880241450511177708070907063708589118806843380013332071444716863456702548712300310015984406898158870053569090932400186123266294514549989253993209156803127022939660610545669472894990409370723542185226469743788413794856299563357829938329636543564731404510515252263059218724318442943914687324914142439611522799271210215112862489904551502223835729622302212651898358363057427068102225818884338)
    else
      if y<67 then
        if y<62 then
          if y<59 then
            if y<58 then
              (3870151166345905277317426555904599611657366178905672931594504294264444233671818476511503958155233200993965692844095761420596920505022841115813499807106520458671022643140342902163910542617105710832084074893549777475806975653394390648654002799729823858687082496, 10842752264084568457428438514959967592376890698603328805733947422112505164934187662208610767308471154546373118222756409158658178679522803810698577758352339578582971360740728313253439976243005757325616228320073231443815538771257300616259792078508957189688564859904640664801476091156421097368490590742112631114086292739622941897749737345332575514104427560435079341109414320212584273467077453485635194428956957522955128482199721818380801097081858893279387335300311917884802069329497302097748113435720728634102611585241679683136191013153952758626167588248771491828904055041883964335564051576898763046555596416690335299744771496978451700458665188156303858488189626775066875522961655575209275535915978273413252839731722611349462678284171016209806570550387811319482866149002061197731132719455911047954544119164632151947697130676553173803827044029484333210554703764054185033469313045934360558172307919636375715142751986922939631384795817174978418900098790454965832174595920029364684436603749488589255401857040658976835250839690791757084337643191787105391536051846264293850458845781196806209351145710160580473635683648542619109264431836567294160628040525390015819199111018937804755218459260627500373120650333188137719622284430008348304201050873588185811154607188163612827797366393862384204722322725345380651515891947080306586860358607161812105672400406047933010761832537582129766321367835592418792394604957156781197930744882446090404832288145118938349894560062289019082944577178523481140180230228126822372144339515677832775967160776284309052484582712366876195766671464128108322846920066115989843680090942504652398869654133690899219582875819503119597078943214487812296784985499402921926604242957677444464597838667817454781461185278474668572329253106200213847124688507260301322402014142894205811829225858206383377538433888329808891217786752265911035507231604138947163322573160074782136609262993816979604621822977027708940267721684224295203428446203631670938140923181607831841321793209407242227715418881971861893501581163124617482269824810812986931180021493983502444397983121171280476384586292287796531255291903041092415462317070600222639032207002226276556221483843465660427532342914990074894182315752077028916793714851041661063266160778927860969637500690123242486642136137843595529439905926367170637249583463745394141534467124142020638534671511976570480061926043740142989612239463029043566647749155002414219278298536760568230085223730795911656884279433917432883359179960832148187225075572440441846390341115915870682738249799151311096057356346593208457726180624354156493135969577124577668753397420355118201473710556289618612044254435305722159818987866194018425664496276379680364827898747653241129917792039839015077237249947958134406186886332780099829708111929097216055152515615972270465498218285608174)
            else
              (453641367170424718000921337670846193749297831266236625134271446653277024968855440586419322356956895470515901778760609683844009671205085453109097245838616720353709415800726985940816236191074014551873414675546886077136225518631104561117190330646528, 614092297328789780905687462970488690176464322654121065688896084573715861245118127854077216010679569691957391723592532532757094949612951472229347527515991806304765864880455506083530779100414194186411738945873710491644144435348797396427657739575497657475709294548462831210423270758800200725084848880331143660974418684834369218097518391982422522747227781696453672144841217587918911734465593191819599720182863161119844435213913795782632167229277896458584334338762279330008569237084248204588820537715802691458246840856855948228662035260060287125949800025672237394136163412030197800198812459067183157549073546816243700715742871371104569029772605452078987311377741965400728864554047781668114557851495634428706710676463980956278804903818620136370278491395463029945000642402672367338735772340892892581960516790769739501647383520935486145930913075477851981310927174925812919857901653709613265790353145663638057744753573438233053728809651087919005095773449971153613748627466499860304421994952335665021836605546666852443448271058367381266828384845555973373955356530733515196661973053792164917965680172005129869764749678380008324572554033044921022113438582485422320574091609106229038510086898390889203411909934767160399870476612129615735017493255868641179471548400449193916438453198548756968920580787466274597988835199071998410053978748505836222874433489205040408800464479465848321612020323775804674375288581480510945196800185691066756178152025758300770254277444977528785478486599783608036279964926194486825481636987552213434666307718453931140879443246547600309638519210982779879857614536605769231302419109021501472529793972760421508573768675982505611209493862592534858549030432716379085814377686559043569901570825481920717865294234043515548652656593501354513189439577922868095787530362691664782961265275035792604252248275041986174368414628699672603052140943890448547041188003241712225512806979522087679850522631841144786758218211452049082759065542256337332398346983349333839044553883912414031133201662950587432035935235534580323577788135015872586845609023272697652119954408648282641312164389340031949230441446263097852571284661387425192291914034874996217426241940846641877587834317857558016967111781945944165145561493339268265606218536355583397004618985217694711185087969738109642786334856243007438346418899822019692228137922614645326190650501287197914136017530302560400071446622874321968918813784469068194451910260200827053235528527210262268081695555253852458074991559669231348475507421725568081445926562804831492934134365616731868519195400067282798667791669257299889336065758052563540474106431356524171294653775436845512288582828840721124766608172240281165946142980452677946)
          else
            if y<60 then
              (48443761164842291456148058259234720150103632321783661024883045371661722048684765740547869668117379817301429363629210086988762878313025249210612516607515330679668364926841484118852976592744092291171595319532558092799402996651484905472, 4123614556553293202843229683620849053298830968458226693573886943560517131543719620033466521784521788636473765831923922928345575163972663176817657569828867757347536523381137427056871310419378838225259537027002979610981135777471997406391631620686639556681327274801858814361825833905874719534114133840348990815081681735591635127047196458285675700399345384711000929255459415967566081139743055250556897419931605017706784823629763684370468681675513943657383881009286459998188573679084059186109455896102494078955948535677032430479767307548793587957296931874930621505348205401620611716356607196049912125111509458204550160625828585215147965116823427678847427972942038885322326808467864669038304323107877153880423158783042503438137009342524632293726882603125757137456040859127481579320977255661132248441374512809422512411480002258982667672306591209473838522655024730461943234194679699130387444196916571292799486240406743710479595244992137621275235101111343395429332468877914688692412371260472874701136779400191897747841404500458741573035588978268572112886470749487213666502607554810534829938533939278467477754328990328589453329565230870148481226803714840678860402818571543048793919537444013529887903071923941841712507850515258989027238151791373398311111815656281662072260208697330586730907552900083602361989236838064186645953780050910658172970160267783620320727127680758556381540852150872291114664884358472868867296486389311622156327593297039579562457186106378210319578290171333703115260824495889533213171534760333980507855542942054859481227800463094220601305495110356667767831097107369681987017606816658064198687348163883789355715084585565516029020590204798230870586824856575838723401957140339621291699514218817910872886327844595830417200503167264431590338104226166651309434543782772598893425630555386209883450105120870167546753301753591543803713706479315906252813531935596981241889176208653698068377125548266863597276261327590457086856406773007822167182001939780901262297109121480220275451787181921671241542813748717397053758675112470267268605202122576808921891895895080812476625954379254419448468729066583744651386335372085810197927635578225270105665754331830033585702804338491762362915532752155612824912779508959051241357979056504722524084664533346906266850532123626647754354900500088159901404361658778074169172980469594459202440853764645620897785383335478080153276128066858139300088695096043678266194615596)
            else
              if y<61 then
                (5683918212821446695139481978177056106884673279836695685558075615008345610661795503277282775989585788559810673916542878587647676529866898234223035403260602530936817791820245377235511829749159173861849666328184396165677056, 89235247127450935380556644947644957562391485415586103197421054472354265762277130874247499089495592063888205557786938217423228782048550487994488548128876949017721539121768862310260732165617727789710048077476855848173537717592979493248838985019675772391143987724448687365542627193272480479329040334487585642509156987497486518665798158985359298369427427150676528752348101974447502942254817375176102167542155278740836710136951733996706108834575580669513830685835539282281276802210502880583030354738003544039382220908840070115076127966668697165660827679160096580094694853797698785130538791943068449645281086141750956262623191906581792180630607342516205464447535349227660686296711173989008045011159692545472365086103530256086010042465244408754620355468928043305961281767029205688152798201095975295265063618245184948384994632261340655718422253254745321604479049757545356460315575486593876169915638466446317344229087395522510645787137239931003503948369611062346544976536898919784278928564290374837998884213870616420146730489750361958906042168706097566787619565173291378288183143533435646731060704658161241910333733847691163517559033874281781429600760065744035112035058679847767016294162236743204014500844836416632492485657757943161659073430475681701467280922452449212068679258115831181728511333813082718896864463839363267764977376988511379386201087796636984708303363378500532238955587353879478008436120699101986845473251512498088500548442392921968921917899772466295445709537741840721146287898127392692560420804717685291056983899121730460346479305040251420260291152758458179676417281880123985756814482025060004259431527636155158601788603030281015583415187157330290205334816144284652733513202394382183153321515486048811141416449399998205517646105796523737777578393069759941568583308206564771897499720953859578607242772280586325638203795608355768937882090460842986907070406693008858838343921096187270155571988007790448360373734142154496378459162480453768912818674713871111613260805908745882644573865489806422102974629747547791676527967886017170411232445529486135596200044299065605883891052295887561484748391828831503650267051192859505803682560925662576948154435493780528424996431329752680200372846789691094510014469158842393045104907038113340846751996266342000778951689442612831332921539441787207013)
              else
                (565610046028076307824849788407291061681399990842427099317934901295308813412583962386741864292581764694757149835093154626346651317868847205447792656321111059013816346164023520577775943902851148781702287196160, 35354304360958576936271846700141169787395260699166448959467791114203519714571766915382778850000597335132613548145654153682231277152635225786221090479768819921966359014345367340611997292740855493168112694800800405628348912984574125101968698404850683506013071447909463128505340184801367881821165361112069619002726290723102049098403460450942646156522182415930015418744355873982652606991480471671748900299061975319367074743733069191322162131433947198381403891568629221036484293638908281308081220167468231074910000189609526329989460704803011021637331177363155073856506955325098869188026633002113852000109787087625446405714039544059734202557336999093499034117119218866428495172459831785681070136736241279134133737017996278068106504503769064281619815885086212714006890754511736893628347249505407742703293870491928943204139779275328171163378356049324321842075191748435864276406206470493678679970713894944896765607426192152149800530969355284016823395075900354944449556314062490139714846714267431528790565747967359372510192176629739491051501740896258588694370036775640739810113793007348434682053416855140177625826828690034460835602430148301814734265341536741629515643790515143754128077013281879689642056287304002812869624488535691183780787959897800275643193689520206524841498671732662941303639127393118029597841999655410212355012804777542713995725618529660813539535047434509770398213631978507250640225645143696683572844532769677290547822571579918278839670668761925130077486932074448212959473136357113942481163882978934198706760595951912193944145015721242840320604528394604165262177613544639667063342525410938398731135100117130854121791655449377655491366823984135021807507760293097198607200494862558347875276512957963064358774968519481923462773675750435305287985559394193663025066316306296713486320500006068259940887696196982629599903860512847500759885253028217593915781827235320438025415395397023756428421363328151557023931935546228791993847514480875357960542333460454532048050743993842282955882204851207146251820910788319555916697418803617482)
        else
          if y<64 then
            if y<63 then
              (68864860304178358157131354974139528751491971084349352840256055501732464361370552015383556052118048094845367110435847717359771544744785813444447529212708129142894381011869786851209828695792943104, 394313340874809557254706825423232354694066604492489758995540486317209104037731779198383445266909602088157245134667244710057417758179577904943508897043549413782476990178839540587797272194164349770868254508103977222861649165468576011199310175285873772473652759341775055593388666507698684832292739556868139295163631719080699875689358024309404943853334334367640426477389259148780430638881419061330281000583603332142490998582309966177357196895393349354127962761897797601240542853746606531801653042584049418544488753351880433574695758216960559710447475213934378246284665211958102459355211856497108893183866568444793198103711498321012140109095927072939457324217186271765707345222136676929179000373618435153405318206116124783889804986869690927144446854887218349571992480385020001211606343619924108725782637355279304573865593186258795329830222580908496516066317252531742110131825012551750868133660935826816724057706152066256728151788806225074081234712851088282638789771672553065504032102425930556079245835717930292409943215764333392456084587572032141291785907199462560699205459603560433388095528931744980419558670985651996530303182074127727603975049886382394874422202099184758504668736553499388700404491576771467108056690342112396419061393163029286439918027597983878529260922536363937006476257432760230927602857302733605131718872921235058039961927182695986549331671633227551968879440691104545169698103369255008324497235370551228904122189678540822407546490498366354058011222850603528022817575670222477991394467516016220666634710654614270002500128179726258064577350792812968609029516225840981735715211098296682194452419688081600973416825853332471821771705195013327630601329289874608640110656818017554291178080758151266309847806752245364725049073572582280885315104195054246040675117277028019879908024728668489312235342599624769144906926426796275229248588103941201047586299780694692381003356749510513239547822019737335267868559478118070616569695978)
            else
              (7046943002881607044492340336391518623919749470217508133984060711897362485750006851917684686437046454776735020754048070573628806013799009284242877707744845000754081211786952909258752, 52744264589815277576671631911847637768438138375029826891260754428884736316330038502657753919887959966560341883452433010570636231526014926993661112541449902069756104839572810608406906910710000287061096177833283675012585517420716462491646323200589106363859194388080758906338558962792892376063993869690131725506487526313514516931745346379196388114804602055418276275724906520921583632503646700496060464376949117915846633588713162633246376942274336307148396037469388752030502802902592089131308495298958915574095508013718921842988325404079381191442882852594279637134064659178879935515515024536728730542726317307656987190332579944422568453714740562001557101888268507002686587465463043360774379631110393149404357083586428676544876730979524052235487428538918005844168770252382974488322768679271816340169945957012321933833157510641651614095887195005268154664930560218365239033357199578158663336026657944908145878220263402870792454871758762372764792595707538676544576954171777970594748082514608461656330472528344195724481437368673392567697484498663341101744793490029867974626761874705396371274003975472267954954212389744877546552116064600182057321486850916056827588458492837034685176480822521768649089329611467830530165044608287984005982242008323727270755305826548945457739309878361953492408449863593235121713898085706525535471923812123215409191455231515751671787885449893944042904622840680520600229517122570092025637591026005663103060393909010816277462847556772668270752637207941313520393341309043269550869126285881698729944474186496935526719930886511244457268112340437302215619064828974843374081926088016190725942719775083286191778600520150018314269241297525796551641190898717432601997945745418972111642615393723732)
          else
            if y<65 then
              (830168114438853879169741657810601041169099275754255872155554229830622145244519265633008160083870927614766679328647895961065541665069822844976713848643186786204479651840, 335520742443131004585732880358628191602745673297580292171039319947097471688169448645768405839565444403187036086116352154778357404178106886263288755207005582754608375166208808085978364102586278008572022049981581378010902348114025153319321104191980372229711866288859381885383159522267476721696674973216191648732423391441739912335285842359118066996026806069513227550289603899536369839057029652711008999850140141099471460160031458007266101952173367587182723520260903608067902505242099419808358805261930131575098045259824529959734311711297017099807054787272296846602841564089635712231417934686940499829451506775300606818758239574189174154848627928746487144785146773997334836296039246953717457030578104430417458735905320650853443941170418601647432961968177548891062797911100657268175829263034498897565697463875522903160688496642789382003110909101740795586796099924030985872465306474812083487573054055866641461543210035124127360955240534647427434959071653941258726669035358733124018969755193748289694056437901209056890122502018541594361333387634035055672254556796446425319173087305148456280797700509816818821397491720618026050525058770387617446106891422347943146746841073764759375520932953595545823564913193136903671363237588263283511198954559094109783923179400254291282317702786705798817952654187137227091600728347502111363477228364190879534935243872757044100135237531582081565829069400071970037220329919511562493718500336838321860639857550171892580898204280961518681641203568319978428835926596028446817149809729441499731862848361440065750371807077489749788812661775773380299395000007948893834783981308400732656427)
            else
              if y<66 then
                (87675290119386351541310479567877351976739683098517961605322152465883478011564856934571980125311171342386928001571815966345803096119128278609440102485721088, 22711115682148515631847796753385096222449703005618311533164687434062734631633160991963295679569967910790264146718756335287142040966076280430803607837780771557325405010965137854615997149114816804658762353723645840929938933973180749366451598114419111386635150991012940790623588016646326775689527567211693599468529139818092597194716021810414357542239882011385389387652390243479091662470979777166397351704161017565082509639833036846676709574028026844618513656493550964558152157149503413871286483156156727923010332497025147178496016925084491692102215353024031110723277266930524580879735105162363906611551873211173516843187207381243203057442963641292683444723202116228740507854052876478213498952372999438774406578725861593788324496233294895769199684498384490909372252430314068690363194495269466545288142065439497413670183519134727486557178237408472420559052378294896785741905136844855792587734440224782629607283441089102663778862565455149089318563745492463373299117275699153793456990200691513985645458525290789493405568874236315633824762980127194511734449966494513722487027783769630113550184183411533645577760752978605920856347520549563730985746285018407112128504006088275708955138203579397365639141364340485075873556748402052592666076053706596911866673864881572205636397312865107592612678683359847776807745432919145491223824148764235024451433757145310876762994700760552848193728554385726284169910902878227)
              else
                (9199429481447322477797862633089004712616867410177263060502622882042478087528689199045280602278401570815799378477510651210378575297599431507968, 4253209465456313710854366774579457217468732719037926148274227168344118262275874701074035862072534047654247150947938649940116339249034044986491872461983192117180491161337421291676009592499165976597330710442002874892526978210355048982450148262656030618573101599248011776249704635884488930411697691218677543227971760412600398697632627584624310069808327367075278441324875774797020377632228457819755284663700333225785327683537871161524379671188176358729787743724376092001312672436458915826748239858228816652334024549361922039585282910065549391652954185772696726788199600085214939477382945815687704162897207927015796517659149112539931698035029366856697873841062822612905850222669487088822574501052502866290515881170414496980281457999445994369841677032375332661352490956430240019533393187604100227932491403952892623846396030874367977944915911218336786015013420269212531998736817039832674280267136502992375532661957696471882390548953495090292296622239363577488136540674523497043529217780856076186984577077481400164697722316667513991296216612193939802415414251706271759033860001306932000232183170023639419032592774185132735450334307407866656468298956349483053089741353630792287715500049294074072531203728093461175498029073693619174639449528958223804740711557836939250188669115061546063404569608489710036553938061)
      else
        if y<72 then
          if y<69 then
            if y<68 then
              (958531321087990552423169944161924501459686433201225267737513063589153423603746572936461926185664159307878792394546047511161470976, 2619170012413650788890134331869271842285268885448582444539617986839903346061772659100197276669676753087557400944635719462444821140541599177005503265698798229043831033534385169549485251181519590548520778375573299808085888160390708001703605286158669607511659874609115634654513209032271278190130491225523699978710901468421451694612124173106678156706786280192322361306300936074981734431913234239916986850486156118353983036959047450084177306464947941230763553390107744062507523473726570020260587135170387052960876150723801526883191839478539158729129415980686154972720860050909464914188969044079575859447548221994869989973648210111094140927459638592939938677189194688178639208043244083286512445521955999085416125155652259314823279546983979275331353405391993563240423706175966634747564064158371978350749157731817305873582522270323628857785413050750399065783598333302145449551420482472674239880543602730562024311186738569479930593690626664031521520365062817638973447272978879928964315600357112667593147705798159477957577411377521841950391671581107184683366369324590182060066439284564080561948930083936330064056835358085351284)
            else
              (94119718251739370503337162795966063479987551230594256043166723299076035326264922328331392992335411845000249881001984, 76832813050498160708686091453706388110117411471663529550318205368750293658940687740404553740792053303361999328597442523564036173107024987779544183936380965658390564299616910340551580870701110796696675829664320558569817857801346707051983020498277726575626186280644097545864684896664923364497714832168322376368677901669999112437183095833109976193025330520928940042665093482108716761179680440289552726039124132246912594557866590087301242924418252627743196744493956742996294952873201426513582149415918237652528409104755944797275062019036694930873078478235662403964089502586323802569226013092822543694664069396274393872123153555025769704526693564575229884210183683639105874602313129718197835679260467172692656252474374974824960446883023221973211539945307440967737621722603776153067834084012705614051549536303232890235293680187343654947901758728519381011974468798387726345703784771104989948707676740284466694791581856618617116474333210729084286377104600549115848869002762275680325638274977382370267740771665609012754669)
          else
            if y<70 then
              (11811297569537882347605318503956028342756262638438339975236650621705848326744916101285971131181217349632, 13253800110087954273128391728842462411984948931133939912386493579703700729157257940371607726029086370030658997581088434856518552229385595706926998058778946552276533952979018055084857662266515877278952943901782601520777204985332079371794580128705790160889701092011865723053208051920862891450876213446236949410524636286331132126714235385350793480862042902747037457145376199963701317983298826201641298751193725229721010864238356856012249888566449219399313394724107415966421682294123008529114430231270015512687748785677748005796253378156792755539068040367566753537873095354997932812869163909034120079012979148939007577586216070194096221868091305875295254849595698426324353292751707885870777501827397083467574767978778998716985215379869252271945425410033853110911784447211718281521533398630541434792871550747207076100532931773234352773111331601428179925978531005741279660674611)
            else
              if y<71 then
                (1087165412034766047064980157667049150527441237573939745486341594952652385517808172058673152, 426825738630997761681656666738972672415541693062152402836929762142973998709661180659675449684784481898953063434769016242707264790888155049322577100735461863117715136326938601126295167455888256436936187671160490841361791719742657231281852209702484756013817201722445402586880509329953998377737750433787258305871625386620351485693993355554272283245605271485920179571010398618847681202213508701107019928616433897545406833859207476824259810019709338820175979237561410196981771462717130848613852929049926439854333915937849935910936620166071313113546839112483017510087691955035581611029883677444418061217902085120381471714287475650001435827222711924381130503750222432077704292100697950576007068060638912541784491677387014612616061342491811155368194637262050)
              else
                (109009335992765224444175687316405100234406726340634111427961315901604631150592, 128089974912290613650979322757288141262096890115637918570427857187094150027306208027745142228983363140688867384731812938793667331263424543008571518776079978287941687403142805389816450183703663830282766671190647173845772562115951444742975067513389762821914622233309671977067925478473423272973366346119230249655553182286693247226457294881405957327496444038099014480434845173045290031414962192338314236485093132685975863608282519066627712892654671314359295139328389237129112942767667513186099382464930761370086966814379919597656315150545720997418195479675508971888486720764734587567364338297780115433222068618481023319346233480790)
        else
          if y<74 then
            if y<73 then
              (12380077461491782867893261168631537006651400845251617843821674496, 379252717648168697592201445683464603065577805417144601832480913682756832526995030853765755597421949230970119180624254554744543063309396386781661598383052363104943260072921931839905384946745506436622251304463790095854881113690454082021909373230640122807267437585143253797964610951781381725910342451274581796470953231041058074892873418409907013960190021265056890966274015814619801389069529938987049281556586467189463189230806621290481058701392444657761349961337704686578556409617537469648506270851302912418899)
            else
              (1125382041065116707587761068301315097751665127981056, 817573678339715713139175407491915836875106482478836051036543327730184157811971451571322788784779196308658329833596809999947594158951777096705541682347286632145115727808735001951732282813211280807208000801553317096924440350172899086183904808412565777848941614388870710725425032360671762417953461993859617268923089158909623245568795771337332073517537293725961612570445226270869793994842)
          else
            if y<75 then
              (117141289962035081900603340697803161600, 756354542428441437320501072648390160194471888164700202164235808119008746613465931453287251968590126350041676503315702101691620495323287321297728042502430112003840605699265693336802074839807454924999335243271868692059288294052211506244140654055999715033592795049636521001291334436147414)
            else
              if y<76 then
                (353949496761782239232, 12798057919688038645606352326676438604019650801414770380307169055606192880636147569134311957221324442293706240248729189387587049424478416120173709486880310462102740158503307450397676)
              else
                (131072, 1)

def coeff : Vec3Z := packet43 38 price tax extra38 data

def passRow (y : ℕ) : Bool := lane (screen 38 extra38) 76 38 price tax coeff y
def checkAt (y : ℕ) := squareCheck (screen 38 extra38) 76 38 price tax coeff y

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row0_0 : segmentCheck (checkAt 0) 0 1 = true := by decide +kernel

theorem lane0 : passRow 0 = true :=
  lane_segment row0_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row1_0 : segmentCheck (checkAt 1) 0 2 = true := by decide +kernel

theorem lane1 : passRow 1 = true :=
  lane_segment row1_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row2_0 : segmentCheck (checkAt 2) 0 3 = true := by decide +kernel

theorem lane2 : passRow 2 = true :=
  lane_segment row2_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row3_0 : segmentCheck (checkAt 3) 0 4 = true := by decide +kernel

theorem lane3 : passRow 3 = true :=
  lane_segment row3_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row4_0 : segmentCheck (checkAt 4) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row4_4 : segmentCheck (checkAt 4) 4 1 = true := by decide +kernel

theorem lane4 : passRow 4 = true :=
  lane_segment (@segment_join (checkAt 4) 0 4 1 row4_0 row4_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row5_0 : segmentCheck (checkAt 5) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row5_4 : segmentCheck (checkAt 5) 4 2 = true := by decide +kernel

theorem lane5 : passRow 5 = true :=
  lane_segment (@segment_join (checkAt 5) 0 4 2 row5_0 row5_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row6_0 : segmentCheck (checkAt 6) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row6_4 : segmentCheck (checkAt 6) 4 3 = true := by decide +kernel

theorem lane6 : passRow 6 = true :=
  lane_segment (@segment_join (checkAt 6) 0 4 3 row6_0 row6_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row7_0 : segmentCheck (checkAt 7) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row7_4 : segmentCheck (checkAt 7) 4 4 = true := by decide +kernel

theorem lane7 : passRow 7 = true :=
  lane_segment (@segment_join (checkAt 7) 0 4 4 row7_0 row7_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row8_0 : segmentCheck (checkAt 8) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row8_4 : segmentCheck (checkAt 8) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row8_8 : segmentCheck (checkAt 8) 8 1 = true := by decide +kernel

theorem lane8 : passRow 8 = true :=
  lane_segment (@segment_join (checkAt 8) 0 8 1 (@segment_join (checkAt 8) 0 4 4 row8_0 row8_4) row8_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row9_0 : segmentCheck (checkAt 9) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row9_4 : segmentCheck (checkAt 9) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row9_8 : segmentCheck (checkAt 9) 8 2 = true := by decide +kernel

theorem lane9 : passRow 9 = true :=
  lane_segment (@segment_join (checkAt 9) 0 8 2 (@segment_join (checkAt 9) 0 4 4 row9_0 row9_4) row9_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row10_0 : segmentCheck (checkAt 10) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row10_4 : segmentCheck (checkAt 10) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row10_8 : segmentCheck (checkAt 10) 8 3 = true := by decide +kernel

theorem lane10 : passRow 10 = true :=
  lane_segment (@segment_join (checkAt 10) 0 8 3 (@segment_join (checkAt 10) 0 4 4 row10_0 row10_4) row10_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row11_0 : segmentCheck (checkAt 11) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row11_4 : segmentCheck (checkAt 11) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row11_8 : segmentCheck (checkAt 11) 8 4 = true := by decide +kernel

theorem lane11 : passRow 11 = true :=
  lane_segment (@segment_join (checkAt 11) 0 8 4 (@segment_join (checkAt 11) 0 4 4 row11_0 row11_4) row11_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_0 : segmentCheck (checkAt 12) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_4 : segmentCheck (checkAt 12) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_8 : segmentCheck (checkAt 12) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row12_12 : segmentCheck (checkAt 12) 12 1 = true := by decide +kernel

theorem lane12 : passRow 12 = true :=
  lane_segment (@segment_join (checkAt 12) 0 12 1 (@segment_join (checkAt 12) 0 8 4 (@segment_join (checkAt 12) 0 4 4 row12_0 row12_4) row12_8) row12_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_0 : segmentCheck (checkAt 13) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_4 : segmentCheck (checkAt 13) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_8 : segmentCheck (checkAt 13) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row13_12 : segmentCheck (checkAt 13) 12 2 = true := by decide +kernel

theorem lane13 : passRow 13 = true :=
  lane_segment (@segment_join (checkAt 13) 0 12 2 (@segment_join (checkAt 13) 0 8 4 (@segment_join (checkAt 13) 0 4 4 row13_0 row13_4) row13_8) row13_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_0 : segmentCheck (checkAt 14) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_4 : segmentCheck (checkAt 14) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_8 : segmentCheck (checkAt 14) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row14_12 : segmentCheck (checkAt 14) 12 3 = true := by decide +kernel

theorem lane14 : passRow 14 = true :=
  lane_segment (@segment_join (checkAt 14) 0 12 3 (@segment_join (checkAt 14) 0 8 4 (@segment_join (checkAt 14) 0 4 4 row14_0 row14_4) row14_8) row14_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_0 : segmentCheck (checkAt 15) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_4 : segmentCheck (checkAt 15) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_8 : segmentCheck (checkAt 15) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row15_12 : segmentCheck (checkAt 15) 12 4 = true := by decide +kernel

theorem lane15 : passRow 15 = true :=
  lane_segment (@segment_join (checkAt 15) 0 12 4 (@segment_join (checkAt 15) 0 8 4 (@segment_join (checkAt 15) 0 4 4 row15_0 row15_4) row15_8) row15_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_0 : segmentCheck (checkAt 16) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_4 : segmentCheck (checkAt 16) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_8 : segmentCheck (checkAt 16) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_12 : segmentCheck (checkAt 16) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row16_16 : segmentCheck (checkAt 16) 16 1 = true := by decide +kernel

theorem lane16 : passRow 16 = true :=
  lane_segment (@segment_join (checkAt 16) 0 16 1 (@segment_join (checkAt 16) 0 12 4 (@segment_join (checkAt 16) 0 8 4 (@segment_join (checkAt 16) 0 4 4 row16_0 row16_4) row16_8) row16_12) row16_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_0 : segmentCheck (checkAt 17) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_4 : segmentCheck (checkAt 17) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_8 : segmentCheck (checkAt 17) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_12 : segmentCheck (checkAt 17) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row17_16 : segmentCheck (checkAt 17) 16 2 = true := by decide +kernel

theorem lane17 : passRow 17 = true :=
  lane_segment (@segment_join (checkAt 17) 0 16 2 (@segment_join (checkAt 17) 0 12 4 (@segment_join (checkAt 17) 0 8 4 (@segment_join (checkAt 17) 0 4 4 row17_0 row17_4) row17_8) row17_12) row17_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_0 : segmentCheck (checkAt 18) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_4 : segmentCheck (checkAt 18) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_8 : segmentCheck (checkAt 18) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_12 : segmentCheck (checkAt 18) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row18_16 : segmentCheck (checkAt 18) 16 3 = true := by decide +kernel

theorem lane18 : passRow 18 = true :=
  lane_segment (@segment_join (checkAt 18) 0 16 3 (@segment_join (checkAt 18) 0 12 4 (@segment_join (checkAt 18) 0 8 4 (@segment_join (checkAt 18) 0 4 4 row18_0 row18_4) row18_8) row18_12) row18_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_0 : segmentCheck (checkAt 19) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_4 : segmentCheck (checkAt 19) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_8 : segmentCheck (checkAt 19) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_12 : segmentCheck (checkAt 19) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row19_16 : segmentCheck (checkAt 19) 16 4 = true := by decide +kernel

theorem lane19 : passRow 19 = true :=
  lane_segment (@segment_join (checkAt 19) 0 16 4 (@segment_join (checkAt 19) 0 12 4 (@segment_join (checkAt 19) 0 8 4 (@segment_join (checkAt 19) 0 4 4 row19_0 row19_4) row19_8) row19_12) row19_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_0 : segmentCheck (checkAt 20) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_4 : segmentCheck (checkAt 20) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_8 : segmentCheck (checkAt 20) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_12 : segmentCheck (checkAt 20) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_16 : segmentCheck (checkAt 20) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row20_20 : segmentCheck (checkAt 20) 20 1 = true := by decide +kernel

theorem lane20 : passRow 20 = true :=
  lane_segment (@segment_join (checkAt 20) 0 20 1 (@segment_join (checkAt 20) 0 16 4 (@segment_join (checkAt 20) 0 12 4 (@segment_join (checkAt 20) 0 8 4 (@segment_join (checkAt 20) 0 4 4 row20_0 row20_4) row20_8) row20_12) row20_16) row20_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_0 : segmentCheck (checkAt 21) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_4 : segmentCheck (checkAt 21) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_8 : segmentCheck (checkAt 21) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_12 : segmentCheck (checkAt 21) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_16 : segmentCheck (checkAt 21) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row21_20 : segmentCheck (checkAt 21) 20 2 = true := by decide +kernel

theorem lane21 : passRow 21 = true :=
  lane_segment (@segment_join (checkAt 21) 0 20 2 (@segment_join (checkAt 21) 0 16 4 (@segment_join (checkAt 21) 0 12 4 (@segment_join (checkAt 21) 0 8 4 (@segment_join (checkAt 21) 0 4 4 row21_0 row21_4) row21_8) row21_12) row21_16) row21_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_0 : segmentCheck (checkAt 22) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_4 : segmentCheck (checkAt 22) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_8 : segmentCheck (checkAt 22) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_12 : segmentCheck (checkAt 22) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_16 : segmentCheck (checkAt 22) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row22_20 : segmentCheck (checkAt 22) 20 3 = true := by decide +kernel

theorem lane22 : passRow 22 = true :=
  lane_segment (@segment_join (checkAt 22) 0 20 3 (@segment_join (checkAt 22) 0 16 4 (@segment_join (checkAt 22) 0 12 4 (@segment_join (checkAt 22) 0 8 4 (@segment_join (checkAt 22) 0 4 4 row22_0 row22_4) row22_8) row22_12) row22_16) row22_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_0 : segmentCheck (checkAt 23) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_4 : segmentCheck (checkAt 23) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_8 : segmentCheck (checkAt 23) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_12 : segmentCheck (checkAt 23) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_16 : segmentCheck (checkAt 23) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row23_20 : segmentCheck (checkAt 23) 20 4 = true := by decide +kernel

theorem lane23 : passRow 23 = true :=
  lane_segment (@segment_join (checkAt 23) 0 20 4 (@segment_join (checkAt 23) 0 16 4 (@segment_join (checkAt 23) 0 12 4 (@segment_join (checkAt 23) 0 8 4 (@segment_join (checkAt 23) 0 4 4 row23_0 row23_4) row23_8) row23_12) row23_16) row23_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_0 : segmentCheck (checkAt 24) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_4 : segmentCheck (checkAt 24) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_8 : segmentCheck (checkAt 24) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_12 : segmentCheck (checkAt 24) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_16 : segmentCheck (checkAt 24) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_20 : segmentCheck (checkAt 24) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row24_24 : segmentCheck (checkAt 24) 24 1 = true := by decide +kernel

theorem lane24 : passRow 24 = true :=
  lane_segment (@segment_join (checkAt 24) 0 24 1 (@segment_join (checkAt 24) 0 20 4 (@segment_join (checkAt 24) 0 16 4 (@segment_join (checkAt 24) 0 12 4 (@segment_join (checkAt 24) 0 8 4 (@segment_join (checkAt 24) 0 4 4 row24_0 row24_4) row24_8) row24_12) row24_16) row24_20) row24_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_0 : segmentCheck (checkAt 25) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_4 : segmentCheck (checkAt 25) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_8 : segmentCheck (checkAt 25) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_12 : segmentCheck (checkAt 25) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_16 : segmentCheck (checkAt 25) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_20 : segmentCheck (checkAt 25) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row25_24 : segmentCheck (checkAt 25) 24 2 = true := by decide +kernel

theorem lane25 : passRow 25 = true :=
  lane_segment (@segment_join (checkAt 25) 0 24 2 (@segment_join (checkAt 25) 0 20 4 (@segment_join (checkAt 25) 0 16 4 (@segment_join (checkAt 25) 0 12 4 (@segment_join (checkAt 25) 0 8 4 (@segment_join (checkAt 25) 0 4 4 row25_0 row25_4) row25_8) row25_12) row25_16) row25_20) row25_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_0 : segmentCheck (checkAt 26) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_4 : segmentCheck (checkAt 26) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_8 : segmentCheck (checkAt 26) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_12 : segmentCheck (checkAt 26) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_16 : segmentCheck (checkAt 26) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_20 : segmentCheck (checkAt 26) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row26_24 : segmentCheck (checkAt 26) 24 3 = true := by decide +kernel

theorem lane26 : passRow 26 = true :=
  lane_segment (@segment_join (checkAt 26) 0 24 3 (@segment_join (checkAt 26) 0 20 4 (@segment_join (checkAt 26) 0 16 4 (@segment_join (checkAt 26) 0 12 4 (@segment_join (checkAt 26) 0 8 4 (@segment_join (checkAt 26) 0 4 4 row26_0 row26_4) row26_8) row26_12) row26_16) row26_20) row26_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_0 : segmentCheck (checkAt 27) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_4 : segmentCheck (checkAt 27) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_8 : segmentCheck (checkAt 27) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_12 : segmentCheck (checkAt 27) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_16 : segmentCheck (checkAt 27) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_20 : segmentCheck (checkAt 27) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row27_24 : segmentCheck (checkAt 27) 24 4 = true := by decide +kernel

theorem lane27 : passRow 27 = true :=
  lane_segment (@segment_join (checkAt 27) 0 24 4 (@segment_join (checkAt 27) 0 20 4 (@segment_join (checkAt 27) 0 16 4 (@segment_join (checkAt 27) 0 12 4 (@segment_join (checkAt 27) 0 8 4 (@segment_join (checkAt 27) 0 4 4 row27_0 row27_4) row27_8) row27_12) row27_16) row27_20) row27_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_0 : segmentCheck (checkAt 28) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_4 : segmentCheck (checkAt 28) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_8 : segmentCheck (checkAt 28) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_12 : segmentCheck (checkAt 28) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_16 : segmentCheck (checkAt 28) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_20 : segmentCheck (checkAt 28) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_24 : segmentCheck (checkAt 28) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row28_28 : segmentCheck (checkAt 28) 28 1 = true := by decide +kernel

theorem lane28 : passRow 28 = true :=
  lane_segment (@segment_join (checkAt 28) 0 28 1 (@segment_join (checkAt 28) 0 24 4 (@segment_join (checkAt 28) 0 20 4 (@segment_join (checkAt 28) 0 16 4 (@segment_join (checkAt 28) 0 12 4 (@segment_join (checkAt 28) 0 8 4 (@segment_join (checkAt 28) 0 4 4 row28_0 row28_4) row28_8) row28_12) row28_16) row28_20) row28_24) row28_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_0 : segmentCheck (checkAt 29) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_4 : segmentCheck (checkAt 29) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_8 : segmentCheck (checkAt 29) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_12 : segmentCheck (checkAt 29) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_16 : segmentCheck (checkAt 29) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_20 : segmentCheck (checkAt 29) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_24 : segmentCheck (checkAt 29) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row29_28 : segmentCheck (checkAt 29) 28 2 = true := by decide +kernel

theorem lane29 : passRow 29 = true :=
  lane_segment (@segment_join (checkAt 29) 0 28 2 (@segment_join (checkAt 29) 0 24 4 (@segment_join (checkAt 29) 0 20 4 (@segment_join (checkAt 29) 0 16 4 (@segment_join (checkAt 29) 0 12 4 (@segment_join (checkAt 29) 0 8 4 (@segment_join (checkAt 29) 0 4 4 row29_0 row29_4) row29_8) row29_12) row29_16) row29_20) row29_24) row29_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_0 : segmentCheck (checkAt 30) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_4 : segmentCheck (checkAt 30) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_8 : segmentCheck (checkAt 30) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_12 : segmentCheck (checkAt 30) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_16 : segmentCheck (checkAt 30) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_20 : segmentCheck (checkAt 30) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_24 : segmentCheck (checkAt 30) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row30_28 : segmentCheck (checkAt 30) 28 3 = true := by decide +kernel

theorem lane30 : passRow 30 = true :=
  lane_segment (@segment_join (checkAt 30) 0 28 3 (@segment_join (checkAt 30) 0 24 4 (@segment_join (checkAt 30) 0 20 4 (@segment_join (checkAt 30) 0 16 4 (@segment_join (checkAt 30) 0 12 4 (@segment_join (checkAt 30) 0 8 4 (@segment_join (checkAt 30) 0 4 4 row30_0 row30_4) row30_8) row30_12) row30_16) row30_20) row30_24) row30_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_0 : segmentCheck (checkAt 31) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_4 : segmentCheck (checkAt 31) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_8 : segmentCheck (checkAt 31) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_12 : segmentCheck (checkAt 31) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_16 : segmentCheck (checkAt 31) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_20 : segmentCheck (checkAt 31) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_24 : segmentCheck (checkAt 31) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row31_28 : segmentCheck (checkAt 31) 28 4 = true := by decide +kernel

theorem lane31 : passRow 31 = true :=
  lane_segment (@segment_join (checkAt 31) 0 28 4 (@segment_join (checkAt 31) 0 24 4 (@segment_join (checkAt 31) 0 20 4 (@segment_join (checkAt 31) 0 16 4 (@segment_join (checkAt 31) 0 12 4 (@segment_join (checkAt 31) 0 8 4 (@segment_join (checkAt 31) 0 4 4 row31_0 row31_4) row31_8) row31_12) row31_16) row31_20) row31_24) row31_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_0 : segmentCheck (checkAt 32) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_4 : segmentCheck (checkAt 32) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_8 : segmentCheck (checkAt 32) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_12 : segmentCheck (checkAt 32) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_16 : segmentCheck (checkAt 32) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_20 : segmentCheck (checkAt 32) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_24 : segmentCheck (checkAt 32) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_28 : segmentCheck (checkAt 32) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row32_32 : segmentCheck (checkAt 32) 32 1 = true := by decide +kernel

theorem lane32 : passRow 32 = true :=
  lane_segment (@segment_join (checkAt 32) 0 32 1 (@segment_join (checkAt 32) 0 28 4 (@segment_join (checkAt 32) 0 24 4 (@segment_join (checkAt 32) 0 20 4 (@segment_join (checkAt 32) 0 16 4 (@segment_join (checkAt 32) 0 12 4 (@segment_join (checkAt 32) 0 8 4 (@segment_join (checkAt 32) 0 4 4 row32_0 row32_4) row32_8) row32_12) row32_16) row32_20) row32_24) row32_28) row32_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_0 : segmentCheck (checkAt 33) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_4 : segmentCheck (checkAt 33) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_8 : segmentCheck (checkAt 33) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_12 : segmentCheck (checkAt 33) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_16 : segmentCheck (checkAt 33) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_20 : segmentCheck (checkAt 33) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_24 : segmentCheck (checkAt 33) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_28 : segmentCheck (checkAt 33) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row33_32 : segmentCheck (checkAt 33) 32 2 = true := by decide +kernel

theorem lane33 : passRow 33 = true :=
  lane_segment (@segment_join (checkAt 33) 0 32 2 (@segment_join (checkAt 33) 0 28 4 (@segment_join (checkAt 33) 0 24 4 (@segment_join (checkAt 33) 0 20 4 (@segment_join (checkAt 33) 0 16 4 (@segment_join (checkAt 33) 0 12 4 (@segment_join (checkAt 33) 0 8 4 (@segment_join (checkAt 33) 0 4 4 row33_0 row33_4) row33_8) row33_12) row33_16) row33_20) row33_24) row33_28) row33_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_0 : segmentCheck (checkAt 34) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_4 : segmentCheck (checkAt 34) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_8 : segmentCheck (checkAt 34) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_12 : segmentCheck (checkAt 34) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_16 : segmentCheck (checkAt 34) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_20 : segmentCheck (checkAt 34) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_24 : segmentCheck (checkAt 34) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_28 : segmentCheck (checkAt 34) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row34_32 : segmentCheck (checkAt 34) 32 3 = true := by decide +kernel

theorem lane34 : passRow 34 = true :=
  lane_segment (@segment_join (checkAt 34) 0 32 3 (@segment_join (checkAt 34) 0 28 4 (@segment_join (checkAt 34) 0 24 4 (@segment_join (checkAt 34) 0 20 4 (@segment_join (checkAt 34) 0 16 4 (@segment_join (checkAt 34) 0 12 4 (@segment_join (checkAt 34) 0 8 4 (@segment_join (checkAt 34) 0 4 4 row34_0 row34_4) row34_8) row34_12) row34_16) row34_20) row34_24) row34_28) row34_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_0 : segmentCheck (checkAt 35) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_4 : segmentCheck (checkAt 35) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_8 : segmentCheck (checkAt 35) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_12 : segmentCheck (checkAt 35) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_16 : segmentCheck (checkAt 35) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_20 : segmentCheck (checkAt 35) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_24 : segmentCheck (checkAt 35) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_28 : segmentCheck (checkAt 35) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row35_32 : segmentCheck (checkAt 35) 32 4 = true := by decide +kernel

theorem lane35 : passRow 35 = true :=
  lane_segment (@segment_join (checkAt 35) 0 32 4 (@segment_join (checkAt 35) 0 28 4 (@segment_join (checkAt 35) 0 24 4 (@segment_join (checkAt 35) 0 20 4 (@segment_join (checkAt 35) 0 16 4 (@segment_join (checkAt 35) 0 12 4 (@segment_join (checkAt 35) 0 8 4 (@segment_join (checkAt 35) 0 4 4 row35_0 row35_4) row35_8) row35_12) row35_16) row35_20) row35_24) row35_28) row35_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_0 : segmentCheck (checkAt 36) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_4 : segmentCheck (checkAt 36) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_8 : segmentCheck (checkAt 36) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_12 : segmentCheck (checkAt 36) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_16 : segmentCheck (checkAt 36) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_20 : segmentCheck (checkAt 36) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_24 : segmentCheck (checkAt 36) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_28 : segmentCheck (checkAt 36) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_32 : segmentCheck (checkAt 36) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row36_36 : segmentCheck (checkAt 36) 36 1 = true := by decide +kernel

theorem lane36 : passRow 36 = true :=
  lane_segment (@segment_join (checkAt 36) 0 36 1 (@segment_join (checkAt 36) 0 32 4 (@segment_join (checkAt 36) 0 28 4 (@segment_join (checkAt 36) 0 24 4 (@segment_join (checkAt 36) 0 20 4 (@segment_join (checkAt 36) 0 16 4 (@segment_join (checkAt 36) 0 12 4 (@segment_join (checkAt 36) 0 8 4 (@segment_join (checkAt 36) 0 4 4 row36_0 row36_4) row36_8) row36_12) row36_16) row36_20) row36_24) row36_28) row36_32) row36_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_0 : segmentCheck (checkAt 37) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_4 : segmentCheck (checkAt 37) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_8 : segmentCheck (checkAt 37) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_12 : segmentCheck (checkAt 37) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_16 : segmentCheck (checkAt 37) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_20 : segmentCheck (checkAt 37) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_24 : segmentCheck (checkAt 37) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_28 : segmentCheck (checkAt 37) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_32 : segmentCheck (checkAt 37) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row37_36 : segmentCheck (checkAt 37) 36 2 = true := by decide +kernel

theorem lane37 : passRow 37 = true :=
  lane_segment (@segment_join (checkAt 37) 0 36 2 (@segment_join (checkAt 37) 0 32 4 (@segment_join (checkAt 37) 0 28 4 (@segment_join (checkAt 37) 0 24 4 (@segment_join (checkAt 37) 0 20 4 (@segment_join (checkAt 37) 0 16 4 (@segment_join (checkAt 37) 0 12 4 (@segment_join (checkAt 37) 0 8 4 (@segment_join (checkAt 37) 0 4 4 row37_0 row37_4) row37_8) row37_12) row37_16) row37_20) row37_24) row37_28) row37_32) row37_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_0 : segmentCheck (checkAt 38) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_4 : segmentCheck (checkAt 38) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_8 : segmentCheck (checkAt 38) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_12 : segmentCheck (checkAt 38) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_16 : segmentCheck (checkAt 38) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_20 : segmentCheck (checkAt 38) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_24 : segmentCheck (checkAt 38) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_28 : segmentCheck (checkAt 38) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_32 : segmentCheck (checkAt 38) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row38_36 : segmentCheck (checkAt 38) 36 3 = true := by decide +kernel

theorem lane38 : passRow 38 = true :=
  lane_segment (@segment_join (checkAt 38) 0 36 3 (@segment_join (checkAt 38) 0 32 4 (@segment_join (checkAt 38) 0 28 4 (@segment_join (checkAt 38) 0 24 4 (@segment_join (checkAt 38) 0 20 4 (@segment_join (checkAt 38) 0 16 4 (@segment_join (checkAt 38) 0 12 4 (@segment_join (checkAt 38) 0 8 4 (@segment_join (checkAt 38) 0 4 4 row38_0 row38_4) row38_8) row38_12) row38_16) row38_20) row38_24) row38_28) row38_32) row38_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_0 : segmentCheck (checkAt 39) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_4 : segmentCheck (checkAt 39) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_8 : segmentCheck (checkAt 39) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_12 : segmentCheck (checkAt 39) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_16 : segmentCheck (checkAt 39) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_20 : segmentCheck (checkAt 39) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_24 : segmentCheck (checkAt 39) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_28 : segmentCheck (checkAt 39) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_32 : segmentCheck (checkAt 39) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row39_36 : segmentCheck (checkAt 39) 36 2 = true := by decide +kernel

theorem lane39 : passRow 39 = true :=
  lane_segment (@segment_join (checkAt 39) 0 36 2 (@segment_join (checkAt 39) 0 32 4 (@segment_join (checkAt 39) 0 28 4 (@segment_join (checkAt 39) 0 24 4 (@segment_join (checkAt 39) 0 20 4 (@segment_join (checkAt 39) 0 16 4 (@segment_join (checkAt 39) 0 12 4 (@segment_join (checkAt 39) 0 8 4 (@segment_join (checkAt 39) 0 4 4 row39_0 row39_4) row39_8) row39_12) row39_16) row39_20) row39_24) row39_28) row39_32) row39_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_0 : segmentCheck (checkAt 40) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_4 : segmentCheck (checkAt 40) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_8 : segmentCheck (checkAt 40) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_12 : segmentCheck (checkAt 40) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_16 : segmentCheck (checkAt 40) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_20 : segmentCheck (checkAt 40) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_24 : segmentCheck (checkAt 40) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_28 : segmentCheck (checkAt 40) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_32 : segmentCheck (checkAt 40) 32 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row40_36 : segmentCheck (checkAt 40) 36 1 = true := by decide +kernel

theorem lane40 : passRow 40 = true :=
  lane_segment (@segment_join (checkAt 40) 0 36 1 (@segment_join (checkAt 40) 0 32 4 (@segment_join (checkAt 40) 0 28 4 (@segment_join (checkAt 40) 0 24 4 (@segment_join (checkAt 40) 0 20 4 (@segment_join (checkAt 40) 0 16 4 (@segment_join (checkAt 40) 0 12 4 (@segment_join (checkAt 40) 0 8 4 (@segment_join (checkAt 40) 0 4 4 row40_0 row40_4) row40_8) row40_12) row40_16) row40_20) row40_24) row40_28) row40_32) row40_36)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_0 : segmentCheck (checkAt 41) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_4 : segmentCheck (checkAt 41) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_8 : segmentCheck (checkAt 41) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_12 : segmentCheck (checkAt 41) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_16 : segmentCheck (checkAt 41) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_20 : segmentCheck (checkAt 41) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_24 : segmentCheck (checkAt 41) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_28 : segmentCheck (checkAt 41) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row41_32 : segmentCheck (checkAt 41) 32 4 = true := by decide +kernel

theorem lane41 : passRow 41 = true :=
  lane_segment (@segment_join (checkAt 41) 0 32 4 (@segment_join (checkAt 41) 0 28 4 (@segment_join (checkAt 41) 0 24 4 (@segment_join (checkAt 41) 0 20 4 (@segment_join (checkAt 41) 0 16 4 (@segment_join (checkAt 41) 0 12 4 (@segment_join (checkAt 41) 0 8 4 (@segment_join (checkAt 41) 0 4 4 row41_0 row41_4) row41_8) row41_12) row41_16) row41_20) row41_24) row41_28) row41_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_0 : segmentCheck (checkAt 42) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_4 : segmentCheck (checkAt 42) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_8 : segmentCheck (checkAt 42) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_12 : segmentCheck (checkAt 42) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_16 : segmentCheck (checkAt 42) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_20 : segmentCheck (checkAt 42) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_24 : segmentCheck (checkAt 42) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_28 : segmentCheck (checkAt 42) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row42_32 : segmentCheck (checkAt 42) 32 3 = true := by decide +kernel

theorem lane42 : passRow 42 = true :=
  lane_segment (@segment_join (checkAt 42) 0 32 3 (@segment_join (checkAt 42) 0 28 4 (@segment_join (checkAt 42) 0 24 4 (@segment_join (checkAt 42) 0 20 4 (@segment_join (checkAt 42) 0 16 4 (@segment_join (checkAt 42) 0 12 4 (@segment_join (checkAt 42) 0 8 4 (@segment_join (checkAt 42) 0 4 4 row42_0 row42_4) row42_8) row42_12) row42_16) row42_20) row42_24) row42_28) row42_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_0 : segmentCheck (checkAt 43) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_4 : segmentCheck (checkAt 43) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_8 : segmentCheck (checkAt 43) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_12 : segmentCheck (checkAt 43) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_16 : segmentCheck (checkAt 43) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_20 : segmentCheck (checkAt 43) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_24 : segmentCheck (checkAt 43) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_28 : segmentCheck (checkAt 43) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row43_32 : segmentCheck (checkAt 43) 32 2 = true := by decide +kernel

theorem lane43 : passRow 43 = true :=
  lane_segment (@segment_join (checkAt 43) 0 32 2 (@segment_join (checkAt 43) 0 28 4 (@segment_join (checkAt 43) 0 24 4 (@segment_join (checkAt 43) 0 20 4 (@segment_join (checkAt 43) 0 16 4 (@segment_join (checkAt 43) 0 12 4 (@segment_join (checkAt 43) 0 8 4 (@segment_join (checkAt 43) 0 4 4 row43_0 row43_4) row43_8) row43_12) row43_16) row43_20) row43_24) row43_28) row43_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_0 : segmentCheck (checkAt 44) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_4 : segmentCheck (checkAt 44) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_8 : segmentCheck (checkAt 44) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_12 : segmentCheck (checkAt 44) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_16 : segmentCheck (checkAt 44) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_20 : segmentCheck (checkAt 44) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_24 : segmentCheck (checkAt 44) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_28 : segmentCheck (checkAt 44) 28 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row44_32 : segmentCheck (checkAt 44) 32 1 = true := by decide +kernel

theorem lane44 : passRow 44 = true :=
  lane_segment (@segment_join (checkAt 44) 0 32 1 (@segment_join (checkAt 44) 0 28 4 (@segment_join (checkAt 44) 0 24 4 (@segment_join (checkAt 44) 0 20 4 (@segment_join (checkAt 44) 0 16 4 (@segment_join (checkAt 44) 0 12 4 (@segment_join (checkAt 44) 0 8 4 (@segment_join (checkAt 44) 0 4 4 row44_0 row44_4) row44_8) row44_12) row44_16) row44_20) row44_24) row44_28) row44_32)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_0 : segmentCheck (checkAt 45) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_4 : segmentCheck (checkAt 45) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_8 : segmentCheck (checkAt 45) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_12 : segmentCheck (checkAt 45) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_16 : segmentCheck (checkAt 45) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_20 : segmentCheck (checkAt 45) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_24 : segmentCheck (checkAt 45) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row45_28 : segmentCheck (checkAt 45) 28 4 = true := by decide +kernel

theorem lane45 : passRow 45 = true :=
  lane_segment (@segment_join (checkAt 45) 0 28 4 (@segment_join (checkAt 45) 0 24 4 (@segment_join (checkAt 45) 0 20 4 (@segment_join (checkAt 45) 0 16 4 (@segment_join (checkAt 45) 0 12 4 (@segment_join (checkAt 45) 0 8 4 (@segment_join (checkAt 45) 0 4 4 row45_0 row45_4) row45_8) row45_12) row45_16) row45_20) row45_24) row45_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_0 : segmentCheck (checkAt 46) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_4 : segmentCheck (checkAt 46) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_8 : segmentCheck (checkAt 46) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_12 : segmentCheck (checkAt 46) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_16 : segmentCheck (checkAt 46) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_20 : segmentCheck (checkAt 46) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_24 : segmentCheck (checkAt 46) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row46_28 : segmentCheck (checkAt 46) 28 3 = true := by decide +kernel

theorem lane46 : passRow 46 = true :=
  lane_segment (@segment_join (checkAt 46) 0 28 3 (@segment_join (checkAt 46) 0 24 4 (@segment_join (checkAt 46) 0 20 4 (@segment_join (checkAt 46) 0 16 4 (@segment_join (checkAt 46) 0 12 4 (@segment_join (checkAt 46) 0 8 4 (@segment_join (checkAt 46) 0 4 4 row46_0 row46_4) row46_8) row46_12) row46_16) row46_20) row46_24) row46_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_0 : segmentCheck (checkAt 47) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_4 : segmentCheck (checkAt 47) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_8 : segmentCheck (checkAt 47) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_12 : segmentCheck (checkAt 47) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_16 : segmentCheck (checkAt 47) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_20 : segmentCheck (checkAt 47) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_24 : segmentCheck (checkAt 47) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row47_28 : segmentCheck (checkAt 47) 28 2 = true := by decide +kernel

theorem lane47 : passRow 47 = true :=
  lane_segment (@segment_join (checkAt 47) 0 28 2 (@segment_join (checkAt 47) 0 24 4 (@segment_join (checkAt 47) 0 20 4 (@segment_join (checkAt 47) 0 16 4 (@segment_join (checkAt 47) 0 12 4 (@segment_join (checkAt 47) 0 8 4 (@segment_join (checkAt 47) 0 4 4 row47_0 row47_4) row47_8) row47_12) row47_16) row47_20) row47_24) row47_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_0 : segmentCheck (checkAt 48) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_4 : segmentCheck (checkAt 48) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_8 : segmentCheck (checkAt 48) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_12 : segmentCheck (checkAt 48) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_16 : segmentCheck (checkAt 48) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_20 : segmentCheck (checkAt 48) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_24 : segmentCheck (checkAt 48) 24 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row48_28 : segmentCheck (checkAt 48) 28 1 = true := by decide +kernel

theorem lane48 : passRow 48 = true :=
  lane_segment (@segment_join (checkAt 48) 0 28 1 (@segment_join (checkAt 48) 0 24 4 (@segment_join (checkAt 48) 0 20 4 (@segment_join (checkAt 48) 0 16 4 (@segment_join (checkAt 48) 0 12 4 (@segment_join (checkAt 48) 0 8 4 (@segment_join (checkAt 48) 0 4 4 row48_0 row48_4) row48_8) row48_12) row48_16) row48_20) row48_24) row48_28)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_0 : segmentCheck (checkAt 49) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_4 : segmentCheck (checkAt 49) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_8 : segmentCheck (checkAt 49) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_12 : segmentCheck (checkAt 49) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_16 : segmentCheck (checkAt 49) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_20 : segmentCheck (checkAt 49) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row49_24 : segmentCheck (checkAt 49) 24 4 = true := by decide +kernel

theorem lane49 : passRow 49 = true :=
  lane_segment (@segment_join (checkAt 49) 0 24 4 (@segment_join (checkAt 49) 0 20 4 (@segment_join (checkAt 49) 0 16 4 (@segment_join (checkAt 49) 0 12 4 (@segment_join (checkAt 49) 0 8 4 (@segment_join (checkAt 49) 0 4 4 row49_0 row49_4) row49_8) row49_12) row49_16) row49_20) row49_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_0 : segmentCheck (checkAt 50) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_4 : segmentCheck (checkAt 50) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_8 : segmentCheck (checkAt 50) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_12 : segmentCheck (checkAt 50) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_16 : segmentCheck (checkAt 50) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_20 : segmentCheck (checkAt 50) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row50_24 : segmentCheck (checkAt 50) 24 3 = true := by decide +kernel

theorem lane50 : passRow 50 = true :=
  lane_segment (@segment_join (checkAt 50) 0 24 3 (@segment_join (checkAt 50) 0 20 4 (@segment_join (checkAt 50) 0 16 4 (@segment_join (checkAt 50) 0 12 4 (@segment_join (checkAt 50) 0 8 4 (@segment_join (checkAt 50) 0 4 4 row50_0 row50_4) row50_8) row50_12) row50_16) row50_20) row50_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_0 : segmentCheck (checkAt 51) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_4 : segmentCheck (checkAt 51) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_8 : segmentCheck (checkAt 51) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_12 : segmentCheck (checkAt 51) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_16 : segmentCheck (checkAt 51) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_20 : segmentCheck (checkAt 51) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row51_24 : segmentCheck (checkAt 51) 24 2 = true := by decide +kernel

theorem lane51 : passRow 51 = true :=
  lane_segment (@segment_join (checkAt 51) 0 24 2 (@segment_join (checkAt 51) 0 20 4 (@segment_join (checkAt 51) 0 16 4 (@segment_join (checkAt 51) 0 12 4 (@segment_join (checkAt 51) 0 8 4 (@segment_join (checkAt 51) 0 4 4 row51_0 row51_4) row51_8) row51_12) row51_16) row51_20) row51_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_0 : segmentCheck (checkAt 52) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_4 : segmentCheck (checkAt 52) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_8 : segmentCheck (checkAt 52) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_12 : segmentCheck (checkAt 52) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_16 : segmentCheck (checkAt 52) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_20 : segmentCheck (checkAt 52) 20 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row52_24 : segmentCheck (checkAt 52) 24 1 = true := by decide +kernel

theorem lane52 : passRow 52 = true :=
  lane_segment (@segment_join (checkAt 52) 0 24 1 (@segment_join (checkAt 52) 0 20 4 (@segment_join (checkAt 52) 0 16 4 (@segment_join (checkAt 52) 0 12 4 (@segment_join (checkAt 52) 0 8 4 (@segment_join (checkAt 52) 0 4 4 row52_0 row52_4) row52_8) row52_12) row52_16) row52_20) row52_24)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_0 : segmentCheck (checkAt 53) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_4 : segmentCheck (checkAt 53) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_8 : segmentCheck (checkAt 53) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_12 : segmentCheck (checkAt 53) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_16 : segmentCheck (checkAt 53) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row53_20 : segmentCheck (checkAt 53) 20 4 = true := by decide +kernel

theorem lane53 : passRow 53 = true :=
  lane_segment (@segment_join (checkAt 53) 0 20 4 (@segment_join (checkAt 53) 0 16 4 (@segment_join (checkAt 53) 0 12 4 (@segment_join (checkAt 53) 0 8 4 (@segment_join (checkAt 53) 0 4 4 row53_0 row53_4) row53_8) row53_12) row53_16) row53_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_0 : segmentCheck (checkAt 54) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_4 : segmentCheck (checkAt 54) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_8 : segmentCheck (checkAt 54) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_12 : segmentCheck (checkAt 54) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_16 : segmentCheck (checkAt 54) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row54_20 : segmentCheck (checkAt 54) 20 3 = true := by decide +kernel

theorem lane54 : passRow 54 = true :=
  lane_segment (@segment_join (checkAt 54) 0 20 3 (@segment_join (checkAt 54) 0 16 4 (@segment_join (checkAt 54) 0 12 4 (@segment_join (checkAt 54) 0 8 4 (@segment_join (checkAt 54) 0 4 4 row54_0 row54_4) row54_8) row54_12) row54_16) row54_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_0 : segmentCheck (checkAt 55) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_4 : segmentCheck (checkAt 55) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_8 : segmentCheck (checkAt 55) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_12 : segmentCheck (checkAt 55) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_16 : segmentCheck (checkAt 55) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row55_20 : segmentCheck (checkAt 55) 20 2 = true := by decide +kernel

theorem lane55 : passRow 55 = true :=
  lane_segment (@segment_join (checkAt 55) 0 20 2 (@segment_join (checkAt 55) 0 16 4 (@segment_join (checkAt 55) 0 12 4 (@segment_join (checkAt 55) 0 8 4 (@segment_join (checkAt 55) 0 4 4 row55_0 row55_4) row55_8) row55_12) row55_16) row55_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_0 : segmentCheck (checkAt 56) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_4 : segmentCheck (checkAt 56) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_8 : segmentCheck (checkAt 56) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_12 : segmentCheck (checkAt 56) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_16 : segmentCheck (checkAt 56) 16 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row56_20 : segmentCheck (checkAt 56) 20 1 = true := by decide +kernel

theorem lane56 : passRow 56 = true :=
  lane_segment (@segment_join (checkAt 56) 0 20 1 (@segment_join (checkAt 56) 0 16 4 (@segment_join (checkAt 56) 0 12 4 (@segment_join (checkAt 56) 0 8 4 (@segment_join (checkAt 56) 0 4 4 row56_0 row56_4) row56_8) row56_12) row56_16) row56_20)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_0 : segmentCheck (checkAt 57) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_4 : segmentCheck (checkAt 57) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_8 : segmentCheck (checkAt 57) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_12 : segmentCheck (checkAt 57) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row57_16 : segmentCheck (checkAt 57) 16 4 = true := by decide +kernel

theorem lane57 : passRow 57 = true :=
  lane_segment (@segment_join (checkAt 57) 0 16 4 (@segment_join (checkAt 57) 0 12 4 (@segment_join (checkAt 57) 0 8 4 (@segment_join (checkAt 57) 0 4 4 row57_0 row57_4) row57_8) row57_12) row57_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_0 : segmentCheck (checkAt 58) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_4 : segmentCheck (checkAt 58) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_8 : segmentCheck (checkAt 58) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_12 : segmentCheck (checkAt 58) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row58_16 : segmentCheck (checkAt 58) 16 3 = true := by decide +kernel

theorem lane58 : passRow 58 = true :=
  lane_segment (@segment_join (checkAt 58) 0 16 3 (@segment_join (checkAt 58) 0 12 4 (@segment_join (checkAt 58) 0 8 4 (@segment_join (checkAt 58) 0 4 4 row58_0 row58_4) row58_8) row58_12) row58_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_0 : segmentCheck (checkAt 59) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_4 : segmentCheck (checkAt 59) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_8 : segmentCheck (checkAt 59) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_12 : segmentCheck (checkAt 59) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row59_16 : segmentCheck (checkAt 59) 16 2 = true := by decide +kernel

theorem lane59 : passRow 59 = true :=
  lane_segment (@segment_join (checkAt 59) 0 16 2 (@segment_join (checkAt 59) 0 12 4 (@segment_join (checkAt 59) 0 8 4 (@segment_join (checkAt 59) 0 4 4 row59_0 row59_4) row59_8) row59_12) row59_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_0 : segmentCheck (checkAt 60) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_4 : segmentCheck (checkAt 60) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_8 : segmentCheck (checkAt 60) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_12 : segmentCheck (checkAt 60) 12 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row60_16 : segmentCheck (checkAt 60) 16 1 = true := by decide +kernel

theorem lane60 : passRow 60 = true :=
  lane_segment (@segment_join (checkAt 60) 0 16 1 (@segment_join (checkAt 60) 0 12 4 (@segment_join (checkAt 60) 0 8 4 (@segment_join (checkAt 60) 0 4 4 row60_0 row60_4) row60_8) row60_12) row60_16)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_0 : segmentCheck (checkAt 61) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_4 : segmentCheck (checkAt 61) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_8 : segmentCheck (checkAt 61) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row61_12 : segmentCheck (checkAt 61) 12 4 = true := by decide +kernel

theorem lane61 : passRow 61 = true :=
  lane_segment (@segment_join (checkAt 61) 0 12 4 (@segment_join (checkAt 61) 0 8 4 (@segment_join (checkAt 61) 0 4 4 row61_0 row61_4) row61_8) row61_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_0 : segmentCheck (checkAt 62) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_4 : segmentCheck (checkAt 62) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_8 : segmentCheck (checkAt 62) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row62_12 : segmentCheck (checkAt 62) 12 3 = true := by decide +kernel

theorem lane62 : passRow 62 = true :=
  lane_segment (@segment_join (checkAt 62) 0 12 3 (@segment_join (checkAt 62) 0 8 4 (@segment_join (checkAt 62) 0 4 4 row62_0 row62_4) row62_8) row62_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_0 : segmentCheck (checkAt 63) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_4 : segmentCheck (checkAt 63) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_8 : segmentCheck (checkAt 63) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row63_12 : segmentCheck (checkAt 63) 12 2 = true := by decide +kernel

theorem lane63 : passRow 63 = true :=
  lane_segment (@segment_join (checkAt 63) 0 12 2 (@segment_join (checkAt 63) 0 8 4 (@segment_join (checkAt 63) 0 4 4 row63_0 row63_4) row63_8) row63_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_0 : segmentCheck (checkAt 64) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_4 : segmentCheck (checkAt 64) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_8 : segmentCheck (checkAt 64) 8 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row64_12 : segmentCheck (checkAt 64) 12 1 = true := by decide +kernel

theorem lane64 : passRow 64 = true :=
  lane_segment (@segment_join (checkAt 64) 0 12 1 (@segment_join (checkAt 64) 0 8 4 (@segment_join (checkAt 64) 0 4 4 row64_0 row64_4) row64_8) row64_12)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_0 : segmentCheck (checkAt 65) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_4 : segmentCheck (checkAt 65) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row65_8 : segmentCheck (checkAt 65) 8 4 = true := by decide +kernel

theorem lane65 : passRow 65 = true :=
  lane_segment (@segment_join (checkAt 65) 0 8 4 (@segment_join (checkAt 65) 0 4 4 row65_0 row65_4) row65_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_0 : segmentCheck (checkAt 66) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_4 : segmentCheck (checkAt 66) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row66_8 : segmentCheck (checkAt 66) 8 3 = true := by decide +kernel

theorem lane66 : passRow 66 = true :=
  lane_segment (@segment_join (checkAt 66) 0 8 3 (@segment_join (checkAt 66) 0 4 4 row66_0 row66_4) row66_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_0 : segmentCheck (checkAt 67) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_4 : segmentCheck (checkAt 67) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row67_8 : segmentCheck (checkAt 67) 8 2 = true := by decide +kernel

theorem lane67 : passRow 67 = true :=
  lane_segment (@segment_join (checkAt 67) 0 8 2 (@segment_join (checkAt 67) 0 4 4 row67_0 row67_4) row67_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_0 : segmentCheck (checkAt 68) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_4 : segmentCheck (checkAt 68) 4 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row68_8 : segmentCheck (checkAt 68) 8 1 = true := by decide +kernel

theorem lane68 : passRow 68 = true :=
  lane_segment (@segment_join (checkAt 68) 0 8 1 (@segment_join (checkAt 68) 0 4 4 row68_0 row68_4) row68_8)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row69_0 : segmentCheck (checkAt 69) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row69_4 : segmentCheck (checkAt 69) 4 4 = true := by decide +kernel

theorem lane69 : passRow 69 = true :=
  lane_segment (@segment_join (checkAt 69) 0 4 4 row69_0 row69_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row70_0 : segmentCheck (checkAt 70) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row70_4 : segmentCheck (checkAt 70) 4 3 = true := by decide +kernel

theorem lane70 : passRow 70 = true :=
  lane_segment (@segment_join (checkAt 70) 0 4 3 row70_0 row70_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row71_0 : segmentCheck (checkAt 71) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row71_4 : segmentCheck (checkAt 71) 4 2 = true := by decide +kernel

theorem lane71 : passRow 71 = true :=
  lane_segment (@segment_join (checkAt 71) 0 4 2 row71_0 row71_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row72_0 : segmentCheck (checkAt 72) 0 4 = true := by decide +kernel

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row72_4 : segmentCheck (checkAt 72) 4 1 = true := by decide +kernel

theorem lane72 : passRow 72 = true :=
  lane_segment (@segment_join (checkAt 72) 0 4 1 row72_0 row72_4)

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row73_0 : segmentCheck (checkAt 73) 0 4 = true := by decide +kernel

theorem lane73 : passRow 73 = true :=
  lane_segment row73_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row74_0 : segmentCheck (checkAt 74) 0 3 = true := by decide +kernel

theorem lane74 : passRow 74 = true :=
  lane_segment row74_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row75_0 : segmentCheck (checkAt 75) 0 2 = true := by decide +kernel

theorem lane75 : passRow 75 = true :=
  lane_segment row75_0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 22000 in
def row76_0 : segmentCheck (checkAt 76) 0 1 = true := by decide +kernel

theorem lane76 : passRow 76 = true :=
  lane_segment row76_0

set_option maxHeartbeats 3000000 in
theorem all_lanes : ∀ y : Fin 77, passRow y.val=true := by
  intro y
  fin_cases y
  · exact lane0
  · exact lane1
  · exact lane2
  · exact lane3
  · exact lane4
  · exact lane5
  · exact lane6
  · exact lane7
  · exact lane8
  · exact lane9
  · exact lane10
  · exact lane11
  · exact lane12
  · exact lane13
  · exact lane14
  · exact lane15
  · exact lane16
  · exact lane17
  · exact lane18
  · exact lane19
  · exact lane20
  · exact lane21
  · exact lane22
  · exact lane23
  · exact lane24
  · exact lane25
  · exact lane26
  · exact lane27
  · exact lane28
  · exact lane29
  · exact lane30
  · exact lane31
  · exact lane32
  · exact lane33
  · exact lane34
  · exact lane35
  · exact lane36
  · exact lane37
  · exact lane38
  · exact lane39
  · exact lane40
  · exact lane41
  · exact lane42
  · exact lane43
  · exact lane44
  · exact lane45
  · exact lane46
  · exact lane47
  · exact lane48
  · exact lane49
  · exact lane50
  · exact lane51
  · exact lane52
  · exact lane53
  · exact lane54
  · exact lane55
  · exact lane56
  · exact lane57
  · exact lane58
  · exact lane59
  · exact lane60
  · exact lane61
  · exact lane62
  · exact lane63
  · exact lane64
  · exact lane65
  · exact lane66
  · exact lane67
  · exact lane68
  · exact lane69
  · exact lane70
  · exact lane71
  · exact lane72
  · exact lane73
  · exact lane74
  · exact lane75
  · exact lane76

set_option maxHeartbeats 1500000 in
theorem numerical38 :
  let k : ℕ := 38
  let n := k+k
  let C (r s : ℕ) : ℝ := r.choose s
  ∀ F : ℕ → ℕ → ℕ → ℝ,
    (∀ x y z, ¬ (x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n) → F x y z=0) →
    F 0 0 0=1 →
    (∀ x y z, F x y z=F y x z) →
    (∀ x y z, F x y z=F x z y) →
    (∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - C (m+y) y ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) →
    (∀ c : ℕ, 0<c → c ≤ k → ∀ (h : ℝ) (u v : ℕ → ℝ),
      let L (p : ℕ) (f : ℕ → ℝ) :=
        ∑ a ∈ range (c+1), C p a * (C (n-p) (c-a) * f (c-a))
      let K (p q : ℕ) (f g : ℕ → ℝ) (b : ℕ) :=
        ∑ a ∈ range (c+1), C (p-b) a *
          ∑ i ∈ range (c-a+1), C b i *
            ∑ t ∈ range (c-(a+i)+1), C (q-p+b) t *
              (let j := c-(a+i+t)
               C (n-q-b) j * (f (t+j) * g (i+j)))
      let R (p : ℕ) (f : ℕ → ℝ) :=
        (∑ b ∈ range (p+1), K p p f f b * (-1:ℝ)^b * F (n-p) p b)/(C n p)^2
      let B := K c k u v
      (∀ b, 0<b → b<c → B b=0) →
      0 ≤ C n c * h^2 + 2*h * (L c u * F 0 0 c / C n c) +
        2*h * (L k v * F 0 0 k / C n k) + R c u + R k v +
        2*((B 0 + B c) * F 0 c k / (C n c * C n k))) →
    F k 0 0 ≤ C n k := by
  dsimp only
  intro F hz h0 h12 h23 rows sq
  have mass : 0 ≤ Mass3 76 F extra38 := by
    simp only [extra38, Mass3_add]
    exact (add_nonneg (add_nonneg (testNorm_scalar norm38by1 norm38by1_valid F h0 sq)
      (testNorm_scalar norm38by5 norm38by5_valid F h0 sq))
      (testNorm_scalar norm38by7 norm38by7_valid F h0 sq))
  exact norm_dual (by decide : 76 ≤ 78) (by decide : 38 ≤ 76) F extra38 mass hz h0 h12 h23 rows
    price tax coeff (by decide +kernel) (by
      have hw := all_lanes
      unfold passRow at hw
      rw [screen_extra] at hw
      exact hw)

end Cut38

end ScalarDual

theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H1_R1.H4 := by
  exact ScalarDual.Cut38.numerical38
